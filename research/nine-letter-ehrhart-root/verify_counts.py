#!/usr/bin/env python3
"""Check root-location and coefficient conjectures for short generalized snakes."""

import argparse
from functools import lru_cache
from itertools import product
from math import comb, gcd


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return tuple(result)


def add(a, b):
    padded = [0] * max(len(a), len(b))
    for i, coefficient in enumerate(a):
        padded[i] += coefficient
    for i, coefficient in enumerate(b):
        padded[i] += coefficient
    return tuple(padded)


@lru_cache(None)
def narayana(n):
    return tuple(
        comb(n + 1, k) * comb(n + 1, k + 1) // (n + 1)
        for k in range(n + 1)
    )


@lru_cache(None)
def numerator(word):
    # Braun and Jal, arXiv:2607.00922, Section 4, snake recurrence.
    last_opposite = word.rfind("R" if word.endswith("L") else "L")
    if last_opposite < 0:
        return narayana(len(word) + 1)
    prefix = last_opposite + 1
    run = len(word) - prefix
    p = narayana(run)
    p_next = narayana(run + 1)
    p_times_one_plus_x = multiply(p, (1, 1))
    xg = tuple(a - b for a, b in zip(p_next, p_times_one_plus_x))[:-1]
    return add(
        multiply(numerator(word[:prefix]), p),
        multiply(numerator(word[:prefix - 1]), xg),
    )


@lru_cache(None)
def quotient_basis(length):
    # Divide every d! * binomial(x+d-j,d) by the common factors,
    # with d=2*length+4 and numerator degree length+1.
    degree = 2 * length + 4
    common = length + 3
    basis = []
    for j in range(length + 2):
        term = (1,)
        for k in range(1 - j, 1):
            term = multiply(term, (k, 1))
        for k in range(common + 1, degree - j + 1):
            term = multiply(term, (k, 1))
        basis.append(term)
    return tuple(basis)


def quotient(word):
    basis = quotient_basis(len(word))
    coefficients = numerator(word)
    return tuple(sum(a * b for a, b in zip(coefficients, column)) for column in zip(*basis))


def routh_failure(coefficients):
    """Return a nonpositive row index in the exact Routh array, or None."""
    if coefficients[-1] < 0:
        coefficients = tuple(-c for c in coefficients)
    degree = len(coefficients) - 1
    if coefficients[-1] == 0:
        return 0
    rows = [list(coefficients[::-2]), list(coefficients[-2::-2])]
    for row in rows:
        row.extend([0] * (degree + 2 - len(row)))
    previous, current = rows
    for i in range(1, degree + 1):
        pivot = current[0]
        if pivot <= 0:
            return i
        next_row = [
            pivot * previous[j + 1] - previous[0] * current[j + 1]
            for j in range(degree + 1)
        ] + [0]
        divisor = gcd(*next_row) or 1
        previous, current = current, [value // divisor for value in next_row]
    return None


@lru_cache(None)
def disk_basis(length):
    # z=(w-1)/(w+1) sends |w|<1 to Re(z)<0. In original coordinates,
    # x=(-1+(length+3)z)/(1-z). Clear the denominator in degree length+1.
    degree = length + 1
    numerator_powers, denominator_powers = [(1,)], [(1,)]
    for _ in range(degree):
        numerator_powers.append(multiply(numerator_powers[-1], (-1, length + 3)))
        denominator_powers.append(multiply(denominator_powers[-1], (1, -1)))
    return tuple(
        multiply(numerator_powers[j], denominator_powers[degree - j])
        for j in range(degree + 1)
    )


def disk_transform(word, coefficients):
    basis = disk_basis(len(word))
    return tuple(sum(a * b for a, b in zip(coefficients, column)) for column in zip(*basis))


def evaluate(polynomial, x):
    value = 0
    for coefficient in reversed(polynomial):
        value = value * x + coefficient
    return value


def schur_reduce(polynomial):
    constant, leading = polynomial[0], polynomial[-1]
    if abs(constant) >= abs(leading):
        raise ValueError("Schur reduction requires the strict coefficient inequality")
    reduced = [
        leading * x - constant * y for x, y in zip(polynomial, reversed(polynomial))
    ][1:]
    factor = gcd(*reduced)
    return tuple(coefficient // factor for coefficient in reduced)


def verify_disk_counterexample():
    word = "LRLRLRLRL"
    verify_small_oracle(word)
    # Horner accumulation with powers of the denominator keeps everything integral.
    source = quotient(word)
    translated = (source[-1],)
    for power, coefficient in enumerate(reversed(source[:-1]), start=1):
        translated = add(multiply(translated, (-13, 11)), (coefficient * 2**power,))
    quartic = (64103928525, 436409183628, 1783854491342, 2006221970060, 1230634335821)
    squared = multiply((-1, 121), quartic)
    expected = [0] * (2 * len(squared) - 1)
    expected[::2] = squared
    assert translated == tuple(expected)
    quadratic = schur_reduce(schur_reduce(quartic))
    assert quadratic[0] > quadratic[-1] > 0
    print(word, "closed disk counterexample", quadratic, flush=True)


def independent_label_count(word, t):
    """Count labels by the two layer chains before adjoining the extrema."""
    values = [[1] * (t + 1) for _ in range(t + 1)]
    for letter in reversed(word):
        partial = [[0] * (t + 2) for _ in range(t + 2)]
        for a in range(t + 1):
            for b in range(t + 1):
                partial[a + 1][b + 1] = (
                    values[a][b] + partial[a + 1][b] + partial[a][b + 1] - partial[a][b]
                )
        values = [
            [
                partial[min(a, b) + 1][b + 1]
                if letter == "L" else partial[a + 1][min(a, b) + 1]
                for b in range(t + 1)
            ]
            for a in range(t + 1)
        ]
    return sum(map(sum, values))


def verify_small_oracle(word):
    degree = 2 * len(word) + 4
    h = numerator(word)
    for t in range(degree + 1):
        from_numerator = sum(c * comb(t + degree - j, degree) for j, c in enumerate(h))
        from_labels = sum((t - s + 1) * independent_label_count(word, s) for s in range(t + 1))
        if from_numerator != from_labels:
            raise AssertionError((word, t, from_numerator, from_labels))


def scan(maximum_length):
    for length in range(maximum_length + 1):
        coefficient, stability, disk = None, None, None
        words = [""] if length == 0 else (
            "L" + "".join(suffix) for suffix in product("LR", repeat=length - 1)
        )
        for word in words:
            if length <= 3:
                verify_small_oracle(word)
            q = quotient(word)
            if coefficient is None and min(q) <= 0:
                coefficient = word, q
            if stability is None:
                failure = routh_failure(q)
                if failure is not None:
                    stability = word, failure
            if disk is None:
                failure = routh_failure(disk_transform(word, q))
                if failure is not None:
                    disk = word, failure
        print(length, "nonpositive quotient", coefficient, "left half-plane", stability,
              "open disk quotient", disk, flush=True)
        numerator.cache_clear()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximum_length", type=int)
    arguments = parser.parse_args()
    verify_disk_counterexample()
    scan(arguments.maximum_length)
