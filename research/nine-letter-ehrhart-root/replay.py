#!/usr/bin/env python3
"""Replay the Lean proof from the module sources using the pinned Mathlib build."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def merged_source(root, module_order, statement_check):
    lines = ["import Mathlib"]
    for module in module_order:
        source = (root / f"{module}.lean").read_text().splitlines()
        body = [line for line in source if not line.startswith("import ")]
        opens = sum(
            bool(re.match(r"(?:noncomputable )?section(?:\s|$)|namespace\s", line))
            for line in body
        )
        closes = sum(bool(re.match(r"end(?:\s|$)", line)) for line in body)
        if closes > opens:
            raise ValueError(f"Unbalanced Lean scopes in {module}")
        lines.extend(("", f"/- Module {module} -/", "section", *body))
        lines.extend("end" for _ in range(1 + opens - closes))
    lines.append(statement_check)
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modules", action="store_true", help="compile each module independently")
    arguments = parser.parse_args()
    root = Path(__file__).resolve().parent
    module_order = (root / "modules.txt").read_text().splitlines()
    lean = os.environ.get("SNAKE_LEAN", "lean")
    flags = ["-j1", "-DElab.async=false", "--trust=0", "-DwarningAsError=true"]
    statement_check = "#print axioms alternatingSnake_frozen_has_root_outside\n"
    if not arguments.modules:
        result = subprocess.run(
            [lean, *flags, "--stdin"], cwd=root,
            input=merged_source(root, module_order, statement_check), text=True,
            stdout=subprocess.PIPE, check=True,
        )
    else:
        with tempfile.TemporaryDirectory(prefix="snake-disk-replay-") as temporary:
            build = Path(temporary)
            environment = os.environ.copy()
            dependency_path = environment.get("LEAN_PATH", "")
            environment["LEAN_PATH"] = os.pathsep.join(
                path for path in (str(build), dependency_path) if path
            )
            for module in module_order:
                print(f"Checking {module}", flush=True)
                subprocess.run(
                    [lean, *flags, "-o", str(build / f"{module}.olean"), f"{module}.lean"],
                    cwd=root, env=environment, check=True,
                )
            check_axioms = "import AlternatingSnakeBridge\n" + statement_check
            result = subprocess.run(
                [lean, *flags, "--stdin"], cwd=root, env=environment,
                input=check_axioms, text=True, stdout=subprocess.PIPE, check=True,
            )
    print(result.stdout, end="")
    expected = (
        "'alternatingSnake_frozen_has_root_outside' depends on axioms: "
        "[propext, Classical.choice, Quot.sound]"
    )
    if result.stdout.strip() != expected:
        raise RuntimeError("Unexpected axiom dependencies")


if __name__ == "__main__":
    main()
