import Mathlib

open Finset Polynomial

/-- The letters following the initial epsilon in a generalized snake word. -/
inductive GeneralizedSnakeOrder.Letter
  | L | R
  deriving DecidableEq

/-- At each step the new covers are recorded with the smaller element first. -/
def GeneralizedSnakeOrder.addedCovers :
    ℕ → Option GeneralizedSnakeOrder.Letter → List GeneralizedSnakeOrder.Letter → List (ℕ × ℕ)
  | _, _, [] => []
  | n, previous, a :: rest =>
    let upper := if previous = none then
        if a = .L then 2 * n - 1 else 2 * n
      else if previous = some a then 2 * n else 2 * n - 1
    [(2 * n + 3, 2 * n + 1), (2 * n + 3, 2 * n + 2), (2 * n + 2, upper)] ++
      GeneralizedSnakeOrder.addedCovers (n + 1) (some a) rest

def GeneralizedSnakeOrder.coverLabels (w : List GeneralizedSnakeOrder.Letter) : List (ℕ × ℕ) :=
  [(1, 0), (2, 0), (3, 1), (3, 2)] ++ GeneralizedSnakeOrder.addedCovers 1 none w

/-- A lattice point using exactly j coordinate values is an order-preserving
surjection to j ranks together with a choice of j values from 0 through t.
This gives the Ehrhart polynomial in the binomial basis. -/
noncomputable def GeneralizedSnakeOrder.polynomialFromCovers (n : ℕ) (labels : List (ℕ × ℕ)) :
    ℚ[X] :=
  let d := 2 * n + 3 + 1
  let edges : List (Fin d × Fin d) :=
    labels.map fun (a, b) => (Fin.ofNat _ a, Fin.ofNat _ b)
  ∑ j : Fin (d + 1),
    C ((Nat.card {f : Fin d → Fin j //
        (∀ e ∈ edges, f e.1 ≤ f e.2) ∧ Function.Surjective f} : ℚ) /
        (j.val.factorial : ℚ)) *
      (descPochhammer ℚ j).comp (X + C 1)

noncomputable def GeneralizedSnakeOrder.polynomial (w : List GeneralizedSnakeOrder.Letter) : ℚ[X] :=
  GeneralizedSnakeOrder.polynomialFromCovers w.length (GeneralizedSnakeOrder.coverLabels w)

def wishpool_target_prop : Prop :=
  ∀ (w : List GeneralizedSnakeOrder.Letter) (k : ℕ),
    0 ≤ (GeneralizedSnakeOrder.polynomial w).coeff k
