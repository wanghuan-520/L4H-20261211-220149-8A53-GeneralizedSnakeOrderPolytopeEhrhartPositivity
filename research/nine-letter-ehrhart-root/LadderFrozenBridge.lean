import Target53
import SurjectiveLabels

open Polynomial

def frozen53Relation (w : List GeneralizedSnakeOrder.Letter)
    (a b : Fin (2 * w.length + 3 + 1)) : Prop :=
  (a,b) ∈ (GeneralizedSnakeOrder.coverLabels w).map fun (a,b) => (Fin.ofNat _ a,Fin.ofNat _ b)

theorem frozen53_map_eq_orderLabelPolynomial (w : List GeneralizedSnakeOrder.Letter) :
    (GeneralizedSnakeOrder.polynomial w).map (Rat.castHom ℝ) = orderLabelPolynomial (frozen53Relation w) := by
  unfold GeneralizedSnakeOrder.polynomial GeneralizedSnakeOrder.polynomialFromCovers orderLabelPolynomial
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hiff (f : Fin (2 * w.length + 3 + 1) → Fin j.val) :
      (∀ e ∈ (GeneralizedSnakeOrder.coverLabels w).map fun (a,b) => (Fin.ofNat _ a,Fin.ofNat _ b),
          f e.1 ≤ f e.2) ↔ ∀ a b, frozen53Relation w a b → f a ≤ f b := by
    constructor
    · exact fun h a b hab => h (a,b) hab
    · rintro h ⟨a,b⟩ hab
      exact h a b hab
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, descPochhammer_map,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_one]
  push_cast
  have hc : Nat.card { f : Fin (2 * w.length + 3 + 1) → Fin j.val //
      (∀ e ∈ (GeneralizedSnakeOrder.coverLabels w).map fun (a,b) => (Fin.ofNat _ a,Fin.ofNat _ b),
        f e.1 ≤ f e.2) ∧ Function.Surjective f } =
      Nat.card (SurjectiveRelLabels (frozen53Relation w) j.val) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun f => and_congr_left (fun _ => hiff f))
  rw [hc]
  change C (((↑(Nat.card (SurjectiveRelLabels (frozen53Relation w) j.val)) /
    ↑j.val.factorial : ℚ) : ℝ)) * _ = _
  push_cast
  rfl

theorem frozen53_nonneg_of_rectangle (w : List GeneralizedSnakeOrder.Letter) (m : ℕ)
    (h : ∀ t, Nat.card (BoundedRelLabels (frozen53Relation w) t) =
      Nat.card (RectangleLabels (m + 1) t)) :
    ∀ k, 0 ≤ (GeneralizedSnakeOrder.polynomial w).coeff k := by
  have he : (GeneralizedSnakeOrder.polynomial w).map (Rat.castHom ℝ) = rectanglePolynomial (m + 1) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hsub : Set.range (fun t : ℕ => (t : ℝ)) ⊆ {x | eval x
        ((GeneralizedSnakeOrder.polynomial w).map (Rat.castHom ℝ)) = eval x (rectanglePolynomial (m + 1))} := by
      rintro x ⟨t,rfl⟩
      change _ = _
      rw [frozen53_map_eq_orderLabelPolynomial, orderLabelPolynomial_evaluates,
        rectangle_polynomial_evaluates, h]
    exact (Set.infinite_range_of_injective Nat.cast_injective).mono hsub
  intro k
  have hc := rectangle_polynomial_coeff_nonneg (m + 1) k
  rw [← he, Polynomial.coeff_map] at hc
  change (0 : ℝ) ≤ (((GeneralizedSnakeOrder.polynomial w).coeff k : ℚ) : ℝ) at hc
  exact Rat.cast_nonneg.mp hc
