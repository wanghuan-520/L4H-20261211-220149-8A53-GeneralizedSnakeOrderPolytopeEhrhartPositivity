import AlternatingSnakeNumerator
import SnakeDiskCertificate
import FrozenCovers
import LadderFrozenBridge
import Mathlib.RingTheory.PowerSeries.WellKnown

open Polynomial SnakeOrderCounting GeneralizedSnakeOrder

private theorem frozen_ehrhart_series_of_interior {n : ℕ} (w : Fin (n + 1) → Bool) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ (2 * (n + 1) + 4 + 1) *
      PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels
        (fun a b : Fin (2 * (n + 1) + 4) => (a.val,b.val) ∈ frozenSnakeCovers w) t) : ℂ)) =
    (1 - PowerSeries.X : PowerSeries ℂ) ^ (2 * (n + 1) + 3) *
      PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels (interiorSnakeRelation w) t) : ℂ)) := by
  simp_rw [Nat.card_congr (frozenSnakeLabelEquiv w _)]
  simpa only [Nat.add_assoc] using order_count_ehrhart_extremes (interiorSnakeRelation w)
    (2 * (n + 1) + 3)

def alternatingSnakeLetters : List Letter := [.L,.R,.L,.R,.L,.R,.L,.R,.L]

theorem alternating_cover_labels :
    coverLabels alternatingSnakeLetters = frozenSnakeCovers alternatingSnakeTags := by
  decide

theorem alternating_frozen_relation (a b : Fin 22) :
    frozen53Relation alternatingSnakeLetters a b ↔
      (a.val,b.val) ∈ frozenSnakeCovers alternatingSnakeTags := by
  unfold frozen53Relation
  rw [alternating_cover_labels, List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,hxy,he⟩
    have hb := frozenSnake_cover_decreases alternatingSnakeTags hxy
    have hx : (Fin.ofNat 22 x).val = x := Nat.mod_eq_of_lt hb.1
    have hy : (Fin.ofNat 22 y).val = y := Nat.mod_eq_of_lt (hb.2.trans hb.1)
    have ha := congrArg (fun z => z.1.val) he
    have hb' := congrArg (fun z => z.2.val) he
    exact (congrArg₂ Prod.mk (hx.symm.trans ha) (hy.symm.trans hb')) ▸ hxy
  · intro h
    exact ⟨(a.val,b.val),h,Prod.ext (Fin.ext (Nat.mod_eq_of_lt a.isLt))
      (Fin.ext (Nat.mod_eq_of_lt b.isLt))⟩

noncomputable def alternatingSnakeLabelCount (t : ℕ) : ℕ :=
  Nat.card (BoundedRelLabels (frozen53Relation alternatingSnakeLetters) t)

noncomputable def alternatingSnakeNumerator : ℂ[X] :=
  ∑ j : Fin 11, C ((alternatingSnakeHValues j : ℕ) : ℂ) * X ^ j.val

theorem alternatingSnake_numerator_eq :
    (snakeWordPolynomial alternatingSnakeWord).map Complex.ofRealHom = alternatingSnakeNumerator := by
  rw [alternatingSnake_numerator_table]
  simp only [alternatingSnakeNumerator, Fin.sum_univ_succ, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow]
  simp [alternatingSnakeHValues, map_ofNat]
  ring

theorem alternatingSnake_labels_series :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ 23 *
      PowerSeries.mk (fun t => (alternatingSnakeLabelCount t : ℂ)) =
      (alternatingSnakeNumerator : PowerSeries ℂ) := by
  have h := frozen_ehrhart_series_of_interior (n := 8) alternatingSnakeTags
  have hEq : (fun a b : Fin 22 => (a.val,b.val) ∈ frozenSnakeCovers alternatingSnakeTags) =
      frozen53Relation alternatingSnakeLetters := by
    funext a b
    exact propext (alternating_frozen_relation a b).symm
  change (1 - PowerSeries.X : PowerSeries ℂ)^23 *
    PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels
      (fun a b : Fin 22 => (a.val,b.val) ∈ frozenSnakeCovers alternatingSnakeTags) t) : ℂ)) =
      (1 - PowerSeries.X : PowerSeries ℂ)^21 *
        PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels
          (interiorSnakeRelation alternatingSnakeTags) t) : ℂ)) at h
  rw [hEq] at h
  refine h.trans ?_
  refine (snake_interior_series_eq_rook_polynomial alternatingSnakeTags).trans ?_
  rw [← rookPolynomial_ofFn, ofFn_alternatingSnakeTags, alternatingSnake_numerator_eq]

theorem alternatingSnake_labels_series_eq :
    PowerSeries.mk (fun t => (alternatingSnakeLabelCount t : ℂ)) =
      (alternatingSnakeNumerator : PowerSeries ℂ) * (PowerSeries.invOneSubPow ℂ 23).val := by
  have h := congrArg (fun U => (PowerSeries.invOneSubPow ℂ 23).val * U) alternatingSnake_labels_series
  rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, one_mul] at h
  exact h.trans (mul_comm _ _)

theorem alternatingSnake_labels_binomial (t : ℕ) :
    (alternatingSnakeLabelCount t : ℂ) =
      ∑ j : Fin 11, if j.val ≤ t then
        (alternatingSnakeHValues j : ℂ) * (Nat.choose (22 + (t-j.val)) 22 : ℂ)
        else 0 := by
  have h := congrArg (PowerSeries.coeff (R := ℂ) t) alternatingSnake_labels_series_eq
  rw [alternatingSnakeNumerator] at h
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose] at h
  simp only [map_sum, PowerSeries.coeff_mk, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', mul_ite, mul_zero] at h
  exact h

theorem scaled_ehrhart_eval_factorial (t : ℕ) :
    alternatingSnakeScaledEhrhart.eval (t : ℂ) = (Nat.factorial 22) * (alternatingSnakeLabelCount t : ℂ) := by
  rw [alternatingSnake_labels_binomial, Finset.mul_sum]
  simp only [alternatingSnakeScaledEhrhart, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · have hp : (∏ k : Fin 22, ((t : ℂ) + ((k.val : ℂ) + 1 - (j.val : ℂ)))) =
        (((t - j.val + 1).ascFactorial 22 : ℕ) : ℂ) := by
      rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
      rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => (t : ℂ) + ((k : ℂ) + 1 - (j.val : ℂ))) 22]
      apply Finset.prod_congr rfl
      intro k _
      push_cast [Nat.cast_sub hj]
      ring
    rw [hp, Nat.ascFactorial_eq_factorial_mul_choose]
    push_cast
    rw [Nat.add_comm (t - j.val) 22]
    ring
  · have hjt : t < j.val := Nat.lt_of_not_ge hj
    let k : Fin 22 := ⟨j.val - t - 1, by have := j.isLt; omega⟩
    have hzero : (t : ℂ) + ((k.val : ℂ) + 1 - (j.val : ℂ)) = 0 := by
      have hk : k.val + t + 1 = j.val := by dsimp [k]; omega
      exact_mod_cast (show (t : ℤ) + ((k.val : ℤ) + 1 - (j.val : ℤ)) = 0 by omega)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hzero]
    simp

theorem alternatingSnake_frozen_has_root_outside : ∃ z : ℂ,
    ((GeneralizedSnakeOrder.polynomial alternatingSnakeLetters).map
      (Complex.ofRealHom.comp (Rat.castHom ℝ))).eval z = 0 ∧ (11 / 2 : ℝ) < ‖z + 13 / 2‖ := by
  have hEq : alternatingSnakeScaledEhrhart =
      C ((Nat.factorial 22) : ℂ) * ((GeneralizedSnakeOrder.polynomial alternatingSnakeLetters).map
        (Complex.ofRealHom.comp (Rat.castHom ℝ))) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨t, rfl⟩
    change alternatingSnakeScaledEhrhart.eval (t : ℂ) = _
    rw [scaled_ehrhart_eval_factorial, eval_mul, eval_C, ← Polynomial.map_map,
      frozen53_map_eq_orderLabelPolynomial]
    have he : ((orderLabelPolynomial (frozen53Relation alternatingSnakeLetters)).map
        Complex.ofRealHom).eval (t : ℂ) =
          Complex.ofRealHom ((orderLabelPolynomial (frozen53Relation alternatingSnakeLetters)).eval (t : ℝ)) := by
      simp
    rw [he, orderLabelPolynomial_evaluates]
    simp [alternatingSnakeLabelCount]
  obtain ⟨z, hz, hbound⟩ := alternating_ehrhart_has_root_outside
  refine ⟨z, ?_, hbound⟩
  rw [hEq, eval_mul, eval_C] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
