import SchurClosedDisk

open Polynomial Complex
open scoped ComplexConjugate

noncomputable def snakeDiscQuartic : ℂ[X] :=
  C 64103928525 + C 436409183628 * X + C 1783854491342 * X ^ 2 +
    C 2006221970060 * X ^ 3 + C 1230634335821 * X ^ 4

noncomputable def snakeDiscCubic : ℂ[X] :=
  C 1595521156508662801473 + C 8128595727898367834497 * X +
    C 9534961322341184903635 * X ^ 2 + C 5899810761129904277611 * X ^ 3

noncomputable def snakeDiscQuadratic : ℂ[X] :=
  C 584713286286467530684105969941321724098077 +
    C 772948588570324376746070793438642980200034 * X +
      C 576108558147812135225284940966165627587457 * X ^ 2

private theorem quartic_degree : snakeDiscQuartic.natDegree = 4 := by
  unfold snakeDiscQuartic
  compute_degree!

private theorem cubic_degree : snakeDiscCubic.natDegree = 3 := by
  unfold snakeDiscCubic
  compute_degree!

private theorem quadratic_degree : snakeDiscQuadratic.natDegree = 2 := by
  unfold snakeDiscQuadratic
  compute_degree!

private theorem quartic_leading : snakeDiscQuartic.leadingCoeff = 1230634335821 := by
  rw [leadingCoeff, quartic_degree]
  norm_num [snakeDiscQuartic, coeff_add, coeff_C_mul, coeff_X_pow]

private theorem cubic_leading : snakeDiscCubic.leadingCoeff = 5899810761129904277611 := by
  rw [leadingCoeff, cubic_degree]
  norm_num [snakeDiscCubic, coeff_add, coeff_C_mul, coeff_X_pow]

private theorem quadratic_leading :
    snakeDiscQuadratic.leadingCoeff = 576108558147812135225284940966165627587457 := by
  rw [leadingCoeff, quadratic_degree]
  norm_num [snakeDiscQuadratic, coeff_add, coeff_C_mul, coeff_X_pow]

private theorem quartic_const : snakeDiscQuartic.coeff 0 = 64103928525 := by
  norm_num [snakeDiscQuartic, coeff_add, coeff_C_mul, coeff_X_pow]

private theorem cubic_const : snakeDiscCubic.coeff 0 = 1595521156508662801473 := by
  norm_num [snakeDiscCubic, coeff_add, coeff_C_mul, coeff_X_pow]

private theorem quadratic_const :
    snakeDiscQuadratic.coeff 0 = 584713286286467530684105969941321724098077 := by
  norm_num [snakeDiscQuadratic, coeff_add, coeff_C_mul, coeff_X_pow]

theorem snakeDiscQuartic_has_root_outside : ∃ z : ℂ, snakeDiscQuartic.eval z = 0 ∧ 1 < ‖z‖ := by
  by_contra! h
  have h4 : ClosedDiscRoots snakeDiscQuartic := h
  have h3s : ClosedDiscRoots (C (256 : ℂ) * snakeDiscCubic) := by
    refine closedDiscRoots_schur (p := snakeDiscQuartic) ?_ h4 ?_ ?_ ?_
    · intro hzero
      have hd := quartic_degree
      rw [hzero, natDegree_zero] at hd
      contradiction
    · intro z
      simp [snakeDiscQuartic, map_ofNat]
    · rw [quartic_const, quartic_leading]
      norm_num
    · intro z hz
      rw [quartic_leading, quartic_const, quartic_degree]
      simp only [snakeDiscQuartic, snakeDiscCubic, eval_add, eval_C, eval_mul, eval_pow, eval_X]
      field_simp
      ring
  have h3 : ClosedDiscRoots snakeDiscCubic := by
    intro z hz
    exact h3s z (by simp [hz])
  have h2s : ClosedDiscRoots (C (56 : ℂ) * snakeDiscQuadratic) := by
    refine closedDiscRoots_schur (p := snakeDiscCubic) ?_ h3 ?_ ?_ ?_
    · intro hzero
      have hd := cubic_degree
      rw [hzero, natDegree_zero] at hd
      contradiction
    · intro z
      simp [snakeDiscCubic, map_ofNat]
    · rw [cubic_const, cubic_leading]
      norm_num
    · intro z hz
      rw [cubic_leading, cubic_const, cubic_degree]
      simp only [snakeDiscCubic, snakeDiscQuadratic, eval_add, eval_C, eval_mul, eval_pow, eval_X]
      field_simp
      ring
  have h2 : ClosedDiscRoots snakeDiscQuadratic := by
    intro z hz
    exact h2s z (by simp [hz])
  have hnz : snakeDiscQuadratic ≠ 0 := by
    intro hzero
    have hd := quadratic_degree
    rw [hzero, natDegree_zero] at hd
    contradiction
  have hc := closedDiscRoots_coeff_zero_le_leading hnz h2
  rw [quadratic_const, quadratic_leading] at hc
  norm_num at hc

def alternatingSnakeHValues : Fin 11 → ℕ := ![1, 19, 145, 575, 1289, 1683, 1289, 575, 145, 19, 1]

/-- The numerator-based formula for the alternating snake, multiplied by 22!. -/
noncomputable def alternatingSnakeScaledEhrhart : ℂ[X] :=
  ∑ j : Fin 11, C ((alternatingSnakeHValues j : ℕ) : ℂ) *
    ∏ k : Fin 22, (X + C ((k.val : ℂ) + 1 - (j.val : ℂ)))

theorem alternating_ehrhart_scaled_center_identity (w : ℂ) :
    (2 : ℂ) ^ 22 * alternatingSnakeScaledEhrhart.eval ((-13 + 11*w) / 2) =
      (∏ k : Fin 12, (-13 + 11*w + 2 * ((k.val : ℂ) + 1))) *
      (121 * w^2 - 1) * snakeDiscQuartic.eval (w^2) := by
  simp only [alternatingSnakeScaledEhrhart, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add,
    eval_X, snakeDiscQuartic, eval_pow]
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp [alternatingSnakeHValues]
  ring

theorem alternating_ehrhart_has_root_outside : ∃ t : ℂ,
    alternatingSnakeScaledEhrhart.eval t = 0 ∧ (11 / 2 : ℝ) < ‖t + 13 / 2‖ := by
  obtain ⟨z, hz, hzNorm⟩ := snakeDiscQuartic_has_root_outside
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
  have hwNorm : 1 < ‖w‖ := by
    rw [← hw, norm_pow] at hzNorm
    nlinarith [norm_nonneg w]
  refine ⟨(-13+11*w)/2, ?_, ?_⟩
  · have h := alternating_ehrhart_scaled_center_identity w
    rw [hw, hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · have h : (-13 + 11*w)/2 + (13 : ℂ)/2 = (11/2)*w := by ring
    rw [h, norm_mul]
    norm_num
    linarith
