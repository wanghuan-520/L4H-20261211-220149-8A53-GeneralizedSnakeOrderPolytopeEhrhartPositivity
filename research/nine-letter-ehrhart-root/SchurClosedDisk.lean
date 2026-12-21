import Mathlib

open Polynomial Complex
open scoped ComplexConjugate

abbrev ClosedDiscRoots (p : ℂ[X]) : Prop := ∀ z, p.eval z = 0 → ‖z‖ ≤ 1

theorem complex_norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun z => ‖z‖).prod :=
  map_multiset_prod (normHom.toMonoidHom : ℂ →* ℝ) s

theorem norm_sub_conj_mul_le (z r : ℂ) (hz : 1 ≤ ‖z‖) (hr : ‖r‖ ≤ 1) :
    ‖1 - conj r * z‖ ≤ ‖z - r‖ := by
  have he : ‖z - r‖ ^ 2 - ‖1 - conj r * z‖ ^ 2 =
      (‖z‖ ^ 2 - 1) * (1 - ‖r‖ ^ 2) := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
      conj_im, one_re, one_im]
    ring
  have hn : 0 ≤ (‖z‖ ^ 2 - 1) * (1 - ‖r‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg r])
  nlinarith [norm_nonneg (z - r), norm_nonneg (1 - conj r * z)]

theorem norm_scaled_eval_inv_le {p : ℂ[X]} (hp : p ≠ 0) (hroots : ClosedDiscRoots p)
    (hconj : ∀ z, p.eval (conj z) = conj (p.eval z)) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖z‖ ^ p.natDegree * ‖p.eval z⁻¹‖ ≤ ‖p.eval z‖ := by
  have hs : p.Splits := IsAlgClosed.splits p
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hcz0 : conj z ≠ 0 := by simpa using hz0
  have hfactor (r : ℂ) : ‖z‖ * ‖(conj z)⁻¹ - r‖ = ‖1 - conj r * z‖ := by
    calc
      _ = ‖conj z * ((conj z)⁻¹ - r)‖ := by rw [norm_mul, Complex.norm_conj]
      _ = ‖1 - conj z * r‖ := by rw [mul_sub, mul_inv_cancel₀ hcz0]
      _ = ‖conj (1 - conj z * r)‖ := (Complex.norm_conj _).symm
      _ = _ := by simp [mul_comm]
  have hnorm : ‖p.eval z⁻¹‖ = ‖p.eval ((conj z)⁻¹)‖ := by
    rw [← map_inv₀, hconj, Complex.norm_conj]
  rw [hnorm, hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, norm_mul, norm_mul,
    hs.natDegree_eq_card_roots]
  simp only [complex_norm_multiset_prod, Multiset.map_map, Function.comp_apply]
  have hproducts := Multiset.prod_map_le_prod_map₀
    (fun r => ‖z‖ * ‖(conj z)⁻¹ - r‖) (fun r => ‖z - r‖)
    (s := p.roots) (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun r hr => (hfactor r).le.trans
      (norm_sub_conj_mul_le z r hz.le (hroots r ((mem_roots hp).1 hr))))
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate] at hproducts
  simpa [mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hproducts (norm_nonneg p.leadingCoeff)

theorem closedDiscRoots_schur {p q : ℂ[X]} (hp : p ≠ 0) (hroots : ClosedDiscRoots p)
    (hconj : ∀ z, p.eval (conj z) = conj (p.eval z))
    (hcoeff : ‖p.coeff 0‖ < ‖p.leadingCoeff‖)
    (hstep : ∀ z : ℂ, z ≠ 0 →
      z * q.eval z = p.leadingCoeff * p.eval z - p.coeff 0 * (z ^ p.natDegree * p.eval z⁻¹)) :
    ClosedDiscRoots q := by
  intro z hq
  by_contra! hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hpz : p.eval z ≠ 0 := fun h => hz.not_ge (hroots z h)
  have h := hstep z hz0
  rw [hq, mul_zero, eq_comm, sub_eq_zero] at h
  have he := congrArg (fun x : ℂ => ‖x‖) h
  simp only [norm_mul, norm_pow] at he
  have hle := mul_le_mul_of_nonneg_left (norm_scaled_eval_inv_le hp hroots hconj hz)
    (norm_nonneg (p.coeff 0))
  exact (not_lt_of_ge hle) (he ▸ mul_lt_mul_of_pos_right hcoeff (norm_pos_iff.mpr hpz))

theorem closedDiscRoots_coeff_zero_le_leading {p : ℂ[X]} (hp : p ≠ 0)
    (hroots : ClosedDiscRoots p) :
    ‖p.coeff 0‖ ≤ ‖p.leadingCoeff‖ := by
  have hs : p.Splits := IsAlgClosed.splits p
  rw [hs.coeff_zero_eq_leadingCoeff_mul_prod_roots, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, complex_norm_multiset_prod]
  suffices hprod : (p.roots.map fun r => ‖r‖).prod ≤ 1 by
    simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg p.leadingCoeff)
  have hproducts := Multiset.prod_map_le_prod_map₀ (fun r : ℂ => ‖r‖) (fun _ => (1 : ℝ))
    (s := p.roots) (fun _ _ => norm_nonneg _) (fun r hr => hroots r ((mem_roots hp).1 hr))
  simpa using hproducts
