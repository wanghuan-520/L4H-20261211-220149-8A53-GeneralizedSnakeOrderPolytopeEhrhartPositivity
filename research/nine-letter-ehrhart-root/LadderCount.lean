import TriangleRooks
import OrderCount

open SnakeOrderCounting RookReflection

def RectangleLabels (m t : ℕ) :=
  BoundedRelLabels (fun a b : Fin 2 × Fin m => a.1 ≤ b.1 ∧ a.2 ≤ b.2) t

def rectangleRows {m t : ℕ} (f : RectangleLabels m t) (r : Fin 2) :
    {g : Fin m → Fin (t + 1) // Monotone g} :=
  ⟨fun i => f.val (r,i), fun _ _ h => f.property _ _ ⟨le_rfl,h⟩⟩

def stretchRow {m t : ℕ} (f : {g : Fin m → Fin (t + 1) // Monotone g}) :
    StrictTuple m (t + m) :=
  ⟨fun i => ⟨(f.val i).val + i.val, by have := (f.val i).isLt; have := i.isLt; omega⟩,
    fun i j h => Nat.add_lt_add_of_le_of_lt (f.property h.le) h⟩

theorem shrinkRow_values_mono {m t : ℕ} (f : StrictTuple (m + 1) (t + (m + 1))) :
    Monotone (fun i => (f.val i).val - i.val) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have h := f.property (Fin.castSucc_lt_succ (i := i))
  change (f.val i.castSucc).val < (f.val i.succ).val at h
  change (f.val i.castSucc).val - i.val ≤ (f.val i.succ).val - (i.val + 1)
  omega

def shrinkRow {m t : ℕ} (f : StrictTuple (m + 1) (t + (m + 1))) :
    {g : Fin (m + 1) → Fin (t + 1) // Monotone g} :=
  ⟨fun i => ⟨(f.val i).val - i.val, by
    have h := shrinkRow_values_mono f (Fin.le_last i)
    have htop := (f.val (Fin.last m)).isLt
    change (f.val i).val - i.val ≤ (f.val (Fin.last m)).val - m at h
    omega⟩, shrinkRow_values_mono f⟩

def rectangleLabelsToGoodPairs {m t : ℕ} (f : RectangleLabels (m + 1) t) :
    GoodTuplePair (m + 1) (t + (m + 1)) :=
  ⟨(stretchRow (rectangleRows f 0), stretchRow (rectangleRows f 1)),
    fun i => Nat.add_le_add_right (f.property (0,i) (1,i)
      ⟨show (0 : Fin 2) ≤ 1 by decide, le_rfl⟩) _⟩

def rectangleLabelsFromGoodPairs {m t : ℕ} (p : GoodTuplePair (m + 1) (t + (m + 1))) :
    RectangleLabels (m + 1) t := by
  let u := shrinkRow p.val.1
  let v := shrinkRow p.val.2
  refine ⟨fun a => if a.1 = 0 then u.val a.2 else v.val a.2, ?_⟩
  rintro ⟨r,i⟩ ⟨s,j⟩ ⟨hrs,hij⟩
  change r ≤ s at hrs
  change i ≤ j at hij
  have hc (k : Fin (m + 1)) : u.val k ≤ v.val k :=
    Nat.sub_le_sub_right (p.property k) _
  fin_cases r <;> fin_cases s <;> dsimp
  · exact u.property hij
  · exact (u.property hij).trans (hc j)
  · exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hrs |>.elim
  · exact v.property hij

def rectangleLabelsEquivGoodPairs (m t : ℕ) :
    RectangleLabels (m + 1) t ≃ GoodTuplePair (m + 1) (t + (m + 1)) where
  toFun := rectangleLabelsToGoodPairs
  invFun := rectangleLabelsFromGoodPairs
  left_inv f := by
    apply Subtype.ext
    funext a
    rcases a with ⟨r,i⟩
    fin_cases r <;> apply Fin.ext <;>
      simp [rectangleLabelsFromGoodPairs, rectangleLabelsToGoodPairs, stretchRow, shrinkRow, rectangleRows]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      simp only [rectangleLabelsToGoodPairs, stretchRow, rectangleRows,
        rectangleLabelsFromGoodPairs, ite_true, shrinkRow]
      exact Nat.sub_add_cancel (strict_tuple_at_least_index p.val.1 i)
    · apply Subtype.ext
      funext i
      apply Fin.ext
      simp [rectangleLabelsToGoodPairs, stretchRow, rectangleRows,
        rectangleLabelsFromGoodPairs, shrinkRow, Nat.sub_add_cancel (strict_tuple_at_least_index p.val.2 i)]

theorem rectangle_label_count_det (m t : ℕ) :
    Nat.card (RectangleLabels (m + 1) t) +
      (t + (m + 1)).choose (m + 2) * (t + (m + 1)).choose m =
      (t + (m + 1)).choose (m + 1) ^ 2 := by
  rw [Nat.card_congr (rectangleLabelsEquivGoodPairs m t)]
  exact goodTuple_card_add_det m (t + (m + 1))

theorem rectangle_label_count_product (m t : ℕ) :
    (Nat.card (RectangleLabels (m + 1) t) : ℝ) =
      ((t + (m + 1)).choose (m + 1) : ℝ) *
        ((t + (m + 1) + 1).choose (m + 1) : ℝ) / ((m : ℝ) + 2) := by
  rw [Nat.card_congr (rectangleLabelsEquivGoodPairs m t),
    ← triangle_rook_coeff_natCard, triangle_rook_coeff_formula, narayanaCoefficient]
  let q := t + (m + 1)
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.add_one_mul_choose_eq q (m + 1))
  push_cast at h
  have e : ((q + 1).choose (m + 1 + 1) : ℝ) =
      ((q : ℝ) + 1) * (q.choose (m + 1) : ℝ) / ((m : ℝ) + 2) := by
    apply (eq_div_iff (by positivity : (m : ℝ) + 2 ≠ 0)).mpr
    linear_combination -h
  change ((q + 1).choose (m + 1) : ℝ) * ((q + 1).choose (m + 1 + 1) : ℝ) /
    ((q : ℝ) + 1) = _
  rw [e]
  change _ = (q.choose (m + 1) : ℝ) * ((q + 1).choose (m + 1) : ℝ) / ((m : ℝ) + 2)
  field_simp

open Polynomial

theorem nonnegative_ascending_shift (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∀ k, 0 ≤ ((ascPochhammer ℝ m).comp (X + C a)).coeff k := by
  induction m with
  | zero => intro k; simp [coeff_one]; split_ifs <;> norm_num
  | succ m ih =>
    intro k
    rw [ascPochhammer_succ_right, mul_comp]
    have hpoly : ((X + (m : ℝ[X])).comp (X + C a)) = X + C (a + (m : ℝ)) := by
      rw [← C_eq_natCast]
      simp [C_add, add_assoc]
    rw [hpoly, mul_add, coeff_add, coeff_mul_C]
    apply add_nonneg _ (mul_nonneg (ih k) (add_nonneg ha (Nat.cast_nonneg _)))
    cases k with
    | zero => simp
    | succ k => rw [coeff_mul_X]; exact ih k

noncomputable def rectanglePolynomial (m : ℕ) : ℝ[X] :=
  C (((m.factorial : ℝ)^2 * ((m : ℝ) + 1))⁻¹) *
    ((ascPochhammer ℝ m).comp (X + C 1) * (ascPochhammer ℝ m).comp (X + C 2))

theorem rectangle_polynomial_coeff_nonneg (m k : ℕ) : 0 ≤ (rectanglePolynomial m).coeff k := by
  unfold rectanglePolynomial
  rw [coeff_C_mul,coeff_mul]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (nonnegative_ascending_shift m (by norm_num) _) (nonnegative_ascending_shift m (by norm_num) _)

theorem ascendingPochhammer_choose_real (a m : ℕ) :
    (ascPochhammer ℝ m).eval ((a : ℝ) + 1) = (m.factorial : ℝ) * ((a + m).choose m : ℝ) := by
  rw [← Nat.cast_one, ← Nat.cast_add, ← ascPochhammer_eval_cast,
    ascPochhammer_nat_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]

theorem rectangle_polynomial_evaluates (m t : ℕ) :
    (rectanglePolynomial (m + 1)).eval (t : ℝ) = (Nat.card (RectangleLabels (m + 1) t) : ℝ) := by
  rw [rectangle_label_count_product]
  unfold rectanglePolynomial
  simp only [eval_C, eval_mul, eval_comp, eval_add, eval_X]
  rw [ascendingPochhammer_choose_real t (m + 1), show (t : ℝ) + 2 = ((t + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    ascendingPochhammer_choose_real (t + 1) (m + 1), show t + 1 + (m + 1) = t + (m + 1) + 1 by omega]
  push_cast
  field_simp
  ring
