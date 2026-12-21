import LadderCount

open SnakeOrderCounting

def SurjectiveRelLabels {A : Type*} (R : A → A → Prop) (j : ℕ) :=
  {f : A → Fin j // (∀ a b, R a b → f a ≤ f b) ∧ Function.Surjective f}

instance {A : Type*} [Finite A] (R : A → A → Prop) (j : ℕ) :
    Finite (SurjectiveRelLabels R j) := inferInstanceAs (Finite {_f : A → Fin j // _})

noncomputable section

open Classical

def labelImage {d t : ℕ} {R : Fin d → Fin d → Prop} (f : BoundedRelLabels R t) :
    Finset (Fin (t + 1)) :=
  Finset.univ.image f.val

theorem value_mem_labelImage {d t : ℕ} {R : Fin d → Fin d → Prop}
    (f : BoundedRelLabels R t) (a : Fin d) :
    f.val a ∈ labelImage f :=
  Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

def labelRanks {d t : ℕ} {R : Fin d → Fin d → Prop} (f : BoundedRelLabels R t) :
    SurjectiveRelLabels R (labelImage f).card := by
  let e := (labelImage f).orderIsoOfFin rfl
  refine ⟨fun a => e.symm ⟨f.val a, value_mem_labelImage f a⟩, ?_, ?_⟩
  · intro a b h
    exact e.symm.monotone (f.property a b h)
  · intro j
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (e j).property
    refine ⟨a, e.symm_apply_eq.mpr ?_⟩
    exact Subtype.ext ha

def surjectiveLabelFibers {d t : ℕ} (R : Fin d → Fin d → Prop) :=
  Σ j : Fin (d + 1), SurjectiveRelLabels R j.val × StrictTuple j.val (t + 1)

theorem orderEmbOfFin_at_cast {A : Type*} [LinearOrder A] (J : Finset A)
    {k : ℕ} (h : J.card = k) (i : Fin J.card) :
    J.orderEmbOfFin h (Fin.cast h i) = J.orderEmbOfFin rfl i := by
  subst k
  rfl

noncomputable def labelSurjectiveEquiv {d : ℕ} (R : Fin d → Fin d → Prop) (t : ℕ) :
    BoundedRelLabels R t ≃ surjectiveLabelFibers (t := t) R where
  toFun f :=
    let j : Fin (d + 1) := ⟨(labelImage f).card, Nat.lt_succ_of_le
      (Finset.card_image_le.trans (by simp))⟩
    ⟨j, labelRanks f, ⟨(labelImage f).orderEmbOfFin rfl, (labelImage f).orderEmbOfFin _ |>.strictMono⟩⟩
  invFun := fun ⟨_, r, s⟩ => ⟨s.val ∘ r.val, fun a b h => s.property.monotone (r.property.1 a b h)⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    have h := ((labelImage f).orderIsoOfFin rfl).apply_symm_apply ⟨f.val a,value_mem_labelImage f a⟩
    exact congrArg Subtype.val h
  right_inv := by
    rintro ⟨j,r,s⟩
    let f : BoundedRelLabels R t := ⟨s.val ∘ r.val,
      fun a b h => s.property.monotone (r.property.1 a b h)⟩
    have himage : labelImage f = Finset.univ.image s.val := by
      ext x
      simp only [labelImage, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨r.val a,ha⟩
      · rintro ⟨i,hi⟩
        obtain ⟨a,ha⟩ := r.property.2 i
        refine ⟨a, ?_⟩
        change s.val (r.val a) = x
        rwa [ha]
    have hj : (labelImage f).card = j.val := by
      rw [himage, Finset.card_image_of_injective _ s.property.injective, Finset.card_univ, Fintype.card_fin]
    have hs : s.val = ⇑((labelImage f).orderEmbOfFin hj) := by
      apply Finset.orderEmbOfFin_unique hj
      · intro i
        rw [himage]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · exact s.property
    have hr (a : Fin d) :
        Fin.cast hj (labelRanks f |>.val a) = r.val a := by
      apply s.property.injective
      rw [hs]
      have h := ((labelImage f).orderIsoOfFin rfl).apply_symm_apply ⟨f.val a,value_mem_labelImage f a⟩
      have hl : (labelImage f).orderEmbOfFin hj (Fin.cast hj (labelRanks f |>.val a)) = f.val a := by
        rw [orderEmbOfFin_at_cast]
        exact congrArg Subtype.val h
      rw [hl]
      exact congrFun hs (r.val a)
    change (⟨⟨(labelImage f).card, _⟩,labelRanks f,⟨(labelImage f).orderEmbOfFin rfl,_⟩⟩ :
      surjectiveLabelFibers (t := t) R) = ⟨j,r,s⟩
    refine Sigma.ext (Fin.ext hj) ?_
    have hpair : ∀ (j k : Fin (d+1)) (h : j = k)
        (p : SurjectiveRelLabels R j.val × StrictTuple j.val (t+1))
        (q : SurjectiveRelLabels R k.val × StrictTuple k.val (t+1)),
        (∀ a, Fin.cast (congrArg Fin.val h) (p.1.val a) = q.1.val a) →
        (∀ i, p.2.val i = q.2.val (Fin.cast (congrArg Fin.val h) i)) →
        HEq p q := by
      rintro j k rfl p q h₁ h₂
      apply heq_of_eq
      exact Prod.ext (Subtype.ext (funext h₁)) (Subtype.ext (funext h₂))
    refine hpair _ _ (Fin.ext hj) _ _ ?_ ?_
    · exact hr
    · intro i
      have h := congrFun hs (Fin.cast hj i)
      rw [orderEmbOfFin_at_cast] at h
      exact h.symm

theorem label_count_by_surjections {d t : ℕ} (R : Fin d → Fin d → Prop) :
    Nat.card (BoundedRelLabels R t) =
      ∑ j : Fin (d+1), Nat.card (SurjectiveRelLabels R j.val) * (t + 1).choose j.val := by
  classical
  rw [Nat.card_congr (labelSurjectiveEquiv R t)]
  unfold surjectiveLabelFibers
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, strictTuple_card]

open Polynomial

noncomputable def orderLabelPolynomial {d : ℕ} (R : Fin d → Fin d → Prop) : ℝ[X] :=
  ∑ j : Fin (d+1),
    C ((Nat.card (SurjectiveRelLabels R j.val) : ℝ) / (j.val.factorial : ℝ)) *
      (descPochhammer ℝ j.val).comp (X + C 1)

theorem orderLabelPolynomial_evaluates {d : ℕ} (R : Fin d → Fin d → Prop) (t : ℕ) :
    (orderLabelPolynomial R).eval (t : ℝ) = (Nat.card (BoundedRelLabels R t) : ℝ) := by
  rw [label_count_by_surjections R]
  unfold orderLabelPolynomial
  rw [eval_finsetSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_mul]
  rw [show (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) by exact_mod_cast rfl,
    descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp
