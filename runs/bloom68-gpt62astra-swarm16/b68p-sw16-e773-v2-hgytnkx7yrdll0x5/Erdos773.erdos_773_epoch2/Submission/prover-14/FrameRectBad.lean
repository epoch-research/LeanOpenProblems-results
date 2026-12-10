import Mathlib

/-! # A bad pair in a rectangle of four independent draws

No conditional distribution on rectangles is used. After reindexing a specified
ordered pair into positions 1 and 0, freeze draws 0,1,2. The last lag is determined,
so its *unconditional* atom cap applies. The bad-pair cap is spent on draw 1,
not on the draw whose lag was determined. Repeated values of draws are allowed.
-/

noncomputable section
namespace Erdos773.FrameRectBad
open Finset
set_option linter.style.openClassical false
open scoped BigOperators Classical
set_option linter.style.openClassical true

variable {α : Type*}

/-- An event under four independent copies of a finite, possibly unnormalized law. -/
def mass4 (X : Finset α) (w : α → ℝ) (P : (Fin 4 → α) → Prop) : ℝ :=
  ∑ v : Fin 4 → ↥X, if P (fun i ↦ (v i : α)) then ∏ i, w (v i) else 0

/-- A permutation changes which corners occur on the two sides, not the law. -/
def rectangle (H : α → ℤ) (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → α) : Prop :=
  H (v (σ 0)) + H (v (σ 3)) = H (v (σ 1)) + H (v (σ 2))

/-- Each of the six unordered pairs has one test, oriented by increasing index.
No symmetry assumption on `bad` is needed. -/
def sixBad (bad : α → α → Prop) (v : Fin 4 → α) : Prop :=
  ∃ i j : Fin 4, i < j ∧ bad (v i) (v j)

private def fourEquiv (S : Type*) : (S × S × S × S) ≃ (Fin 4 → S) where
  toFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  invFun v := (v 0, v 1, v 2, v 3)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

private theorem map_four {γ : Type*} (f : α → γ) (a b c d : α) :
    (fun i ↦ f (![a,b,c,d] i)) = ![f a,f b,f c,f d] := by funext i; fin_cases i <;> rfl

/-- Exact reindexing, also usable for other (non-indicator) tuple statistics. -/
theorem sum4_eq_nested {V : Type*} [AddCommMonoid V] (X : Finset α) (f : (Fin 4 → α) → V) :
    (∑ v : Fin 4 → ↥X, f (fun j ↦ (v j : α))) =
      ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X, f ![a,b,c,d] := by
  rw [← (fourEquiv ↥X).sum_comp (fun v ↦ f (fun j ↦ (v j : α)))]
  simp only [Fintype.sum_prod_type]
  change (∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X, f (fun i ↦ (![a,b,c,d] i : α))) = _
  simp_rw [map_four (fun x : ↥X ↦ (x : α))]
  simp_rw [← sum_coe_sort (s := X)]

/-- The unsubtyped tuple interface, on the entire cartesian power of `X`. -/
theorem sum4_eq_piFinset {V : Type*} [AddCommMonoid V] (X : Finset α) (f : (Fin 4 → α) → V) :
    (∑ v : Fin 4 → ↥X, f (fun j ↦ (v j : α))) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 4 ↦ X), f v :=
  sum_bij' (fun v _ j ↦ (v j : α)) (fun v hv j ↦ ⟨v j, Fintype.mem_piFinset.mp hv j⟩)
    (fun v _ ↦ Fintype.mem_piFinset.mpr fun j ↦ (v j).property) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem mass4_eq_piFinset (X : Finset α) (w : α → ℝ) (P : (Fin 4 → α) → Prop) [DecidablePred P] :
    mass4 X w P = ∑ v ∈ Fintype.piFinset (fun _ : Fin 4 ↦ X) with P v, ∏ j, w (v j) := by
  rw [sum_filter, ← sum4_eq_piFinset X (fun v ↦ if P v then ∏ j, w (v j) else 0)]
  apply sum_congr rfl; intro v _
  by_cases h : P (fun i ↦ (v i : α)) <;> simp [h]

theorem mass4_eq_nested (X : Finset α) (w : α → ℝ) (P : (Fin 4 → α) → Prop) [DecidablePred P] :
    mass4 X w P = ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X,
      if P ![a,b,c,d] then w a * w b * w c * w d else 0 := by
  simpa [mass4, Fin.prod_univ_four] using
    sum4_eq_nested X (fun v ↦ if P v then ∏ j, w (v j) else 0)

theorem mass4_eq_iterated (X : Finset α) (w : α → ℝ) (P : (Fin 4 → α) → Prop) [DecidablePred P] :
    mass4 X w P = ∑ a ∈ X, w a * ∑ b ∈ X, w b * ∑ c ∈ X, w c *
      ∑ d ∈ X with P ![a,b,c,d], w d := by
  rw [mass4_eq_nested]
  simp only [sum_filter, mul_sum, mul_ite, mul_zero, mul_assoc]

/-- Literal six tests for users working with four nested binders. -/
theorem sixBad_four_iff (bad : α → α → Prop) (a b c d : α) :
    sixBad bad ![a,b,c,d] ↔ bad a b ∨ bad a c ∨ bad a d ∨ bad b c ∨ bad b d ∨ bad c d := by
  simp [sixBad, Fin.exists_fin_succ, or_assoc]

/-- The identity-order event as one test under a literal fourfold product sum. -/
theorem mass4_bad_eq_four (X : Finset α) (w : α → ℝ) (H : α → ℤ) (bad : α → α → Prop) [DecidableRel bad] :
    mass4 X w (fun v ↦ rectangle H (Equiv.refl _) v ∧ sixBad bad v) =
      ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X,
        if H a + H d = H b + H c ∧
          (bad a b ∨ bad a c ∨ bad a d ∨ bad b c ∨ bad b d ∨ bad c d) then
          w a * w b * w c * w d else 0 := by
  rw [mass4_eq_nested]; simp [rectangle, sixBad_four_iff]

theorem mass4_perm (X : Finset α) (w : α → ℝ) (P : (Fin 4 → α) → Prop)
    (e : Equiv.Perm (Fin 4)) : mass4 X w (fun v ↦ P (v ∘ e)) = mass4 X w P := by
  let f (v : Fin 4 → ↥X) := if P (fun i ↦ (v i : α)) then ∏ i, w (v i) else 0
  let E := e.symm.arrowCongr (Equiv.refl ↥X)
  calc
    _ = ∑ v : Fin 4 → ↥X, f (E v) := by
      refine sum_congr rfl fun v _ ↦ ?_
      change (if P (fun i ↦ (v (e i) : α)) then ∏ i, w (v i) else 0) =
        (if P (fun i ↦ (v (e i) : α)) then ∏ i, w (v (e i)) else 0)
      rw [Equiv.prod_comp e (fun i ↦ w (v i))]
    _ = _ := E.sum_comp f

private theorem rigid {u v : Fin 4 → ℤ}
    (hu : u 0 + u 3 = u 1 + u 2) (hv : v 0 + v 3 = v 1 + v 2)
    (k : Fin 4) (h : ∀ l, l ≠ k → u l = v l) : u k = v k := by
  fin_cases k
  · change u 0 = v 0
    linarith only [hu, hv, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  · change u 1 = v 1
    linarith only [hu, hv, h 0 (by decide), h 2 (by decide), h 3 (by decide)]
  · change u 2 = v 2
    linarith only [hu, hv, h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · change u 3 = v 3
    linarith only [hu, hv, h 0 (by decide), h 1 (by decide), h 2 (by decide)]

/-- Fixing the other three actual draws determines the lag (not necessarily the draw). -/
theorem lag_eq_of_rectangle (H : α → ℤ) (σ : Equiv.Perm (Fin 4)) {u v : Fin 4 → α}
    (hu : rectangle H σ u) (hv : rectangle H σ v) (i : Fin 4)
    (h : ∀ j, j ≠ i → u j = v j) : H (u i) = H (v i) := by
  have he := rigid (u := fun k ↦ H (u (σ k))) (v := fun k ↦ H (v (σ k))) hu hv (σ.symm i)
    (fun l hl ↦ congrArg H (h _ (fun he ↦ hl (σ.eq_symm_apply.mpr he))))
  simpa only [Equiv.apply_symm_apply] using he

private theorem last_mass_le (X : Finset α) (w : α → ℝ) (H : α → ℤ) {δ : ℝ}
    (hw : ∀ x ∈ X, 0 ≤ w x) (hδ : 0 ≤ δ) (atom : ∀ t, (∑ x ∈ X with H x = t, w x) ≤ δ)
    (σ : Equiv.Perm (Fin 4)) (a b c : α) :
    (∑ d ∈ X with rectangle H σ ![a,b,c,d], w d) ≤ δ := by
  let S := X.filter (fun d ↦ rectangle H σ ![a,b,c,d])
  change ∑ d ∈ S, w d ≤ δ
  by_cases hS : S.Nonempty
  · obtain ⟨z,hz⟩ := hS
    apply le_trans _ (atom (H z))
    apply sum_le_sum_of_subset_of_nonneg _ (fun d hd _ ↦ hw d (mem_filter.mp hd).1)
    intro d hd
    refine mem_filter.mpr ⟨(mem_filter.mp hd).1, ?_⟩
    apply lag_eq_of_rectangle H σ (mem_filter.mp hd).2 (mem_filter.mp hz).2 3
    intro j hj; fin_cases j <;> first | rfl | exact (hj rfl).elim
  · simpa only [not_nonempty_iff_eq_empty.mp hS, sum_empty] using hδ

private theorem first_pair_le (X : Finset α) (w : α → ℝ) (H : α → ℤ) (bad : α → α → Prop)
    [DecidableRel bad] {β δ : ℝ} (hw : ∀ x ∈ X, 0 ≤ w x) (hsub : ∑ x ∈ X, w x ≤ 1) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (pair : ∀ y ∈ X, (∑ x ∈ X with bad x y, w x) ≤ β)
    (atom : ∀ t, (∑ x ∈ X with H x = t, w x) ≤ δ) (σ : Equiv.Perm (Fin 4)) :
    mass4 X w (fun v ↦ rectangle H σ v ∧ bad (v 1) (v 0)) ≤ β * δ := by
  let r a b c := ∑ d ∈ X with rectangle H σ ![a,b,c,d] ∧ bad b a, w d
  have hc (a b) : ∑ c ∈ X, w c * r a b c ≤ (if bad b a then δ else 0) := by
    by_cases hb : bad b a
    · rw [if_pos hb]
      calc
        _ ≤ ∑ c ∈ X, w c * δ := by
          refine sum_le_sum fun c h ↦ mul_le_mul_of_nonneg_left ?_ (hw c h)
          simpa only [r, hb, and_true] using last_mass_le X w H hw hδ atom σ a b c
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left hδ hsub
    · simp [hb, r]
  rw [mass4_eq_iterated]
  calc
    _ = ∑ a ∈ X, w a * ∑ b ∈ X, w b * ∑ c ∈ X, w c * r a b c := by
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr! 10
    _ ≤ ∑ a ∈ X, w a * ((∑ b ∈ X with bad b a, w b) * δ) := by
      apply sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (hw a ha)
      calc
        _ ≤ ∑ b ∈ X, w b * (if bad b a then δ else 0) :=
          sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hc a b) (hw b hb)
        _ = (∑ b ∈ X with bad b a, w b) * δ := by
          simp only [sum_filter, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    _ ≤ ∑ a ∈ X, w a * (β * δ) := sum_le_sum fun a ha ↦
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pair a ha) hδ) (hw a ha)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (mul_nonneg hβ hδ) hsub

/-- One **specified ordered pair**, anywhere in an arbitrarily permuted rectangle. -/
theorem pair_rectangle_le (X : Finset α) (w : α → ℝ) (H : α → ℤ) (bad : α → α → Prop)
    [DecidableRel bad] {β δ : ℝ} (hw : ∀ x ∈ X, 0 ≤ w x) (hsub : ∑ x ∈ X, w x ≤ 1) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (pair : ∀ y ∈ X, (∑ x ∈ X with bad x y, w x) ≤ β)
    (atom : ∀ t, (∑ x ∈ X with H x = t, w x) ≤ δ) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) (hij : i ≠ j) :
    mass4 X w (fun v ↦ rectangle H σ v ∧ bad (v i) (v j)) ≤ β * δ := by
  let s := Equiv.swap i (1 : Fin 4)
  have hs : s i = 1 := Equiv.swap_apply_left ..
  have hsj : s j ≠ 1 := fun h ↦ hij (s.injective (hs.trans h.symm))
  let e := s.trans (Equiv.swap (s j) 0)
  have hei : e i = 1 := by
    change Equiv.swap (s j) 0 (s i) = 1
    rw [hs, Equiv.swap_apply_of_ne_of_ne hsj.symm (by decide : (1 : Fin 4) ≠ 0)]
  have hej : e j = 0 := Equiv.swap_apply_left ..
  rw [← mass4_perm X w _ e]
  simpa only [rectangle, Function.comp_apply, hei, hej, Equiv.trans_apply] using
    first_pair_le X w H bad hw hsub hβ hδ pair atom (σ.trans e)

/-- Union bound for any finite list of events under the product weights. -/
theorem mass4_exists_le {κ : Type*} (X : Finset α) (w : α → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x)
    (I : Finset κ) (P : κ → (Fin 4 → α) → Prop) :
    mass4 X w (fun v ↦ ∃ k ∈ I, P k v) ≤ ∑ k ∈ I, mass4 X w (P k) := by
  unfold mass4
  rw [sum_comm (s := I)]
  refine sum_le_sum fun v _ ↦ ?_
  have hnn (k : κ) : 0 ≤ (if P k (fun j ↦ (v j : α)) then ∏ j, w (v j) else 0) := by
    split_ifs <;> first | exact prod_nonneg fun j _ ↦ hw _ (v j).property | rfl
  split_ifs with h
  · obtain ⟨k,hk,hv⟩ := h
    simpa only [if_pos hv] using single_le_sum (s := I) (fun k _ ↦ hnn k) hk
  · exact sum_nonneg fun k _ ↦ hnn k

private def edges := (univ : Finset (Fin 4 × Fin 4)).filter fun e ↦ e.1 < e.2
private theorem card_edges : edges.card = 6 := by decide

/-- The true joint event (one indicator, not an independently sampled copy of either event). -/
theorem sixBad_rectangle_le (X : Finset α) (w : α → ℝ) (H : α → ℤ) (bad : α → α → Prop)
    [DecidableRel bad] {β δ : ℝ} (hw : ∀ x ∈ X, 0 ≤ w x) (hsub : ∑ x ∈ X, w x ≤ 1) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (pair : ∀ y ∈ X, (∑ x ∈ X with bad x y, w x) ≤ β)
    (atom : ∀ t, (∑ x ∈ X with H x = t, w x) ≤ δ) (σ : Equiv.Perm (Fin 4)) :
    mass4 X w (fun v ↦ rectangle H σ v ∧ sixBad bad v) ≤ 6 * β * δ := by
  let P (e : Fin 4 × Fin 4) (v : Fin 4 → α) := rectangle H σ v ∧ bad (v e.1) (v e.2)
  have he : (fun v ↦ rectangle H σ v ∧ sixBad bad v) = (fun v ↦ ∃ k ∈ edges, P k v) := by
    funext v; apply propext; constructor
    · rintro ⟨hr,i,j,hij,hb⟩; exact ⟨(i,j), mem_filter.mpr ⟨mem_univ _,hij⟩, hr, hb⟩
    · rintro ⟨⟨i,j⟩,he,hr,hb⟩; exact ⟨hr, i, j, (mem_filter.mp he).2, hb⟩
  rw [he]
  calc
    _ ≤ ∑ k ∈ edges, mass4 X w (P k) := mass4_exists_le X w hw edges P
    _ ≤ ∑ _ ∈ edges, β * δ := sum_le_sum fun k hk ↦
      pair_rectangle_le X w H bad hw hsub hβ hδ pair atom σ k.1 k.2 (mem_filter.mp hk).2.ne
    _ = _ := by simp only [sum_const, card_edges, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

end Erdos773.FrameRectBad
end
