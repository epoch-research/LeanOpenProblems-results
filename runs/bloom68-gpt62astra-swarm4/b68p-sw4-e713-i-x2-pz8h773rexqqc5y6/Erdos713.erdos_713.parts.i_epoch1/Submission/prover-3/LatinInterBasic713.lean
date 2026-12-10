import FormalConjecturesUtil

/-!
# Finite averaging and partial Latin charts

Ordered intercalates are counted as actual quadruples. A row can be completed to
an arbitrary permutation without changing any of its specified entries. The four
entries of an intercalate then give a fixed point of a squared difference.
-/

namespace Erdos713.LatinInter
open Finset
open scoped Classical

/-- Rows and columns are indexed separately, both by `Fin m`; `none` is a hole. -/
abbrev Chart (m : ℕ) := Fin m → Fin m → Option (Fin m)

/-- Injectivity on filled symbols, not on `none`. -/
structure Latin {m : ℕ} (L : Chart m) : Prop where
  row : ∀ {i v w s}, L i v = some s → L i w = some s → v = w
  col : ∀ {i j v s}, L i v = some s → L j v = some s → i = j

/-- The ordered four filled cells read `[s t; t s]`. In a Latin chart the two
symbols are automatically distinct, since `v ≠ w`. -/
def Inter {m : ℕ} (L : Chart m) (i j v w : Fin m) : Prop :=
  i ≠ j ∧ v ≠ w ∧ ∃ s t : Fin m, L i v = some s ∧ L i w = some t ∧
    L j v = some t ∧ L j w = some s

/-- Different choices of first row or first column are counted separately. -/
noncomputable def intercalates {m : ℕ} (L : Chart m) : Finset (Fin m × Fin m × Fin m × Fin m) :=
  univ.filter (fun p => Inter L p.1 p.2.1 p.2.2.1 p.2.2.2)

@[simp] theorem mem_intercalates {m : ℕ} {L : Chart m} {i j v w : Fin m} :
    (i,j,v,w) ∈ intercalates L ↔ Inter L i j v w := by simp [intercalates]

/-- To count quadruples it suffices to count their first three coordinates. -/
theorem card_intercalates {m : ℕ} {L : Chart m} (hL : Latin L) :
    (intercalates L).card = (univ.filter (fun p : Fin m × Fin m × Fin m =>
      ∃ w, Inter L p.1 p.2.1 p.2.2 w)).card := by
  apply card_bij (fun p _ => (p.1, p.2.1, p.2.2.1))
  · rintro ⟨i,j,v,w⟩ h
    exact mem_filter.mpr ⟨mem_univ _, w, mem_intercalates.mp h⟩
  · rintro ⟨i,j,v,w⟩ h ⟨i',j',v',w'⟩ h' he
    obtain rfl : i = i' := congrArg Prod.fst he
    obtain rfl : j = j' := congrArg (fun p => p.2.1) he
    obtain rfl : v = v' := congrArg (fun p => p.2.2) he
    obtain ⟨_, _, s, _, hs, _, _, hw⟩ := mem_intercalates.mp h
    obtain ⟨_, _, t, _, ht, _, _, hw'⟩ := mem_intercalates.mp h'
    obtain rfl : s = t := Option.some.inj (hs.symm.trans ht)
    rw [hL.row hw hw']
  · rintro ⟨i,j,v⟩ h
    obtain ⟨w, hw⟩ := (mem_filter.mp h).2
    exact ⟨(i,j,v,w), mem_intercalates.mpr hw, rfl⟩

/-- A convenient unnormalized counting bound for summing over several charts. -/
theorem card_intercalates_le_cube {m : ℕ} {L : Chart m} (hL : Latin L) :
    (intercalates L).card ≤ m^3 := by
  rw [card_intercalates hL]
  exact (card_le_univ _).trans_eq (by simp [pow_succ, mul_assoc])

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

variable {m : ℕ}

/-- Complete an injective partial map to a permutation of the same finite type. -/
theorem extend_option {F : Fin m → Option (Fin m)}
    (hi : ∀ {v w s}, F v = some s → F w = some s → v = w) :
    ∃ f : Perm m, ∀ {v s}, F v = some s → f v = s := by
  let S := {v : Fin m // ∃ s, F v = some s}
  let g (v : S) := Classical.choose v.property
  have hg (v : S) : F v.val = some (g v) := Classical.choose_spec v.property
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : S → Fin m) g
    Subtype.val_injective (fun u v h => Subtype.ext (hi (hg u) (h ▸ hg v)))
  refine ⟨f, fun {v s} h => ?_⟩
  let u : S := ⟨v,s,h⟩
  exact (hf u).trans (Option.some.inj ((hg u).symm.trans h))

/-- Uniform average over the index set of the chart. -/
noncomputable def av (f : Fin m → ℝ) : ℝ := (∑ i, f i) / m

theorem av_le {f g : Fin m → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem av_congr {f g : Fin m → ℝ} (h : ∀ i, f i = g i) : av f = av g :=
  congrArg av (funext h)

theorem av_nonneg {f : Fin m → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

@[simp] theorem av_const [NeZero m] (a : ℝ) : av (fun _ : Fin m => a) = a := by
  simp [av, NeZero.ne m, mul_div_cancel_left₀]

@[simp] theorem av_add (f g : Fin m → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp [av, sum_add_distrib, add_div]

@[simp] theorem av_sub (f g : Fin m → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp [av, sum_sub_distrib, sub_div]

@[simp] theorem av_mul_left (a : ℝ) (f : Fin m → ℝ) : av (fun i => a * f i) = a * av f := by
  simp [av, ← mul_sum, mul_div_assoc]

theorem av_swap (f : Fin m → Fin m → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

@[simp] theorem av_perm (p : Perm m) (f : Fin m → ℝ) : av (fun i => f (p i)) = av f := by
  unfold av; rw [Equiv.sum_comp p f]

theorem pick_av [NeZero m] (f : Fin m → ℝ) : ∃ i, f i ≤ av f := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (f := f) (g := fun _ => av f) univ_nonempty
    (show ∑ i, f i ≤ ∑ _ : Fin m, av f by simp [av, ← mul_div_assoc, hm])
  exact ⟨i, hi⟩

/-- Indicator in real arithmetic, for finite union bounds. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma ind_of_true {p : Prop} (hp : p) : ind p = 1 := if_pos hp
@[simp] lemma ind_of_false {p : Prop} (hp : ¬p) : ind p = 0 := if_neg hp
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num

theorem av_mem (s : Finset (Fin m)) : av (fun i => ind (i ∈ s)) = s.card / (m : ℝ) := by
  have h := @sum_boole (Fin m) ℝ _ (fun i => i ∈ s) (fun _ => Classical.propDecidable _) univ
  apply congrArg (fun t : ℝ => t / (m : ℝ))
  exact h.trans (congrArg (fun S : Finset (Fin m) => (S.card : ℝ)) (by ext; simp))

/-- Mismatch of two point values. -/
noncomputable def err {α : Type*} (x y : α) : ℝ := ind (x ≠ y)

@[simp] theorem err_self {α : Type*} (x : α) : err x x = 0 := by simp [err]
@[simp] theorem err_of_ne {α : Type*} {x y : α} (h : x ≠ y) : err x y = 1 := ind_of_true h
lemma err_nonneg {α : Type*} (x y : α) : 0 ≤ err x y := ind_nonneg _
lemma err_le_one {α : Type*} (x y : α) : err x y ≤ 1 := ind_le_one _
lemma err_symm {α : Type*} (x y : α) : err x y = err y x := by simp [err, ne_comm]
lemma err_tri {α : Type*} (x y z : α) : err x z ≤ err x y + err y z := by
  by_cases e : x = y
  · simp [e]
  · rw [err_of_ne e]; linarith only [err_le_one x z, err_nonneg y z]

@[simp] lemma err_perm (f : Perm m) (x y : Fin m) : err (f x) (f y) = err x y := by
  simp [err]

/-- Normalized Hamming distance. -/
noncomputable def hamm (f g : Perm m) : ℝ := av fun x => err (f x) (g x)

theorem hamm_nonneg (f g : Perm m) : 0 ≤ hamm f g := av_nonneg fun _ => err_nonneg ..
@[simp] theorem hamm_self (f : Perm m) : hamm f f = 0 := by simp [hamm, av]
theorem hamm_symm (f g : Perm m) : hamm f g = hamm g f := av_congr fun _ => err_symm ..
theorem hamm_tri (f g h : Perm m) : hamm f h ≤ hamm f g + hamm g h := by
  unfold hamm; rw [← av_add]; exact av_le fun _ => err_tri ..
@[simp] theorem hamm_left (p f g : Perm m) : hamm (p*f) (p*g) = hamm f g := by
  simp [hamm, Equiv.Perm.mul_apply]
@[simp] theorem hamm_right (p f g : Perm m) : hamm (f*p) (g*p) = hamm f g := by
  exact av_perm p (fun x => err (f x) (g x))

noncomputable def hole (L : Chart m) (i x : Fin m) : ℝ := ind (L i x = none)

private theorem fixed_of_inter {L : Chart m} {f : Fin m → Perm m}
    (hf : ∀ i {v s}, L i v = some s → f i v = s)
    {i j v w} (h : Inter L i j v w) : (((f i)⁻¹ * f j)^2) v = v := by
  obtain ⟨_, _, s,t,hs,ht,hs',ht'⟩ := h
  let p := (f i)⁻¹ * f j
  have hv : p v = w := (f i).symm_apply_eq.mpr ((hf j hs').trans (hf i ht).symm)
  have hw : p w = v := (f i).symm_apply_eq.mpr ((hf j ht').trans (hf i hs).symm)
  change (p^2) v = v
  simp [pow_two, Equiv.Perm.mul_apply, hv, hw]

/-- The total count, normalized, is the success probability on triples. -/
private theorem inter_density {L : Chart m} (hL : Latin L) :
    av (fun i => av (fun j => av (fun v => ind (∃ w, Inter L i j v w)))) =
      (intercalates L).card / (m:ℝ)^3 := by
  rw [card_intercalates hL, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [av, ← sum_div, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ind]
  ring_nf

/-- Input estimates from one intercalate count. They hold for *every* family
of completed rows, so no Latin square completion theorem is being assumed. -/
theorem chart_estimates [NeZero m] {L : Chart m} (hL : Latin L) (f : Fin m → Perm m)
    (hf : ∀ i {v s}, L i v = some s → f i v = s) {ε : ℝ}
    (hI : (1-ε)*(m:ℝ)^3 ≤ (intercalates L).card) :
    av (fun i => av (hole L i)) ≤ ε ∧
    av (fun i => av fun j => hamm (((f i)⁻¹ * f j)^2) 1) ≤ ε := by
  let q i j v := ind (∃ w, Inter L i j v w)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hd : 1-ε ≤ av (fun i => av (fun j => av (q i j))) := by
    rw [show av (fun i => av (fun j => av (q i j))) = _ from inter_density hL]
    exact (le_div_iff₀ (pow_pos hm 3)).mpr hI
  have hbad : av (fun i => av (fun j => av (fun v => 1 - q i j v))) ≤ ε := by
    simp only [av_sub, av_const]; linarith only [hd]
  constructor
  · have ub := av_le (fun i => av_le (fun j => av_le (show ∀ v, hole L i v ≤ 1 - q i j v by
        intro v
        by_cases h : ∃ w, Inter L i j v w
        · obtain ⟨w, hw⟩ := h
          obtain ⟨_, _, s, _, hs, _⟩ := hw
          simpa [hole, hs, q] using ind_le_one (∃ w, Inter L i j v w)
        · simpa [q, h, hole] using ind_le_one (L i v = none))))
    simpa only [av_const] using ub.trans hbad
  · apply le_trans _ hbad
    apply av_le; intro i; apply av_le; intro j; apply av_le; intro v
    by_cases h : ∃ w, Inter L i j v w
    · obtain ⟨w, hw⟩ := h
      simp [q, show ∃ w, Inter L i j v w from ⟨w, hw⟩, fixed_of_inter hf hw]
    · simpa [q, h] using err_le_one ((((f i)⁻¹ * f j)^2) v) v

end Erdos713.LatinInter
