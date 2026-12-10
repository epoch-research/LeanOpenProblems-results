import Submission.E126ThresholdData

/-! Active equivalence fibers of a finite nested threshold system.  Occurrences at
separate positive levels are retained, even when their carrier sets agree. -/
namespace E126Architecture
open Finset Interfaces

attribute [local instance] Classical.propDecidable

namespace ThresholdData
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
variable {F : I → I → ℝ} (T : ThresholdData (P := P) F)

noncomputable def fiber (p : P) (h : ℕ) (i : I) : Finset I := by
  classical
  exact univ.filter (T.rel p h i)

@[simp] lemma mem_fiber (p : P) (h : ℕ) (i j : I) :
    j ∈ T.fiber p h i ↔ T.rel p h i j := by
  classical
  simp [fiber]

@[simp] lemma self_mem_fiber (p : P) (h : ℕ) (i : I) : i ∈ T.fiber p h i :=
  (T.mem_fiber p h i i).mpr ((T.rel_equiv p h).refl i)

lemma fiber_eq_of_mem (p : P) (h : ℕ) (i j : I) (hj : j ∈ T.fiber p h i) :
    T.fiber p h i = T.fiber p h j := by
  ext k
  simp only [mem_fiber] at hj ⊢
  constructor
  · exact fun hk ↦ (T.rel_equiv p h).trans ((T.rel_equiv p h).symm hj) hk
  · exact fun hk ↦ (T.rel_equiv p h).trans hj hk

noncomputable def fibers (p : P) (h : ℕ) : Finset (Finset I) := by
  classical
  exact univ.image (T.fiber p h)

def Mixed (p : P) (s : Finset I) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, T.sign p i ≠ T.sign p j

noncomputable def activeFibers (p : P) (h : ℕ) : Finset (Finset I) := by
  classical
  exact (T.fibers p h).filter (T.Mixed p)

lemma mem_activeFibers (p : P) (h : ℕ) (s : Finset I) :
    s ∈ T.activeFibers p h ↔ (∃ i, T.fiber p h i = s) ∧ T.Mixed p s := by
  classical
  simp [activeFibers, fibers]

lemma fiber_eq_of_active_mem (p : P) (h : ℕ) (s : Finset I)
    (hs : s ∈ T.activeFibers p h) (i : I) (hi : i ∈ s) :
    s = T.fiber p h i := by
  obtain ⟨⟨r, rfl⟩, _⟩ := (T.mem_activeFibers p h s).mp hs
  exact T.fiber_eq_of_mem p h r i hi

lemma active_fiber_iff (p : P) (h : ℕ) (i : I) :
    T.fiber p h i ∈ T.activeFibers p h ↔
      ∃ j, T.rel p h i j ∧ T.sign p i ≠ T.sign p j := by
  classical
  rw [mem_activeFibers]
  constructor
  · rintro ⟨_, a, ha, b, hb, hab⟩
    by_cases hia : T.sign p i = T.sign p a
    · exact ⟨b, (T.mem_fiber p h i b).mp hb, by simpa [hia] using hab⟩
    · exact ⟨a, (T.mem_fiber p h i a).mp ha, hia⟩
  · rintro ⟨j, hij, hs⟩
    exact ⟨⟨i, rfl⟩, i, T.self_mem_fiber p h i, j, (T.mem_fiber p h i j).mpr hij, hs⟩

lemma fiber_laminar (p : P) (h k : ℕ) (i j : I) :
    T.fiber p h i ⊆ T.fiber p k j ∨ T.fiber p k j ⊆ T.fiber p h i ∨
      Disjoint (T.fiber p h i) (T.fiber p k j) := by
  classical
  by_cases hex : ∃ z, z ∈ T.fiber p h i ∧ z ∈ T.fiber p k j
  · obtain ⟨z, hz, hz'⟩ := hex
    simp only [mem_fiber] at hz hz'
    rcases le_total h k with hhk | hkh
    · right; left
      intro x hx
      rw [mem_fiber] at hx ⊢
      exact (T.rel_equiv p h).trans hz ((T.rel_equiv p h).trans
        ((T.rel_equiv p h).symm (T.rel_mono p h k j z hhk hz'))
        (T.rel_mono p h k j x hhk hx))
    · left
      intro x hx
      rw [mem_fiber] at hx ⊢
      exact (T.rel_equiv p k).trans hz' ((T.rel_equiv p k).trans
        ((T.rel_equiv p k).symm (T.rel_mono p k h i z hkh hz))
        (T.rel_mono p k h i x hkh hx))
  · right; right
    exact Finset.disjoint_left.mpr fun z hz hz' ↦ hex ⟨z, hz, hz'⟩

/-- A finite set of `(level, carrier)` occurrences, not a set of carriers. -/
noncomputable def occurrences (p : P) : Finset (Σ _ : ℕ, Finset I) :=
  (Icc 1 (T.height p)).sigma (T.activeFibers p)

abbrev Occurrence (p : P) := ↥(T.occurrences p)

noncomputable def occurrenceEquiv (p : P) :
    Fin (Fintype.card (T.Occurrence p)) ≃ T.Occurrence p :=
  (Fintype.equivFin (T.Occurrence p)).symm

noncomputable def family : SignedLaminarFamily I P where
  count p := Fintype.card (T.Occurrence p)
  carrier p c := (T.occurrenceEquiv p c).val.2
  sign := T.sign
  weight := T.weight
  weight_nonneg := T.weight_nonneg
  laminar p := by
    classical
    intro s hs t ht
    obtain ⟨c, _, rfl⟩ := mem_image.mp hs
    obtain ⟨d, _, rfl⟩ := mem_image.mp ht
    have hc := (mem_sigma.mp (T.occurrenceEquiv p c).property).2
    have hd := (mem_sigma.mp (T.occurrenceEquiv p d).property).2
    obtain ⟨⟨i, hi⟩, _⟩ := (T.mem_activeFibers p _ _).mp hc
    obtain ⟨⟨j, hj⟩, _⟩ := (T.mem_activeFibers p _ _).mp hd
    rw [← hi, ← hj]
    exact T.fiber_laminar p _ _ i j

lemma sum_family_carrier {M : Type*} [AddCommMonoid M] (p : P) (f : Finset I → M) :
    (∑ c, f (T.family.carrier p c)) =
      ∑ h ∈ Icc 1 (T.height p), ∑ s ∈ T.activeFibers p h, f s := by
  classical
  change (∑ c, f (T.occurrenceEquiv p c).val.2) = _
  rw [(T.occurrenceEquiv p).sum_comp (fun x ↦ f x.val.2)]
  rw [Finset.sum_coe_sort (T.occurrences p) (fun x ↦ f x.2)]
  exact Finset.sum_sigma _ _ _

lemma depth_diag (p : P) (i : I) : T.depth p i i = 0 := by
  by_contra hn
  have hp : 0 < T.depth p i i := Nat.pos_of_ne_zero hn
  have hd := ((T.threshold p (T.depth p i i) i i hp (T.depth_le p i i)).mp le_rfl).2
  exact hd rfl

lemma depth_symm (p : P) (i j : I) : T.depth p i j = T.depth p j i := by
  have hl : ∀ a b, T.depth p a b ≤ T.depth p b a := by
    intro a b
    by_cases hp : 0 < T.depth p a b
    · have hd := (T.threshold p (T.depth p a b) a b hp (T.depth_le p a b)).mp le_rfl
      exact (T.threshold p (T.depth p a b) b a hp (T.depth_le p a b)).mpr
        ⟨(T.rel_equiv p _).symm hd.1, Ne.symm hd.2⟩
    · omega
  exact le_antisymm (hl i j) (hl j i)

include T in
lemma F_diag (i : I) : F i i = 0 := by simp [T.pair_log, T.depth_diag]

include T in
lemma F_symm (i j : I) : F i j = F j i := by
  rw [T.pair_log, T.pair_log]
  apply sum_congr rfl
  intro p _
  rw [T.depth_symm p i j]

include T in
lemma F_nonneg (i j : I) : 0 ≤ F i j := by
  rw [T.pair_log]
  exact sum_nonneg fun p _ ↦ mul_nonneg (T.weight_nonneg p) (Nat.cast_nonneg _)

end ThresholdData

/-- Counting the positive levels up to a bounded depth. -/
lemma fiber_level_count (H d : ℕ) (hd : d ≤ H) :
    (∑ h ∈ Icc 1 H, if h ≤ d then (1 : ℝ) else 0) = d := by
  classical
  rw [Finset.sum_boole]
  have he : (Icc 1 H).filter (fun h ↦ h ≤ d) = Icc 1 d := by
    ext h
    simp only [mem_filter, mem_Icc]
    omega
  rw [he, Nat.card_Icc]
  simp

lemma commonLevelCount_eq (I : Type*) (H : ℕ) (r : ℕ → I → I → Prop) (i j : I) :
    commonLevelCount H r i j = ((Icc 1 H).filter (fun h ↦ r h i j)).card := by
  classical
  unfold commonLevelCount
  congr 1
  ext h
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨hh, hp, hr⟩
    exact ⟨⟨by omega, by omega⟩, hr⟩
  · rintro ⟨⟨hp, hh⟩, hr⟩
    exact ⟨by omega, by omega, hr⟩

end E126Architecture
