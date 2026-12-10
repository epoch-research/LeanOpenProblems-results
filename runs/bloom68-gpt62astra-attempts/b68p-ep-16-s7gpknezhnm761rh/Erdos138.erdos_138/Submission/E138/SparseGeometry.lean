import Submission.E138.FineCommon

/-! # Finite neighborhoods and disjoint tests for short predictors -/

namespace E138.Sparse
open scoped Classical

/-- A word with at most two occurrences of any one value. -/
def CapTwo {V : Type*} [DecidableEq V] {k : ℕ} (w : Fin k → V) : Prop :=
  ∀ v, (Finset.univ.filter (fun i => w i = v)).card ≤ 2

/-- Count slots by their actual keys, also when only a subset of slots is used. -/
theorem card_slots {V : Type*} [DecidableEq V] {k : ℕ} {w : Fin k → V} (hw : CapTwo w)
    (s : Finset (Fin k)) (t : Finset V) (hst : ∀ i ∈ s, w i ∈ t) : s.card ≤ 2 * t.card :=
  Finset.card_le_mul_card_image_of_maps_to hst 2 fun v _ =>
    (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩).trans (hw v)

/-- The patch and checksum are fixed regardless of the radius. -/
noncomputable def box {m : ℕ} (r : ℕ) (p : FineKey m) : Finset (FineKey m) :=
  ((Finset.Icc (p.2.2.1 - r) (p.2.2.1 + r)) ×ˢ (Finset.Icc (p.2.2.2 - r) (p.2.2.2 + r))).image
    (fun z => (p.1, p.2.1, z.1, z.2))

theorem mem_box {m r : ℕ} {x p : FineKey m} : x ∈ box r p ↔
    x.1 = p.1 ∧ x.2.1 = p.2.1 ∧ |x.2.2.1 - p.2.2.1| ≤ r ∧ |x.2.2.2 - p.2.2.2| ≤ r := by
  simp only [box, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
    exact ⟨rfl,rfl,by dsimp at *; omega,by dsimp at *; omega⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨(x.2.2.1,x.2.2.2), ⟨by dsimp; omega,by dsimp; omega⟩,
      Prod.ext h₁.symm (Prod.ext h₂.symm rfl)⟩

@[simp] theorem mem_box_one {m : ℕ} {x p : FineKey m} : x ∈ box 1 p ↔ Nearby x p := mem_box

theorem card_box_le {m : ℕ} (r : ℕ) (p : FineKey m) : (box r p).card ≤ (2*r+1)^2 := by
  apply Finset.card_image_le.trans
  have h (a : ℤ) : (Finset.Icc (a-r) (a+r)).card = 2*r+1 := by rw [Int.card_Icc]; omega
  rw [Finset.card_product, h, h, pow_two]

/-- Greedily remove one conflict set per chosen slot. The conflict set includes
its center, so the bound includes the chosen slot, not just its other neighbors. -/
theorem pack_disjoint {I V : Type*} (N : I → Finset V) (C : I → Finset I) (D : ℕ)
    (hself : ∀ i, i ∈ C i) (hdisj : ∀ i j, j ∉ C i → Disjoint (N i) (N j))
    (hcard : ∀ i, (C i).card ≤ D) (S : Finset I) :
    ∃ T ⊆ S, (T : Set I).PairwiseDisjoint N ∧ S.card ≤ D * T.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    have hi' : i ∉ S \ C i := Finset.notMem_sdiff_of_mem_right (hself i)
    have hlt : S \ C i ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, fun h => hi' (by rw [h]; exact hi)⟩
    obtain ⟨T,hT,hd,hn⟩ := ih _ hlt
    have hit : i ∉ T := fun h => hi' (hT h)
    refine ⟨insert i T, Finset.insert_subset hi (hT.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.coe_insert]; exact hd.insert fun j hj _ => hdisj i j (Finset.mem_sdiff.mp (hT hj)).2
    · rw [Finset.card_insert_of_notMem hit, Nat.mul_succ]
      exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add hn (hcard i))

/-- A common candidate for slots `i,j` puts their *actual* keys within four
bins in both counters. This costs at most `9²` actual keys, not a factor
exponential in the patch dimension. -/
private theorem four_steps {m : ℕ} {u v p q x : FineKey m}
    (hu : Nearby u p) (hv : Nearby v q) (hp : Nearby x p) (hq : Nearby x q) : v ∈ box 4 u := by
  simp only [Nearby, abs_le] at hu hv hp hq
  rw [mem_box]; simp only [abs_le]; norm_num
  exact ⟨hv.1.trans (hq.1.symm.trans (hp.1.trans hu.1.symm)),
    hv.2.1.trans (hq.2.1.symm.trans (hp.2.1.trans hu.2.1.symm)), by omega, by omega⟩

/-- Only one capped realization is used to find the slots. The disjoint sets
that are returned are the **full** neighborhoods of the predictor. -/
theorem disjoint_slots {m k : ℕ} {p w : Fin k → FineKey m} (hwp : ∀ i, Nearby (w i) (p i))
    (hw : CapTwo w) : ∃ s : Finset (Fin k),
    (s : Set (Fin k)).PairwiseDisjoint (fun i => box 1 (p i)) ∧ k ≤ 162 * s.card := by
  let C (i : Fin k) := Finset.univ.filter fun j => w j ∈ box 4 (w i)
  have hc i : (C i).card ≤ 162 := by
    have h := card_slots hw (C i) (box 4 (w i)) fun j hj => (Finset.mem_filter.mp hj).2
    exact h.trans (Nat.mul_le_mul_left 2 (card_box_le 4 (w i)))
  have hs i : i ∈ C i := by simp [C, mem_box]
  have hd i j (h : j ∉ C i) : Disjoint (box 1 (p i)) (box 1 (p j)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact four_steps (hwp i) (hwp j) (mem_box_one.mp hx) (mem_box_one.mp hy)
  obtain ⟨s, -, h, hn⟩ := pack_disjoint _ C 162 hs hd hc Finset.univ
  exact ⟨s,h,by simpa using hn⟩

end E138.Sparse
