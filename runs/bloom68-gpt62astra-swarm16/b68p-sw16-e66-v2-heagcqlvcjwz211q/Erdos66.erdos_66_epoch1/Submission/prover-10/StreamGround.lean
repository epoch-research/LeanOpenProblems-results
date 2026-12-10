import Submission.StreamCore

/-!
# Finite ground for a cutoff and a prefix

A key universe at horizon `N` contains at most `N+1` keys. Below-cut stages are
excluded *from the ground*, not merely given selection probability zero. These
facts require no lower bound on the place bases: all nonempty cells are disjoint
even if a base is zero (in which case the subsequent cells are empty).
-/

namespace Erdos66.Stream.Ground
open Finset
open scoped Classical
noncomputable section

variable {C : Configuration} {i j n N cut : ℕ} {u v : Key} {a b x : ℕ}

private theorem place_dvd (B : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) : place B i ∣ place B j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ hj =>
    have hs : place B (j+1) = place B j * B j := prod_range_succ _ j
    rw [hs]
    exact dvd_mul_of_dvd_left hj _

private theorem place_pos_of_cell (ha : x ∈ C.cell j) : 0 < place C.B j := by
  by_contra! hz
  have he := Nat.eq_zero_of_le_zero hz
  have hs : place C.B (j+1) = 0 := by
    rw [show place C.B (j+1) = place C.B j * C.B j from prod_range_succ _ j, he, zero_mul]
  have h := (mem_Ico.mp ha).2
  omega

/-- Cells which meet must be equal in stage. -/
theorem stage_unique (hi : x ∈ C.cell i) (hj : x ∈ C.cell j) : i = j := by
  have hdis {i j : ℕ} (hi : x ∈ C.cell i) (hj : x ∈ C.cell j) (hlt : i < j) : False := by
    have hp := Nat.le_of_dvd (place_pos_of_cell hj) (place_dvd C.B (Nat.succ_le_of_lt hlt))
    exact (not_lt_of_ge (hp.trans (mem_Ico.mp hj).1)) (mem_Ico.mp hi).2
  by_contra hn
  exact (lt_or_gt_of_ne hn).elim (hdis hi hj) (hdis hj hi)

private def keyOf (C : Configuration) (x : ℕ) : Key :=
  if h : ∃ i, C.accept i x then C.key h.choose x else C.key 0 x

private theorem keyOf_eq (h : C.accept i x) : keyOf C x = C.key i x := by
  let he : ∃ j, C.accept j x := ⟨_,h⟩
  rw [keyOf, dif_pos he, stage_unique he.choose_spec.1 h.1]

/-- The finite ground available for selection: one key for each admitted prefix integer. -/
def ground (C : Configuration) (cut N : ℕ) : Finset Key :=
  ((range (N+1)).filter fun x => ∃ i, cut ≤ i ∧ C.accept i x).image (keyOf C)

theorem mem_ground {k : Key} :
    k ∈ ground C cut N ↔ ∃ x ≤ N, C.accept k.stage x ∧ cut ≤ k.stage ∧ C.key k.stage x = k := by
  constructor
  · rintro hk
    obtain ⟨x,hx,he⟩ := mem_image.mp hk
    obtain ⟨hx,i,hi,ha⟩ := mem_filter.mp hx
    rw [keyOf_eq ha] at he
    subst k
    exact ⟨x, Nat.le_of_lt_succ (mem_range.mp hx), ha, hi, rfl⟩
  · rintro ⟨x,hx,ha,hi,he⟩
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx),
      ⟨_, hi, ha⟩⟩,(keyOf_eq ha).trans he⟩

theorem key_mem (ha : C.accept i x) (hi : cut ≤ i) (hx : x ≤ N) :
    C.key i x ∈ ground C cut N := mem_ground.mpr ⟨x,hx,ha,hi,rfl⟩

theorem stages_generated {k : Key} (hk : k ∈ ground C cut N) : cut ≤ k.stage :=
  (mem_ground.mp hk).choose_spec.2.2.1

theorem card_le : (ground C cut N).card ≤ N+1 := by
  exact card_image_le.trans ((card_filter_le ..).trans (card_range _).le)

theorem subset {cut' : ℕ} (hcut : cut' ≤ cut) (hn : n ≤ N) :
    ground C cut n ⊆ ground C cut' N := by
  intro k hk
  obtain ⟨x,hx,ha,hi,rfl'⟩ := mem_ground.mp hk
  exact mem_ground.mpr ⟨x,hx.trans hn,ha,hcut.trans hi,rfl'⟩

theorem mono (hn : n ≤ N) : ground C cut n ⊆ ground C cut N := subset le_rfl hn

theorem early_absent {W : Finset Key} (hW : W ⊆ ground C cut N) (hi : i < cut) :
    C.key i x ∉ W := fun h => (not_le_of_gt hi) (stages_generated (hW h))

theorem pair_support {z : ℕ × ℕ} (hz : z ∈ C.rawPairs i j n)
    (hi : cut ≤ i) (hj : cut ≤ j) (hn : n ≤ N) :
    C.key i z.1 ∈ ground C cut N ∧ C.key j z.2 ∈ ground C cut N := by
  obtain ⟨hsum,ha,hb⟩ := Configuration.mem_rawPairs.mp hz
  exact ⟨key_mem ha hi (by omega),key_mem hb hj (by omega)⟩

theorem edge_support (he : (u,v) ∈ C.edges i j n) (hi : cut ≤ i) (hj : cut ≤ j) (hn : n ≤ N) :
    {u,v} ⊆ ground C cut N := by
  obtain ⟨z,hz,hh⟩ := mem_image.mp he
  obtain ⟨hl,hr⟩ := pair_support hz hi hj hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
  exact insert_subset hl (singleton_subset_iff.mpr hr)

theorem early_row_empty {W : Finset Key} (hW : W ⊆ ground C cut N) (he : i < cut ∨ j < cut) :
    ((C.rawPairs i j n).filter fun z => C.key i z.1 ∈ W ∧ C.key j z.2 ∈ W) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro z hz
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hz
  exact he.elim (fun hi => early_absent hW hi hl) (fun hj => early_absent hW hj hr)

/-- The one accepted stage per integer is enough to test `toSet`. -/
theorem mem_toSet_iff_of_accept (ha : C.accept i x) (W : Finset Key) :
    x ∈ C.toSet W ↔ C.key i x ∈ W := by
  constructor
  · rintro ⟨j,hj,hw⟩
    rwa [stage_unique hj.1 ha.1] at hw
  · exact fun hw => ⟨_,ha,hw⟩

theorem mem_toSet_of_ground {W : Finset Key} (hW : W ⊆ ground C cut N) :
    x ∈ C.toSet W ↔ ∃ i, cut ≤ i ∧ C.accept i x ∧ C.key i x ∈ W := by
  constructor
  · rintro ⟨i,ha,hw⟩
    exact ⟨_,stages_generated (hW hw),ha,hw⟩
  · rintro ⟨i,_,ha,hw⟩
    exact ⟨_,ha,hw⟩

/-- A horizon selector can be restricted to the ground of any tested prefix. -/
theorem restrict_iff {W : Finset Key} (hW : W ⊆ ground C cut N) (hx : x ≤ n) :
    x ∈ C.toSet (W ∩ ground C cut n) ↔ x ∈ C.toSet W := by
  constructor
  · rintro ⟨i,ha,hw⟩
    exact ⟨_,ha,(mem_inter.mp hw).1⟩
  · rintro ⟨i,ha,hw⟩
    exact ⟨_,ha,mem_inter.mpr ⟨hw, key_mem ha (stages_generated (hW hw)) hx⟩⟩

end
end Erdos66.Stream.Ground
