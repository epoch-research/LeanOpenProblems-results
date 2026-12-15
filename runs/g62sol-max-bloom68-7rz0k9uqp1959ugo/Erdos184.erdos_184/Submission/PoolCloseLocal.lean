import Submission.Pool
import Submission.Packing

/-!
# Local paths in a ranked pool

A fresh first neighbor starts the descent. Each chosen vertex avoids used edges
both to its predecessor and to the target; the latter guarantees that the last
step out of rank zero is available. The forbidden set grows by one at each step.
-/

namespace Erdos184.PoolClose

open SimpleGraph CutDense Pool

variable {V I : Type*}

/-- The routing part of a prepared pool certificate. Rank zero only needs to
imply adjacency to the target; a rank bound is needed on its entire core. -/
structure LocalCertificate (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (W : Finset V) (rank : V → V → ℕ) (R M : ℕ) : Prop where
  subset : W ⊆ s
  hits : LocalHits G s cluster W rank M
  zero_adj : ∀ y ∈ s, ∀ v ∈ core s cluster (cluster y), rank y v = 0 → G.Adj y v
  depth : ∀ y ∈ s, ∀ v ∈ core s cluster (cluster y), rank y v ≤ R

/-- Convert the lists and ranks supplied by pool preparation into a local
routing certificate. The lower bound on the original (pre-pool) lists is
no longer needed. -/
theorem LocalCertificate.of_ranked {G : SimpleGraph V} {s W : Finset V} {cluster : V → I}
    {rank : V → V → ℕ} {m R M : ℕ} (hW : W ⊆ s) (hh : LocalHits G s cluster W rank M)
    (hr : ∀ y ∈ s, IsRanked G (core s cluster (cluster y)) y (rank y) m R) :
    LocalCertificate G s cluster W rank R M :=
  ⟨hW, hh, fun y hy v hv ↦ ((hr y hy).zero_iff v hv).mp,
    fun y hy ↦ (hr y hy).depth⟩

variable [DecidableEq V]

private theorem exists_fresh {U : SimpleGraph V} {s C F : Finset V} {x y : V} {D M : ℕ}
    (hC : C ⊆ s) (hM : M ≤ C.card) (hd : ∀ v, degreeIn U s v ≤ D)
    (hroom : F.card + 1 + 2 * D < M) :
    ∃ w ∈ C, w ∉ F ∧ w ≠ y ∧ ¬U.Adj x w ∧ ¬U.Adj y w := by
  let bad := insert y F ∪ (neighbors U s x ∪ neighbors U s y)
  have hbad : bad.card ≤ F.card + 1 + 2 * D := by
    have hin := Finset.card_insert_le y F
    have hn := (Finset.card_union_le _ _).trans (add_le_add (hd x) (hd y))
    have hb : bad.card ≤ F.card + 1 + (D + D) :=
      (Finset.card_union_le (insert y F) _).trans (add_le_add hin hn)
    omega
  obtain ⟨w, hw, hwb⟩ := Finset.exists_mem_notMem_of_card_lt_card (hbad.trans_lt (hroom.trans_le hM))
  have hws := hC hw
  have hf : w ∉ insert y F := fun h ↦ hwb (Finset.mem_union_left _ h)
  refine ⟨w, hw, fun h ↦ hf (Finset.mem_insert_of_mem h),
    fun h ↦ hf (Finset.mem_insert.mpr (Or.inl h)), ?_, ?_⟩
  · exact fun h ↦ hwb (Finset.mem_union_right _ (Finset.mem_union_left _ (mem_neighbors.mpr ⟨hws, h⟩)))
  · exact fun h ↦ hwb (Finset.mem_union_right _ (Finset.mem_union_right _ (mem_neighbors.mpr ⟨hws, h⟩)))

private theorem exists_descending_path {G U : SimpleGraph V} {s W : Finset V} {cluster : V → I}
    {rank : V → V → ℕ} {R M D : ℕ} (h : LocalCertificate G s cluster W rank R M)
    (hd : ∀ v, degreeIn U s v ≤ D) {y : V} (hy : y ∈ W) :
    ∀ (k : ℕ) (x : V) (F : Finset V), rank y x = k → x ∈ W \ F → y ∉ F →
      cluster x = cluster y → x ≠ y → ¬ U.Adj y x → F.card + k + 2 * D + 1 < M →
      ∃ p : (G \ U).Walk x y, p.IsPath ∧ p.length ≤ k + 1 ∧
        ∀ v ∈ p.support, v ∈ W \ F ∧ cluster v = cluster y := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x F hxk hx hyF hc hxy hUy hr
    have hxs : x ∈ core s cluster (cluster y) := mem_core.mpr ⟨h.subset (Finset.mem_sdiff.mp hx).1, hc⟩
    have hys := h.subset hy
    by_cases hk : k = 0
    · have hadj : (G \ U).Adj x y := ⟨(h.zero_adj y hys x hxs (hxk.trans hk)).symm,
        fun ha ↦ hUy ha.symm⟩
      refine ⟨hadj.toWalk, hadj.isPath_toWalk, by simp [Adj.toWalk], ?_⟩
      intro z hz
      simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨hx, hc⟩
      · exact ⟨Finset.mem_sdiff.mpr ⟨hy, hyF⟩, rfl⟩
    · let C := earlierNeighbors G (core W cluster (cluster y)) (rank y) x
      have hcsub : C ⊆ s := (earlierNeighbors_subset _ _ _ _).trans ((core_subset _ _ _).trans h.subset)
      have hck : M ≤ C.card := h.hits.earlier y hys x hxs (by omega)
      have hcard := Finset.card_insert_le x F
      obtain ⟨w, hw, hwF, hwy, huw, huy⟩ := exists_fresh (F := insert x F) (x := x) (y := y)
        hcsub hck hd (by omega)
      obtain ⟨hwc0, ha, hlt⟩ := mem_earlierNeighbors.mp hw
      obtain ⟨hwW, hwc⟩ := mem_core.mp hwc0
      have hyF' : y ∉ insert x F := by simp [hxy.symm, hyF]
      have hlt' : rank y w < k := hxk ▸ hlt
      obtain ⟨p, hp, hlen, hsup⟩ := ih (rank y w) hlt' w (insert x F) rfl
        (Finset.mem_sdiff.mpr ⟨hwW, hwF⟩) hyF' hwc hwy huy (by omega)
      have hxp : x ∉ p.support := fun hm ↦
        (Finset.mem_sdiff.mp (hsup x hm).1).2 (Finset.mem_insert_self _ _)
      refine ⟨Walk.cons ⟨ha, huw⟩ p, hp.cons hxp, by rw [Walk.length_cons]; omega, ?_⟩
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨hx, hc⟩
      · obtain ⟨hzW, hzc⟩ := hsup z hz
        exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzW).1,
          fun hm ↦ (Finset.mem_sdiff.mp hzW).2 (Finset.mem_insert_of_mem hm)⟩, hzc⟩

/-- Join two pool vertices in the same core using only that core, avoiding
`U`'s edges and the forbidden vertices `F`. A repeated endpoint is allowed
and is joined by the empty walk. -/
theorem exists_local_path {G U : SimpleGraph V} {s W F : Finset V} {cluster : V → I}
    {rank : V → V → ℕ} {R M D : ℕ} (h : LocalCertificate G s cluster W rank R M)
    (hd : ∀ v, degreeIn U s v ≤ D) (hroom : F.card + R + 2 + 2 * D < M)
    {x y : V} (hx : x ∈ W \ F) (hy : y ∈ W \ F) (hc : cluster x = cluster y) :
    ∃ p : (G \ U).Walk x y, p.IsPath ∧ p.length ≤ R + 2 ∧
      ∀ v ∈ p.support, v ∈ W \ F ∧ cluster v = cluster y := by
  by_cases hxy : x = y
  · subst y
    refine ⟨Walk.nil, Walk.IsPath.nil, by simp, ?_⟩
    intro v hv
    have he : v = x := by simpa using hv
    subst v
    exact ⟨hx, rfl⟩
  let C := neighbors G (core W cluster (cluster x)) x
  have hcsub : C ⊆ s := (neighbors_subset _ _ _).trans ((core_subset _ _ _).trans h.subset)
  have hC : M ≤ C.card := by
    rw [show C.card = degreeIn G (core W cluster (cluster x)) x from card_neighbors _ _ _]
    exact h.hits.neighbors x (h.subset (Finset.mem_sdiff.mp hx).1)
  have hcard := Finset.card_insert_le x F
  obtain ⟨w, hw, hwF, hwy, huw, huy⟩ := exists_fresh (F := insert x F) (x := x) (y := y)
    hcsub hC hd (by omega)
  obtain ⟨hwc0, ha⟩ := mem_neighbors.mp hw
  obtain ⟨hwW, hwc⟩ := mem_core.mp hwc0
  have hwc' := hwc.trans hc
  obtain ⟨hyW, hyF⟩ := Finset.mem_sdiff.mp hy
  have hwks : w ∈ core s cluster (cluster y) := mem_core.mpr ⟨h.subset hwW, hwc'⟩
  have hdepth := h.depth y (h.subset hyW) w hwks
  obtain ⟨p, hp, hlen, hsup⟩ := exists_descending_path h hd hyW (rank y w) w (insert x F) rfl
    (Finset.mem_sdiff.mpr ⟨hwW, hwF⟩) (by simp [Ne.symm hxy, hyF]) hwc' hwy huy (by omega)
  have hxp : x ∉ p.support := fun hmem ↦ (Finset.mem_sdiff.mp (hsup x hmem).1).2 (Finset.mem_insert_self _ _)
  refine ⟨Walk.cons ⟨ha, huw⟩ p, hp.cons hxp, by rw [Walk.length_cons]; omega, ?_⟩
  intro v hv
  rw [Walk.support_cons, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact ⟨hx, hc⟩
  · obtain ⟨hvW, hvc⟩ := hsup v hv
    exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvW).1,
      fun hm ↦ (Finset.mem_sdiff.mp hvW).2 (Finset.mem_insert_of_mem hm)⟩, hvc⟩

end Erdos184.PoolClose
