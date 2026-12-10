import Mathlib
import Submission.HNSix.BlockClusters

/-! A boundary-avoidance construction for *all* locally designated pair contacts at once.
Work in the compact metric domain `X` (for example a closed square as a subtype of `ℂ`). -/
namespace HNSix.Blocks
open Set Metric Topology

section ZeroDim
variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
theorem td_subset {A B : Set X} (h : A ⊆ B) (ht : IsTotallyDisconnected B) :
    IsTotallyDisconnected A := fun s hs => ht s (hs.trans h)

/-- Cut a compact totally disconnected `Q` into two compact pieces. The first contains a
prescribed compact set `B` and is contained in a prescribed ambient open set. -/
theorem compact_patch {B U Q : Set X} (hQ : IsCompact Q) (ht : IsTotallyDisconnected Q)
    (hB : IsCompact B) (hU : IsOpen U) (hBQ : B ⊆ Q) (hBU : B ⊆ U) :
    ∃ C : Set X, IsCompact C ∧ IsCompact (Q \ C) ∧ B ⊆ C ∧ C ⊆ U ∧ C ⊆ Q := by
  have := isCompact_iff_compactSpace.mp hQ
  have := totallyDisconnectedSpace_subtype_iff.mpr ht
  let f : Q → X := Subtype.val
  obtain ⟨A, hA, hBA, hAU⟩ := exists_clopen_of_closed_subset_open
    (hB.isClosed.preimage (show Continuous f from continuous_subtype_val))
    (hU.preimage continuous_subtype_val) (preimage_mono hBU)
  refine ⟨f '' A, hA.isClosed.isCompact.image continuous_subtype_val, ?_, ?_,
    image_subset_iff.mpr hAU, ?_⟩
  · have heq : Q \ f '' A = f '' Aᶜ := by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective]; simp [f]
    rw [heq]; exact hA.compl.isClosed.isCompact.image continuous_subtype_val
  · exact fun x hx => ⟨⟨x, hBQ hx⟩, hBA hx, rfl⟩
  · exact fun x ⟨a, _, e⟩ => e ▸ a.2

/-- Closed finite-sum principle (two summands). If a preconnected `s ⊆ A ∪ B` leaves `B`,
a small clopen patch of `A` at a point of `s \ B` misses `B` and any prescribed second point.
Its complement in `A ∪ B` is closed, which forces `s` into the patch. -/
theorem totallyDisconnected_union {A B : Set X} (hA : IsCompact A) (hB : IsClosed B)
    (ta : IsTotallyDisconnected A) (tb : IsTotallyDisconnected B) : IsTotallyDisconnected (A ∪ B) := by
  intro s hs hc
  by_cases h : s ⊆ B
  · exact tb s h hc
  obtain ⟨x, hx, hxb⟩ := not_subset.mp h
  have hxa := (hs hx).resolve_right hxb
  suffices hh : ∀ y ∈ s, y = x from fun y hy z hz => (hh y hy).trans (hh z hz).symm
  intro y hy
  by_contra hne
  let U := (B ∪ {y})ᶜ
  have hxU : x ∈ U := by simp [U, hxb, Ne.symm hne]
  obtain ⟨C, hC, hAC, hxC, hCU, -⟩ := compact_patch hA ta isCompact_singleton
    (hB.union (isClosed_singleton (x := y))).isOpen_compl (singleton_subset_iff.mpr hxa)
    (singleton_subset_iff.mpr hxU)
  have hx' := singleton_subset_iff.mp hxC
  have hsub : s ⊆ C ∪ ((A \ C) ∪ B) := by
    intro z hz; by_cases hzc : z ∈ C
    · exact Or.inl hzc
    · exact Or.inr ((hs hz).imp_left fun hza => ⟨hza, hzc⟩)
  have hdis : s ∩ (C ∩ ((A \ C) ∪ B)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨_, hzc, h | h⟩
    · exact h.2 hzc
    · exact hCU hzc (Or.inl h)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc _ _ hC.isClosed (hAC.isClosed.union hB)
    hsub hdis with hl | hr
  · exact hCU (hl hy) (Or.inr rfl)
  · exact (hr hx).elim (fun hm => hm.2 hx') hxb

/-- A finite union of compact totally disconnected subspaces is totally disconnected. -/
theorem totallyDisconnected_iUnion {E : Type*} [Finite E] (P : E → Set X)
    (hc : ∀ e, IsCompact (P e)) (ht : ∀ e, IsTotallyDisconnected (P e)) :
    IsTotallyDisconnected (⋃ e, P e) := by
  suffices h : ∀ s : Set E, s.Finite → IsCompact (⋃ e ∈ s, P e) ∧
      IsTotallyDisconnected (⋃ e ∈ s, P e) by simpa using (h univ (finite_univ)).2
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using And.intro (isCompact_empty (X := X)) isTotallyDisconnected_empty
  | @insert a s _ _ ih =>
    rw [Set.biUnion_insert]
    exact ⟨(hc a).union ih.1, totallyDisconnected_union (hc a) ih.1.isClosed (ht a) ih.2⟩

end ZeroDim

section Buffers
variable {X I : Type*} [MetricSpace X] [Finite I]

/-- Positive common lower bound, also when the finite index type is empty. -/
theorem finite_pos_lower_bound {r : I → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ δ > 0, ∀ i, δ ≤ r i := by
  classical
  let _ := Fintype.ofFinite I
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨1, zero_lt_one, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
    exact ⟨r i, hr i, fun j => hi j (Finset.mem_univ _)⟩

/-- Disjoint buffers, with disjoint closures, respecting the individual open neighborhoods. -/
theorem disjoint_buffers (B U : I → Set X) (hB : ∀ i, IsCompact (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (hU : ∀ i, IsOpen (U i))
    (hbU : ∀ i, B i ⊆ U i) : ∃ V : I → Set X, (∀ i, IsOpen (V i)) ∧
      (∀ i, B i ⊆ V i) ∧ (∀ i, closure (V i) ⊆ U i) ∧
      Pairwise fun i j => Disjoint (closure (V i)) (closure (V j)) := by
  classical
  have sep (p : I × I) : ∃ r > 0, p.1 ≠ p.2 →
      Disjoint (cthickening r (B p.1)) (cthickening r (B p.2)) := by
    by_cases h : p.1 = p.2
    · exact ⟨1, zero_lt_one, fun hn => (hn h).elim⟩
    · obtain ⟨r, hr, hd'⟩ := (hd h).exists_cthickenings (hB _) (hB _).isClosed
      exact ⟨r, hr, fun _ => hd'⟩
  choose r hr hdr using sep
  obtain ⟨ε, hε, hεr⟩ := finite_pos_lower_bound hr
  choose t ht htU using fun i => (hB i).exists_cthickening_subset_open (hU i) (hbU i)
  let V i := thickening (min ε (t i)) (B i)
  have hcl (i : I) : closure (V i) ⊆ cthickening (min ε (t i)) (B i) :=
    closure_thickening_subset_cthickening _ _
  refine ⟨V, fun _ => isOpen_thickening, fun i => self_subset_thickening (lt_min hε (ht i)) _,
    fun i => (hcl i).trans ((cthickening_mono (min_le_right ..) _).trans (htU i)), ?_⟩
  intro i j hij
  apply (hdr (i,j) hij).mono <;>
    exact (hcl _).trans (cthickening_mono ((min_le_left ..).trans (hεr (i,j))) _)

end Buffers
section Excision
variable {X I E : Type*} [MetricSpace X]

/-- `T` is the multiple locus, `K` the clusters, `P e` the *full* contact for pair `e`,
`W x` the designated (weak) pair IDs at `x`. The true block is the clopen fiber `cluster q v`
of `T`. The larger compact `core v` also absorbs **every** designated contact in `safe v`.
Thus any closed set between the core (in its interior) and the safe neighborhood has good
relative boundary. Centers are actual points of `T`, not necessarily points of their block. -/
structure Excision (T : Set X) (K : I → Set X) (P : E → Set X) (W : T → Set E) (η : ℝ) where
  q : DiscreteQuotient T
  finite : Finite q
  center : q → T
  core : q → Set X
  safe : q → Set X
  core_compact : ∀ b, IsCompact (core b)
  block_core : ∀ b, cluster q b ⊆ core b
  core_safe : ∀ b, core b ⊆ safe b
  safe_open : ∀ b, IsOpen (safe b)
  separated : Pairwise fun b c => Disjoint (closure (safe b)) (closure (safe c))
  near : ∀ b, safe b ⊆ ball (center b).val (η / 3)
  incident : ∀ b i, (safe b ∩ K i).Nonempty → (center b).val ∈ K i
  absorbs : ∀ b e, e ∈ W (center b) → P e ∩ safe b ⊆ core b

/-- In an open neighborhood of `x`, all cluster labels are incident at `x`. -/
def labelOpen (K : I → Set X) (x : X) : Set X := ⋂ i : {i // x ∉ K i}, (K i)ᶜ

theorem isOpen_labelOpen [Finite I] {K : I → Set X} (hK : ∀ i, IsClosed (K i)) (x : X) :
    IsOpen (labelOpen K x) := isOpen_iInter_of_finite fun i => (hK i).isOpen_compl

omit [MetricSpace X] in
theorem mem_labelOpen (K : I → Set X) (x : X) : x ∈ labelOpen K x :=
  mem_iInter.mpr fun i => i.property

omit [MetricSpace X] in
theorem labelOpen_incident {K : I → Set X} {x y : X} (hy : y ∈ labelOpen K x)
    {i : I} (hi : y ∈ K i) : x ∈ K i := by
  by_contra hn; exact mem_iInter.mp hy ⟨i, hn⟩ hi

/-- From *individual local* total disconnectedness for weak contacts, construct simultaneous
finite disjoint block neighborhoods with compact contact-absorbing cores. -/
theorem exists_excision [CompactSpace X] [Finite I] [Finite E]
    {T : Set X} (hT : IsCompact T) (tdT : IsTotallyDisconnected T)
    {K : I → Set X} (hK : ∀ i, IsClosed (K i)) {P : E → Set X} (hP : ∀ e, IsClosed (P e))
    {W : T → Set E} (hW : ∀ (x : T) (e : W x), ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      IsTotallyDisconnected (P e ∩ U)) {η : ℝ} (hη : 0 < η) :
    Nonempty (Excision T K P W η) := by
  classical
  have := isCompact_iff_compactSpace.mp hT
  have := totallyDisconnectedSpace_subtype_iff.mpr tdT
  choose U hU hxU htU using hW
  let N (x : T) := (ball x.val (η / 3) ∩ labelOpen K x.val) ∩ ⋂ e, U x e
  have hN (x : T) : IsOpen (N x) := (isOpen_ball.inter (isOpen_labelOpen hK _)).inter
    (isOpen_iInter_of_finite (hU x))
  have hxN (x : T) : x.val ∈ N x :=
    ⟨⟨mem_ball_self (by positivity), mem_labelOpen _ _⟩, mem_iInter.mpr (hxU x)⟩
  obtain ⟨q, hq⟩ := exists_quotient_refining (fun x : T => Subtype.val ⁻¹' N x)
    (fun x => (hN x).preimage continuous_subtype_val) (fun x => by
      rw [connectedComponent_eq_singleton]; exact singleton_subset_iff.mpr (hxN x))
  choose center hcenter using hq
  let B := cluster q
  have hB := cluster_compact hT q
  have hBN (b : q) : B b ⊆ N (center b) := image_subset_iff.mpr (hcenter b)
  obtain ⟨V, hVo, hBV, hVN, hdis⟩ := disjoint_buffers B _ hB (cluster_pairwise q)
    (fun b => hN (center b)) hBN
  let R (b : q) (e : W (center b)) := P e ∩ closure (V b)
  have hR (b : q) (e : W (center b)) : IsCompact (R b e) := ((hP e).inter isClosed_closure).isCompact
  have htR (b : q) (e : W (center b)) : IsTotallyDisconnected (R b e) :=
    td_subset (B := P e ∩ U (center b) e) (fun z hz => ⟨hz.1, mem_iInter.mp (hVN b hz.2).2 e⟩) (htU (center b) e)
  let Q (b : q) := B b ∪ ⋃ e, R b e
  have hQ (b : q) : IsCompact (Q b) := (hB b).union (isCompact_iUnion (hR b))
  have htQ (b : q) : IsTotallyDisconnected (Q b) := totallyDisconnected_union (hB b)
    (isCompact_iUnion (hR b)).isClosed (td_subset (cluster_subset _ _) tdT)
    (totallyDisconnected_iUnion _ (hR b) (htR b))
  choose C hC hQC hBC hCV hCQ using fun b => compact_patch (hQ b) (htQ b) (hB b)
    (hVo b) (show B b ⊆ Q b from subset_union_left) (hBV b)
  let S b := V b \ (Q b \ C b)
  have hSN (b : q) : S b ⊆ N (center b) := sdiff_subset.trans (subset_closure.trans (hVN b))
  refine ⟨⟨q, inferInstance, center, C, S, hC, hBC, fun b z hz => ⟨hCV b hz, fun h => h.2 hz⟩,
    fun b => (hVo b).sdiff (hQC b).isClosed, fun b c h => (hdis h).mono (closure_mono sdiff_subset)
      (closure_mono sdiff_subset), fun b z hz => (hSN b hz).1.1, ?_, ?_⟩⟩
  · rintro b i ⟨z, hz, hi⟩
    exact labelOpen_incident (hSN b hz).1.2 hi
  · intro b e he z hz
    by_contra hn
    exact hz.2.2 ⟨Or.inr (mem_iUnion.mpr ⟨⟨e, he⟩, hz.1, subset_closure hz.2.1⟩), hn⟩

end Excision
end HNSix.Blocks
