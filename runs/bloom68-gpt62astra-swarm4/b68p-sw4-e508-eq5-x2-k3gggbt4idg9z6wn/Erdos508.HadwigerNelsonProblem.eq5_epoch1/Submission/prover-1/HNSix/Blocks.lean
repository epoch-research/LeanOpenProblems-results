import Mathlib
import Submission.HNSix.BlockStrata
import Submission.HNSix.BlockSquare

/-! Compact clusters, triple blocks and the two mesh scales for the global no-five argument.
Use `prepare_blocks` with STRATA's triple-locus theorem, or `prepare_blocks_of_marks` with
finite strong-center marks. Use `Excision.grid_scale` for the coarse grid and `stencil_scale`
for a subsequent fine triangulation respecting those closed cell unions. -/
namespace HNSix.Blocks
open Set Metric Topology

variable {X H : Type*} [MetricSpace X] {F : H → Set X}

/-- The abstract vertex type is `Σ i, q i`, so vertices keep their hue. -/
def hueCluster (q : (i : H) → DiscreteQuotient (F i)) (v : Σ i, q i) := cluster (q v.1) v.2

theorem hueCluster_subset (q : (i : H) → DiscreteQuotient (F i)) (v : Σ i, q i) :
    hueCluster q v ⊆ F v.1 := cluster_subset _ _

theorem hueCluster_covers (q : (i : H) → DiscreteQuotient (F i)) (h : ∀ x, ∃ i, x ∈ F i) (x : X) :
    ∃ v, x ∈ hueCluster q v := by
  obtain ⟨i, hi⟩ := h x
  let p : F i := ⟨x, hi⟩
  exact ⟨⟨i, (q i).proj p⟩, (mem_cluster_iff p).mpr rfl⟩

/-- At an individual point, a hue determines at most one cluster. -/
theorem hueCluster_hue_inj (q : (i : H) → DiscreteQuotient (F i)) {x : X} {v w : Σ i, q i}
    (hv : x ∈ hueCluster q v) (hw : x ∈ hueCluster q w) (e : v.1 = w.1) : v = w := by
  obtain ⟨i, a⟩ := v; obtain ⟨j, b⟩ := w
  dsimp at e; subst j
  let p : F i := ⟨x, cluster_subset _ _ hv⟩
  have : a = b := ((mem_cluster_iff p).mp hv).symm.trans ((mem_cluster_iff p).mp hw)
  cases this; rfl

theorem tripleLocus_hueCluster (q : (i : H) → DiscreteQuotient (F i)) :
    tripleLocus (hueCluster q) = tripleLocus F := by
  ext x
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
    exact ⟨a.1,b.1,c.1,hueCluster_subset q a ha,hueCluster_subset q b hb,hueCluster_subset q c hc,
      fun h => hab (hueCluster_hue_inj _ ha hb h), fun h => hac (hueCluster_hue_inj _ ha hc h),
      fun h => hbc (hueCluster_hue_inj _ hb hc h)⟩
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
    let v (i : H) (hi : x ∈ F i) : Σ i, q i := ⟨i, (q i).proj ⟨x, hi⟩⟩
    have hv (i) (hi : x ∈ F i) : x ∈ hueCluster q (v i hi) := (mem_cluster_iff ⟨x,hi⟩).mpr rfl
    exact ⟨v a ha, v b hb, v c hc, hv _ _, hv _ _, hv _ _, fun h => hab (congrArg Sigma.fst h),
      fun h => hac (congrArg Sigma.fst h), fun h => hbc (congrArg Sigma.fst h)⟩

/-- Joint output: finite marked hue quotients, and an excision scheme for their labeled vertices.
All sets here are relative to `X`, normally a compact square subtype. -/
structure CoverBlocks (F : H → Set X) (M : Set X) (W : X → Set (H × H)) (d η : ℝ) where
  q : (i : H) → DiscreteQuotient (F i)
  finite : ∀ i, Finite (q i)
  compact : ∀ v, IsCompact (hueCluster q v)
  small : ∀ v, diam (hueCluster q v) < d + η
  marked : ∀ v, ∀ x ∈ M, ∀ y ∈ M, x ∈ hueCluster q v → y ∈ hueCluster q v →
    y ∈ connectedComponentIn (F v.1) x
  exc : Excision (tripleLocus F) (hueCluster q) (pairContact F) (fun x => W x.val) η

/-- Main construction when zero-dimensionality of the triple stratum is supplied directly. -/
theorem prepare_blocks [CompactSpace X] [Finite H] (hF : ∀ i, IsClosed (F i))
    {M : Set X} (hM : M.Finite) {W : X → Set (H × H)} (hW : WeakLocal F W)
    (ht : IsTotallyDisconnected (tripleLocus F)) {d η : ℝ} (hη : 0 < η)
    (hd : ∀ i, ∀ x ∈ F i, diam (connectedComponentIn (F i) x) ≤ d) :
    Nonempty (CoverBlocks F M W d η) := by
  obtain ⟨q, hf, hsm, hm⟩ := exists_hue_quotients F (fun i => (hF i).isCompact) M hM hη hd
  have (i : H) : Finite (q i) := hf i
  have hc (v : Σ i, q i) : IsCompact (hueCluster q v) := cluster_compact (hF _).isCompact _ _
  obtain ⟨s⟩ := exists_excision (isClosed_tripleLocus hF).isCompact ht (fun v => (hc v).isClosed)
    (P := pairContact F) (fun e => (hF e.1).inter (hF e.2))
    (W := fun x => W x.val) (fun x e => hW x x.property e e.property) hη
  exact ⟨⟨q, hf, hc, fun v => hsm v.1 v.2, fun v => hm v.1 v.2, s⟩⟩

/-- Variant not assuming a separate theorem about the triple stratum. -/
theorem prepare_blocks_of_marks [CompactSpace X] [Finite H] (hF : ∀ i, IsClosed (F i))
    {M : Set X} (hM : M.Finite) {W : X → Set (H × H)} (hW : WeakLocal F W)
    (hm : StrongMarked F W M) {d η : ℝ} (hη : 0 < η)
    (hd : ∀ i, ∀ x ∈ F i, diam (connectedComponentIn (F i) x) ≤ d) :
    Nonempty (CoverBlocks F M W d η) :=
  prepare_blocks hF hM hW (triple_td_of_marks hF hM hW hm) hη hd

/-- Labels available somewhere on a set; different labels may come from different points. -/
def hits {I : Type*} (K : I → Set X) (U : Set X) : Set I := {i | (U ∩ K i).Nonempty}

/-- Fine-mesh rules on a cut: at most two *cluster vertices* are available in each exterior
stencil; no designated pair of endpoint hues is available on a frontier stencil. Vertices may
be labeled by **any** incident cluster, with no coherence or special boundary choices. -/
theorem CoverBlocks.stencil_scale [CompactSpace X] [Finite H] {M : Set X} {W : X → Set (H × H)}
    {d η : ℝ} (c : CoverBlocks F M W d η) {A : c.exc.q → Set X} (hA : c.exc.Fits A) :
    ∃ δ > 0, (∀ z ∈ exterior A, (hits (hueCluster c.q) (ball z δ)).ncard ≤ 2) ∧
      ∀ b, ∀ z ∈ frontier (A b), ∀ v ∈ hits (hueCluster c.q) (ball z δ),
        ∀ w ∈ hits (hueCluster c.q) (ball z δ), (v.1,w.1) ∉ W (c.exc.center b).val := by
  have (i : H) : Finite (c.q i) := c.finite i
  obtain ⟨δ, hδ, hext, hfront⟩ := hA.label_scale (fun v => (c.compact v).isClosed)
  have H {x z : X} (hs : ball z δ ⊆ labelOpen (hueCluster c.q) x) (i : Σ i, c.q i)
      (hi : i ∈ hits (hueCluster c.q) (ball z δ)) : x ∈ hueCluster c.q i := by
    obtain ⟨p,hp,hpi⟩ := hi; exact labelOpen_incident (hs hp) hpi
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, hx'⟩ := hext z hz
    apply le_of_not_gt; intro hn
    obtain ⟨a,b,k,ha,hb,hk,hab,hak,hbk⟩ := (two_lt_ncard_iff (Set.toFinite _)).mp hn
    apply disjoint_left.mp hA.exterior_disjoint hx
    rw [← tripleLocus_hueCluster c.q]
    exact ⟨a,b,k,H hx' a ha,H hx' b hb,H hx' k hk,hab,hak,hbk⟩
  · intro b z hz v hv w hw he
    obtain ⟨x, hx, hx'⟩ := hfront b z hz
    exact disjoint_left.mp (hA.frontier_disjoint b (v.1,w.1) he) hx
      ⟨hueCluster_subset _ _ (H hx' v hv), hueCluster_subset _ _ (H hx' w hw)⟩

/-- A concrete pair of grids on a side-`b` square. Coarse regions are disjoint closed unions of
cells. In the fine grid, every cell meeting the exterior offers at most two cluster labels, and
every cell meeting a block frontier offers no weak pair at that block's actual center. The
second grid is an integer-multiple subdivision; `gridCell_refined` is the exact nesting identity. -/
theorem CoverBlocks.square_mesh [Finite H] {o : ℂ} {b d η : ℝ} {G : H → Set (square o b)}
    {M : Set (square o b)} {W : square o b → Set (H × H)} (c : CoverBlocks G M W d η) (hb : 0 < b) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : c.exc.q → Finset (Fin n × Fin n),
      let A := fun v => cellUnion (gridCell o b n) (t v)
      c.exc.Fits A ∧ ∃ m : ℕ, 0 < m ∧
        (∀ k, (gridCell o b (n*m) k ∩ exterior A).Nonempty →
          (hits (hueCluster c.q) (gridCell o b (n*m) k)).ncard ≤ 2) ∧
        ∀ v k, (gridCell o b (n*m) k ∩ frontier (A v)).Nonempty →
          ∀ i ∈ hits (hueCluster c.q) (gridCell o b (n*m) k),
          ∀ j ∈ hits (hueCluster c.q) (gridCell o b (n*m) k), (i.1,j.1) ∉ W (c.exc.center v).val := by
  obtain ⟨n, hn, t, hA⟩ := c.exc.square_grid hb
  obtain ⟨δ, hδ, he, hf⟩ := c.stencil_scale hA
  obtain ⟨m, hm, hmesh⟩ := grid_refinement_scale (o := o) hb hn hδ
  have (i : H) : Finite (c.q i) := c.finite i
  have hsub (k : Fin (n*m) × Fin (n*m)) {z} (hz : z ∈ gridCell o b (n*m) k) :
      hits (hueCluster c.q) (gridCell o b (n*m) k) ⊆ hits (hueCluster c.q) (ball z δ) := by
    rintro i ⟨y, hy, hi⟩
    exact ⟨y, (dist_le_diam_of_mem isBounded_of_compactSpace hy hz).trans_lt (hmesh k), hi⟩
  refine ⟨n, hn, t, hA, m, hm, ?_, ?_⟩
  · rintro k ⟨z, hzk, hz⟩; exact (ncard_le_ncard (hsub k hzk)).trans (he z hz)
  · rintro v k ⟨z, hzk, hz⟩ i hi j hj
    exact hf v z hz i (hsub k hzk hi) j (hsub k hzk hj)

section Restrict
/-- Restriction to the compact domain as a metric subtype. -/
def restrictHue (D : Set X) (F : H → Set X) (i : H) : Set D := Subtype.val ⁻¹' F i

omit [MetricSpace X] in
@[simp] theorem tripleLocus_restrict (D : Set X) (F : H → Set X) :
    tripleLocus (restrictHue D F) = Subtype.val ⁻¹' tripleLocus F := rfl

theorem WeakLocal.restrict {W : X → Set (H × H)} (h : WeakLocal F W) (D : Set X) :
    WeakLocal (restrictHue D F) (fun x => W x.val) := by
  intro x hx e he
  obtain ⟨U,ho,hxU,ht⟩ := h x.val hx e he
  refine ⟨Subtype.val ⁻¹' U, ho.preimage continuous_subtype_val, hxU, ?_⟩
  apply Topology.IsEmbedding.subtypeVal.isTotallyDisconnected
  exact td_subset (show Subtype.val '' _ ⊆ pairContact F e ∩ U from fun z ⟨w, hw, e⟩ => e ▸ hw) ht

/-- Restricting to the square may split an ambient component but cannot increase its diameter.
Use a point-distance bound on the *unrestricted* components (avoids `diam = 0` on unbounded sets). -/
theorem component_diam_restrict (D : Set X) {F₀ : Set X} {d : ℝ}
    (hd : ∀ x ∈ F₀, ∀ y ∈ connectedComponentIn F₀ x, dist x y ≤ d)
    (a : D) (ha : a.val ∈ F₀) : diam (connectedComponentIn (Subtype.val ⁻¹' F₀) a) ≤ d := by
  let A : Set D := Subtype.val ⁻¹' F₀
  apply diam_le_of_forall_dist_le_of_nonempty ⟨a, mem_connectedComponentIn ha⟩
  intro y hy z hz
  have hyA := connectedComponentIn_subset A a hy
  have him : Subtype.val '' A ⊆ F₀ := image_subset_iff.mpr Subset.rfl
  apply hd y.val hyA z.val ((connectedComponentIn_mono y.val him) ?_)
  apply continuous_subtype_val.continuousOn.mapsTo_connectedComponentIn hyA
  rwa [← connectedComponentIn_eq hy]

/-- Direct compact-domain interface, e.g. with `X = ℂ`, `H = Fin 5`, `d = 1`. The marks need
only be finite *on `D`*. Closedness suffices; no use of regular closedness is required here. -/
theorem prepare_on_domain [Finite H] (D : Set X) (hD : IsCompact D) (hF : ∀ i, IsClosed (F i))
    {W : X → Set (H × H)} (hW : WeakLocal F W) {M : Set D} (hM : M.Finite)
    (hm : StrongMarked (restrictHue D F) (fun x => W x.val) M) {d η : ℝ} (hη : 0 < η)
    (hd : ∀ i, ∀ x ∈ F i, ∀ y ∈ connectedComponentIn (F i) x, dist x y ≤ d) :
    Nonempty (CoverBlocks (restrictHue D F) M (fun x => W x.val) d η) := by
  have := isCompact_iff_compactSpace.mp hD
  exact prepare_blocks_of_marks (fun i => (hF i).preimage continuous_subtype_val) hM (hW.restrict D)
    hm hη (fun i => component_diam_restrict D (hd i))

end Restrict
end HNSix.Blocks
