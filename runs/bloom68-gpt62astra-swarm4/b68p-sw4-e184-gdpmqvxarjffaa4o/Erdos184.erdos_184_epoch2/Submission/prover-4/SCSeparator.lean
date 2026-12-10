import Submission.SCSeparatorChunk

/-! # Weighted localization for bounded circumference

`weighted_partition` partitions the edges and bounds the *total* size of the supports,
not just their maximum marked size. The overhead is at most one short boundary per
`q` marked vertices. Every cycle and edge used in the cost inequality is accounted
for by the abstract disjoint-union inequality of `EGBase`.
-/

namespace EG.SC

variable {V : Type*} [DecidableEq V]

/-- An indexed list of edge parts with vertex supports. Empty parts are allowed.
The marked set of a part `z` is exactly `z.2 ∩ Y`. -/
structure WeightedPartition (E : Finset (Sym2 V)) (X Y : Finset V) (L q : ℕ)
    (P : List (Finset (Sym2 V) × Finset V)) : Prop where
  part : ∀ z ∈ P, z.1 ⊆ E ∧ verts z.1 ⊆ z.2 ∧ z.2 ⊆ X ∧ (z.2 ∩ Y).card ≤ 2*q+(L+1)
  separate : P.Pairwise (fun a b ↦ Disjoint a.1 b.1)
  union_eq : P.foldr (fun z F ↦ z.1 ∪ F) ∅ = E
  cost_le : cost E ≤ (P.map fun z ↦ cost z.1).sum
  total_order : (P.map fun z ↦ z.2.card).sum ≤ X.card + (L+1)*((X ∩ Y).card / q)
  total_marked : (P.map fun z ↦ (z.2 ∩ Y).card).sum ≤ (X ∩ Y).card + (L+1)*((X ∩ Y).card / q)
  length_le : P.length ≤ (X ∩ Y).card / q + 1

private theorem vertex_of_mem_edge {E : Finset (Sym2 V)} {e : Sym2 V} {v : V}
    (he : e ∈ E) (hv : v ∈ e) : v ∈ verts E :=
  Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hv⟩

/-- Give every edge touching the peeled set to that set, even when only one of
its ends is peeled. The remaining graph needs no copies of boundary vertices. -/
private theorem split_touch (E : Finset (Sym2 V)) (X S : Finset V) (hX : verts E ⊆ X) :
    ∃ F ⊆ E, verts F ⊆ S ∪ outerBoundary E X S ∧ verts (E \ F) ⊆ X \ S := by
  classical
  let F := E.filter (fun e ↦ ∃ a ∈ S, a ∈ e)
  refine ⟨F, Finset.filter_subset _ _, ?_, ?_⟩
  · intro v hv
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨heE,a,ha,hae⟩ := Finset.mem_filter.mp he
    by_cases hvS : v ∈ S
    · exact Finset.mem_union_left _ hvS
    apply Finset.mem_union_right _ ∘ mem_outerBoundary.mpr
    refine ⟨hX (vertex_of_mem_edge heE (Sym2.mem_toFinset.mp hve)), hvS, a, ha, ?_⟩
    obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hve) with rfl|rfl
    · contradiction
    · exact heE
  · intro v hv
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨heE,heF⟩ := Finset.mem_sdiff.mp he
    have hve' := Sym2.mem_toFinset.mp hve
    exact Finset.mem_sdiff.mpr ⟨hX (vertex_of_mem_edge heE hve'),
      fun hvS ↦ heF (Finset.mem_filter.mpr ⟨heE,v,hvS,hve'⟩)⟩

/-- Partition into pieces with at most `2*q+(L+1)` marked vertices each, duplicating
at most `(L+1) * floor(|X ∩ Y| / q)` vertices in total. Neither connectedness nor an
assumption that `Y` covers the graph is needed. -/
theorem weighted_partition (E : Finset (Sym2 V)) (X Y : Finset V) (L q : ℕ)
    (hX : verts E ⊆ X) (hq : 0 < q)
    (hcirc : ∀ l : List V, l.Nodup → 3 ≤ l.length → cycEdges l ⊆ E → l.length ≤ L) :
    ∃ P : List (Finset (Sym2 V) × Finset V), WeightedPartition E X Y L q P := by
  classical
  induction X using Finset.strongInductionOn generalizing E with
  | _ X ih =>
    by_cases hsmall : (X ∩ Y).card ≤ 2*q
    · refine ⟨[(E,X)], ?_⟩
      constructor
      · intro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨Finset.Subset.rfl,hX,Finset.Subset.rfl,by dsimp; omega⟩
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
    obtain ⟨S,hSX,hqS,h2S,hB⟩ := weighted_chunk E X Y L q hq (by omega) hcirc
    let B := outerBoundary E X S
    let Z := S ∪ B
    have hne : S.Nonempty := (Finset.card_pos.mp (hq.trans_le hqS)).mono Finset.inter_subset_left
    have hZX : Z ⊆ X := Finset.union_subset hSX (fun _ hz ↦ (mem_outerBoundary.mp hz).1)
    have hZ : Z.card ≤ S.card + (L+1) :=
      (Finset.card_union_le S B).trans (Nat.add_le_add_left hB _)
    have hZY : (Z ∩ Y).card ≤ (S ∩ Y).card + (L+1) := by
      rw [show Z ∩ Y = (S ∩ Y) ∪ (B ∩ Y) by exact Finset.union_inter_distrib_right ..]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((Finset.card_le_card (Finset.inter_subset_left : B ∩ Y ⊆ B)).trans hB) _)
    obtain ⟨F,hFE,hFZ,hrest⟩ := split_touch E X S hX
    let G := E \ F
    have hGE : G ⊆ E := Finset.sdiff_subset
    have hd : Disjoint F G := Finset.disjoint_sdiff
    have hu : F ∪ G = E := Finset.union_sdiff_of_subset hFE
    obtain ⟨P,hP⟩ := ih (X \ S) (Finset.sdiff_ssubset hSX hne) G hrest
      (fun l hn hl he ↦ hcirc l hn hl (he.trans hGE))
    have hsplit := card_marked_split Y hSX
    have hnext : ((X \ S) ∩ Y).card / q + 1 ≤ (X ∩ Y).card / q := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      rw [Nat.add_one_mul]
      exact (Nat.add_le_add (Nat.div_mul_le_self _ _) hqS).trans_eq hsplit
    have hpay := Nat.mul_le_mul_left (L+1) hnext
    rw [Nat.mul_add, Nat.mul_one] at hpay
    refine ⟨(F,Z) :: P, ?_⟩
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨hFE,hFZ,hZX,by dsimp; omega⟩
      · obtain ⟨he,hv,hX',hw⟩ := hP.part z hz
        exact ⟨he.trans hGE,hv,hX'.trans Finset.sdiff_subset,hw⟩
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ hd.mono_right (hP.part z hz).1,hP.separate⟩
    · simpa only [List.foldr_cons,hP.union_eq] using hu
    · calc
        cost E = cost (F ∪ G) := congrArg cost hu.symm
        _ ≤ cost F + cost G := cost_union_le hd
        _ ≤ _ := Nat.add_le_add_left hP.cost_le _
    · change Z.card + (P.map fun z ↦ z.2.card).sum ≤ _
      have := hP.total_order
      have := Finset.card_sdiff_add_card_eq_card hSX
      omega
    · change (Z ∩ Y).card + (P.map fun z ↦ (z.2 ∩ Y).card).sum ≤ _
      have := hP.total_marked
      omega
    · simp only [List.length_cons]
      have := hP.length_le
      omega

/-- A global vertex cover restricts to the stated local marked set, with no
need to take the full global cover as the support of a piece. -/
theorem WeightedPartition.local_cover {E : Finset (Sym2 V)} {X Y : Finset V} {L q : ℕ}
    {P : List (Finset (Sym2 V) × Finset V)} (h : WeightedPartition E X Y L q P)
    (hcov : ∀ e ∈ E, ∃ y ∈ Y, y ∈ e) {z} (hz : z ∈ P) :
    ∀ e ∈ z.1, ∃ y ∈ z.2 ∩ Y, y ∈ e := by
  intro e he
  obtain ⟨hsub,hsupp,_⟩ := h.part z hz
  obtain ⟨y,hy,hye⟩ := hcov e (hsub he)
  exact ⟨y,Finset.mem_inter.mpr ⟨hsupp (vertex_of_mem_edge he hye),hy⟩,hye⟩

/-- Constant-factor form for `q ≥ L+1`, suitable for exponent iteration. -/
theorem WeightedPartition.linear_bounds {E : Finset (Sym2 V)} {X Y : Finset V} {L q : ℕ}
    {P : List (Finset (Sym2 V) × Finset V)} (h : WeightedPartition E X Y L q P) (hq : L+1 ≤ q) :
    (P.map fun z ↦ z.2.card).sum ≤ 2*X.card ∧
    (P.map fun z ↦ (z.2 ∩ Y).card).sum ≤ 2*(X ∩ Y).card ∧
    ∀ z ∈ P, (z.2 ∩ Y).card ≤ 3*q := by
  have hdup := (Nat.mul_le_mul_right ((X ∩ Y).card / q) hq).trans (Nat.mul_div_le _ _)
  have ht := Finset.card_le_card (Finset.inter_subset_left : X ∩ Y ⊆ X)
  refine ⟨?_,?_,?_⟩
  · have := h.total_order; omega
  · have := h.total_marked; omega
  · intro z hz
    have := (h.part z hz).2.2.2
    omega

private theorem sum_local_budget (P : List (Finset (Sym2 V) × Finset V)) (Y : Finset V) (a b : ℝ)
    (h : ∀ z ∈ P, (cost z.1 : ℝ) ≤ a * z.2.card + b * (z.2 ∩ Y).card) :
    (((P.map fun z ↦ cost z.1).sum : ℕ) : ℝ) ≤
      a * (((P.map fun z ↦ z.2.card).sum : ℕ) : ℝ) +
      b * (((P.map fun z ↦ (z.2 ∩ Y).card).sum : ℕ) : ℝ) := by
  induction P with
  | nil => simp
  | cons z P ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp h
    have h' := add_le_add hz (ih ht)
    simpa only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add,add_add_add_comm] using h'

/-- Factor a real-valued local linear budget through the partition. For a power
estimate on marked counts, the coefficient `b` can include a power of `3*q`.
The hypotheses of the local estimate refer only to subgraphs on small marked sets. -/
theorem weighted_factor (E : Finset (Sym2 V)) (X Y : Finset V) (L q : ℕ) (a b : ℝ)
    (hX : verts E ⊆ X) (hq : L+1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcirc : ∀ l : List V, l.Nodup → 3 ≤ l.length → cycEdges l ⊆ E → l.length ≤ L)
    (hlocal : ∀ F ⊆ E, ∀ Z ⊆ X, verts F ⊆ Z → (Z ∩ Y).card ≤ 3*q →
      (cost F : ℝ) ≤ a * Z.card + b * (Z ∩ Y).card) :
    (cost E : ℝ) ≤ 2*a*X.card + 2*b*(X ∩ Y).card := by
  obtain ⟨P,hP⟩ := weighted_partition E X Y L q hX (by omega) hcirc
  obtain ⟨hord,hmarked,hmax⟩ := hP.linear_bounds hq
  have hc : (cost E : ℝ) ≤ (((P.map fun z ↦ cost z.1).sum : ℕ) : ℝ) := by exact_mod_cast hP.cost_le
  have hn : (((P.map fun z ↦ z.2.card).sum : ℕ) : ℝ) ≤ 2*(X.card : ℝ) := by exact_mod_cast hord
  have ht : (((P.map fun z ↦ (z.2 ∩ Y).card).sum : ℕ) : ℝ) ≤ 2*((X ∩ Y).card : ℝ) := by
    exact_mod_cast hmarked
  apply hc.trans ((sum_local_budget P Y a b ?_).trans ?_)
  · intro z hz
    obtain ⟨he,hv,hzX,_⟩ := hP.part z hz
    exact hlocal z.1 he z.2 hzX hv (hmax z hz)
  · calc
      _ ≤ a*(2*X.card) + b*(2*(X ∩ Y).card) :=
        add_le_add (mul_le_mul_of_nonneg_left hn ha) (mul_le_mul_of_nonneg_left ht hb)
      _ = _ := by ring

end EG.SC
