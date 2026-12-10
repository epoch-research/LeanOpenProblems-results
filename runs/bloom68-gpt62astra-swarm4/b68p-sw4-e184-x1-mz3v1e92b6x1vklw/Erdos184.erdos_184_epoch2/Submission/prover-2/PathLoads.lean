import Submission.PathBound

/-!
# A simple-path partition with bounded endpoint loads

The FIFO matching on an even subgraph of the lower/upper lift has at most one charged
transition at each lifted vertex. A cut charges its head, both as the start of the next
path and as the end of the preceding one. Folding identifies just two copies of a vertex.
-/

namespace Erdos184.PathLoads

open SimpleGraph Equiv NestedPaths WindOrient PathBound
open scoped BigOperators Classical

variable {V : Type*}

/-- A single orientation and successor work simultaneously at every star. The filter counts
non-increases (including ties) whose middle vertex is `v`. -/
theorem exists_initial_per_star {K : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : ∀ v, Even (G.degree v)) [LinearOrder K] (rank : V ↪ K) :
    ∃ (O : Orientation G) (σ : Perm O.DirectedEdge), O.IsEulerian ∧
      (∀ e, (σ e).val.fst = e.val.snd) ∧ ∀ v,
        (Finset.univ.filter (fun e : O.DirectedEdge ↦
          e.val.snd = v ∧ rank (σ e).val.snd ≤ rank e.val.fst)).card ≤ 1 := by
  let q (v : V) : Fin (G.degree v / 2) × Fin 2 ≃ Star G v :=
    WindMatch.sortedPairsBy (G.neighborFinset v) (Nat.two_mul_div_two_of_even (he v)).symm rank
  obtain ⟨O, hO⟩ := exists_orientation_respecting G (pairingOfRows G q)
  have hs (v : V) : WindMatch.Splits (q v) (O.Incoming v) := split_rows G hO v
  let M (v : V) : O.InAt v ≃ O.OutAt v := WindMatch.splitFifo _ _ (hs v)
  refine ⟨O, O.successor M, hO.eulerian, O.successor_fst M, fun v ↦ ?_⟩
  rw [Finset.card_filter, O.sum_successor M
    (fun a x b ↦ if x = v ∧ rank b ≤ rank a then 1 else 0 : V → V → V → ℕ)]
  rw [Finset.sum_eq_single v]
  · simpa only [true_and, eq_self] using
      WindMatch.sum_nonincrease_sortedPairsBy_le_one (G.neighborFinset v) _ rank _ (hs v)
  · intro x _ hx; simp [hx]
  · simp

/-- Length of a directed lift edge measured *after* projection to the actual graph. -/
abbrev foldedLength {H : SimpleGraph (Bool × V)} (r : V → ℕ) (O : Orientation H) :=
  edgeLength r (fun e : O.DirectedEdge ↦ e.val.fst.2) (fun e ↦ e.val.snd.2)

/-- Each projected length non-decrease is charged to the lifted head of its label. This
map on cuts is injective, since each star admits at most one non-increasing turn. -/
theorem exists_fold_successor [Fintype V] (G : SimpleGraph V) (r : V ↪ ℕ) {N : ℕ}
    (hr : ∀ v, r v < N) (H : SimpleGraph (Bool × V)) (hle : H ≤ Lift G r)
    (he : ∀ v, Even (H.degree v)) :
    ∃ (O : Orientation H) (σ : Perm O.DirectedEdge),
      (∀ e, (σ e).val.fst = e.val.snd) ∧
        Function.Injective (fun i : ↥(bad (foldedLength r O) σ) ↦ i.val.val.snd) := by
  let kr := doubledRank r N hr
  obtain ⟨O, σ, -, hσ, hstar⟩ := exists_initial_per_star H he kr
  have ha (e : O.DirectedEdge) : (Lift G r).Adj e.val.fst e.val.snd := hle e.val.adj
  have hb (i : ↥(bad (foldedLength r O) σ)) : kr (σ i).val.snd ≤ kr i.val.val.fst := by
    apply bad_of_adj hr (ha i.val) (hσ i.val ▸ ha (σ i))
    simpa only [foldedLength, edgeLength, hσ] using mem_bad.mp i.property
  refine ⟨O, σ, hσ, fun i j hij ↦ Subtype.ext ?_⟩
  apply Finset.card_le_one.mp (hstar i.val.val.snd)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_self]; exact hb i
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hij.symm, hb j⟩

/-- An injective lift of an endpoint assignment leaves just the Boolean role to distinguish
indices in each actual-vertex fiber. -/
private theorem fiber_le_two {I : Type*} [Fintype I] (key : I → Bool × V)
    (hk : Function.Injective key) (point : I → V) (hpoint : ∀ i, point i = (key i).2) (u : V) :
    {i | point i = u}.ncard ≤ 2 := by
  let S := {i | point i = u}
  let role (i : S) := (key i.val).1
  have hinj : Function.Injective role := by
    intro i j h
    exact Subtype.ext (hk (Prod.ext h <| (hpoint i.val).symm.trans <|
      i.property.trans (j.property.symm.trans (hpoint j.val))))
  simpa only [Set.fintypeCard_eq_ncard, Fintype.card_bool] using
    Fintype.card_le_of_injective role hinj

section Cuts

variable {E : Type*} [Fintype E] {G : SimpleGraph V} (tail head : E → V) (σ : Perm E)
local notation "edge" => (fun e ↦ s(tail e, head e))

/-- Recover the terminal cut from the specification of a run path. No choice of how the
path was constructed is required: at its end `z` there is only one incident path edge. -/
theorem terminal_cut_of_run (len : E → ℕ) (hσ : ∀ e, tail (σ e) = head e)
    (hinj : Function.Injective edge) (a : E) {x z : V} (p : G.Path x z)
    (hstart : x = tail a) (hpos : 0 < p.val.length)
    (hset : p.val.edgeSet = runEdges edge len σ a) :
    ∃ j : ↥(bad len σ), Follows len σ a j ∧ z = head j := by
  have hn := Walk.not_nil_iff_lt_length.mpr hpos
  have hlast : s(p.val.penultimate, z) ∈ runEdges edge len σ a := by
    rw [← hset]; exact p.val.mk_penultimate_end_mem_edges hn
  obtain ⟨j, hj, hedge⟩ := hlast
  change Follows len σ a j at hj
  -- `j` is the only label of this run incident to `z`.
  have onlyLast (f : E) (hf : Follows len σ a f) (hz : z ∈ edge f) : f = j := by
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hz
    have hm : edge f ∈ p.val.edgeSet := hset ▸ ⟨f, hf, rfl⟩
    rw [hw] at hm
    apply hinj
    rw [hw, p.property.eq_penultimate_of_mem_edges hm, hedge]
    exact Sym2.eq_swap
  have hinc : z ∈ edge j := hedge ▸ Sym2.mem_mk_right _ _
  have hend : z = head j := by
    rcases Sym2.mem_iff.mp hinc with ht | hh
    · -- If `j` pointed away from `z`, it would have to be the first edge, or its
      -- uncut predecessor would be another path edge at `z`. Neither is possible.
      exfalso
      obtain heq | ⟨f, hf, hs, hlt⟩ := Relation.ReflTransGen.cases_tail hj
      · exact hn (p.property.nil_iff_eq.mpr <| hstart.trans <| (congrArg tail heq.symm).trans ht.symm)
      · have hfend : z = head f := ht.trans ((congrArg tail hs.symm).trans (hσ f))
        have hfj := onlyLast f hf (Sym2.mem_iff.mpr (Or.inr hfend))
        exact hlt.ne (congrArg len hfj.symm)
    · exact hh
  refine ⟨⟨j, mem_bad.mpr (le_of_not_gt ?_)⟩, hj, hend⟩
  intro hlt
  -- An uncut successor would likewise give another incident edge.
  have heq := onlyLast (σ j) (hj.tail ⟨rfl, hlt⟩)
    (Sym2.mem_iff.mpr (Or.inl (hend.trans (hσ j).symm)))
  exact hlt.ne (congrArg len heq)

variable (rank : V → ℕ)
local notation "len" => edgeLength rank tail head

/-- The cut-indexed paths of `NestedPaths.exists_cut_paths`, with their actual endpoints.
`last` permutes the cuts: path `i` goes from `head i` to `head (last i)`. -/
theorem exists_cut_paths_with_ends (hadj : ∀ e, G.Adj (tail e) (head e))
    (hσ : ∀ e, tail (σ e) = head e)
    (hturn : ∀ e, Extremum (rank (tail e)) (rank (head e)) (rank (head (σ e))))
    (hinj : Function.Injective edge) :
    ∃ (p : ↥(bad len σ) → PackedPath G) (last : Perm ↥(bad len σ)),
      IsPathPartition (Set.range edge) p ∧ ∀ i,
        (p i).1 = head i ∧ (p i).2.1 = head (last i) ∧ Follows len σ (σ i) (last i) ∧
        (p i).2.2.val.edgeSet = runEdges edge len σ (σ i) := by
  obtain ⟨p, hspec, hp⟩ := exists_cut_paths G tail head rank σ hadj hσ hturn hinj
  choose last hfollow hend using fun i : ↥(bad len σ) ↦
    terminal_cut_of_run tail head σ len hσ hinj (σ i) (p i).2.2 (hspec i).1 (hp.1 i) (hspec i).2
  have hl : Function.Injective last := by
    intro i j h
    apply (existsUnique_start len σ (last j)).unique _ (hfollow j)
    rw [← h]; exact hfollow i
  exact ⟨p, Equiv.ofBijective last hl.bijective_of_finite, hp,
    fun i ↦ ⟨(hspec i).1.trans (hσ i), hend i, hfollow i, (hspec i).2⟩⟩

end Cuts

/-- Number of path indices starting at `u`. -/
noncomputable def startLoad {I : Type*} {G : SimpleGraph V} (p : I → PackedPath G) (u : V) : ℕ :=
  {i | (p i).1 = u}.ncard

/-- Number of path indices ending at `u`. -/
noncomputable def endLoad {I : Type*} {G : SimpleGraph V} (p : I → PackedPath G) (u : V) : ℕ :=
  {i | (p i).2.1 = u}.ncard

theorem startLoad_eq_card_filter {I : Type*} [Fintype I] [DecidableEq V] {G : SimpleGraph V}
    (p : I → PackedPath G) (u : V) :
    startLoad p u = (Finset.univ.filter (fun i ↦ (p i).1 = u)).card := by
  rw [startLoad, ← Finset.coe_filter_univ, Set.ncard_coe_finset]

theorem endLoad_eq_card_filter {I : Type*} [Fintype I] [DecidableEq V] {G : SimpleGraph V}
    (p : I → PackedPath G) (u : V) :
    endLoad p u = (Finset.univ.filter (fun i ↦ (p i).2.1 = u)).card := by
  rw [endLoad, ← Finset.coe_filter_univ, Set.ncard_coe_finset]

/-- Bounded loads for the folded edges of *any* even subgraph of the lower/upper lift. -/
theorem even_fold_paths_bounded [Fintype V] (G : SimpleGraph V) (r : V ↪ ℕ) {N : ℕ}
    (hr : ∀ v, r v < N) (H : SimpleGraph (Bool × V)) (hle : H ≤ Lift G r)
    (he : ∀ v, Even (H.degree v)) :
    ∃ k ≤ 2 * Fintype.card V, ∃ p : Fin k → PackedPath G,
      IsPathPartition (foldEdge '' H.edgeSet) p ∧ ∀ u,
        startLoad p u ≤ 2 ∧ endLoad p u ≤ 2 ∧ startLoad p u + endLoad p u ≤ 4 := by
  obtain ⟨O, σ, hσ, hstar⟩ := exists_fold_successor G r hr H hle he
  let tail (e : O.DirectedEdge) := e.val.fst.2
  let head (e : O.DirectedEdge) := e.val.snd.2
  let B := bad (foldedLength r O) σ
  let star (i : ↥B) := i.val.val.snd
  have hk : B.card ≤ 2 * Fintype.card V := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] using
      Fintype.card_le_of_injective star hstar
  have ha (e : O.DirectedEdge) : (Lift G r).Adj e.val.fst e.val.snd := hle e.val.adj
  have hn (e : O.DirectedEdge) : (Lift G r).Adj e.val.snd (σ e).val.snd := hσ e ▸ ha (σ e)
  have hinj : Function.Injective (fun e ↦ s(tail e, head e)) := by
    intro a b h
    exact O.edge_injective (fold_injOn G r (edgeSet_mono hle a.val.edge_mem)
      (edgeSet_mono hle b.val.edge_mem) h)
  obtain ⟨p, last, hp, hends⟩ := exists_cut_paths_with_ends tail head σ r
    (fun e ↦ (ha e).1) (fun e ↦ congrArg Prod.snd (hσ e))
    (fun e ↦ turn_of_adj (ha e) (hn e)) hinj
  have hcover : Set.range (fun e ↦ s(tail e, head e)) = foldEdge '' H.edgeSet := by
    ext x; constructor
    · rintro ⟨e, rfl⟩; exact ⟨e.val.edge, e.val.edge_mem, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨q, hq⟩ := O.edgeEquiv.surjective ⟨e, he⟩
      exact ⟨q, congrArg (fun z : H.edgeSet ↦ foldEdge z.val) hq⟩
  let ix := B.equivFin.symm
  let P (i : Fin B.card) := p (ix i)
  refine ⟨B.card, hk, P, hcover ▸ hp.reindex ix, fun u ↦ ?_⟩
  have hs : startLoad P u ≤ 2 := fiber_le_two (fun i ↦ star (ix i)) (hstar.comp ix.injective)
    (fun i ↦ (P i).1) (fun i ↦ (hends (ix i)).1) u
  have ht : endLoad P u ≤ 2 := fiber_le_two (fun i ↦ star (last (ix i)))
    (hstar.comp (last.injective.comp ix.injective)) (fun i ↦ (P i).2.1)
    (fun i ↦ (hends (ix i)).2.1) u
  exact ⟨hs, ht, by omega⟩

/-- The number of paths with either endpoint at `u` is bounded by the sum of the two loads. -/
theorem endpoint_ncard_le {I : Type*} {G : SimpleGraph V} (p : I → PackedPath G) (u : V) :
    {i | (p i).1 = u ∨ (p i).2.1 = u}.ncard ≤ startLoad p u + endLoad p u :=
  Set.ncard_union_le {i | (p i).1 = u} {i | (p i).2.1 = u}

/-- Discard at most `2 n` edges. The rest partition into at most `2 n` nonempty simple
paths with at most two starts and two ends at each actual vertex, hence at most four
endpoints there. The discarded edges are the fold image of the unused lift forest. -/
theorem path_partition [Fintype V] (G : SimpleGraph V) :
    ∃ F : Set (Sym2 V), F ⊆ G.edgeSet ∧ F.ncard ≤ 2 * Fintype.card V ∧
      ∃ k ≤ 2 * Fintype.card V, ∃ p : Fin k → PackedPath G,
        IsPathPartition (G.edgeSet \ F) p ∧ ∀ u,
          startLoad p u ≤ 2 ∧ endLoad p u ≤ 2 ∧ startLoad p u + endLoad p u ≤ 4 := by
  let r : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  let L := Lift G r
  obtain ⟨H, hh, -, hf⟩ := Erdos184Preparation.exists_maximal_even_with_forest L
  have hle := hh.1.1
  obtain ⟨k, hk, p, hp, hload⟩ := even_fold_paths_bounded G r
    (fun v ↦ ((Fintype.equivFin V) v).isLt) H hle hh.1.2
  let S := foldEdge '' H.edgeSet
  let F := foldEdge '' (L \ H).edgeSet
  have hS : S ⊆ G.edgeSet := image_fold G r ▸ Set.image_mono (edgeSet_mono hle)
  have hF : F = G.edgeSet \ S := by
    dsimp only [F, S]
    rw [edgeSet_sdiff, (fold_injOn G r).image_sdiff,
      Set.inter_eq_right.mpr (edgeSet_mono hle), image_fold]
  refine ⟨F, hF ▸ Set.sdiff_subset, ?_, k, hk, p, ?_, hload⟩
  · calc F.ncard ≤ (L \ H).edgeSet.ncard := Set.ncard_image_le
         _ ≤ _ := by simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_prod,
           Fintype.card_bool] using hf
  · rwa [hF, sdiff_sdiff_eq_self hS]

/-- Version not requiring a chosen enumeration of the finite vertex type. -/
theorem path_partition_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ F : Set (Sym2 V), F ⊆ G.edgeSet ∧ F.ncard ≤ 2 * Nat.card V ∧
      ∃ k ≤ 2 * Nat.card V, ∃ p : Fin k → PackedPath G,
        IsPathPartition (G.edgeSet \ F) p ∧ ∀ u,
          startLoad p u ≤ 2 ∧ endLoad p u ≤ 2 ∧ startLoad p u + endLoad p u ≤ 4 := by
  let := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using path_partition G

end Erdos184.PathLoads

namespace Erdos184.PathBound

/-- `PathLoads.path_partition`, exposed alongside the ordinary full-edge path bound. -/
alias ordinary_bounded_load := PathLoads.path_partition

end Erdos184.PathBound
