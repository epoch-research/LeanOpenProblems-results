import Submission.RichDefs
import Submission.RichSamples

/-!
# Sampling and preserving cut-dense clusters

`EG.Rich.clusterTests` assembles the local routers of a finite partition into one
family to sample. No sampling rate or numerical exponents are fixed.

`EG.CutDense.of_lostDegree` bounds density loss by charging missing edges to
the smaller shore. `EG.CutDense.deleteEdges` and `EG.CutDense.half_of_edgeDegree`
specialize it to used-edge budgets. The vertex type need not be finite.
-/

namespace EG
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

namespace Rich

/-- Consequences of hitting the cluster tests. Vertices have many neighbors in the
sample in their own part. Routes have internal vertices in the sampled part, and
only the endpoints are exempt from vertex deletions. -/
structure ClusterHits (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (B : Finset V) (d : ℝ) (h : ℕ) : Prop where
  degree : ∀ x ∈ S, h ≤ degreeOn G (P.part x ∩ B) x
  route : ∀ C ∈ P.parts, ∀ (E : Finset (Sym2 V)) (Z : Finset V) (D : ℕ),
    (∀ v ∈ C, RouteBatch.edgeDegree E v ≤ D) → Z.card + 2 * D < h →
    ∀ x ∈ C, ∀ y ∈ C, HasPoolPath G (fromEdgeSet (E : Set (Sym2 V))) (C ∩ B) Z d x y

variable {G : SimpleGraph V} [DecidableRel G.Adj] {S B : Finset V} {P : Finpartition S}
    {d : ℝ} {h : ℕ}

/-- Exact maximum degree version; only vertices in the current part matter. -/
theorem ClusterHits.route_of_sup (hits : ClusterHits G P B d h) (C : Finset V) (hC : C ∈ P.parts)
    (E : Finset (Sym2 V)) (Z : Finset V) (hroom : Z.card + 2 * C.sup (RouteBatch.edgeDegree E) < h) :
    ∀ x ∈ C, ∀ y ∈ C, HasPoolPath G (fromEdgeSet (E : Set (Sym2 V))) (C ∩ B) Z d x y :=
  hits.route C hC E Z _ (fun _ hv ↦ Finset.le_sup hv) hroom

/-- The literal local hypothesis of `EG.Rich.oracle_of_clusters`. The cardinality
of the edge set is unrestricted for the local router. -/
theorem ClusterHits.for_oracle (hits : ClusterHits G P B d h) {M z0 d0 : ℕ}
    (hroom : z0 + 2 * d0 < h) :
    ∀ C ∈ P.parts, ∀ (E : Finset (Sym2 V)) (Z : Finset V),
      E.card ≤ M → Z.card ≤ z0 → (∀ v, RouteBatch.edgeDegree E v ≤ d0) →
      ∀ x ∈ C ∩ B, ∀ y ∈ C ∩ B,
        HasPoolPath G (fromEdgeSet (E : Set (Sym2 V))) (C ∩ B) Z d x y := by
  intro C hC E Z _ hZ hdeg x hx y hy
  exact hits.route C hC E Z d0 (fun v _ ↦ hdeg v) ((Nat.add_le_add_right hZ _).trans_lt hroom)
    x (mem_inter.mp hx).1 y (mem_inter.mp hy).1

/-- One family works simultaneously for all samples, thresholds, deletions and
terminal pairs. Charging `2 * |C|²` per part gives at most `2 * |S|²` tests. -/
theorem clusterTests (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (P : Finpartition S)
    {d u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hu : 2 ≤ u)
    (hdense : ∀ C ∈ P.parts, CutDense G C d) (hsize : ∀ C ∈ P.parts, u ≤ C.card) :
    ∃ Fs : Finset (Finset V), Fs.card ≤ 2 * S.card ^ 2 ∧
      (∀ F ∈ Fs, F ⊆ S ∧ d ^ 2 * u / 4 ≤ F.card) ∧
      (∀ x ∈ S, (P.part x).filter (G.Adj x) ∈ Fs) ∧
      ∀ (B : Finset V) (h : ℕ), (∀ F ∈ Fs, h ≤ (F ∩ B).card) → ClusterHits G P B d h := by
  classical
  have htwo (C : Finset V) (hC : C ∈ P.parts) : 2 ≤ C.card := by
    exact_mod_cast hu.trans (hsize C hC)
  choose! tests hnum hgood hneigh hroute using fun C (hC : C ∈ P.parts) ↦
    poolRouter G C d (hdense C hC) hd hd1 (htwo C hC)
  let Fs := P.parts.biUnion tests
  have incl {C : Finset V} (hC : C ∈ P.parts) : tests C ⊆ Fs := subset_biUnion_of_mem tests hC
  have hn (x : V) (hx : x ∈ S) : (P.part x).filter (G.Adj x) ∈ Fs :=
    incl (P.part_mem.mpr hx) (hneigh _ (P.part_mem.mpr hx) x (P.mem_part hx))
  refine ⟨Fs, ?_, ?_, hn, ?_⟩
  · calc
      Fs.card ≤ ∑ C ∈ P.parts, (tests C).card := card_biUnion_le
      _ ≤ ∑ C ∈ P.parts, 2 * S.card * C.card := by
        refine sum_le_sum fun C hC ↦ (hnum C hC).trans ?_
        have hc := card_le_card (P.subset hC)
        simpa only [sq, mul_assoc] using Nat.mul_le_mul_right C.card (Nat.mul_le_mul_left 2 hc)
      _ = 2 * S.card ^ 2 := by rw [← mul_sum, P.sum_card_parts]; ring
  · intro F hF
    obtain ⟨C, hC, hFC⟩ := mem_biUnion.mp hF
    obtain ⟨hs, hg⟩ := hgood C hC F hFC
    refine ⟨hs.trans (P.subset hC), le_trans ?_ hg⟩
    gcongr
    exact hsize C hC
  · intro B h hit
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simpa only [degreeOn, filter_inter] using hit _ (hn x hx)
    · intro C hC E Z D hdeg hroom
      have hslice (F : Finset V) (hF : F ∈ tests C) : h ≤ (F ∩ (C ∩ B)).card := by
        rw [← inter_assoc, inter_eq_left.mpr (hgood C hC F hF).1]
        exact hit F (incl hC hF)
      exact hroute C hC (C ∩ B) inter_subset_left h hslice Z (fromEdgeSet (E : Set (Sym2 V))) D
        (fun v hv ↦ (RouteBatch.degreeOn_fromEdgeSet_le E C v).trans (hdeg v hv)) hroom

end Rich

section Density

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {A B C : Finset V} {d d' : ℝ} {k : ℕ}

omit [DecidableEq V] in
/-- Swapping the shores preserves the ordered cut count of an undirected graph. -/
theorem cut_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cut G A B = cut G B A := by
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) A B

/-- A weaker density threshold holds on the same set. -/
theorem CutDense.mono (hdense : CutDense G C d) (hle : d' ≤ d) : CutDense G C d' := by
  intro A hA
  refine le_trans ?_ (hdense A hA)
  gcongr

/-- Adding edges **on the cluster** preserves its cut density; no inclusion of
ambient graphs is needed. -/
theorem CutDense.mono_on (hdense : CutDense G C d)
    (hkeep : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → H.Adj x y) : CutDense H C d := by
  intro A hA
  refine (hdense A hA).trans (Nat.cast_le.mpr (card_le_card ?_))
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy, hadj⟩ := Rel.mk_mem_interedges_iff.mp hxy
  exact Rel.mk_mem_interedges_iff.mpr ⟨hx, hy, hkeep x (hA hx) y (sdiff_subset hy) hadj⟩

theorem CutDense.mono_graph (hdense : CutDense G C d) (hGH : G ≤ H) : CutDense H C d :=
  hdense.mono_on fun _ _ _ _ h ↦ hGH h

/-- Replacing the ambient graph by another representation with the same edges on
`C` leaves `CutDense` unchanged. -/
theorem cutDense_congr_on (hadj : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔ H.Adj x y) :
    CutDense G C d ↔ CutDense H C d :=
  ⟨fun h ↦ h.mono_on fun x hx y hy ↦ (hadj x hx y hy).mp,
   fun h ↦ h.mono_on fun x hx y hy ↦ (hadj x hx y hy).mpr⟩

/-- In particular the residual graph can be specified by adjacency rather than
constructed with `deleteEdges`. -/
theorem cutDense_deleteEdges_iff (U : Finset (Sym2 V))
    (hadj : ∀ x ∈ C, ∀ y ∈ C, H.Adj x y ↔ G.Adj x y ∧ s(x,y) ∉ U) :
    CutDense (G.deleteEdges (U : Set (Sym2 V))) C d ↔ CutDense H C d :=
  cutDense_congr_on fun x hx y hy ↦ deleteEdges_adj.trans (hadj x hx y hy).symm

/-- Charge each lost edge of an ordered cut to the smaller shore. `G \ H`
counts actual losses, so edges added by `H` do not mask any missing neighbors. -/
theorem cut_le_add_min_of_lostDegree (hA : A ⊆ C) (hB : B ⊆ C)
    (hlost : ∀ v ∈ C, degreeOn (G \ H) C v ≤ k) :
    cut G A B ≤ cut H A B + min A.card B.card * k := by
  have charge (A B : Finset V) (hA : A ⊆ C) (hB : B ⊆ C) :
      cut G A B ≤ cut H A B + A.card * k := by
    rw [cut_eq_sum_degreeOn, cut_eq_sum_degreeOn]
    calc
      _ ≤ ∑ x ∈ A, (degreeOn H B x + k) := by
        refine sum_le_sum fun x hx ↦ ?_
        have hsub : B.filter (G.Adj x) ⊆ B.filter (H.Adj x) ∪ C.filter ((G \ H).Adj x) := by
          intro y hy
          obtain ⟨hy, hxy⟩ := mem_filter.mp hy
          by_cases h : H.Adj x y
          · exact mem_union_left _ (mem_filter.mpr ⟨hy, h⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hB hy, hxy, h⟩)
        exact (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (hlost x (hA hx)) _))
      _ = _ := by simp [sum_add_distrib]
  rcases le_total A.card B.card with h | h
  · rw [min_eq_left h]; exact charge A B hA hB
  · rw [min_eq_right h, cut_comm G A B, cut_comm H A B]; exact charge B A hB hA

private lemma dense_empty (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :
    CutDense G ∅ d := by
  intro A hA
  obtain rfl := subset_empty.mp hA
  simp

/-- General density decay: a uniform cap `k` on the neighbors lost per vertex
suffices for any new threshold `d'` with `2k ≤ (d-d')|C|`. There is no
assumption on the signs of the two thresholds or the size of `C`. -/
theorem CutDense.of_lostDegree (hdense : CutDense G C d)
    (hlost : ∀ v ∈ C, degreeOn (G \ H) C v ≤ k)
    (hroom : 2 * (k : ℝ) ≤ (d - d') * C.card) : CutDense H C d' := by
  by_cases hempty : C = ∅
  · subst C; exact dense_empty H d'
  have hpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (nonempty_iff_ne_empty.mpr hempty).card_pos
  have hdd : 0 ≤ d - d' :=
    nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ 2 * (k : ℝ)).trans hroom) hpos
  intro A hA
  let B := C \ A
  have hsum : B.card + A.card = C.card := card_sdiff_add_card_eq_card hA
  have hmx : (C.card : ℝ) ≤ 2 * (max A.card B.card : ℕ) := by
    exact_mod_cast (show C.card ≤ 2 * max A.card B.card by omega)
  have hk : (k : ℝ) ≤ (d - d') * (max A.card B.card : ℕ) := by
    linarith only [hroom, mul_le_mul_of_nonneg_left hmx hdd]
  have hcharge := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (min A.card B.card))
  rw [mul_left_comm _ (d - d'), fn_min_mul_fn_max (fun a : ℕ ↦ (a : ℝ))] at hcharge
  have hcuts : (cut G A B : ℝ) ≤ cut H A B + (min A.card B.card : ℕ) * (k : ℝ) := by
    exact_mod_cast cut_le_add_min_of_lostDegree hA (show B ⊆ C from sdiff_subset) hlost
  have horig : d * (A.card : ℝ) * B.card ≤ cut G A B := hdense A hA
  change d' * (A.card : ℝ) * B.card ≤ cut H A B
  linarith only [horig, hcuts, hcharge]

/-- Explicit additive decay, including empty clusters (`ℝ` uses total division). -/
theorem CutDense.decay (hdense : CutDense G C d)
    (hlost : ∀ v ∈ C, degreeOn (G \ H) C v ≤ k) :
    CutDense H C (d - 2 * (k : ℝ) / C.card) := by
  by_cases hC : C.card = 0
  · obtain rfl := card_eq_zero.mp hC
    exact dense_empty H _
  apply hdense.of_lostDegree hlost
  rw [sub_sub_cancel, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hC)]

theorem CutDense.half_of_lostDegree (hdense : CutDense G C d)
    (hlost : ∀ v ∈ C, degreeOn (G \ H) C v ≤ k)
    (hroom : 4 * (k : ℝ) ≤ d * C.card) : CutDense H C (d / 2) :=
  hdense.of_lostDegree hlost (by linarith only [hroom])

/-- For a fixed vertex, send each missing neighbor to its distinct used edge.
Diagonal or irrelevant elements of `U` require no special hypothesis. -/
theorem lostDegree_le_edgeDegree (U : Finset (Sym2 V))
    (hkeep : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → s(x,y) ∉ U → H.Adj x y)
    (x : V) (hx : x ∈ C) : degreeOn (G \ H) C x ≤ RouteBatch.edgeDegree U x := by
  apply card_le_card_of_injOn (fun y : V ↦ s(x,y))
  · intro y hy
    obtain ⟨hyC, hG, hnH⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨?_, Sym2.mem_mk_left x y⟩
    by_contra hU
    exact hnH (hkeep x hx y hyC hG hU)
  · intro a _ b _ heq
    exact Sym2.congr_right.mp heq

/-- Any graph containing the surviving edges **inside `C`** retains half the
density. Used degrees are likewise bounded only at vertices of `C`. -/
theorem CutDense.half_of_edgeDegree (hdense : CutDense G C d) (U : Finset (Sym2 V))
    (hkeep : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → s(x,y) ∉ U → H.Adj x y)
    (hused : ∀ v ∈ C, RouteBatch.edgeDegree U v ≤ k)
    (hroom : 4 * (k : ℝ) ≤ d * C.card) : CutDense H C (d / 2) :=
  hdense.half_of_lostDegree
    (fun v hv ↦ (lostDegree_le_edgeDegree U hkeep v hv).trans (hused v hv)) hroom

/-- Literal edge deletion with the same local budget. -/
theorem CutDense.deleteEdges (hdense : CutDense G C d) (U : Finset (Sym2 V))
    (hused : ∀ v ∈ C, RouteBatch.edgeDegree U v ≤ k)
    (hroom : 4 * (k : ℝ) ≤ d * C.card) :
    CutDense (G.deleteEdges (U : Set (Sym2 V))) C (d / 2) :=
  hdense.half_of_edgeDegree U (fun _ _ _ _ h hU ↦ deleteEdges_adj.mpr ⟨h, hU⟩) hused hroom

end Density
end EG
