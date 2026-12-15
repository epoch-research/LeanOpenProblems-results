import Submission.Fourteen

/-!
# A sparse half at order fourteen

This file works independently of the problem specification.  Its starting point is
`Fourteen.lean`'s structure theorem for a putative floor-half-dense counterexample.
-/

namespace Erdos128FourteenFinal

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V]

/-- The trace of a vertex on the neighborhood of the root. -/
noncomputable def trace (G : SimpleGraph V) (A : Finset V) (x : V) : Finset V := by
  classical
  exact A.filter (G.Adj x)

open Classical in
/-- The properties of the neighborhood of a degree-five root that will be
used below.  Both `H` and `L` lie outside `A`, and `H` contains the root. -/
structure RootSetup (G : SimpleGraph V) (r : V) (A H L : Finset V) : Prop where
  free : G.CliqueFree 3
  cardA : A.card = 5
  indepA : G.IsIndepSet (A : Set V)
  indepH : G.IsIndepSet (H : Set V)
  disAH : Disjoint A H
  disAL : Disjoint A L
  disHL : Disjoint H L
  rootH : r ∈ H
  rootNo : ∀ x ∈ L, ¬ G.Adj r x
  lowTrace : ∀ x ∈ L, (trace G A x).card = 2
  cap : ∀ a ∈ A, (L.filter (G.Adj a)).card ≤ 2
  complement : ∀ h ∈ H, ∀ x ∈ L, G.Adj h x →
    ∀ a ∈ A, (G.Adj h a ↔ ¬ G.Adj x a)
  maxIndep : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5
  denseSeven : ∀ S : Finset V, S.card = 7 → 8 ≤ LargeIndependence.twiceEdges G S
  highBounds : 4 ≤ H.card ∧ H.card ≤ 5
  lowHighSum : L.card + H.card = 9

open Classical in
/-- All the fields of `RootSetup` follow from the previously established
restrictions for a dense order-fourteen triangle-free graph. -/
theorem rootSetup_of_dense (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (r : V) (hr : G.degree r = 5) :
    RootSetup G r (G.neighborFinset r)
      (LargeIndependence.highNeighbors G (G.neighborFinset r))
      (Erdos128Fourteen.lowVertices G (G.neighborFinset r)) := by
  classical
  let A := G.neighborFinset r
  let H := LargeIndependence.highNeighbors G A
  let L := Erdos128Fourteen.lowVertices G A
  have hAc : A.card = 5 := by simp [A, hr]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet r from SimpleGraph.coe_neighborFinset G r]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree r
  have hHi : G.IsIndepSet (H : Set V) :=
    LargeIndependence.highNeighbors_independent G hfree A
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5 := by
    intro I hi
    have hh := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree hdense I hi
    rw [hV] at hh
    omega
  have hmaxA : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    rw [hAc]
    exact hmax I hi
  have hAH : Disjoint A H := by
    apply Finset.disjoint_left.mpr
    intro x hx hxH
    exact ((LargeIndependence.mem_highNeighbors G A x).mp hxH).1 hx
  have hAL : Disjoint A L := by
    apply Finset.disjoint_left.mpr
    intro x hx hxL
    exact ((Erdos128Fourteen.mem_lowVertices G A x).mp hxL).1 hx
  have hHL : Disjoint H L := by
    apply Finset.disjoint_left.mpr
    intro x hxH hxL
    have hh := (LargeIndependence.mem_highNeighbors G A x).mp hxH
    have hl := (Erdos128Fourteen.mem_lowVertices G A x).mp hxL
    rw [hAc] at hh
    omega
  have hrA : r ∉ A := by simp [A]
  have hrtrace : LargeIndependence.degreeIn G A r = 5 := by
    unfold LargeIndependence.degreeIn
    have hf : A.filter (G.Adj r) = A := Finset.filter_eq_self.mpr
      (fun a ha => (G.mem_neighborFinset r a).mp ha)
    rw [hf, hAc]
  have hrH : r ∈ H := (LargeIndependence.mem_highNeighbors G A r).mpr
    ⟨hrA, by rw [hAc, hrtrace]; omega⟩
  have hrno (x : V) (hx : x ∈ L) : ¬ G.Adj r x := by
    intro hadj
    exact ((Erdos128Fourteen.mem_lowVertices G A x).mp hx).1
      ((G.mem_neighborFinset r x).mpr hadj)
  have hltrace (x : V) (hx : x ∈ L) : (trace G A x).card = 2 := by
    simpa [trace, LargeIndependence.degreeIn, A, L] using
      Erdos128Fourteen.degree_five_root_low_traces_exactly_two G hfree hdense hV r hr x hx
  have hcap (a : V) (ha : a ∈ A) : (L.filter (G.Adj a)).card ≤ 2 :=
    Erdos128Fourteen.low_neighbors_at_most_two G hfree hdense hV A hAi hAc a ha
  have hcomp (h : V) (hh : h ∈ H) (x : V) (hx : x ∈ L) (hhx : G.Adj h x) :
      ∀ a ∈ A, (G.Adj h a ↔ ¬ G.Adj x a) := by
    apply Erdos128Fourteen.high_low_edge_complementary_traces G hfree A hAc hh
    · simpa [trace, LargeIndependence.degreeIn] using hltrace x hx
    · exact hhx
  have hd7 (S : Finset V) (hS : S.card = 7) : 8 ≤ LargeIndependence.twiceEdges G S := by
    have hs : 2 * (S : Set V).ncard + 1 ≥ Fintype.card V := by
      rw [Set.ncard_coe_finset, hS, hV]
      norm_num
    have he := hdense (S : Set V) hs
    rw [hV] at he
    norm_num at he
    rw [LargeIndependence.twiceEdges_eq_two_mul_induced]
    omega
  have hbounds := Erdos128Fourteen.high_card_bounds G hfree hdense hV A hAi hAc hmaxA
  have hsum := Erdos128Fourteen.low_high_card_sum G hV A hAc
  exact ⟨hfree, hAc, hAi, hHi, hAH, hAL, hHL, hrH, hrno, hltrace,
    hcap, hcomp, hmax, hd7, hbounds, hsum⟩

section Abstract

variable {G : SimpleGraph V} {r : V} {A H L : Finset V}
variable (C : RootSetup G r A H L)
include C

omit [Fintype V] in
/-- Two lows joined to the same high vertex have the same two-trace. -/
theorem same_trace_of_common_high {h x y : V}
    (hh : h ∈ H) (hx : x ∈ L) (hy : y ∈ L)
    (hhx : G.Adj h x) (hhy : G.Adj h y) : trace G A x = trace G A y := by
  classical
  have hxcomp := C.complement h hh x hx hhx
  have hycomp := C.complement h hh y hy hhy
  ext a
  simp only [trace, Finset.mem_filter]
  constructor <;> rintro ⟨ha, hadj⟩ <;> refine ⟨ha, ?_⟩
  · by_contra hn
    exact ((hxcomp a ha).mp ((hycomp a ha).mpr hn)) hadj
  · by_contra hn
    exact ((hycomp a ha).mp ((hxcomp a ha).mpr hn)) hadj

omit [Fintype V] in
/-- Two low vertices whose traces intersect are nonadjacent. -/
theorem no_edge_of_trace_inter {x y : V}
    (hinter : ¬ Disjoint (trace G A x) (trace G A y)) : ¬ G.Adj x y := by
  classical
  obtain ⟨a, ha, hb⟩ := Finset.not_disjoint_iff.mp hinter
  have hxa : G.Adj x a := (Finset.mem_filter.mp ha).2
  have hya : G.Adj y a := (Finset.mem_filter.mp hb).2
  intro hxy
  exact (G.isIndepSet_neighborSet_of_triangleFree C.free a) hxa.symm hya.symm hxy.ne hxy

omit [Fintype V] in
/-- A family of two-traces contained in a three-set is independent. -/
theorem independent_of_traces_in_three (B R : Finset V) (hB : B.card = 3)
    (hsub : ∀ x ∈ R, trace G A x ⊆ B)
    (hcard : ∀ x ∈ R, (trace G A x).card = 2) :
    G.IsIndepSet (R : Set V) := by
  classical
  intro x hx y hy hxy hadj
  have hdis : Disjoint (trace G A x) (trace G A y) := by
    by_contra h
    exact no_edge_of_trace_inter C h hadj
  have hle := Finset.card_le_card (Finset.union_subset (hsub x hx) (hsub y hy))
  rw [Finset.card_union_of_disjoint hdis, hcard x hx, hcard y hy, hB] at hle
  omega

open Classical in
omit [Fintype V] C in
/-- Union of independent sets with no edges across the partition. -/
theorem indep_union (P Q : Finset V)
    (hp : G.IsIndepSet (P : Set V)) (hq : G.IsIndepSet (Q : Set V))
    (hno : ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y) :
    G.IsIndepSet ((P ∪ Q : Finset V) : Set V) := by
  classical
  intro x hx y hy hxy hadj
  simp only [Finset.mem_coe, Finset.mem_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hp hx hy hxy hadj
  · exact hno x hx y hy hadj
  · exact hno y hy x hx hadj.symm
  · exact hq hx hy hxy hadj


/-- Low vertices whose two-traces avoid the trace of `x`. -/
noncomputable def traceAvoid (G : SimpleGraph V) (A L : Finset V) (x : V) : Finset V := by
  classical
  exact L.filter (fun y => Disjoint (trace G A x) (trace G A y))

omit [Fintype V] in
/-- At most three low traces can meet a specified low trace: each of its
points supports at most two lows, and the original low is counted twice. -/
theorem traceAvoid_card_lower {x : V} (hx : x ∈ L) :
    L.card ≤ (traceAvoid G A L x).card + 3 := by
  classical
  let P := trace G A x
  let R := traceAvoid G A L x
  have hP : P.card = 2 := C.lowTrace x hx
  have hPsub : P ⊆ A := Finset.filter_subset _ _
  obtain ⟨a, b, hab, hPab⟩ := Finset.card_eq_two.mp hP
  have haP : a ∈ P := by rw [hPab]; simp
  have hbP : b ∈ P := by rw [hPab]; simp
  have haA : a ∈ A := hPsub haP
  have hbA : b ∈ A := hPsub hbP
  have hxa : G.Adj a x := (Finset.mem_filter.mp haP).2.symm
  have hxb : G.Adj b x := (Finset.mem_filter.mp hbP).2.symm
  let Fa := L.filter (G.Adj a)
  let Fb := L.filter (G.Adj b)
  have hFa : Fa.card ≤ 2 := C.cap a haA
  have hFb : Fb.card ≤ 2 := C.cap b hbA
  have hxinter : x ∈ Fa ∩ Fb := by
    simp [Fa, Fb, hx, hxa, hxb]
  have hint : 1 ≤ (Fa ∩ Fb).card := Finset.one_le_card.mpr ⟨x, hxinter⟩
  have hunion : (Fa ∪ Fb).card ≤ 3 := by
    have hh := Finset.card_union_add_card_inter Fa Fb
    omega
  have hRsub : R ⊆ L := Finset.filter_subset _ _
  have hcover : L \ R ⊆ Fa ∪ Fb := by
    intro y hy
    have hyL := (Finset.mem_sdiff.mp hy).1
    have hyR := (Finset.mem_sdiff.mp hy).2
    have hnot : ¬ Disjoint P (trace G A y) := by
      intro hd
      exact hyR (Finset.mem_filter.mpr ⟨hyL, hd⟩)
    obtain ⟨z, hzP, hzy⟩ := Finset.not_disjoint_iff.mp hnot
    rw [hPab] at hzP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
    rcases hzP with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyL, (Finset.mem_filter.mp hzy).2.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyL, (Finset.mem_filter.mp hzy).2.symm⟩)
  have hcomp := Finset.card_le_card hcover
  have hsplit := Finset.card_sdiff_of_subset hRsub
  change L.card ≤ R.card + 3
  omega

omit [Fintype V] in
/-- Lows whose traces avoid a fixed two-trace form an independent set. -/
theorem traceAvoid_independent {x : V} (hx : x ∈ L) :
    G.IsIndepSet (traceAvoid G A L x : Set V) := by
  classical
  let P := trace G A x
  let R := traceAvoid G A L x
  have hP : P.card = 2 := C.lowTrace x hx
  have hPsub : P ⊆ A := Finset.filter_subset _ _
  have hB : (A \ P).card = 3 := by
    rw [Finset.card_sdiff_of_subset hPsub, C.cardA, hP]
  apply independent_of_traces_in_three C (A \ P) R hB
  · intro y hy z hz
    have hy' := Finset.mem_filter.mp hy
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1,
      fun hzP => Finset.disjoint_left.mp hy'.2 hzP hz⟩
  · intro y hy
    exact C.lowTrace y (Finset.mem_filter.mp hy).1

omit [Fintype V] in
/-- With four high vertices, no low can meet two high vertices.  Otherwise
its two-trace, the two highs, and two lows avoiding that trace form an
independent set of at least six vertices. -/
theorem low_high_degree_le_one_of_four (hH : H.card = 4) {x : V} (hx : x ∈ L) :
    LargeIndependence.degreeIn G H x ≤ 1 := by
  classical
  let P := trace G A x
  let R := traceAvoid G A L x
  let X := H.filter (G.Adj x)
  have hP : P.card = 2 := C.lowTrace x hx
  have hPsub : P ⊆ A := Finset.filter_subset _ _
  have hRsub : R ⊆ L := Finset.filter_subset _ _
  have hXsub : X ⊆ H := Finset.filter_subset _ _
  have hL : L.card = 5 := by have h := C.lowHighSum; omega
  have hR : 2 ≤ R.card := by
    have h := traceAvoid_card_lower C hx
    change L.card ≤ R.card + 3 at h
    omega
  have hPi : G.IsIndepSet (P : Set V) := Set.Pairwise.mono (by simpa using hPsub) C.indepA
  have hXi : G.IsIndepSet (X : Set V) := Set.Pairwise.mono (by simpa using hXsub) C.indepH
  have hRi : G.IsIndepSet (R : Set V) := traceAvoid_independent C hx
  have hPXno (a : V) (ha : a ∈ P) (h : V) (hh : h ∈ X) : ¬ G.Adj a h := by
    have ha' := Finset.mem_filter.mp ha
    have hh' := Finset.mem_filter.mp hh
    have hc := C.complement h hh'.1 x hx hh'.2.symm a ha'.1
    intro hadj
    exact (hc.mp hadj.symm) ha'.2
  have hPRno (a : V) (ha : a ∈ P) (y : V) (hy : y ∈ R) : ¬ G.Adj a y := by
    have haA := hPsub ha
    have hy' := (Finset.mem_filter.mp hy).2
    intro hadj
    have hay : a ∈ trace G A y := Finset.mem_filter.mpr ⟨haA, hadj.symm⟩
    exact Finset.disjoint_left.mp hy' ha hay
  have hXRno (h : V) (hh : h ∈ X) (y : V) (hy : y ∈ R) : ¬ G.Adj h y := by
    have hh' := Finset.mem_filter.mp hh
    have hy' := Finset.mem_filter.mp hy
    intro hadj
    have heq := same_trace_of_common_high C hh'.1 hx hy'.1 hh'.2.symm hadj
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have hay : a ∈ trace G A y := heq ▸ ha
    exact Finset.disjoint_left.mp hy'.2 ha hay
  have hPX : Disjoint P X := by
    exact Disjoint.mono hPsub hXsub C.disAH
  have hPR : Disjoint P R := by
    exact Disjoint.mono hPsub hRsub C.disAL
  have hXR : Disjoint X R := by
    exact Disjoint.mono hXsub hRsub C.disHL
  have hI : G.IsIndepSet (((P ∪ X) ∪ R : Finset V) : Set V) := by
    apply indep_union (P ∪ X) R (indep_union P X hPi hXi hPXno) hRi
    intro z hz y hy
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hPRno z hz y hy
    · exact hXRno z hz y hy
  have hc := C.maxIndep ((P ∪ X) ∪ R) hI
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPR, hXR⟩),
    Finset.card_union_of_disjoint hPX, hP] at hc
  change X.card ≤ 1
  omega


open Classical in
omit [Fintype V] in
/-- If two distinct lows have the same trace, every other low avoids that
trace, because both of its points have reached their capacity of two. -/
theorem repeated_trace_rest_avoids {x y : V} (hx : x ∈ L) (hy : y ∈ L)
    (hne : x ≠ y) (heq : trace G A x = trace G A y) :
    L \ {x, y} ⊆ traceAvoid G A L x := by
  classical
  intro z hz
  have hzL : z ∈ L := (Finset.mem_sdiff.mp hz).1
  have hzout : z ∉ ({x, y} : Finset V) := (Finset.mem_sdiff.mp hz).2
  have hzx : z ≠ x := by intro h; subst z; exact hzout (by simp)
  have hzy : z ≠ y := by intro h; subst z; exact hzout (by simp)
  apply Finset.mem_filter.mpr
  refine ⟨hzL, ?_⟩
  by_contra hdis
  obtain ⟨a, haP, haz⟩ := Finset.not_disjoint_iff.mp hdis
  have haA : a ∈ A := (Finset.mem_filter.mp haP).1
  have hay : a ∈ trace G A y := heq ▸ haP
  let T : Finset V := {x, y, z}
  have hT : T.card = 3 := by simp [T, hne, hzx.symm, hzy.symm]
  have hsub : T ⊆ L.filter (G.Adj a) := by
    intro w hw
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp haP).2.symm⟩
    · exact Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hay).2.symm⟩
    · exact Finset.mem_filter.mpr ⟨hzL, (Finset.mem_filter.mp haz).2.symm⟩
  have hcap := C.cap a haA
  have hh := Finset.card_le_card hsub
  omega

omit [Fintype V] in
/-- For a repeated trace the avoiding family contains all but those two lows. -/
theorem repeated_trace_avoid_card {x y : V} (hx : x ∈ L) (hy : y ∈ L)
    (hne : x ≠ y) (heq : trace G A x = trace G A y) :
    L.card ≤ (traceAvoid G A L x).card + 2 := by
  classical
  have hsub : ({x, y} : Finset V) ⊆ L := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have htwo : ({x, y} : Finset V).card = 2 := by simp [hne]
  have hrest := Finset.card_sdiff_of_subset hsub
  have hle := Finset.card_le_card (repeated_trace_rest_avoids C hx hy hne heq)
  omega

omit [Fintype V] in
/-- The seven-set density condition, specialized to the disjoint union of
`H` and a set of lows. -/
theorem dense_high_union (T : Finset V) (hTL : T ⊆ L)
    (hsize : H.card + T.card = 7) :
    8 ≤ LargeIndependence.twiceEdges G T + 2 * LargeIndependence.pairCount G H T := by
  classical
  have hd : Disjoint H T := Disjoint.mono_right hTL C.disHL
  have hc : (H ∪ T).card = 7 := by rw [Finset.card_union_of_disjoint hd, hsize]
  have h := C.denseSeven (H ∪ T) hc
  rw [LargeIndependence.twiceEdges_union G H T hd,
    LargeIndependence.twiceEdges_eq_zero_of_indep G H C.indepH] at h
  omega

omit [Fintype V] in
/-- An independent selection of lows completing `H` to seven vertices must
send at least four edges to `H`. -/
theorem dense_high_union_indep (T : Finset V) (hTL : T ⊆ L)
    (hsize : H.card + T.card = 7) (hTi : G.IsIndepSet (T : Set V)) :
    4 ≤ LargeIndependence.pairCount G H T := by
  have h := dense_high_union C T hTL hsize
  rw [LargeIndependence.twiceEdges_eq_zero_of_indep G T hTi] at h
  omega

omit [Fintype V] C in
/-- A pointwise bound on the low-to-high degrees bounds the cross edges. -/
theorem cross_le_of_low_degree (T : Finset V) (d : ℕ)
    (hd : ∀ x ∈ T, LargeIndependence.degreeIn G H x ≤ d) :
    LargeIndependence.pairCount G H T ≤ d * T.card := by
  classical
  rw [LargeIndependence.pairCount_comm]
  unfold LargeIndependence.pairCount
  calc
    (∑ x ∈ T, LargeIndependence.degreeIn G H x) ≤ ∑ _x ∈ T, d := Finset.sum_le_sum hd
    _ = d * T.card := by simp [Nat.mul_comm]

omit [Fintype V] in
/-- With four highs, repeated low traces already contradict the seven-set
condition: the other three lows are independent and send at most one edge each. -/
theorem low_traces_distinct_of_four (hH : H.card = 4) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : trace G A x ≠ trace G A y := by
  classical
  intro heq
  let R := traceAvoid G A L x
  have hL : L.card = 5 := by have h := C.lowHighSum; omega
  have hR : 3 ≤ R.card := by
    have h := repeated_trace_avoid_card C hx hy hne heq
    change L.card ≤ R.card + 2 at h
    omega
  obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq hR
  have hTL : T ⊆ L := Finset.Subset.trans hTR (Finset.filter_subset _ _)
  have hTi : G.IsIndepSet (T : Set V) :=
    Set.Pairwise.mono (by simpa using hTR) (traceAvoid_independent C hx)
  have hlower := dense_high_union_indep C T hTL (by omega) hTi
  have hupper := cross_le_of_low_degree (G := G) (H := H) T 1 (fun z hz =>
    low_high_degree_le_one_of_four C hH (hTL hz))
  omega


omit [Fintype V] in
/-- Under the four-high alternative, no high has two low neighbors: such
neighbors would have the same trace. -/
theorem high_low_degree_le_one_of_four (hH : H.card = 4) {h : V} (hh : h ∈ H) :
    LargeIndependence.degreeIn G L h ≤ 1 := by
  classical
  let X := L.filter (G.Adj h)
  by_contra hn
  have hX : 1 < X.card := by
    change ¬ X.card ≤ 1 at hn
    omega
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hX
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have heq := same_trace_of_common_high C hh hx'.1 hy'.1 hx'.2 hy'.2
  exact low_traces_distinct_of_four C hH hx'.1 hy'.1 hne heq

omit [Fintype V] in
/-- If there are four highs, the root has no low neighbors and the other
three highs have at most one each. -/
theorem cross_edges_le_three_of_four (hH : H.card = 4) :
    LargeIndependence.pairCount G H L ≤ 3 := by
  classical
  let H₀ := H.erase r
  have hH₀ : H₀.card = 3 := by simp [H₀, C.rootH, hH]
  have hzero : LargeIndependence.degreeIn G L r = 0 := by
    unfold LargeIndependence.degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx
    exact C.rootNo x hx
  have hsum : (∑ h ∈ H₀, LargeIndependence.degreeIn G L h) ≤ 3 := by
    calc
      _ ≤ ∑ _h ∈ H₀, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro h hh
        exact high_low_degree_le_one_of_four C hH (Finset.mem_of_mem_erase hh)
      _ = 3 := by simp [hH₀]
  unfold LargeIndependence.pairCount
  have heq : H = insert r H₀ := by simp [H₀, C.rootH]
  rw [heq, Finset.sum_insert (by simp [H₀]), hzero, zero_add]
  exact hsum

omit [Fintype V] in
/-- The four-high configuration cannot satisfy the dense seven-set condition. -/
theorem not_four_high (hH : H.card = 4) : False := by
  classical
  have hL : L.card = 5 := by have h := C.lowHighSum; omega
  have hcross := cross_edges_le_three_of_four C hH
  rw [LargeIndependence.pairCount_comm] at hcross
  let Z := L.filter (fun x => LargeIndependence.degreeIn G H x = 0)
  let N := L.filter (fun x => LargeIndependence.degreeIn G H x ≠ 0)
  have hNle : N.card ≤ LargeIndependence.pairCount G L H := by
    dsimp [N]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    unfold LargeIndependence.pairCount
    apply Finset.sum_le_sum
    intro x hx
    split_ifs <;> omega
  have hsplit : Z.card + N.card = L.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := L) (fun x => LargeIndependence.degreeIn G H x = 0)
    simpa [Z, N] using h
  have hZ : 2 ≤ Z.card := by omega
  obtain ⟨D, hDZ, hD⟩ := Finset.exists_subset_card_eq hZ
  have hDL : D ⊆ L := Finset.Subset.trans hDZ (Finset.filter_subset _ _)
  have hrest : 0 < (L \ D).card := by
    have h := Finset.card_sdiff_of_subset hDL
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hrest
  have hxL := (Finset.mem_sdiff.mp hx).1
  have hxD := (Finset.mem_sdiff.mp hx).2
  let T := insert x D
  have hTL : T ⊆ L := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxL
    · exact hDL hy
  have hT : T.card = 3 := by simp [T, hxD, hD]
  have hcrossT : LargeIndependence.pairCount G H T ≤ 1 := by
    rw [LargeIndependence.pairCount_comm]
    unfold LargeIndependence.pairCount
    have hDzero : (∑ y ∈ D, LargeIndependence.degreeIn G H y) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      exact (Finset.mem_filter.mp (hDZ hy)).2
    change (∑ y ∈ insert x D, LargeIndependence.degreeIn G H y) ≤ 1
    rw [Finset.sum_insert hxD, hDzero, add_zero]
    exact low_high_degree_le_one_of_four C hH hxL
  have hdense := dense_high_union C T hTL (by omega)
  have htri := LargeIndependence.triangleFree_twiceEdges_le G C.free T
  rw [hT] at htri
  norm_num at htri
  omega


/-- High vertices adjacent to at least one low having the same trace as `x`. -/
noncomputable def traceHigh (G : SimpleGraph V) (A H L : Finset V) (x : V) : Finset V := by
  classical
  exact H.filter (fun h => ∃ z ∈ L, trace G A z = trace G A x ∧ G.Adj h z)

omit [Fintype V] in
/-- The two trace points, all highs attached to that trace, and all avoiding
lows form an independent set.  Consequently the latter two sets have total
size at most three. -/
theorem traceHigh_avoid_bound {x : V} (hx : x ∈ L) :
    (traceHigh G A H L x).card + (traceAvoid G A L x).card ≤ 3 := by
  classical
  let P := trace G A x
  let R := traceAvoid G A L x
  let X := traceHigh G A H L x
  have hP : P.card = 2 := C.lowTrace x hx
  have hPsub : P ⊆ A := Finset.filter_subset _ _
  have hRsub : R ⊆ L := Finset.filter_subset _ _
  have hXsub : X ⊆ H := Finset.filter_subset _ _
  have hPi : G.IsIndepSet (P : Set V) := Set.Pairwise.mono (by simpa using hPsub) C.indepA
  have hXi : G.IsIndepSet (X : Set V) := Set.Pairwise.mono (by simpa using hXsub) C.indepH
  have hRi : G.IsIndepSet (R : Set V) := traceAvoid_independent C hx
  have hPXno (a : V) (ha : a ∈ P) (h : V) (hh : h ∈ X) : ¬ G.Adj a h := by
    obtain ⟨hhH, z, hzL, hzx, hhz⟩ := Finset.mem_filter.mp hh
    have haz : a ∈ trace G A z := by rw [hzx]; exact ha
    have haz' := Finset.mem_filter.mp haz
    have hc := C.complement h hhH z hzL hhz a haz'.1
    intro hadj
    exact (hc.mp hadj.symm) haz'.2
  have hPRno (a : V) (ha : a ∈ P) (y : V) (hy : y ∈ R) : ¬ G.Adj a y := by
    have haA := hPsub ha
    have hy' := (Finset.mem_filter.mp hy).2
    intro hadj
    have hay : a ∈ trace G A y := Finset.mem_filter.mpr ⟨haA, hadj.symm⟩
    exact Finset.disjoint_left.mp hy' ha hay
  have hXRno (h : V) (hh : h ∈ X) (y : V) (hy : y ∈ R) : ¬ G.Adj h y := by
    obtain ⟨hhH, z, hzL, hzx, hhz⟩ := Finset.mem_filter.mp hh
    have hy' := Finset.mem_filter.mp hy
    intro hadj
    have hzy := same_trace_of_common_high C hhH hzL hy'.1 hhz hadj
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have hay : a ∈ trace G A y := by rw [← hzy, hzx]; exact ha
    exact Finset.disjoint_left.mp hy'.2 ha hay
  have hPX : Disjoint P X := Disjoint.mono hPsub hXsub C.disAH
  have hPR : Disjoint P R := Disjoint.mono hPsub hRsub C.disAL
  have hXR : Disjoint X R := Disjoint.mono hXsub hRsub C.disHL
  have hI : G.IsIndepSet (((P ∪ X) ∪ R : Finset V) : Set V) := by
    apply indep_union (P ∪ X) R (indep_union P X hPi hXi hPXno) hRi
    intro z hz y hy
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hPRno z hz y hy
    · exact hXRno z hz y hy
  have hc := C.maxIndep ((P ∪ X) ∪ R) hI
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPR, hXR⟩),
    Finset.card_union_of_disjoint hPX, hP] at hc
  change X.card + R.card ≤ 3
  omega

open Classical in
omit [Fintype V] C in
/-- Every high neighbor of a low with trace `trace x` lies in `traceHigh x`. -/
theorem trace_neighbor_subset {x z : V} (hz : z ∈ L)
    (heq : trace G A z = trace G A x) :
    H.filter (G.Adj z) ⊆ traceHigh G A H L x := by
  classical
  intro h hh
  obtain ⟨hhH, hzh⟩ := Finset.mem_filter.mp hh
  exact Finset.mem_filter.mpr ⟨hhH, z, hz, heq, hzh.symm⟩

omit [Fintype V] in
/-- With five highs, repeated low traces also contradict the seven-set
condition.  Their common trace admits at most one incident high, whereas the
independent pair together with `H` requires at least four cross edges. -/
theorem low_traces_distinct_of_five (hH : H.card = 5) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : trace G A x ≠ trace G A y := by
  classical
  intro heq
  let R := traceAvoid G A L x
  let X := traceHigh G A H L x
  have hL : L.card = 4 := by have h := C.lowHighSum; omega
  have hR : 2 ≤ R.card := by
    have h := repeated_trace_avoid_card C hx hy hne heq
    change L.card ≤ R.card + 2 at h
    omega
  have hX : X.card ≤ 1 := by
    have h := traceHigh_avoid_bound C hx
    change X.card + R.card ≤ 3 at h
    omega
  have hxdeg : LargeIndependence.degreeIn G H x ≤ 1 := by
    have h := Finset.card_le_card (trace_neighbor_subset (G := G) (A := A) (H := H) hx rfl)
    change LargeIndependence.degreeIn G H x ≤ X.card at h
    omega
  have hydeg : LargeIndependence.degreeIn G H y ≤ 1 := by
    have h := Finset.card_le_card (trace_neighbor_subset (G := G) (A := A) (H := H) hy heq.symm)
    change LargeIndependence.degreeIn G H y ≤ X.card at h
    omega
  have hnotdis : ¬ Disjoint (trace G A x) (trace G A y) := by
    intro hd
    have hpos : 0 < (trace G A x).card := by rw [C.lowTrace x hx]; norm_num
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have ha' : a ∈ trace G A y := heq ▸ ha
    exact Finset.disjoint_left.mp hd ha ha'
  have hno : ¬ G.Adj x y := no_edge_of_trace_inter C hnotdis
  let T : Finset V := {x, y}
  have hTL : T ⊆ L := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hT : T.card = 2 := by simp [T, hne]
  have hTi : G.IsIndepSet (T : Set V) := by
    intro a ha b hb hab hadj
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hno hadj
    · exact hno hadj.symm
    · exact hab rfl
  have hlower := dense_high_union_indep C T hTL (by omega) hTi
  have hupper := cross_le_of_low_degree (G := G) (H := H) T 1 (by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption)
  omega


omit [Fintype V] in
/-- A high cannot see two lows when there are five highs, since all low
traces are then distinct. -/
theorem high_low_degree_le_one_of_five (hH : H.card = 5) {h : V} (hh : h ∈ H) :
    LargeIndependence.degreeIn G L h ≤ 1 := by
  classical
  let X := L.filter (G.Adj h)
  by_contra hn
  have hX : 1 < X.card := by
    change ¬ X.card ≤ 1 at hn
    omega
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hX
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have heq := same_trace_of_common_high C hh hx'.1 hy'.1 hx'.2 hy'.2
  exact low_traces_distinct_of_five C hH hx'.1 hy'.1 hne heq

omit [Fintype V] in
/-- Every low meets the five-element independent high set: otherwise adding
it to the highs would give an independent set of size six. -/
theorem low_high_degree_pos_of_five (hH : H.card = 5) {x : V} (hx : x ∈ L) :
    0 < LargeIndependence.degreeIn G H x := by
  classical
  by_contra hn
  have hzero : LargeIndependence.degreeIn G H x = 0 := by omega
  have hfilter : H.filter (G.Adj x) = ∅ := by
    apply Finset.card_eq_zero.mp
    exact hzero
  have hno : ∀ h ∈ H, ¬ G.Adj x h := by
    intro h hh hadj
    have hm : h ∈ H.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hh, hadj⟩
    rw [hfilter] at hm
    exact Finset.notMem_empty h hm
  have hxH : x ∉ H := by
    intro hh
    exact Finset.disjoint_left.mp C.disHL hh hx
  have hI := Erdos128SmallGraphs.indep_insert_of_no_neighbors G H x C.indepH hno
  have hc := C.maxIndep (insert x H) hI
  rw [Finset.card_insert_of_notMem hxH, hH] at hc
  omega

omit [Fintype V] in
/-- At most four edges join highs to lows: the root has none and each of
its four fellow highs has at most one. -/
theorem cross_edges_le_four_of_five (hH : H.card = 5) :
    LargeIndependence.pairCount G H L ≤ 4 := by
  classical
  let H₀ := H.erase r
  have hH₀ : H₀.card = 4 := by simp [H₀, C.rootH, hH]
  have hzero : LargeIndependence.degreeIn G L r = 0 := by
    unfold LargeIndependence.degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx
    exact C.rootNo x hx
  have hsum : (∑ h ∈ H₀, LargeIndependence.degreeIn G L h) ≤ 4 := by
    calc
      _ ≤ ∑ _h ∈ H₀, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro h hh
        exact high_low_degree_le_one_of_five C hH (Finset.mem_of_mem_erase hh)
      _ = 4 := by simp [hH₀]
  unfold LargeIndependence.pairCount
  have heq : H = insert r H₀ := by simp [H₀, C.rootH]
  rw [heq, Finset.sum_insert (by simp [H₀]), hzero, zero_add]
  exact hsum

omit [Fintype V] in
/-- All four lows have exactly one high neighbor. -/
theorem low_high_degree_eq_one_of_five (hH : H.card = 5) {x : V} (hx : x ∈ L) :
    LargeIndependence.degreeIn G H x = 1 := by
  classical
  have hL : L.card = 4 := by have h := C.lowHighSum; omega
  let R := L.erase x
  have hR : R.card = 3 := by simp [R, hx, hL]
  have hrest : 3 ≤ ∑ y ∈ R, LargeIndependence.degreeIn G H y := by
    calc
      3 = ∑ _y ∈ R, (1 : ℕ) := by simp [hR]
      _ ≤ ∑ y ∈ R, LargeIndependence.degreeIn G H y := by
        apply Finset.sum_le_sum
        intro y hy
        have h := low_high_degree_pos_of_five C hH (Finset.mem_of_mem_erase hy)
        omega
  have hsplit : LargeIndependence.pairCount G L H =
      LargeIndependence.degreeIn G H x + ∑ y ∈ R, LargeIndependence.degreeIn G H y := by
    unfold LargeIndependence.pairCount
    nth_rw 1 [← Finset.insert_erase hx]
    rw [Finset.sum_insert (by simp)]
  have hupper := cross_edges_le_four_of_five C hH
  rw [LargeIndependence.pairCount_comm] at hupper
  have hpos := low_high_degree_pos_of_five C hH hx
  omega

omit [Fintype V] in
/-- Three two-traces on a five-set cannot be pairwise disjoint. -/
theorem exists_intersecting_low_traces (hL : 3 ≤ L.card) :
    ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ ¬ Disjoint (trace G A x) (trace G A y) := by
  classical
  by_contra hn
  have hd (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (hne : x ≠ y) :
      Disjoint (trace G A x) (trace G A y) := by
    by_contra h
    exact hn ⟨x, hx, y, hy, hne, h⟩
  obtain ⟨T, hTL, hT⟩ := Finset.exists_subset_card_eq hL
  obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hT
  have hx : x ∈ L := hTL (by rw [hTeq]; simp)
  have hy : y ∈ L := hTL (by rw [hTeq]; simp)
  have hz : z ∈ L := hTL (by rw [hTeq]; simp)
  have hxyD := hd x hx y hy hxy
  have hxzD := hd x hx z hz hxz
  have hyzD := hd y hy z hz hyz
  have hsub : (trace G A x ∪ trace G A y) ∪ trace G A z ⊆ A := by
    exact Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hxzD, hyzD⟩),
    Finset.card_union_of_disjoint hxyD, C.lowTrace x hx, C.lowTrace y hy,
    C.lowTrace z hz, C.cardA] at hc
  omega

omit [Fintype V] in
/-- The five-high configuration is impossible. -/
theorem not_five_high (hH : H.card = 5) : False := by
  classical
  have hL : L.card = 4 := by have h := C.lowHighSum; omega
  obtain ⟨x, hx, y, hy, hne, hinter⟩ := exists_intersecting_low_traces C (by omega)
  have hno := no_edge_of_trace_inter C hinter
  let T : Finset V := {x, y}
  have hTL : T ⊆ L := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hT : T.card = 2 := by simp [T, hne]
  have hTi : G.IsIndepSet (T : Set V) := by
    intro a ha b hb hab hadj
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hno hadj
    · exact hno hadj.symm
    · exact hab rfl
  have hlower := dense_high_union_indep C T hTL (by omega) hTi
  have hupper := cross_le_of_low_degree (G := G) (H := H) T 1 (by
    intro z hz
    have hzL := hTL hz
    have h := low_high_degree_eq_one_of_five C hH hzL
    omega)
  omega

omit [Fintype V] in
/-- The restrictions at a degree-five root are inconsistent in either of the
only possible cases for the high-set size. -/
theorem rootSetup_impossible : False := by
  have h := C.highBounds
  have hcases : H.card = 4 ∨ H.card = 5 := by omega
  rcases hcases with h4 | h5
  · exact not_four_high C h4
  · exact not_five_high C h5

end Abstract


/-- There is no floor-half-dense triangle-free graph on fourteen vertices. -/
theorem not_floor_dense_of_card_eq_fourteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 14) :
    ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) := by
  classical
  intro hdense
  obtain ⟨A, hAc, hAi, hmax⟩ :=
    Erdos128SmallGraphs.fourteen_maximum_independent_set G hfree hdense hV
  obtain ⟨r, _, hr⟩ :=
    Erdos128Fourteen.degree_five_in_every_maximum_independent_five_set
      G hfree hdense hV A hAi hAc hmax
  exact rootSetup_impossible (rootSetup_of_dense G hfree hdense hV r hr)

/-- Every triangle-free graph on fourteen vertices has seven vertices
spanning at most three edges. -/
theorem fourteen_vertices_seven_set_at_most_three_edges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 14) :
    ∃ S : Set V, S.ncard = 7 ∧ (G.induce S).edgeSet.ncard ≤ 3 := by
  obtain ⟨S, hS, hE⟩ := Erdos128SmallGraphs.sparse_floor_half_of_not_dense G
    (not_floor_dense_of_card_eq_fourteen G hfree hV)
  refine ⟨S, ?_, ?_⟩
  · rw [hV] at hS
    norm_num at hS
    exact hS
  · rw [hV] at hE
    norm_num at hE
    omega

/-- The exact sparse-floor-half statement at order fourteen. -/
theorem exists_sparse_floor_half_of_card_eq_fourteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 14) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 :=
  Erdos128SmallGraphs.sparse_floor_half_of_not_dense G
    (not_floor_dense_of_card_eq_fourteen G hfree hV)

/-- Combining the fourteen-vertex result with the established smaller cases
proves the same exact floor-half statement for all orders at most fourteen. -/
theorem exists_sparse_floor_half_of_card_le_fourteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V ≤ 14) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases hsmall : Fintype.card V ≤ 13
  · exact Erdos128SmallGraphs.exists_sparse_floor_half_of_card_le_thirteen G hfree hsmall
  · exact exists_sparse_floor_half_of_card_eq_fourteen G hfree (by omega)

/-- For all graphs with at most fourteen vertices, the dense-floor-half
hypothesis forces a triangle.  This is a bounded-order result, not the
general conjecture. -/
theorem statement_for_card_le_fourteen (G : SimpleGraph V) (hV : Fintype.card V ≤ 14) :
    (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro hdense hfree
  obtain ⟨S, hS, hE⟩ := exists_sparse_floor_half_of_card_le_fourteen G hfree hV
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have h := hdense S hsize
  omega

end Erdos128FourteenFinal
