import Submission.Proof.Work.BareFmt27
import Submission.Proof.Work.PolarForest32
import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.WCutTerminal14

/-! # Bare split incidence strata on the actual ordinary flags

A witness node fixes a chart, a formatted support in the simple cone, and one actual
matrix for each selected flag. The two high masks are in the same chart on both shores. -/

noncomputable section
namespace Erdos1083.BareNode27
open PolarForest32 PolarClaims5 BarePolarWitness BareFmt27 BareFormat8 RealRank BareRankGlue
open Finset WitnessCut14

abbrev I (d : ℕ) := Fin (d+1)
abbrev C (d : ℕ) := BareNormalize.Chart (I d)
abbrev M (d : ℕ) := Witness (I d) → ℝ
abbrev P (d : ℕ) := Label (I d) → ℝ
abbrev Fam (d L : ℕ) : Family d d := splitFamily RealCanon d 0 0 L
abbrev Input (d L : ℕ) := SplitInput RealCanon d 0 0 L

variable {d L : ℕ}

abbrev model (i : Input d L) := SplitLineModel.modelOfSplit i.A.Q i.hdim i.hpos i.hneg
abbrev name (i : Input d L) (c : C d) : Space i.A.V → P d := coord (model i) c
abbrev Edge (i : Input d L) := (Fam d L).Pair i

/-- The support need not be a variety or dense in an irreducible component. Witnesses
are total only to simplify the finite filter APIs; no behavior outside `E` is used. -/
structure Node (i : Input d L) where
  c : C d
  W : Set (M d)
  fmt : ℕ
  format : Fmt W fmt
  cone : W ⊆ simpleCone (I d)
  E : Finset (Edge i)
  eligible : E ⊆ (Fam d L).flags i
  w : Edge i → M d
  liveEnds : ∀ e ∈ E, live (model i) c e.1 ∧ live (model i) c e.2
  assigned : ∀ e ∈ E, w e ∈ trace (model i) c W e.1 ∧ w e ∈ trace (model i) c W e.2

/-- Affordable lower-mode predicate requested from the safe two-endpoint cutter. -/
def HighMask (d L b : ℕ) (i : Input d L) (E : Finset (Edge i)) : Prop :=
  ∃ (c : C d) (X Y : Set (P d)), Fmt X b ∧ Fmt Y b ∧
    X ⊆ normalizedSet (I d) ∧ Y ⊆ normalizedSet (I d) ∧
    dim X ≤ 2*d ∧ dim Y ≤ 2*d ∧ min (dim X) (dim Y) ≤ 2*d-2 ∧
    ∀ e ∈ E, name i c e.1 ∈ X ∧ name i c e.2 ∈ Y

namespace Node
variable {i : Input d L} (s : Node i)

abbrev rank : ℕ := (active s.W).card
abbrev rankBound (d : ℕ) := 2^(Fintype.card (Witness (I d)))
theorem rank_le : s.rank ≤ rankBound d := depth_bound s.W

theorem dim_le (hd : 0 < d) : dim s.W ≤ 2*d-1 := by
  have h : dim s.W ≤ dim (simpleCone (I d)) := Finset.sup_mono (active_mono s.cone)
  rw [dim_simpleCone (by simp [I]; omega), Fintype.card_fin] at h
  omega

theorem normalized_ends {e : Edge i} (he : e ∈ s.E) :
    name i s.c e.1 ∈ normalizedSet (I d) ∧ name i s.c e.2 ∈ normalizedSet (I d) := by
  obtain ⟨hx,hy,-,-⟩ := mem_flags.mp (s.eligible he)
  exact ⟨normalized _ _ (i.hX.mem_carrier _ hx) (s.liveEnds e he).1,
    normalized _ _ (i.hY.mem_carrier _ hy) (s.liveEnds e he).2⟩

theorem assigned_mem (e : Edge i) (he : e ∈ s.E) : s.w e ∈ s.W := (s.assigned e he).1.1

open Classical in
/-- A literal active-coordinate wall, evaluated on the originally assigned matrices. -/
def child (J : Finset (Witness (I d))) (p : HamCut.Partition.Poly J.card) {D b : ℕ}
    (hb : s.fmt ≤ b) (hd : p.totalDegree ≤ D) (E : Finset (Edge i)) (hE : E ⊆ s.E)
    (wall : ∀ e ∈ E, MvPolynomial.eval (Gate.π J (s.w e)) p = 0) : Node i where
  c := s.c
  W := Gate.child s.W J p
  fmt := wallFmt b D
  format := (s.format.mono hb).gate J p hd
  cone := (Gate.child_subset ..).trans s.cone
  E := E
  eligible := hE.trans s.eligible
  w := s.w
  liveEnds e he := s.liveEnds e (hE he)
  assigned e he := by
    have ⟨hu,hv⟩ := s.assigned e (hE he)
    exact ⟨⟨⟨hu.1,wall e he⟩,hu.2⟩,⟨⟨hv.1,wall e he⟩,hv.2⟩⟩

abbrev high (v : Space i.A.V) := name i s.c v ∈ highLabels s.W

open Classical in
def redHigh := s.E.filter fun e ↦ s.high e.1
open Classical in
def blueHigh := s.E.filter fun e ↦ ¬s.high e.1 ∧ s.high e.2
open Classical in
def lowLow := s.E.filter fun e ↦ ¬s.high e.1 ∧ ¬s.high e.2

theorem decomposition {e : Edge i} (he : e ∈ s.E) :
    e ∈ s.redHigh ∨ e ∈ s.blueHigh ∨ e ∈ s.lowLow := by
  classical
  by_cases hx : s.high e.1
  · exact Or.inl (mem_filter.mpr ⟨he,hx⟩)
  by_cases hy : s.high e.2
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨he,hx,hy⟩))
  exact Or.inr (Or.inr (mem_filter.mpr ⟨he,hx,hy⟩))

open Classical in
theorem low_red {e : Edge i} (h : e ∈ s.lowLow) :
    name i s.c e.1 ∈ lowAt s.W (halfUp (dim s.W)) :=
  ⟨(s.normalized_ends (mem_filter.mp h).1).1, (mem_filter.mp h).2.1⟩

open Classical in
theorem low_blue {e : Edge i} (h : e ∈ s.lowLow) :
    name i s.c e.2 ∈ lowAt s.W (halfUp (dim s.W)) :=
  ⟨(s.normalized_ends (mem_filter.mp h).1).2, (mem_filter.mp h).2.2⟩

/-- Both high arms meet the same uniform lower-mode predicate, in original coordinates. -/
theorem high_masks (hd : 2 ≤ d) {b : ℕ} (hb : s.fmt ≤ b) :
    HighMask d L (splitFmt (I d) b) i s.redHigh ∧
      HighMask d L (splitFmt (I d) b) i s.blueHigh := by
  classical
  let N := normalizedSet (I d)
  let X := highLabels s.W
  have sub : X ⊆ N := fun _ hx => hx.1
  have hN : Fmt N (splitFmt (I d) b) := normalized_splitFmt _ _
  have hX : Fmt X (splitFmt (I d) b) := ((s.format.mono hb).high _).mono
    ((Nat.le_add_left ..).trans (le_max_right ..))
  have hn : dim N ≤ 2*d := by simpa only [N,Fintype.card_fin, show 2*(d+1)-2=2*d by omega] using BareEndpointRank.dim_normalized (I d)
  have hx : dim X ≤ 2*d-2 := by
    have h := (s.format.mono hb).dim_high (show 3 ≤ Fintype.card (I d) by simp [I]; omega)
    change dim X ≤ _ at h
    simpa only [Fintype.card_fin,show 2*(d+1)-4=2*d-2 by omega] using h
  constructor
  · refine ⟨s.c,X,N,hX,hN,sub,(fun _ h => h),by omega,hn,(min_le_left ..).trans hx,fun e he => ?_⟩
    exact ⟨(mem_filter.mp he).2,(s.normalized_ends (mem_filter.mp he).1).2⟩
  · refine ⟨s.c,N,X,hN,hX,(fun _ h => h),sub,hn,by omega,(min_le_right ..).trans hx,fun e he => ?_⟩
    exact ⟨(s.normalized_ends (mem_filter.mp he).1).1,(mem_filter.mp he).2.2⟩

end Node

/-- A zero-dimensional witness support costs only a bounded number of original complete
rectangles; no cap for the projected family and no injectivity of the assigned matrix. -/
theorem zero_card {i : Input d L} (s : Node i) (hd : 0 < d) {b : ℕ} (hb : s.fmt ≤ b)
    (h0 : dim s.W = 0) :
    s.E.card ≤ (projFmt (Witness (I d)) b * projFmt (Witness (I d)) b)^Fintype.card (Witness (I d)) *
      (max 2 L * i.R^(2*d-1)) := by
  classical
  have hrel := Terminal.relations_of_rank_zero (K := ℝ) h0 (subsetRelation (K := ℝ) (s.format.mono hb))
  obtain ⟨T,hST,hT⟩ := Terminal.cover_of_relations hrel
  refine (finite_matrix_bill i.A.Q i.hdim i.hpos i.hneg i.hX i.hY s.eligible
    (A := model i) s.c hd i.R_one T s.W ?_).trans (Nat.mul_le_mul_right _ hT)
  intro z hz
  exact ⟨(s.liveEnds z hz).1, (s.liveEnds z hz).2, s.w z, hST (s.assigned_mem z hz), s.assigned z hz⟩

abbrev strata (d L : ℕ) : Strata (Fam d L) where
  Node i := Node i
  edges s := s.E
  eligible s := s.eligible
  rank s := s.rank
  fmt s := s.fmt

private theorem diag_price {i : Input d L} (hd : 0 < d) {ε : ℝ} (hε : 0 ≤ ε) :
    (i.X.card:ℝ) ≤ price d d i.R ε := by
  have hr : (1:ℝ) ≤ i.R := by exact_mod_cast i.R_one
  calc (i.X.card:ℝ) ≤ (i.R:ℝ)^d := by exact_mod_cast i.hX.size
       _ = (i.R:ℝ)^((d:ℕ):ℝ) := (Real.rpow_natCast ..).symm
       _ ≤ price d d i.R ε := by
         apply Real.rpow_le_rpow_of_exponent_le hr
         have : d ≤ d+d-1 := by omega
         exact le_trans (Nat.cast_le.mpr this) (le_add_of_nonneg_right hε)

/-- Only physical coincidences are billed directly in the finite root cover. -/
theorem roots (d L : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 ≤ ε) : Roots (strata d L) ε := by
  classical
  refine ⟨Node.rankBound d,rootFmt (I d),Fintype.card (C d),1,1,by norm_num,?_⟩
  intro i _
  let D := ordinaryAtlas (model i) i.hX i.hY (show (Fam d L).flags i ⊆ _ from fun _ h ↦ h)
  let root (c : C d) : Node i := {
    c := c
    W := simpleCone (I d)
    fmt := rootFmt (I d)
    format := fmt_simpleCone _
    cone := fun _ h => h
    E := D.part c
    eligible := D.part_subset c
    w := fun e => if h : e ∈ D.part c then D.witness c ⟨e,h⟩ else 0
    liveEnds := D.part_valid c
    assigned := fun e he => by simpa only [dif_pos he] using D.witness_valid c ⟨e,he⟩ }
  let enum := Fintype.equivFin (C d)
  refine ⟨⟨Fintype.card (C d),fun k => root (enum.symm k),le_rfl,fun k => (root _).rank_le,
    fun _ => le_rfl,D.diag,?_,?_⟩⟩
  · rw [one_mul]; apply le_trans _ (diag_price (i := i) hd hε)
    exact_mod_cast D.diag_le.trans (min_le_left ..)
  · intro e he
    by_cases h : e.1 = e.2
    · exact Or.inl (D.mem_diag.mpr ⟨he,h⟩)
    obtain ⟨c,hc,-⟩ := D.cover e he h
    exact Or.inr ⟨enum c,by simpa [enum] using hc⟩

end Erdos1083.BareNode27
