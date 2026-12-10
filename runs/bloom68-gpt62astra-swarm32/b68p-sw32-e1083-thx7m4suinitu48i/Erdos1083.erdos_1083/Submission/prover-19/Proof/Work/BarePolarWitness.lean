import Submission.Proof.Work.BareTraceAdapter
import Submission.Proof.Work.FiniteAtlas
import Submission.Proof.Work.SplitLineModel
import Submission.Proof.Work.CanonicalBill

/-! # A finite normalized atlas on actual bare polar flags

The lists and all pair masks remain lists of genuine parent subspaces. `ordinaryAtlas`
partitions **any selected subset** of the original non-exempt flags. Its witnesses are in
exactly the product-indexed cone/trace used by the real rank estimates. A single witness
never inserts a false cross edge; a finite set of witnesses is priced at parent scale
without treating artificial colors, projected lists, or exceptional cliques as original.
-/
noncomputable section
namespace Erdos1083.BarePolarWitness
open BareWitness BareNormalize SplitLineModel
open PolarClaims5 (Space Perp Good ordinary mem_flags)
open QuadricCore (Carrier)
open Module QuadraticMap
open scoped Matrix BigOperators

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (A : Model B ι)

/-- The marker is a single total function of the actual subspace, independent of the edge. -/
abbrev coord (c : Chart ι) (U : Space V) : ι ⊕ ι → ℝ := marker c (A.v U) (A.w U)

/-- Both incidences and the high mask are evaluated only on live endpoints. -/
abbrev live (c : Chart ι) (U : Space V) : Prop := diff c (A.v U) (A.w U) ≠ 0

/-- A fixed real witness wall cuts the full (not projected) normalized trace. -/
abbrev trace (c : Chart ι) (W : Set (ι × ι → ℝ)) (U : Space V) : Set (ι × ι → ℝ) :=
  BareRankGlue.Trace W (coord A c U ∘ Sum.inl) (coord A c U ∘ Sum.inr)

/-- Whole canonical lines are uniquely recovered from normalized markers. -/
theorem coord_injOn (c : Chart ι) : Set.InjOn (coord A c) {U | Carrier B 0 U} := by
  intro U hU T hT he
  exact A.eq_of_proportional U T hU hT (proportional_of_marker_eq c he)

theorem normalized (c : Chart ι) {U : Space V} (hU : Carrier B 0 U) (h : live A c U) :
    BareRankGlue.Normalized (coord A c U ∘ Sum.inl) (coord A c U ∘ Sum.inr) :=
  BareTraceAdapter.marker_normalized c (A.nullGram U hU) h

/-- Shared trace membership tests actual perpendicularity, including when the endpoints
are equal. The two trace walls can be different. -/
theorem common_perp (c : Chart ι) {U T : Space V} (hU : Carrier B 0 U) (hT : Carrier B 0 T)
    (u : live A c U) (t : live A c T) {W Z : Set (ι × ι → ℝ)} {m : ι × ι → ℝ}
    (hu : m ∈ trace A c W U) (ht : m ∈ trace A c Z T) : Perp B U T := by
  obtain ⟨_,hm,hx⟩ := (BareTraceAdapter.mem_trace_marker_iff W c (A.nullGram U hU) u m).mp hu
  have hy := ((BareTraceAdapter.mem_trace_marker_iff Z c (A.nullGram T hT) t m).mp ht).2.2
  exact (A.perp_iff U T hU hT).mpr ((compatible_of_tests hm hx hy).trans (twist_dot ..))

/-- Every distinct perpendicular pair has a live, normalized, real cone witness. -/
theorem incidence_iff {U T : Space V} (hU : Carrier B 0 U) (hT : Carrier B 0 T) (ne : U ≠ T) :
    Perp B U T ↔ ∃ c, (live A c U ∧ live A c T) ∧ ∃ m : ι × ι → ℝ,
      m ∈ trace A c (BareRankGlue.simpleCone ι) U ∧ m ∈ trace A c (BareRankGlue.simpleCone ι) T := by
  constructor
  · intro h
    have hn := mt (A.eq_of_proportional U T hU hT) ne
    obtain ⟨c,hu,ht,M,hm,hm'⟩ := (BareNormalize.incidence_iff (A.v_ne U hU) (A.w_ne U hU) hn
      (A.nullGram U hU) (A.nullGram T hT)).mp ((A.perp_iff U T hU hT).mp h)
    let m := Function.uncurry M
    exact ⟨c,⟨hu,ht⟩,m,(BareTraceAdapter.fiber_iff_mem_root_trace _ m).mp hm,
      (BareTraceAdapter.fiber_iff_mem_root_trace _ m).mp hm'⟩
  · rintro ⟨c,⟨hu,ht⟩,m,hm,hm'⟩
    exact common_perp A c hU hT hu ht hm hm'

/-- A bilinear evaluation on the fixed normalized endpoint chart. For fixed opposite
label the proper/full tests are homogeneous linear polynomials, independently of pivot. -/
def eval (x y : ι ⊕ ι → ℝ) : ℝ :=
  (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inr) + (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inl)

/-- Exact scalar cut on either shore, including the diagonal and even unused slots. -/
theorem eval_eq (c : Chart ι) (U T : Space V) :
    eval (coord A c U) (coord A c T) =
      2 * scale (diff c (A.v U) (A.w U)) * scale (diff c (A.v T) (A.w T)) *
        ((A.v U) ⬝ᵥ (A.v T) - (A.w U) ⬝ᵥ (A.w T)) := by
  change leftVec c (A.v U) (A.w U) ⬝ᵥ sumVec c (A.v T) (A.w T) +
    sumVec c (A.v U) (A.w U) ⬝ᵥ leftVec c (A.v T) (A.w T) = _
  simp only [leftVec,sumVec,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  generalize scale (diff c (A.v U) (A.w U)) = a
  generalize scale (diff c (A.v T) (A.w T)) = b
  simp only [diff,plus,sub_dotProduct,dotProduct_add,add_dotProduct,dotProduct_sub,twisted,twist_dot]
  ring

theorem perp_iff_eval_zero (c : Chart ι) {U T : Space V} (hU : Carrier B 0 U) (hT : Carrier B 0 T) :
    Perp B U T ↔ eval (coord A c U) (coord A c T) = 0 := by
  rw [A.perp_iff U T hU hT,eval_eq]
  simp [scale_ne_zero, sub_eq_zero]

/-- One exact disjoint atlas for any original parent mask. -/
def ordinaryAtlas {d R L : ℕ} {X Y : Finset (Space V)} {S : Finset (Space V × Space V)}
    (hX : Good (Carrier B) d 0 R X) (hY : Good (Carrier B) d 0 R Y)
    (hS : S ⊆ ordinary B d 0 0 R L X Y) : FiniteAtlas.Data S X Y
      (fun c z => live A c z.1 ∧ live A c z.2)
      (fun c z m => m ∈ trace A c (BareRankGlue.simpleCone ι) z.1 ∧
        m ∈ trace A c (BareRankGlue.simpleCone ι) z.2) := by
  have hz (z) (h : z ∈ S) := mem_flags.mp (hS h)
  refine FiniteAtlas.ofCover (fun z h => Finset.mem_product.mpr ⟨(hz z h).1,(hz z h).2.1⟩) ?_
  intro z h hn
  obtain ⟨hu,ht,hp,_⟩ := hz z h
  exact (incidence_iff A (hX.mem_carrier _ hu) (hY.mem_carrier _ ht) hn).mp hp

omit [Fintype ι] [DecidableEq ι] in
theorem card_chart (ι : Type*) [Fintype ι] : Fintype.card (Chart ι) = 2 * (Fintype.card ι)^2 := by
  simp [Chart,pow_two]; ring

section Price
variable [FiniteDimensional ℝ V] {d R L k : ℕ} (Q : QuadraticForm ℝ V)
    (dim : finrank ℝ V = 2*d+2) (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1)
    {X Y : Finset (Space V)} (hX : Good (Carrier (associated Q)) d 0 R X)
    (hY : Good (Carrier (associated Q)) d 0 R Y) {S : Finset (Space V × Space V)}
    (hS : S ⊆ ordinary (associated Q) d 0 0 R L X Y)

/-- The original diagonal and the exact number of chart parts. This uses no lower bound
on sizes of either color. -/
theorem heavy_chart :
    let A := modelOfSplit Q dim hp hn
    let D := ordinaryAtlas A hX hY hS
    ∃ c, S.card ≤ min X.card Y.card + 2*(d+1)^2 * (D.part c).card := by
  dsimp only
  let D := ordinaryAtlas (modelOfSplit Q dim hp hn) hX hY hS
  have hcount : Fintype.card (Chart (Fin (d+1))) = 2*(d+1)^2 := by rw [card_chart,Fintype.card_fin]
  obtain ⟨c,h⟩ := D.exists_heavy (by rw [hcount]; positivity)
  rw [hcount] at h
  exact ⟨c,h.trans ((Nat.add_le_add_right D.diag_le _))⟩

include dim hp hn hX hY hS

/-- A zero-dimensional witness that covers an arbitrary selected original mask costs
one ordinary rectangle, with the original rich/exempt test, not an artificial clique. -/
theorem one_matrix_bill {A : Model (associated Q) ι} (c : Chart ι) (hd : 0 < d) (hR : 1 ≤ R)
    (W : Set (ι × ι → ℝ)) (m : ι × ι → ℝ)
    (h : ∀ z ∈ S, live A c z.1 ∧ live A c z.2 ∧ m ∈ trace A c W z.1 ∧ m ∈ trace A c W z.2) :
    S.card ≤ max 2 L * R^(2*d-1) := by
  simpa only [Nat.sub_zero,two_mul] using CanonicalBill.split_rectangle hd hd hR Q dim hp hn hX hY S hS (by
    intro z hz y hy
    exact common_perp A c (hX.mem_carrier _ (mem_flags.mp (hS hz)).1)
      (hY.mem_carrier _ (mem_flags.mp (hS hy)).2.1) (h z hz).1 (h y hy).2.1 (h z hz).2.2.1 (h y hy).2.2.2)

/-- A fixed finite witness stratum is charged only by its true number of witnesses. -/
theorem finite_matrix_bill {A : Model (associated Q) ι} (c : Chart ι) (hd : 0 < d) (hR : 1 ≤ R)
    (Z : Finset (ι × ι → ℝ)) (W : Set (ι × ι → ℝ))
    (h : ∀ z ∈ S, live A c z.1 ∧ live A c z.2 ∧ ∃ m ∈ Z,
      m ∈ trace A c W z.1 ∧ m ∈ trace A c W z.2) : S.card ≤ Z.card * (max 2 L * R^(2*d-1)) := by
  classical
  let part (m : ι × ι → ℝ) := S.filter fun z => m ∈ trace A c W z.1 ∧ m ∈ trace A c W z.2
  have sub : S ⊆ Z.biUnion part := by
    intro z hz
    obtain ⟨m,hm,hh⟩ := (h z hz).2.2
    exact Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_filter.mpr ⟨hz,hh⟩⟩
  have H (m : ι × ι → ℝ) : (part m).card ≤ max 2 L * R^(2*d-1) := by
    apply one_matrix_bill Q dim hp hn hX hY ((Finset.filter_subset _ _).trans hS) c hd hR W m
    intro z hz
    obtain ⟨h0,hh⟩ := Finset.mem_filter.mp hz
    exact ⟨(h z h0).1,(h z h0).2.1,hh⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le).trans (by simpa using Finset.sum_le_sum (s := Z) (fun m _ => H m)))

end Price
end Erdos1083.BarePolarWitness
