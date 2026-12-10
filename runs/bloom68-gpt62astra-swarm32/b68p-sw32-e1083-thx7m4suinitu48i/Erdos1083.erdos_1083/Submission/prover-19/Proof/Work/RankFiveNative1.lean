import Submission.Proof.Work.SplitRoot32
import Submission.Proof.Work.SplitHom2
import Submission.Proof.Work.QuadCorePackages21
import Submission.Proof.ConeDep17
import Submission.Proof.RealSupport29

/-! # Native row geometry for the one-sided rank-five branch

In `T : SplitRoot32.Charts i X Y 1 0`, the red testers have order `e` and
vector dimension `e+2`, whereas the blue sites are normalized points on null
lines. The blue cut has **zero** rows. Thus its homogeneous chart is an
*equivalence onto the original ambient space*, not an independently chosen
parametrization of a test flat.

`native` packages the ranks and the normalized traces needed on one mask `E`.
The polynomial query and the homogeneous null trace are identified on the
caller's very same set `s`, at every site, not merely on the finite markers.
There is no inference of high dimension from the number of edges. This file
needs neither a regularity certificate for `s` nor a pricing theorem. -/

noncomputable section
namespace Erdos1083.RankFiveNative1
open Module PolarClaims5 PolarForest32 SplitRoot32 QuadCorePackages21 MvPolynomial
open scoped Classical

/-- Original labels occurring in the mask; in particular no tester is added. -/
abbrev rows {α β : Type*} (E : Finset (α × β)) := E.image Prod.fst
abbrev cols {α β : Type*} (E : Finset (α × β)) := E.image Prod.snd

abbrev Aff (d : ℕ) := Fin (SplitEndpoint32.width d 0) → ℝ
abbrev Hom (d : ℕ) := Option (Fin (SplitEndpoint32.width d 0)) → ℝ

variable {d e L : ℕ} {i : SplitInput RealCanon d e 0 L} {X Y : Finset (Space i.A.V)}

/-- Precisely the zero-row equivalence of the supplied blue chart. -/
abbrev chartEquiv (T : Charts i X Y 1 0) : Hom d ≃ₗ[ℝ] i.A.V :=
  SplitHom2.zeroEquiv T.blue (SplitEndpoint32.chart T.blue i.hdim)

abbrev plane (T : Charts i X Y 1 0) (U : Space i.A.V) :=
  cut (AmbientForm i.A) (chartEquiv T).toLinearMap U
abbrev form (T : Charts i X Y 1 0) : LinearMap.BilinForm ℝ (Hom d) := sectionForm (AmbientForm i.A) (chartEquiv T).toLinearMap
abbrev mark (T : Charts i X Y 1 0) (b : Space i.A.V) := ConeDep17.gradeOne (T.by' b)

/-- The affine preimage of the *homogeneous* null section on the given source.
The grouping here is literal `ConedPatch17.nullTrace s (plane T U) (form T)`
when the regular-patch client is imported; we do not depend on that client. -/
abbrev rowTrace (T : Charts i X Y 1 0) (s : Set (Aff d)) (U : Space i.A.V) : Set (Aff d) :=
  {z | (z ∈ s ∧ ConeDep17.gradeOne z ∈ plane T U) ∧
    form T (ConeDep17.gradeOne z) (ConeDep17.gradeOne z) = 0}

/-- Geometric contract. `dimCut` and `hrr` concern the pullback of the polar
of the **original** red carrier. `dim` and `nonflat` concern the carrier itself. -/
structure Native (T : Charts i X Y 1 0) (E : Finset (Space i.A.V × Space i.A.V))
    (s : Set (Aff d)) : Prop where
  symm : LinearMap.BilinForm.IsSymm (AmbientForm i.A)
  nondeg : (AmbientForm i.A).Nondegenerate
  form_symm : LinearMap.BilinForm.IsSymm (form T)
  epos : 0 < e
  hm : 2 ≤ (d-e)+d
  hH : finrank ℝ (Hom d) = (d-e)+d+1+(e+1)
  red : rows E ⊆ i.X
  blue : cols E ⊆ i.Y
  ends : E ⊆ rows E ×ˢ cols E
  trueFlag : ∀ a ∈ E, Perp (AmbientForm i.A) a.1 a.2
  dim : ∀ U ∈ rows E, finrank ℝ U = e+2
  nonflat : ∀ U ∈ rows E, 3 ≤ finrank ℝ (LinearMap.BilinForm.restrict (AmbientForm i.A) U).range
  dimCut : ∀ U ∈ rows E, finrank ℝ (plane T U) = (d-e)+d
  hrr : ∀ U ∈ rows E, 5 ≤ finrank ℝ ((form T).restrict (plane T U)).range
  grade : ∀ w : Hom d, T.blue.ell (chartEquiv T w) = w none
  lift : ∀ z : Aff d, chartEquiv T (ConeDep17.gradeOne z) = (SplitEndpoint32.chart T.blue i.hdim).F z
  cut_iff : ∀ (U : Space i.A.V) (z : Aff d), ConeDep17.gradeOne z ∈ plane T U ↔ eval z (T.blueEq U) = 0
  patchNull : ∀ z ∈ s, form T (ConeDep17.gradeOne z) (ConeDep17.gradeOne z) = 0
  trace_eq : ∀ U, rowTrace T s U = s ∩ {z | eval z (T.blueEq U) = 0}
  high : ∀ U ∈ rows E, Strat.Block.ProjGE (rowTrace T s U) ((d-e)+d-2)
  blueDim : ∀ b ∈ cols E, finrank ℝ b = 1
  blueNull : ∀ b ∈ cols E, Perp (AmbientForm i.A) b b
  point : ∀ b ∈ cols E, T.by' b ∈ s
  hx : ∀ b : cols E, chartEquiv T (mark T b.val) ∈ b.val
  hq : ∀ b : cols E, form T (mark T b.val) (mark T b.val) = 0

/-- All rank-five native inputs from the actual one-sided parent chart, the
selected original flags, and the measured high traces on `s`. Valid also for
`E = ∅`; no high hypothesis on unused labels and no chart re-selection. -/
theorem native (T : Charts i X Y 1 0) (E : Finset (Space i.A.V × Space i.A.V)) (s : Set (Aff d))
    (he : 2 ≤ d-e) (hepos : 0 < e) (mask : E ⊆ (splitFamily RealCanon d e 0 L).flags i)
    (ends : E ⊆ X ×ˢ Y) (root : s ⊆ T.blueRoot) (point : ∀ b ∈ cols E, T.by' b ∈ s)
    (hi : ∀ U ∈ rows E, Strat.Block.ProjGE (s ∩ {z | eval z (T.blueEq U) = 0}) ((d-e)+d-2)) :
    Native T E s := by
  let P : LinearMap.BilinForm ℝ i.A.V := AmbientForm i.A
  let C := SplitEndpoint32.chart T.blue i.hdim
  have hs : P.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ i.A.Q⟩
  have hn : P.Nondegenerate := by
    change (QuadraticMap.associated i.A.Q).Nondegenerate
    rw [QuadraticMap.nondegenerate_associated_iff, QuadraticMap.nondegenerate_iff_radical_eq_bot,
      ← Submodule.finrank_eq_zero]
    have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := i.A.Q)
    rw [i.hpos, i.hneg, i.hdim] at h
    omega
  have usedX : rows E ⊆ X := by
    intro U hU
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hU
    exact (Finset.mem_product.mp (ends ha)).1
  have usedY : cols E ⊆ Y := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_product.mp (ends ha)).2
  have dim (U) (hU : U ∈ rows E) : finrank ℝ U = e+2 := T.red_rank U (usedX hU)
  have nf (U) (hU : U ∈ rows E) : 3 ≤ PolarSection.formRank P U := by
    have hc : QuadricCore.Carrier P e U := i.hX.mem_carrier U (T.red_original (usedX hU))
    rcases hc with ⟨_, h⟩ | ⟨⟨g⟩, _⟩
    · have := dim U hU; omega
    · exact g.finrank_range_ge (QuadricCore.restrict_symm P hs U)
  have ranks (U) (hU : U ∈ rows E) : finrank ℝ (plane T U) = (d-e)+d ∧
      5 ≤ finrank ℝ ((form T).restrict (plane T U)).range := by
    obtain ⟨hd, hr, h5⟩ := SplitHom2.oneSided_nonnull_ranks T.blue C hs hn i.hdim
      ⟨U, usedX hU⟩ (dim U hU) (nf U hU) he
    exact ⟨hd.trans (Nat.add_comm ..), h5.trans hr⟩
  have blueDim (b) (hb : b ∈ cols E) : finrank ℝ b = 1 := T.blue_rank b (usedY hb)
  have blueNull (b) (hb : b ∈ cols E) : Perp P b b := by
    have hc : QuadricCore.Carrier P 0 b := i.hY.mem_carrier b (T.blue_original (usedY hb))
    rcases hc with ⟨h, _⟩ | ⟨_, h⟩
    · exact (perp_iff P b b).mpr h
    · have := blueDim b hb; omega
  have cutIff (U : Space i.A.V) (z : Aff d) : ConeDep17.gradeOne z ∈ plane T U ↔ eval z (T.blueEq U) = 0 :=
    (SplitHom2.gradeOne_mem_cut_iff T.blue C z U).trans (SplitEndpoint32.eval_hit T.blue i.hdim U z).symm
  have null (z) (hz : z ∈ s) : form T (ConeDep17.gradeOne z) (ConeDep17.gradeOne z) = 0 :=
    (SplitHom2.sectionForm_gradeOne T.blue C z).trans ((SplitEndpoint32.mem_root T.blue i.hdim z).mp (root hz) rfl)
  have tr (U) : rowTrace T s U = s ∩ {z | eval z (T.blueEq U) = 0} := by
    ext z
    exact ⟨fun ⟨⟨hz, hL⟩, _⟩ ↦ ⟨hz, (cutIff U z).mp hL⟩,
      fun ⟨hz, hq⟩ ↦ ⟨⟨hz, (cutIff U z).mpr hq⟩, null z hz⟩⟩
  refine { symm := hs, nondeg := hn, form_symm := LinearMap.BilinForm.isSymm_iff.mpr (SplitHom2.sectionForm_symm T.blue C hs),
           epos := hepos, hm := by omega, hH := ?_,
           red := usedX.trans T.red_original, blue := usedY.trans T.blue_original, ends := ?_,
           trueFlag := fun _ ha ↦ (mem_flags.mp (mask ha)).2.2.1, dim := dim, nonflat := nf,
           dimCut := fun U hU ↦ (ranks U hU).1, hrr := fun U hU ↦ (ranks U hU).2,
           grade := C.ell_homLift, lift := C.homLift_gradeOne, cut_iff := cutIff, patchNull := null,
           trace_eq := tr, high := fun U hU ↦ (tr U).symm ▸ hi U hU,
           blueDim := blueDim, blueNull := blueNull, point := point, hx := ?_,
           hq := fun b ↦ null _ (point b.val b.property) }
  · rw [(chartEquiv T).finrank_eq, i.hdim]; omega
  · exact fun a ha ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
  · intro b
    let v : Y := ⟨b.val, usedY b.property⟩
    change C.homLift (RootSlice.gradeOne (SplitEndpoint32.point T.blue i.hdim v.val)) ∈ v.val
    rw [SplitEndpoint32.point_val]
    exact SplitHom2.homLift_marker_mem T.blue C v

end Erdos1083.RankFiveNative1
