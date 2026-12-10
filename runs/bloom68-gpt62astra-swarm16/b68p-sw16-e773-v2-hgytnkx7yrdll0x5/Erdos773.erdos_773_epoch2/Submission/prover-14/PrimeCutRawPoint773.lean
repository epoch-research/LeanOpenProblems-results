import Submission.PrimeCutReady773
import Submission.FlatRawPoint773
import Submission.NativeTails773

/-! # The original cut feeds the native fourth-moment and finite raw-peak theorems

`Ready` provides the estimates on ordered pairs; `halfDraw` only reindexes their original
weights. The three native magnitudes, signed lags, physical words and erased-lag law are those
used by `rawAt_pow`. No density, conditioned probability, count or tail is assumed.
-/
namespace Erdos773.FlatRawPoint
open Finset MiddleInput FrameWindowPhysical HalfLaw TriCRT
noncomputable section
set_option exponentiation.threshold 1024

/-- Native magnitude estimates give the actual f253 bounds for every original triple. -/
theorem minorFit_of_native {M : ℕ} {U : Finset Pair} {K : ℝ} (hK : 0 < K) (hg : PairGood U)
    (hm : ∀ u ∈ U.image halfRow, ∀ i, (M:ℝ)^2/K ≤ (FrameRectGood.mag i u:ℝ) ∧
      (FrameRectGood.mag i u:ℝ) ≤ K*(M:ℝ)^2) : MinorFit M U K := by
  intro x hx t ht
  obtain ⟨b,hb,z,_,rfl⟩ := mem_ofPairs.mp hx
  let F := originalFrame (FrameWindowPhysical.label b z)
  have h := originalFrame_coords (good_label (hg b hb) z)
  have he : (F.m,F.n) = halfRow b := Prod.ext h.1 h.2
  obtain ⟨i,eq⟩ : ∃ i : Fin 3, t = FrameRectGood.mag i (F.m,F.n) := by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  rw [he] at eq
  obtain ⟨lo,hi⟩ := hm _ (mem_image_of_mem _ hb) i
  rw [eq]; exact ⟨by simpa only [mul_comm K] using (div_le_iff₀ hK).mp lo,hi⟩

/-- Same natural ordered input, native physical trace on the signed half chart. -/
theorem rawAt_of_draw {M R B : ℕ} (hm : 2 ≤ M) (U : Finset Pair) (J : ℕ)
    (w : Fin 4 → Fin (M^1000) → ℝ) (hw : ∀ j i, |w j i| ≤ 1) (K C r d : ℝ)
    (L : FrameRectBad.DrawLaw (U.image halfRow) (lagSet (M^998) ∘ backRow)
      (rowProb J ∘ backRow) (kernel (M^998) ∘ backRow) K ((M:ℝ)^2) ((M:ℝ)^998) ((M:ℝ)^1000))
    (hU : U ⊆ Icc M (2*M) ×ˢ Icc M (2*M)) (hg : PairGood U)
    (hbox : U.image halfRow ⊆ FrameBox.box R ×ˢ FrameBox.box R) (hgn : ∀ u ∈ U.image halfRow, FrameBox.Good u)
    (hR : (R:ℝ) ≤ K*M) (hK : 1 ≤ K) (hk : K ≤ M)
    (hmag : ∀ u ∈ U.image halfRow, ∀ j, (M:ℝ)^2/K ≤ (FrameRectGood.mag j u:ℝ) ∧
      (FrameRectGood.mag j u:ℝ) ≤ K*(M:ℝ)^2)
    (hd : 1 ≤ d) (hW : 1 ≤ FlatBudgetFit.W (M^1000)) (hH : 25*FlatBudgetFit.invRho (M^1000) d ≤ (M:ℝ)^998)
    (hC : (27*K^4)^3 ≤ C) (hr : 10*C ≤ r*(1/FlatBudgetFit.invRho (M^1000) d))
    (hCr : 1 ≤ C) (hrr : 1 ≤ r) (hB : 0 < B) (hBM : B^4 ≤ M) (hBR : B^2 ≤ R)
    (hCg : FrameTraceFit.Cg M K ≤ C^4) (hCb : FrameTraceFit.Cb M K*(20*K^2)^4*r^1200 ≤ B)
    (hδ : 1/d ≤ ‖∑ b ∈ U, ((1/(J:ℝ)^2 : ℝ) : ℂ) * FrameWindowPhysical.rowMean M (M^1000) b
      (fun x => (Bias.evenExt (w 0) x : ℂ)) (fun x => (Bias.evenExt (w 1) x : ℂ))
      (fun x => (Bias.evenExt (w 2) x : ℂ)) (fun x => (Bias.evenExt (w 3) x : ℂ))‖) :
    MatchBudgetLaw.RawAt M (M^998) (M^1000) K r (w 2) := by
  have L' : FrameRectBad.DrawLaw (U.image halfRow) (lagSet (M^998) ∘ backRow)
      (rowProb J ∘ backRow) (kernel (M^998) ∘ backRow) K ((M:ℝ)^2) ((M^998:ℕ):ℝ) ((M^1000:ℕ):ℝ) :=
    by simpa only [Nat.cast_pow] using L
  have hp : PairParity U := fun b hb => (hg b hb).parity
  have hsub : (∑ b ∈ U,rowProb J b) ≤ 1 := (sum_backRow hp (rowProb J)).symm.le.trans L.row_subprob
  apply rawAt_pow hm U J w hw K C r d hU hg hsub (fun b hb => L.row_cap _ (mem_image_of_mem _ hb))
    hK hk (minorFit_of_native (zero_lt_one.trans_le hK) hg hmag) hd hW
    (by simpa only [Nat.cast_pow] using hH) hC hr hδ
  apply SlotTails.native_tails L' hm hK hk hB hBM hBR hbox hgn hR hmag _ primitiveFrame
    (fun _ hy => primitiveFrame_coords_rows hg hy) _ _ _ hrr
    (fun _ => FlatBudgetFit.tail hK hrr hCr hCg (Nat.cast_pos.mpr hB) hCb)
  intro u _ z hz
  have hz' := mem_erase.mp hz
  have hle : |z| ≤ ((M^998:ℕ):ℤ) := abs_le.mpr (mem_Icc.mp hz'.2)
  have hle' : z.natAbs ≤ M^998 := by exact_mod_cast (show (z.natAbs:ℤ) ≤ (M^998:ℕ) by simpa using hle)
  exact ⟨hz'.1, (by exact_mod_cast hle' : (z.natAbs:ℝ) ≤ (M^998:ℕ)).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hK)⟩
end
end Erdos773.FlatRawPoint

namespace Erdos773.PrimeCut
open Finset HalfLaw
set_option exponentiation.threshold 2048

/-- Same unconditioned weights on the injectively reindexed ordered pairs. -/
theorem Ready.halfDraw {m : ℕ} {p : Finset ℕ} {D : ℝ} (ready : Ready m p D) :
    FrameRectBad.DrawLaw ((cutPairs p D).image halfRow) (FlatRawPoint.lagSet (m^998) ∘ backRow)
      (rowProb p ∘ backRow) (FlatRawPoint.kernel (m^998) ∘ backRow)
      (geom m p.card D) ((m:ℝ)^2) ((m:ℝ)^998) ((m:ℝ)^1000) := by
  have hm := ready.Mpos
  have hh : 0 < m^998 := pow_pos hm _
  have hK := (by norm_num : (1:ℝ) ≤ 64).trans ready.K_le
  have hp : PairParity (cutPairs p D) := fun b hb => (ready.good b hb).parity
  refine ⟨zero_le_one.trans hK,by positivity,by positivity,by rw [← pow_add],
    fun _ _ => by dsimp [rowProb]; positivity,?_,?_,fun _ _ z _ => FrameWindow.lagWeight_nonneg _ z,
    fun _ _ => FrameWindow.lagWeight_nonzero_total hh,?_⟩
  · exact (sum_backRow hp (rowProb p)).trans_le ready.subprob
  · rintro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    exact ready.atom b hb
  · intro _ _ z _
    change FrameWindow.lagWeight (m^998) z ≤ geom m p.card D/(m:ℝ)^998
    simpa only [Nat.cast_pow] using
      (FrameWindow.lagWeight_le hh z).trans (div_le_div_of_nonneg_right hK (Nat.cast_nonneg _))

/-- The finite `Ready` interface supplies *all* original and signed half-row geometry.
Only scalar window/trace room and the disposable four-word row hit remain. -/
theorem Ready.rawAt {m : ℕ} {p : Finset ℕ} {D C r : ℝ} {B : ℕ} (ready : Ready m p D)
    (hm : 2 ≤ m) (hk : geom m p.card D ≤ m) (w : Terminal.Words (m^1000))
    (hw : ∀ j i, |w j i| ≤ 1) (hW : 1 ≤ FlatBudgetFit.W (m^1000))
    (hH : 25*FlatBudgetFit.invRho (m^1000) (2*D) ≤ (m:ℝ)^998)
    (hC : (27*(geom m p.card D)^4)^3 ≤ C) (hr : 10*C ≤ r*(1/FlatBudgetFit.invRho (m^1000) (2*D)))
    (hCr : 1 ≤ C) (hrr : 1 ≤ r) (hB : 0 < B) (hBM : B^4 ≤ m) (hB2 : B^2 ≤ m)
    (hCg : FrameTraceFit.Cg m (geom m p.card D) ≤ C^4)
    (hCb : FrameTraceFit.Cb m (geom m p.card D)*(20*(geom m p.card D)^2)^4*r^1200 ≤ B)
    (hδ : 1/(2*D) ≤ ‖∑ b ∈ cutPairs p D, (rowProb p b:ℂ) * FrameWindowPhysical.rowMean m (m^1000) b
      (GenuinePrimeCut.cword (w 0)) (GenuinePrimeCut.cword (w 1))
      (GenuinePrimeCut.cword (w 2)) (GenuinePrimeCut.cword (w 3))‖) :
    MatchBudgetLaw.RawAt m (m^998) (m^1000) (geom m p.card D) r (w 2) := by
  let K := geom m p.card D
  have h2 : 2 ≤ K := (by norm_num : (2:ℝ) ≤ 64).trans ready.K_le
  refine FlatRawPoint.rawAt_of_draw (R := 2*m) hm _ p.card w hw K C r (2*D) ready.halfDraw
    ready.box ready.good ?_ ?_ ?_ (one_le_two.trans h2) hk ?_ (by linarith [ready.D_one]) hW hH
    hC hr hCr hrr hB hBM (by omega) hCg hCb hδ
  · intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    rw [show halfRow b = half b by rfl]
    exact mem_product.mpr ⟨mem_Icc.mpr (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using abs_le.mp (ready.signs b hb).1),
      mem_Icc.mpr (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using abs_le.mp (ready.signs b hb).2)⟩
  · intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    exact ready.coparity b hb
  · push_cast; exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  · intro u hu i
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    fin_cases i <;> first | exact ready.mags b hb 0 | exact ready.mags b hb 1 | exact ready.mags b hb 2

end Erdos773.PrimeCut
