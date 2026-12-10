import Submission.LiveLoops13
import Submission.NativeMixed13
import Submission.CoreLow16
import Submission.RawMasks19


namespace Erdos101.GainWords13.Motifs
open FourLift CurveChange13 LiftData12 Filter Finset TauCeti Matrix
open scoped Classical
universe u v
variable {E X J:Type*} [Field E] [CharZero E] {p:X→Fin 3→E} {κ:ℕ→Type u} {ρ:ℕ→Type v}
  {Z:ℕ→Type*} [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)] [∀n,Fintype (Z n)] [Fintype J]
  [∀n,DecidableEq (κ n)] [∀n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {e:E→+*ℝ} {T:Test e} (A:Motifs D J Z)


private theorem late_tol (δ:ℝ) (hδ:0<δ) : ∀ᶠ j in atTop, RobustCatalog.tol j ≤ Web.Core.tolerance δ := by
  have hx : (0:ℝ)<Web.Core.tolerance δ := lt_min hδ (by norm_num)
  have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const hx
  filter_upwards [H] with j hj using (by simpa [RobustCatalog.tol,one_div] using hj.le)

include A in

theorem stable_forbidden [Nonempty X] (R:D.Stages T) (ht:Mixed29.TightUpper) (ha:Mixed29.NoBalanced)
    (supply:∀s t,0<s → ∃N,SieveRole28.Uniform.{u,v} s (max 1 D.M) t N) : False := by
  let B:=2*A.rounds
  let V:=A.m*Fintype.card J
  let G:=genus T.k T.F+T.O.degree
  let K:=Web.Core.chartRate D.M
  let S:=Web.Core.lossRate D.M R.δ
  let L:=FFEnd9.preK B V 48 G (R.d*K) G S+1
  let s:=LevelSample.gate L 48
  let t:=2*LevelSample.deg L 48
  have cv:=R.curve_eventually s t (supply s t (by dsimp only [s,LevelSample.gate]; omega))
  have mx:=R.residual_eventually.{0} ht ha (s*48)
  have win : ∀ᶠ j:ℕ in atTop, False := by
    filter_upwards [A.live_many R,late_tol _ R.positive,R.size_tends.eventually_ge_atTop (max 1 s),cv,mx] with j many small size curve rare
    let n:=R.t j
    let C:=R.core j
    let g:=D.tested_actual T n
    let Q:=C.quads g
    have nonemp : 0<C.V.card := (le_max_left ..).trans size
    let _ : Nonempty C.V := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_coe] using nonemp)
    let _ : Nonempty (Fin C.dim) := Fin.pos_iff_nonempty.mp ((R.dim j).symm ▸ R.rank_pos)
    let _ : Algebra T.k ℂ := T.complexConstants
    have Mpos : 0<D.M := by
      have hn := (card_le_univ C.V).trans (D.order n)
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,zero_mul] at hn; omega
    have hl : 2≤D.level n := (by omega : 2≤n+2).trans (D.growth n)
    let U₀ : C.H.Space ≃ₗ[T.F] (Fin C.dim→T.F) := (Module.finBasis T.F C.H.Space).equivFun
    obtain ⟨U,hh⟩ := Minimum9.minHeight_achieved T.hF C.H.site U₀
    have red := C.min_redraw T.hF T.exactConstants T.O g R.positive D.M Mpos hl (D.order n)
      ((R.loss j).trans small) (fun P hP=>R.stable j P (small.trans (min_le_left ..)) hP) U₀ U
    have gap : FFEnd9.preK B V 48 G (C.dim*K) G S<L := by rw [show C.dim=R.d from R.dim j]; exact Nat.lt_succ_self _
    obtain ⟨P,read⟩ := R.chart_matrix j U (fun _=>1)
    apply DeepBound19.alternative_forbidden T.hF T.O (Q.arrows U) (A.loops C U many) (Q.loads U) red L gap hh P
      (R.coord j 0) (R.coord j 1) (fun _=>1) (fun _=>one_ne_zero) _ _ _ _
    · intro a; simpa only [Q,C,Arrows9.Quads.arrows,Web.Core.quads,LiftData12.Stages.coord,Units.val_one,one_smul] using read a
    · simpa only [Fintype.card_coe] using (le_max_right _ _).trans size
    · apply RawMasks19.quads_chartMask
      intro p M hM w hw
      have H:=rare U (fun _=>1) p M hM w hw
      simp only [LiftData12.Stages.raw,Units.val_one,one_smul,Mixed29.mixed] at H
      simp only [Q,C,Web.Core.quads,RawResidue10.straddle,FFEnd9.cap]
      convert! H using 2
    · intro f hf hd
      have H:=curve f hf hd
      change s*_≤Fintype.card (R.core j).V
      convert! H using 2
      congr 1
      ext a
      simp only [mem_filter,mem_univ,true_and]
  exact Eventually.exists win |>.choose_spec

include A in

theorem native_forbidden [Nonempty X] [Algebra.EssFiniteType ℚ E] (e:E→+*ℝ)
    (ht:Mixed29.TightUpper) (ha:Mixed29.NoBalanced)
    (supply:∀s t,0<s → ∃N,SieveRole28.Uniform.{u,v} s (max 1 D.M) t N) : False := by
  obtain ⟨T,⟨R⟩⟩:=D.models_exist e
  exact A.stable_forbidden R ht ha supply

end Erdos101.GainWords13.Motifs


