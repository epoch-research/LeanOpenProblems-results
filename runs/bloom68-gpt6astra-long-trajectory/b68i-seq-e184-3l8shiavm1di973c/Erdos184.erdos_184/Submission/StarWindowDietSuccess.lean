import Submission.StarWindowDietColors

/-! # One positive-support color history passes ALL diets

The matrix union uses 16 Σm_i² and q Σm_i. Its total dimension is at most
17N², never the global palette times every host times an ambient dimension.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open StarWindowCutoff
lemma combined_scalar_allowance (D:ScaleData) :
    (7*(D.N:ℝ)+34*(D.N:ℝ)^2)*Real.exp (-D.s)≤D.scalarFailure := by
  have hN:0≤(D.N:ℝ):=Nat.cast_nonneg _
  have hq:0≤(D.q:ℝ):=Nat.cast_nonneg _
  have hcoef : 7*(D.N:ℝ)+34*(D.N:ℝ)^2≤(2^16:ℝ)*D.N*((D.Q:ℝ)+1) := by
    unfold ScaleData.Q
    push_cast
    nlinarith [mul_nonneg hN hq,sq_nonneg (D.N:ℝ)]
  exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
lemma color_scalar_allowance (D:ScaleData) : 34*(D.N:ℝ)^2*Real.exp (-D.s)≤D.scalarFailure := by
  have he:0≤7*(D.N:ℝ):=by positivity
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left he) (Real.exp_pos _).le).trans
    (combined_scalar_allowance D)
lemma complete_preprocessing_budget (D:ScaleData) :
    StarWindowSample.failureBudget D + 2*(D.N:ℝ)*Real.exp (-D.s) +
      (D.C6+34*(D.N:ℝ)^2*Real.exp (-D.s))≤D.preprocessingFailure := by
  have hs:=combined_scalar_allowance D
  unfold StarWindowSample.failureBudget ScaleData.preprocessingFailure
  nlinarith
end StarWindowPreprocess

namespace StarWindowPreprocess.Returned
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff StarWindowDiet StarWindowFiniteKernel
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {Ω P:Finset V} {D:ScaleData}
variable {Q:StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning}
variable {z:V→Bool} (C:Returned G D Q z)
variable (T:Gates D) (hN:Ω.card=D.N) (hP:P⊆Ω)
variable (hclosed:∀v∈P,∀w,G.Adj v w→w∈Ω)
variable (hz:0<(law (anchors G Q)).weight z) (hp:Passing G D Q z)

include hN in
lemma host_sum_real : (∑i:Host G Q,(hostOrder (home G Q) i:ℝ))≤D.N := by
  exact_mod_cast (by simpa only [hN] using host_sum G Q : (∑i:Host G Q,hostOrder (home G Q) i)≤D.N)
include hN in
lemma host_squares_real : (∑i:Host G Q,(hostOrder (home G Q) i:ℝ)^2)≤(D.N:ℝ)^2 := by
  have hm:=host_sum_real (Q:=Q) hN
  have hi(i:Host G Q):(hostOrder (home G Q) i:ℝ)≤D.N := by
    exact_mod_cast (by simpa only [hN] using host_order_le G Q i : hostOrder (home G Q) i≤D.N)
  calc
    _ ≤ ∑i:Host G Q,(D.N:ℝ)*hostOrder (home G Q) i := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [mul_le_mul_of_nonneg_right (hi i) (Nat.cast_nonneg (α:=ℝ) (hostOrder (home G Q) i))]
    _ = (D.N:ℝ)*∑i:Host G Q,(hostOrder (home G Q) i:ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (D.N:ℝ)*(D.N:ℝ) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    _ = _ := by ring

include T hN in
lemma summed_dimension :
    16*(∑i:Host G Q,(hostOrder (home G Q) i)^2)+D.q*(∑i:Host G Q,hostOrder (home G Q) i)≤17*D.N^2 :=
  dimension_bill _ _ _ (by simpa only [hN] using host_sum G Q) T.q_le_order

include T hN hP hclosed hz hp in
lemma all_color_failure : (C.colorLaw T.q_pos).prob (fun color=>¬C.ColorPass color)≤
    D.C6+34*(D.N:ℝ)^2*Real.exp (-D.s) := by
  let Pr:=(i:Host G Q)×Fin (16*hostOrder (home G Q) i)
  let Sh:=Host G Q×Fin D.q
  let priv:=fun (x:Pr) (color:C.ColorHistory)=>StarWindowDiet.Control (reference G Q z x.1)
    (C.terminals x.1 color (Sum.inl x)) (C.shadows x.1 color (Sum.inl x))
  let shared:=fun (x:Sh) (color:C.ColorHistory)=>StarWindowDiet.Control (reference G Q z x.1)
    (C.terminals x.1 color (Sum.inr x.2)) (C.shadows x.1 color (Sum.inr x.2))
  let U:ℝ:=StarWindowMask.Psi D.N (4*D.Rsm) (1/128)
  let W:ℝ:=StarWindowMask.Psi (2*(D.N:ℝ)^2/D.q) (4*D.Rsm) (1/128)
  let E:ℝ:=Real.exp (-D.s)
  have hU:0≤U:=StarWindowMask.Psi_nonneg (Nat.cast_nonneg _)
  have hW:0≤W:=StarWindowMask.Psi_nonneg (by positivity)
  have hE:0≤E:=(Real.exp_pos _).le
  have hpriv: (C.colorLaw T.q_pos).prob (fun color=>¬∀x:Pr,priv x color)≤16*(D.N:ℝ)^2*(U+2*E) := by
    apply (all_tests_failure _ priv (fun x=>(hostOrder (home G Q) x.1:ℝ)*(U+2*E))
      (fun x=>C.private_color_failure T hN hP hclosed hz hp x.1 x.2)).trans
    change (∑x:Pr,(hostOrder (home G Q) x.1:ℝ)*(U+2*E))≤_
    have he : (∑x:Pr,(hostOrder (home G Q) x.1:ℝ)*(U+2*E)) =
        16*(∑i:Host G Q,(hostOrder (home G Q) i:ℝ)^2)*(U+2*E) := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (host_squares_real (Q:=Q) hN) (by norm_num)) (by positivity)
  have hshared: (C.colorLaw T.q_pos).prob (fun color=>¬∀x:Sh,shared x color)≤(D.q:ℝ)*D.N*(W+2*E) := by
    apply (all_tests_failure _ shared (fun x=>(hostOrder (home G Q) x.1:ℝ)*(W+2*E))
      (fun x=>C.shared_color_failure T hN hP hclosed hz hp x.1 x.2)).trans
    have he : (∑x:Sh,(hostOrder (home G Q) x.1:ℝ)*(W+2*E)) =
        (D.q:ℝ)*(∑i:Host G Q,(hostOrder (home G Q) i:ℝ))*(W+2*E) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (host_sum_real (Q:=Q) hN) (Nat.cast_nonneg _)) (by positivity)
  have hi : (C.colorLaw T.q_pos).prob (fun color=>¬C.ColorPass color)≤
      (C.colorLaw T.q_pos).prob (fun color=>(¬∀x:Pr,priv x color)∨¬∀x:Sh,shared x color) := by
    apply prob_mono
    intro color hn
    by_contra hb
    simp only [not_or,not_not] at hb
    apply hn
    intro i c hc
    cases c with
    | inl x =>
      obtain ⟨j,c⟩:=x
      have he: j=i :=(private_active_iff _ _ _ _ _).mp hc
      subst j
      exact hb.1 ⟨i,c⟩
    | inr c => exact hb.2 (i,c)
  have hu:=prob_or_le (C.colorLaw T.q_pos) (fun color=>¬∀x:Pr,priv x color) (fun color=>¬∀x:Sh,shared x color)
  have hq:(D.q:ℝ)≤D.N:=by exact_mod_cast T.q_le_order
  have hqN:(D.q:ℝ)*D.N≤(D.N:ℝ)^2:=by nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) D.N)]
  have he:=mul_le_mul_of_nonneg_right hqN hE
  have hC:D.C6=16*(D.N:ℝ)^2*U+(D.q:ℝ)*D.N*W:=rfl
  rw [hC]
  change _ ≤_+34*(D.N:ℝ)^2*E
  nlinarith

include T hN hP hclosed hz hp in
theorem exists_diet_coloring : ∃color:C.ColorHistory,
    0<(C.colorLaw T.q_pos).weight color ∧ Proper C.family.paths color ∧
    (∀j,color j∈palette (hostOrder (home G Q)) D.q (C.family.block j)) ∧ C.ColorPass color := by
  have hn:D.C6+34*(D.N:ℝ)^2*Real.exp (-D.s)<1:=by
    have hs:=color_scalar_allowance D
    linarith [T.color_matrix,T.scalar_probability]
  obtain ⟨color,hc,hpass⟩:=exists_positive_outside (C.colorLaw T.q_pos) (fun color=>¬C.ColorPass color)
    ((C.all_color_failure T hN hP hclosed hz hp).trans_lt hn)
  exact ⟨color,hc,C.proper_supported T hN hP hclosed hz hp color hc,
    C.palette_supported T hN hP hclosed hz hp color hc,not_not.mp hpass⟩
end StarWindowPreprocess.Returned
