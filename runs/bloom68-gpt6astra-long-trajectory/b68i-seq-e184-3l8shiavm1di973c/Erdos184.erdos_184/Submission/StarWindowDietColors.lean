import Submission.StarWindowDietColumns
import Submission.StarWindowDietBlock

/-! # The actual LSMW kernel supplies both private and shared diets -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open StarWindowCutoff
lemma diet_row_threshold {D:ScaleData} (T:Gates D) {pi occ deg:ℝ}
    (hm:pi*occ≤1/(2^16:ℝ)) (hd:D.dStar≤deg) :
    2*(pi*(occ*deg))+4*D.s≤(1/64:ℝ)*deg := by
  have hd0:0≤deg:=T.dStar_pos.le.trans hd
  have hs0:=T.s_pos.le
  have he := mul_le_mul_of_nonneg_left hd (div_nonneg (show 0≤4*D.s by positivity) T.dStar_pos.le)
  rw [div_mul_cancel₀ _ T.dStar_pos.ne'] at he
  have ht:=mul_le_mul_of_nonneg_right (mask_row_threshold T).le hd0
  have hmean:=mul_le_mul_of_nonneg_right hm hd0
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

include T in
lemma host_positive (i:Host G Q) : 0<(hostOrder (home G Q) i:ℝ) := by
  rw [host_order]
  have hh:=h_pos T
  have hm:=Q.order_gt_half i.val i.property
  linarith

include T hN hP hclosed hz hp in
lemma private_block (i:Host G Q) (c:Fin (16*hostOrder (home G Q) i))
    (color:C.ColorHistory) (hc:0<(C.colorLaw T.q_pos).weight color) :
    ∀j,color j=Sum.inl ⟨i,c⟩→j∈C.family.privateList i := by
  intro j hj
  have he:=(mem_palette _ _ _ _).mp (C.palette_supported T hN hP hclosed hz hp color hc j)
  rw [hj] at he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩

include T hN hP hclosed hz hp in
lemma shared_block (c:Fin D.q) (color:C.ColorHistory) (hc:0<(C.colorLaw T.q_pos).weight color) :
    ∀j,color j=Sum.inr c→j∈C.family.sharedList := by
  intro j hj
  have he:=(mem_palette _ _ _ _).mp (C.palette_supported T hN hP hclosed hz hp color hc j)
  rw [hj] at he
  have tests:=C.colorTests T hN hP hclosed hz hp
  have hk:=(C.family.block_none_iff tests.selected_hosted j).mp he.symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩

include T hN hP hclosed hz hp in
lemma private_color_failure (i:Host G Q) (c:Fin (16*hostOrder (home G Q) i)) :
    (C.colorLaw T.q_pos).prob (fun color=>¬StarWindowDiet.Control (reference G Q z i)
      (C.terminals i color (Sum.inl ⟨i,c⟩)) (C.shadows i color (Sum.inl ⟨i,c⟩))) ≤
      (hostOrder (home G Q) i:ℝ)*(StarWindowMask.Psi D.N (4*D.Rsm) (1/128)+2*Real.exp (-D.s)) := by
  let m:ℝ:=hostOrder (home G Q) i
  let pi:ℝ:=1/(8*m)
  let occ:ℝ:=5*p*m
  have hm:0 < m:=host_positive T i
  have hpi:0≤pi:=by dsimp [pi]; positivity
  have hocc:0≤occ:=by dsimp [occ]; positivity [p_pos]
  have he:pi*occ=(5/8:ℝ)*p := by dsimp [pi,occ]; field_simp <;> ring
  have hmean:pi*occ≤1/(2^16:ℝ):=by rw [he]; exact private_occurrence_mean
  have hcol:2*(pi*(5*p*m))+(2/D.dStar)*D.s≤1/256 := by
    change 2*(pi*occ)+(2/D.dStar)*D.s≤_
    rw [he]
    have hecol : 2*((5/8:ℝ)*p)+(2/D.dStar)*D.s = (5/4:ℝ)*p+2*D.s/D.dStar := by ring
    rw [hecol]
    exact (private_column T).le
  have hspec:2*(pi*occ)+(1/128:ℝ)≤1/64 := by
    have heps:=mask_spectral_threshold
    linarith
  have ht:=block_control_failure C.family (refEmbedding G Q z i) (reference G Q z i)
    (C.colorKernel T.q_pos) (C.family.privateList i) (Sum.inl ⟨i,c⟩)
    (pi:=pi) (occ:=occ) (b:=2/D.dStar) (Wcol:=5*p*m) (tau:=1/128) (s:=D.s)
    T.dStar_pos T.lambdaStar_pos (reference_minimum G Q hp i) (reference_gap G Q hp i)
    hpi hocc (by positivity [T.dStar_pos]) (by norm_num)
    (fun j hj a=>C.private_probability T hN hP hclosed hz hp i j hj a _)
    (C.private_mask_occurrence T hN hP hclosed hz hp i)
    (fun j _ u=>C.private_column_jump T hp i j u)
    (C.private_column_total T hN hP hclosed hz hp i) hcol
    (fun u=>diet_row_threshold T hmean (reference_minimum G Q hp i u)) hspec
    (C.proper_supported T hN hP hclosed hz hp)
    (C.private_block T hN hP hclosed hz hp i c)
  rw [smoothed_reference_jump] at ht
  have hn:(C.family.privateList i).card≤(hostOrder (home G Q) i)^2:=C.private_count T hN hP hclosed hz hp i
  have hn':((C.family.privateList i).card:ℝ)≤ m^2:=by dsimp only [m]; exact_mod_cast hn
  have heff:pi*(C.family.privateList i).card≤(D.N:ℝ) := by
    have hmN:m≤D.N:=by
      dsimp only [m]
      have ho : hostOrder (home G Q) i ≤ D.N := by simpa only [hN] using host_order_le G Q i
      exact_mod_cast ho
    calc
      _ ≤ pi*m^2:=mul_le_mul_of_nonneg_left hn' hpi
      _ = m/8:=by dsimp [pi]; field_simp <;> ring
      _ ≤ D.N:=by linarith
  have hdim:(Fintype.card (RefVertex G Q z i):ℝ)≤ m:=by dsimp only [m]; exact_mod_cast reference_card G Q z i
  have hpsi:=StarWindowMask.Psi_mono_A (R:=4*D.Rsm) (tau:=1/128)
    (mul_nonneg hpi (Nat.cast_nonneg _)) heff
  have hmat:=mul_le_mul hdim hpsi (StarWindowMask.Psi_nonneg (mul_nonneg hpi (Nat.cast_nonneg _))) hm.le
  have hsc:=mul_le_mul_of_nonneg_right hdim (Real.exp_pos (-D.s)).le
  apply ht.trans
  change _ ≤ m*_
  nlinarith

include T hN hP hclosed hz hp in
lemma shared_color_failure (i:Host G Q) (c:Fin D.q) :
    (C.colorLaw T.q_pos).prob (fun color=>¬StarWindowDiet.Control (reference G Q z i)
      (C.terminals i color (Sum.inr c)) (C.shadows i color (Sum.inr c))) ≤
      (hostOrder (home G Q) i:ℝ)*(StarWindowMask.Psi (2*(D.N:ℝ)^2/D.q) (4*D.Rsm) (1/128)+2*Real.exp (-D.s)) := by
  let pi:ℝ:=2/D.q
  let occ:ℝ:=D.t+2*p*D.q+D.s+D.Bret
  have hq:0<(D.q:ℝ):=by exact_mod_cast T.q_pos
  have hh:=h_pos T
  have hpi:0≤pi:=by dsimp [pi]; positivity
  have hocc:0≤occ:=by dsimp [occ]; positivity [T.t_pos,T.s_pos,Bret_nonneg T,p_pos]
  have hmean:pi*occ≤1/(2^16:ℝ):=shared_occurrence_mean T
  have hcol:2*(pi*(4*(D.N:ℝ)*D.Bret/D.h))+(8/D.h)*D.s≤1/256 := by
    have hecol : 2*(pi*(4*(D.N:ℝ)*D.Bret/D.h))+(8/D.h)*D.s =
        16*D.N*D.Bret/((D.q:ℝ)*D.h)+8*D.s/D.h := by dsimp [pi]; ring
    rw [hecol]
    exact (shared_column T).le
  have hspec:2*(pi*occ)+(1/128:ℝ)≤1/64 := by
    have heps:=mask_spectral_threshold
    linarith
  have ht:=block_control_failure C.family (refEmbedding G Q z i) (reference G Q z i)
    (C.colorKernel T.q_pos) C.family.sharedList (Sum.inr c)
    (pi:=pi) (occ:=occ) (b:=8/D.h) (Wcol:=4*(D.N:ℝ)*D.Bret/D.h) (tau:=1/128) (s:=D.s)
    T.dStar_pos T.lambdaStar_pos (reference_minimum G Q hp i) (reference_gap G Q hp i)
    hpi hocc (by positivity) (by norm_num)
    (fun j hj a=>C.shared_probability T hN hP hclosed hz hp j hj a _)
    (C.shared_mask_occurrence T hN hP hclosed hz hp i)
    (fun j hj u=>C.shared_column_jump T hN hP hclosed hz hp i j hj u)
    (C.shared_column_total T hN hP hclosed hz hp i) hcol
    (fun u=>diet_row_threshold T hmean (reference_minimum G Q hp i u)) hspec
    (C.proper_supported T hN hP hclosed hz hp)
    (C.shared_block T hN hP hclosed hz hp c)
  rw [smoothed_reference_jump] at ht
  have hn:C.family.sharedList.card≤D.N^2:=C.shared_count hN hP hclosed hz
  have hn':(C.family.sharedList.card:ℝ)≤(D.N:ℝ)^2:=by exact_mod_cast hn
  have heff:pi*C.family.sharedList.card≤2*(D.N:ℝ)^2/D.q := by
    calc
      _ ≤ pi*(D.N:ℝ)^2 := mul_le_mul_of_nonneg_left hn' hpi
      _ = _ := by dsimp [pi]; ring
  have hdim:(Fintype.card (RefVertex G Q z i):ℝ)≤hostOrder (home G Q) i:=by exact_mod_cast reference_card G Q z i
  have hpsi:=StarWindowMask.Psi_mono_A (R:=4*D.Rsm) (tau:=1/128)
    (mul_nonneg hpi (Nat.cast_nonneg _)) heff
  have hmat:=mul_le_mul hdim hpsi (StarWindowMask.Psi_nonneg (mul_nonneg hpi (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  have hsc:=mul_le_mul_of_nonneg_right hdim (Real.exp_pos (-D.s)).le
  apply ht.trans
  nlinarith
end StarWindowPreprocess.Returned
