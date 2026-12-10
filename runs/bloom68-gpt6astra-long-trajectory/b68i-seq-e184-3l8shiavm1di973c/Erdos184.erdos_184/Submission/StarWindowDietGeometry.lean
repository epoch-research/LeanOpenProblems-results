import Submission.StarWindowPreprocessReturned
import Submission.StarWindowDietFinite

/-! # Actual reference/returned-path inputs to the one color experiment -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowDiet
open StarWindow StarWindowAtom StarWindowReturn StarWindowColor
variable {W V I H : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable [Fintype I] [DecidableEq I] [DecidableEq H]
variable {G : SimpleGraph V} {S : Finset V} {home : V→Option H} {P : Partition G S}
variable (F : Frozen P home I) (e : W↪V)
lemma terminal_card (i:I) : (atomTerminals F e i).card≤2 := by
  have hs : ∀v∈atomTerminals F e i,e v∈(F.paths i).endpoints := fun v hv => (mem_atomTerminals F e i v).mp hv
  have h := Finset.card_le_card_of_injOn e hs (fun _ _ _ _ he => e.injective he)
  have hh := Finset.card_insert_le (F.paths i).first ({(F.paths i).last}:Finset V)
  simp only [Finset.card_singleton] at hh
  exact h.trans hh

lemma sum_weight_le_card (J : Finset W) (f:W→ℝ) {b:ℝ} (h:∀v∈J,f v≤b) :
    (∑v∈J,f v)≤(J.card:ℝ)*b := by
  calc _ ≤ ∑_v∈J,b := Finset.sum_le_sum h
       _ = _ := by simp

lemma row_atom_bound (R:SimpleGraph W) [DecidableRel R.Adj] (i:I) (u:W) :
    (∑v∈atomMask F e i, if R.Adj u v then (1:ℝ) else 0)≤4 := by
  have ht := sum_weight_le_card (atomMask F e i) (fun v => if R.Adj u v then (1:ℝ) else 0)
    (b:=1) (fun _ _ => by split_ifs <;> norm_num)
  simp only [mul_one] at ht
  exact ht.trans (by exact_mod_cast mask_card F e i)

lemma row_total (R:SimpleGraph W) [DecidableRel R.Adj] (J:Finset I) {c:ℝ}
    (hocc:∀v,((J.filter fun i => v∈atomMask F e i).card:ℝ)≤c) (u:W) :
    (∑i∈J,∑v∈atomMask F e i, if R.Adj u v then (1:ℝ) else 0)≤c*(R.degree u:ℝ) := by
  rw [sum_atoms_eq]
  calc
    _ ≤ ∑v,c*(if R.Adj u v then (1:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_right (hocc v) (by split_ifs <;> norm_num)
    _ = c*(R.degree u:ℝ) := by rw [←Finset.mul_sum]; congr 1; exact (R.degree_eq_sum_if_adj u).symm

lemma column_atom_bound (R:SimpleGraph W) [DecidableRel R.Adj] (i:I) (u:W) {d:ℝ}
    (hd:0<d) (hmin:∀v∈atomTerminals F e i,d≤(R.degree v:ℝ)) :
    (∑v∈atomTerminals F e i,if R.Adj v u then 1/(R.degree v:ℝ) else 0)≤2/d := by
  have hb := sum_weight_le_card (atomTerminals F e i)
    (fun v => if R.Adj v u then 1/(R.degree v:ℝ) else 0) (b:=1/d) (by
      intro v hv
      split_ifs
      · exact one_div_le_one_div_of_le hd (hmin v hv)
      · positivity)
  calc
    _ ≤ (atomTerminals F e i).card*(1/d) := hb
    _ ≤ 2*(1/d) := mul_le_mul_of_nonneg_right (by exact_mod_cast terminal_card F e i) (by positivity)
    _ = _ := by ring
end StarWindowDiet

namespace StarWindowPreprocess
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff StarWindowDiet
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P:Finset V} {D:ScaleData}
variable (Q:StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning)

def refEmbedding (z:V→Bool) (i:Host G Q) : RefVertex G Q z i ↪ V :=
  ⟨fun v=>v.val.val, fun _ _ h=>Subtype.ext (Subtype.ext h)⟩
@[simp] lemma refEmbedding_apply (z:V→Bool) (i:Host G Q) (v:RefVertex G Q z i) :
    refEmbedding G Q z i v=v.val.val := rfl
lemma reference_card (z:V→Bool) (i:Host G Q) : Fintype.card (RefVertex G Q z i)≤hostOrder (home G Q) i := by
  rw [host_order]
  have h := Fintype.card_le_of_injective (fun v:RefVertex G Q z i=>v.val) Subtype.val_injective
  have hc:Fintype.card (CoreVertex G Q i)=i.val.card:=Fintype.card_coe _
  rwa [hc] at h
lemma reference_order (hN:Ω.card=D.N) (z:V→Bool) (i:Host G Q) : Fintype.card (RefVertex G Q z i)≤D.N :=
  (reference_card G Q z i).trans (by simpa only [hN] using host_order_le G Q i)
lemma reference_minimum {z:V→Bool} (hp:Passing G D Q z) (i:Host G Q) (v:RefVertex G Q z i) :
    D.dStar≤((reference G Q z i).degree v:ℝ) := by
  have hm:=Q.helper_minimum i.val i.property v.val
  have hh:=(hp.cores i).2.degree v
  change D.d0 ≤ ((core G Q i).degree v.val:ℝ) at hm
  change (1/2:ℝ)*((core G Q i).degree v.val:ℝ) ≤ ((reference G Q z i).degree v:ℝ) at hh
  change D.d0/2≤_
  linarith
lemma reference_gap {z:V→Bool} (hp:Passing G D Q z) (i:Host G Q) :
    StarWindow.HasGap (reference G Q z i) D.lambdaStar := (hp.cores i).2.gap
lemma reference_degree_order (z:V→Bool) (i:Host G Q) (v:RefVertex G Q z i) :
    (reference G Q z i).degree v≤hostOrder (home G Q) i :=
  ((reference G Q z i).degree_lt_card_verts v).le.trans (reference_card G Q z i)

namespace Returned
variable {G Q} {z:V→Bool} (C:Returned G D Q z)
abbrev Colors (_C : Returned G D Q z) := Label (hostOrder (home G Q)) D.q
abbrev ColorHistory := Fin C.size→C.Colors
def colorKernel (hq:0<D.q) := lsmwKernel C.family D.q hq
def colorLaw (hq:0<D.q) := StarWindowFiniteKernel.historyLaw (C.colorKernel hq) C.size

def terminals (i:Host G Q) (color:C.ColorHistory) (c:C.Colors) : Finset (RefVertex G Q z i) :=
  StarWindowDiet.terminals C.family (refEmbedding G Q z i) Finset.univ color c
def shadows (i:Host G Q) (color:C.ColorHistory) (c:C.Colors) : Finset (RefVertex G Q z i) :=
  StarWindowDiet.shadows C.family (refEmbedding G Q z i) Finset.univ color c

def ColorPass (color:C.ColorHistory) : Prop := ∀i c,c∈active (hostOrder (home G Q)) D.q i→
  StarWindowDiet.Control (reference G Q z i) (C.terminals i color c) (C.shadows i color c)

variable (T:Gates D) (hN:Ω.card=D.N) (hP:P⊆Ω)
variable (hclosed:∀v∈P,∀w,G.Adj v w→w∈Ω)
variable (hz:0<(law (anchors G Q)).weight z) (hp:Passing G D Q z)

include T hN hP hclosed hz hp in
lemma palette_supported (color:C.ColorHistory) (hc:0<(C.colorLaw T.q_pos).weight color) :
    ∀i,color i∈palette (hostOrder (home G Q)) D.q (C.family.block i) := by
  let tests:=C.colorTests T hN hP hclosed hz hp
  intro i
  exact (Finset.mem_sdiff.mp (history_color_available C.family.paths C.family.block
    (palette (hostOrder (home G Q)) D.q) (Sum.inr ⟨0,T.q_pos⟩)
    lengthBudget (occurrenceBudget (home:=home G Q) p D.t D.s D.Bret D.q)
    tests.occurrence_nonneg (tests.path_length C.geometry) (tests.block_occurrence C.geometry)
    (tests.half_palette C.geometry) color hc i)).1

include T hN hP hclosed hz hp in
lemma proper_supported (color:C.ColorHistory) (hc:0<(C.colorLaw T.q_pos).weight color) :
    Proper C.family.paths color :=
  lsmw_history_proper C.geometry (C.colorTests T hN hP hclosed hz hp) color hc

include T hN hP hclosed hz hp in
lemma private_probability (i:Host G Q) (j:Fin C.size) (hj:j∈C.family.privateList i)
    (past:StarWindowFiniteKernel.History C.Colors j.val) (c:C.Colors) :
    (C.colorKernel T.q_pos j.val past).weight c≤1/(8*(hostOrder (home G Q) i:ℝ)) :=
  lsmw_private_color C.geometry (C.colorTests T hN hP hclosed hz hp) i j hj past c

include T hN hP hclosed hz hp in
lemma shared_probability (j:Fin C.size) (hj:j∈C.family.sharedList)
    (past:StarWindowFiniteKernel.History C.Colors j.val) (c:C.Colors) :
    (C.colorKernel T.q_pos j.val past).weight c≤2/(D.q:ℝ) :=
  lsmw_shared_color C.geometry (C.colorTests T hN hP hclosed hz hp) j hj past c

include hN hP hclosed hz hp T in
lemma private_count (i:Host G Q) : (C.family.privateList i).card≤(hostOrder (home G Q) i)^2 := by
  have tests:=C.colorTests T hN hP hclosed hz hp
  exact C.family.private_atom_count C.geometry i tests.external_exposure (tests.t_order i)
include hN hP hclosed hz in
lemma shared_count : C.family.sharedList.card≤D.N^2 := by
  have hS: selectedSet z⊆P := (selected_subset _ z hz).trans (anchors_subset G Q)
  have ht:=C.family.atom_count_le_support_sq C.family.sharedList Ω (hS.trans hP) (fun v hv=>hclosed v (hS hv))
  simpa only [hN] using ht

include T hN hP hclosed hz hp in
lemma private_mask_occurrence (i:Host G Q) (v:RefVertex G Q z i) :
    (((C.family.privateList i).filter fun j=>v∈StarWindowDiet.atomMask C.family (refEmbedding G Q z i) j).card:ℝ)≤
      5*p*hostOrder (home G Q) i := by
  have hc : ((C.family.privateList i).filter fun j=>v∈StarWindowDiet.atomMask C.family (refEmbedding G Q z i) j).card≤
      C.family.endpointCount Finset.univ v.val.val := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj,hv⟩:=Finset.mem_filter.mp hj
    rcases (StarWindowDiet.mem_atomMask _ _ _ _).mp hv with he|hd
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    · exact ((C.family.private_old_interiors C.geometry hj hd).2 (core_host G Q i v.val)).elim
  have hd:0<((reference G Q z i).degree v:ℝ):=T.dStar_pos.trans_le (reference_minimum G Q hp i v)
  have hb := (div_le_iff₀ hd).mp (C.source_tariff T hN hP hclosed hz hp i v)
  have ho : ((reference G Q z i).degree v:ℝ)≤hostOrder (home G Q) i := by exact_mod_cast reference_degree_order G Q z i v
  exact (show (_:ℝ)≤C.family.endpointCount Finset.univ v.val.val by exact_mod_cast hc).trans
    (hb.trans (mul_le_mul_of_nonneg_left ho (by positivity [p_pos])))

include T hN hP hclosed hz hp in
lemma shared_mask_occurrence (i:Host G Q) (v:RefVertex G Q z i) :
    ((C.family.sharedList.filter fun j=>v∈StarWindowDiet.atomMask C.family (refEmbedding G Q z i) j).card:ℝ)≤
      D.t+2*p*D.q+D.s+D.Bret := by
  have hc : (C.family.sharedList.filter fun j=>v∈StarWindowDiet.atomMask C.family (refEmbedding G Q z i) j).card≤
      C.family.vertexCount C.family.sharedList v.val.val := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj,hv⟩:=Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hj,?_⟩
    rcases (StarWindowDiet.mem_atomMask _ _ _ _).mp hv with he|hd
    · exact (C.family.paths j).endpoints_subset he
    · exact C.family.oldInteriors_subset_support j hd
  exact (show (_:ℝ)≤C.family.vertexCount C.family.sharedList v.val.val by exact_mod_cast hc).trans
    ((C.colorTests T hN hP hclosed hz hp).shared_occurrence C.geometry v.val.val)
end Returned
end StarWindowPreprocess
