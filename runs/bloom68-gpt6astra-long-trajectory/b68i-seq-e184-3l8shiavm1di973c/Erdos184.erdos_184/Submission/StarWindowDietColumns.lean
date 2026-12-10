import Submission.StarWindowDietGeometry

/-! # Weighted endpoint columns retain the actual helper/anchor denominators -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess.Returned
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff StarWindowDiet
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {Ω P:Finset V} {D:ScaleData}
variable {Q:StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning}
variable {z:V→Bool} (C:Returned G D Q z)
variable (T:Gates D) (hN:Ω.card=D.N) (hP:P⊆Ω)
variable (hclosed:∀v∈P,∀w,G.Adj v w→w∈Ω)
variable (hz:0<(law (anchors G Q)).weight z) (hp:Passing G D Q z)

lemma terminal_occurrence (i:Host G Q) (J:Finset (Fin C.size)) (v:RefVertex G Q z i) :
    (J.filter fun j=>v∈atomTerminals C.family (refEmbedding G Q z i) j).card =
      C.family.endpointCount J v.val.val := by
  unfold Frozen.endpointCount
  congr 1
  ext j
  constructor
  · intro hj
    obtain ⟨hj,hv⟩:=Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,(mem_atomTerminals C.family (refEmbedding G Q z i) j v).mp hv⟩
  · intro hj
    obtain ⟨hj,hv⟩:=Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,(mem_atomTerminals C.family (refEmbedding G Q z i) j v).mpr hv⟩

include T hN hP hclosed hz hp in
lemma private_column_total (i:Host G Q) (u:RefVertex G Q z i) :
    (∑j∈C.family.privateList i, ∑v∈atomTerminals C.family (refEmbedding G Q z i) j,
      if (reference G Q z i).Adj v u then 1/((reference G Q z i).degree v:ℝ) else 0) ≤
      5*p*hostOrder (home G Q) i := by
  rw [sum_atoms_eq]
  simp_rw [C.terminal_occurrence]
  have hb (v:RefVertex G Q z i) :
      (C.family.endpointCount (C.family.privateList i) v.val.val:ℝ) /
          (reference G Q z i).degree v ≤ 5*p := by
    apply le_trans _ (C.source_tariff T hN hP hclosed hz hp i v)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast C.family.endpointCount_mono (Finset.subset_univ _) v.val.val
  calc
    _ ≤ ∑v:RefVertex G Q z i,if (reference G Q z i).Adj v u then 5*p else 0 := by
      apply Finset.sum_le_sum
      intro v _
      split_ifs with ha
      · simpa only [div_eq_mul_inv,one_div,one_mul] using hb v
      · simp
    _ = 5*p*((reference G Q z i).degree u:ℝ) := by
      simp_rw [(reference G Q z i).adj_comm _ u]
      have he := (reference G Q z i).degree_eq_sum_if_adj (R:=ℝ) u
      rw [he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast reference_degree_order G Q z i u) (by positivity [p_pos])

lemma shared_anchor (i:Host G Q) {j:Fin C.size} (hj:j∈C.family.sharedList)
    {v:RefVertex G Q z i} (hv:v∈atomTerminals C.family (refEmbedding G Q z i) j) : v.val.val∈anchors G Q := by
  have he := (mem_atomTerminals C.family (refEmbedding G Q z i) j v).mp hv
  have hk:kind G (selectedSet z) (exceptions G Q) (home G Q) (C.family.atom j).val=.normal :=
    (Finset.mem_filter.mp hj).2
  rw [C.family.endpoints_eq_returned C.geometry (by simp [hk])] at he
  exact C.family.returned_anchors C.geometry j he

include C T hN hP hclosed hz hp in
lemma shared_degree (i:Host G Q) {v:RefVertex G Q z i} (hv:v.val.val∈anchors G Q) :
    D.h/4≤((reference G Q z i).degree v:ℝ) := by
  have tests:=C.colorTests T hN hP hclosed hz hp
  have ht:=(tests.reference_degrees i v.val.val (core_host G Q i v.val) (ref_not_selected G Q z i v)).2.2.2.1 hv
  rwa [refDegree_eq G Q z i v] at ht

lemma shared_endpoint_off_anchor (v:V) (hv:v∉anchors G Q) : C.family.endpointCount C.family.sharedList v=0 := by
  rw [C.family.shared_endpoints_count C.geometry,C.family.returnedCount_off_anchor C.geometry _ hv]
include T in
lemma shared_endpoint_le (v:V) : (C.family.endpointCount C.family.sharedList v:ℝ)≤D.Bret := by
  rw [C.family.shared_endpoints_count C.geometry]
  by_cases hv:v∈anchors G Q
  · exact C.normal_load v hv
  · rw [C.family.returnedCount_off_anchor C.geometry _ hv,Nat.cast_zero]
    exact Bret_nonneg T

include T hN hP hclosed hz hp in
lemma shared_column_total (i:Host G Q) (u:RefVertex G Q z i) :
    (∑j∈C.family.sharedList, ∑v∈atomTerminals C.family (refEmbedding G Q z i) j,
      if (reference G Q z i).Adj v u then 1/((reference G Q z i).degree v:ℝ) else 0) ≤
      4*(D.N:ℝ)*D.Bret/D.h := by
  rw [sum_atoms_eq]
  simp_rw [C.terminal_occurrence]
  have hh:=h_pos T
  have hB:=Bret_nonneg T
  have hb(v:RefVertex G Q z i) :
      (C.family.endpointCount C.family.sharedList v.val.val:ℝ) /
        (reference G Q z i).degree v ≤ 4*D.Bret/D.h := by
    by_cases hv:v.val.val∈anchors G Q
    · have hd:=C.shared_degree T hN hP hclosed hz hp i hv
      have hd0:0<((reference G Q z i).degree v:ℝ):= lt_of_lt_of_le (by positivity) hd
      have hc:(C.family.endpointCount C.family.sharedList v.val.val:ℝ)≤D.Bret := by
        rw [C.family.shared_endpoints_count C.geometry]
        exact C.normal_load _ hv
      calc
        _ ≤ D.Bret / (reference G Q z i).degree v := div_le_div_of_nonneg_right hc hd0.le
        _ ≤ D.Bret / (D.h/4) := div_le_div_of_nonneg_left hB (by positivity) hd
        _ = _ := by ring
    · rw [C.shared_endpoint_off_anchor _ hv,Nat.cast_zero,zero_div]
      positivity
  calc
    _ ≤ ∑_v:RefVertex G Q z i,4*D.Bret/D.h := by
      apply Finset.sum_le_sum
      intro v _
      split_ifs
      · simpa only [div_eq_mul_inv,one_div,one_mul] using hb v
      · simp only [mul_zero]
        positivity
    _ = (Fintype.card (RefVertex G Q z i):ℝ)*(4*D.Bret/D.h) := by simp
    _ ≤ (D.N:ℝ)*(4*D.Bret/D.h) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast reference_order G Q hN z i) (by positivity)
    _ = _ := by ring

include T hp in
lemma private_column_jump (i:Host G Q) (j:Fin C.size) (u:RefVertex G Q z i) :
    (∑v∈atomTerminals C.family (refEmbedding G Q z i) j,
      if (reference G Q z i).Adj v u then 1/((reference G Q z i).degree v:ℝ) else 0)≤2/D.dStar :=
  column_atom_bound C.family (refEmbedding G Q z i) (reference G Q z i) j u T.dStar_pos
    (fun v _=>reference_minimum G Q hp i v)

include T hN hP hclosed hz hp in
lemma shared_column_jump (i:Host G Q) (j:Fin C.size) (hj:j∈C.family.sharedList) (u:RefVertex G Q z i) :
    (∑v∈atomTerminals C.family (refEmbedding G Q z i) j,
      if (reference G Q z i).Adj v u then 1/((reference G Q z i).degree v:ℝ) else 0)≤8/D.h := by
  have hh:=h_pos T
  have ht:=column_atom_bound C.family (refEmbedding G Q z i) (reference G Q z i) j u
    (by positivity : 0<D.h/4) (fun v hv=>C.shared_degree T hN hP hclosed hz hp i (C.shared_anchor i hj hv))
  convert ht using 1 <;> ring
end StarWindowPreprocess.Returned
