import Submission.StarWindowPreprocessReturned

/-! # Complete preprocessing omission bill on actual original atoms -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff StarWindowBernoulli
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {Ω P:Finset V} {D:ScaleData}
variable {Q:StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning}
variable {z:V→Bool}

lemma debt_union_le {S:Finset V} (B:Partition G S) (J K:Finset B.atoms) :
    B.debt (J∪K)≤B.debt J+B.debt K := by
  have he:=Finset.sum_union_inter (s₁:=J) (s₂:=K) (f:=fun a=>a.val.tau)
  change (∑a∈J∪K,a.val.tau)≤(∑a∈J,a.val.tau)+(∑a∈K,a.val.tau)
  omega

namespace Returned
variable (C:Returned G D Q z)

/-- Failed cross atoms keep their full weight TWO; mixed atoms cost at most
one per selected center. No chosen future color affects this ledger. -/
theorem omission_rows_bound (hP:P⊆Ω) (hclosed:∀v∈P,∀w,G.Adj v w→w∈Ω)
    (hz:0<(law (anchors G Q)).weight z) :
    (C.omissionBill:ℝ)≤((selectedSet z).card:ℝ)+StarWindowSample.debt G D Q z := by
  let A:=anchors G Q
  let S:=selectedSet z
  let X:=exceptions G Q
  let B:=C.atoms
  let M:=omittedMixed G S X (home G Q) B
  let K:=omittedCross G S X (home G Q) B.partition
  let N:=omittedNormal G S X (home G Q) B A
  let E:=omittedExceptional G S X (home G Q) B.partition A
  have hS:S⊆A:=selected_subset A z hz
  have hX:Disjoint X S:=Q.exceptional_disjoint.mono_right hS
  have hm:B.partition.debt M≤S.card:=mixed_debt G S X (home G Q) B
  have hn:=normal_debt_support G A X (home G Q) z B hS Ω (anchors_closed G Q hclosed)
  have hk:=cross_debt_original_sample G X (home G Q) z B hX
  have hx:=exceptional_debt_original_sample G A X (home G Q) z B hS
  have heCross : (∑v:V,bit (z v)*rowDebt (crossRow G X (home G Q) v) z)=
      ∑v:Ω,bit (z v.val)*rowDebt (crossRow G X (home G Q) v.val) z := by
    rw [Finset.sum_coe_sort Ω (fun v:V=>bit (z v)*rowDebt (crossRow G X (home G Q) v) z)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have hvA:v∉A:=fun ha=>hv (anchors_support G Q hP ha)
    rw [zero_off_anchor A z hz hvA,bit_false,zero_mul]
  rw [heCross] at hk
  have hu:B.partition.debt (M∪K∪N∪E)≤B.partition.debt M+B.partition.debt K+B.partition.debt N+B.partition.debt E := by
    have h1:=debt_union_le B.partition M K
    have h2:=debt_union_le B.partition (M∪K) N
    have h3:=debt_union_le B.partition (M∪K∪N) E
    omega
  have he : C.omitted=M∪K∪N∪E := Assembly.omitted_exact G A S X (home G Q) B
  have hu' : (C.omissionBill:ℝ)≤(B.partition.debt M:ℝ)+B.partition.debt K+B.partition.debt N+B.partition.debt E := by
    unfold omissionBill
    rw [he]
    exact_mod_cast hu
  have hm':(B.partition.debt M:ℝ)≤S.card:=by exact_mod_cast hm
  unfold StarWindowSample.debt
  change _≤(S.card:ℝ)+_
  linarith

/-- The complete preprocessing omission debt is at most 1602 p N. -/
theorem omission_bill (hP:P⊆Ω) (hclosed:∀v∈P,∀w,G.Adj v w→w∈Ω)
    (hz:0<(law (anchors G Q)).weight z) (hp:Passing G D Q z) :
    (C.omissionBill:ℝ)≤1602*p*D.N := by
  have h:=C.omission_rows_bound hP hclosed hz
  linarith [hp.size_upper,hp.omission_rows]
end Returned
end StarWindowPreprocess
