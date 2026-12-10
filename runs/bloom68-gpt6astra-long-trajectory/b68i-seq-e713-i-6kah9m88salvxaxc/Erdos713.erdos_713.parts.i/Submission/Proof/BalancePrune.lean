import Submission.Proof.BalanceGeometry

/-! Real weighted finite deletion, with variable trigger costs and an exact
closed-family certificate. Each trigger is used at most once. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset
attribute [local instance] Classical.propDecidable
noncomputable section

def incidenceLoad {Q T : Type*} (I : Q → T → Prop) (w : Q → ℝ) (S : Finset Q) (t : T) : ℝ :=
  ∑ q ∈ S, if I q t then w q else 0

theorem incidenceLoad_nonneg {Q T : Type*} (I : Q → T → Prop) (w : Q → ℝ)
    (hw : ∀ q, 0 ≤ w q) (S : Finset Q) (t : T) : 0 ≤ incidenceLoad I w S t := by
  apply sum_nonneg
  intro q _
  split_ifs <;> first | exact hw q | exact le_rfl

/-- The final family is EXACTLY the original family avoiding the fired
triggers. This extra closure assertion is essential for all-current-square
product preservation, and is stronger than arbitrary weighted pruning. -/
theorem prune_closed_incidence {Q T : Type*} [DecidableEq Q] [DecidableEq T]
    (I : Q → T → Prop) (w : Q → ℝ) (hw : ∀ q, 0 ≤ w q)
    (cost : T → ℝ) (hc : ∀ t, 0 ≤ cost t) (triggers : Finset T) (S : Finset Q)
    (hsupport : ∀ q ∈ S, ∀ t, I q t → t ∈ triggers) :
    ∃ U ⊆ S, ∃ K ⊆ triggers,
      U = S.filter (fun q => ∀ t ∈ K, ¬I q t) ∧
      (∑ q ∈ S, w q) - (∑ t ∈ triggers, cost t) ≤ ∑ q ∈ U, w q ∧
      ∀ t, incidenceLoad I w U t = 0 ∨ cost t ≤ incidenceLoad I w U t := by
  classical
  induction triggers using Finset.strongInductionOn generalizing S with
  | _ triggers ih =>
    by_cases hg : ∀ t, incidenceLoad I w S t = 0 ∨ cost t ≤ incidenceLoad I w S t
    · refine ⟨S,Subset.rfl,∅,empty_subset _,by simp,?_,hg⟩
      exact sub_le_self _ (sum_nonneg (fun t _ => hc t))
    · push Not at hg
      obtain ⟨t,hne,hlo⟩ := hg
      have hp : 0 < incidenceLoad I w S t :=
        lt_of_le_of_ne (incidenceLoad_nonneg I w hw S t) (Ne.symm hne)
      have ht : t ∈ triggers := by
        obtain ⟨q,hq,hpos⟩ := (sum_pos_iff_of_nonneg (fun q _ => by
          split_ifs <;> first | exact hw q | exact le_rfl)).mp hp
        have hqt : I q t := by by_contra hn; simp [hn] at hpos
        exact hsupport q hq t hqt
      let S' := S.filter (fun q => ¬I q t)
      have hsub : S' ⊆ S := filter_subset _ _
      have hs' : ∀ q ∈ S', ∀ f, I q f → f ∈ triggers.erase t := by
        intro q hq f hf
        refine mem_erase.mpr ⟨?_,hsupport q (hsub hq) f hf⟩
        intro he
        exact (mem_filter.mp hq).2 (he ▸ hf)
      obtain ⟨U,hU,K,hK,hclosed,hm,hfloor⟩ := ih (triggers.erase t) (erase_ssubset ht) S' hs'
      have hsplit : (∑ q ∈ S', w q) + incidenceLoad I w S t = ∑ q ∈ S, w q := by
        rw [show S' = S.filter (fun q => ¬I q t) from rfl, sum_filter, incidenceLoad, ← sum_add_distrib]
        apply sum_congr rfl
        intro q _
        by_cases hq : I q t <;> simp [hq]
      have hcost : (∑ f ∈ triggers.erase t, cost f) + cost t = ∑ f ∈ triggers, cost f := sum_erase_add _ _ ht
      refine ⟨U,hU.trans hsub,insert t K,?_,?_,by linarith,hfloor⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact ht
        · exact mem_of_mem_erase (hK hf)
      · rw [hclosed]
        ext q
        simp [S',and_assoc]

end
end Balance713
