import Submission.Reduction

/-! Summation of the local piece budgets. -/
namespace EG184
open Finset

private lemma add_complement {B E : Edges} {i j : ℕ} (hB : B ⊆ E)
    (h : Cost B i) (h' : Cost (E \ B) j) : Cost E (i+j) := by
  simpa only [sdiff_union_of_subset hB, Nat.add_comm j i] using
    Cost.union (A := E \ B) (B := B) sdiff_disjoint h' h

private lemma amortize (c : ℕ)
    (step : ∀ V E, On V E → V.Nonempty → VertexStep c V E ∨ CycleStep V E) (n : ℕ) :
    ∀ V E, V.card + E.card = n → On V E →
      ∃ k, Cost E k ∧ (k : ℝ) ≤ (c : ℝ)*V.card + mass V E := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E hn h
    by_cases hV : V.Nonempty
    · rcases step V E h hV with ⟨A,B,hne,hA,hB,hcost,hrem⟩ | ⟨B,hB,hne,hcost,hgain⟩
      · have hsum := card_sdiff_add_card_eq_card hA
        have hpos := card_pos.mpr hne
        have he : (E \ B).card ≤ E.card := card_le_card sdiff_subset
        obtain ⟨j,hj,hjc⟩ := ih ((V \ A).card + (E \ B).card) (by omega) _ _ rfl hrem
        refine ⟨_,add_complement hB hcost hj,?_⟩
        have hm := mass_mono (U := V \ A) (V := V) (F := E \ B) (E := E) sdiff_subset sdiff_subset
        have hc : ((V \ A).card : ℝ) + A.card = V.card := by exact_mod_cast hsum
        push_cast
        linarith only [hjc,hm,congrArg (fun x : ℝ => c*x) hc]
      · have hsum := card_sdiff_add_card_eq_card hB
        have hpos := card_pos.mpr hne
        obtain ⟨j,hj,hjc⟩ := ih (V.card + (E \ B).card) (by omega) _ _ rfl (h.mono sdiff_subset)
        refine ⟨_,add_complement hB hcost hj,?_⟩
        push_cast; linarith
    · have hE : E = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e
        induction e using Sym2.inductionOn with | _ x y =>
          exact fun he => hV ⟨x,(h he).1⟩
      subst E
      exact ⟨0,Cost.empty,by push_cast; positivity [mass_nonneg V ∅]⟩

/-- All finite labeled graphs admit a cycles-and-edges partition with a fixed linear budget. -/
theorem linearBound : LinearBound := by
  obtain ⟨c,step⟩ := exists_reduction
  obtain ⟨d,budget⟩ := mass_bound
  refine ⟨c+d,?_⟩
  intro V E h
  obtain ⟨k,hk,hc⟩ := amortize c step _ V E rfl h
  refine hk.mono ?_
  have : (k : ℝ) ≤ ((c:ℝ)+d)*V.card := by linarith [budget V E]
  exact_mod_cast this

end EG184
