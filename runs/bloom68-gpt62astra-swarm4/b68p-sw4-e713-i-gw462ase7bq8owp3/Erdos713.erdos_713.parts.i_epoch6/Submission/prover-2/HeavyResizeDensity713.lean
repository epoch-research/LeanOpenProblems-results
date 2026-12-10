import Submission.HeavyTagPeak713

/-! # Sampling a dense subgraph on exactly `t` vertices

The witness is obtained by repeatedly deleting a current minimum-degree
vertex. The retained proportion of edges is at least `choose t 2 / choose m 2`,
not a bound involving the original maximum degree. -/
namespace HeavyTag713.Resize
open SimpleGraph Finset
open scoped Classical

/-- One deletion preserves (or increases) the fraction of unordered pairs that are edges. -/
private theorem exists_delete {C : Type*} [Fintype C] (R : SimpleGraph C) {m : ℕ}
    (hc : Fintype.card C = m+1) (hm : 2 ≤ m) : ∃ v : C,
    (R.edgeFinset.card:ℝ) / ((m+1).choose 2:ℕ) ≤
      ((R.induce {v}ᶜ).edgeFinset.card:ℝ) / (m.choose 2:ℕ) := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,hv⟩ := R.exists_minimal_degree_vertex
  have hav : (m+1)*R.degree v ≤ 2*R.edgeFinset.card := calc
    _ = ∑ _ : C, R.degree v := by simp [hc]
    _ ≤ ∑ w : C, R.degree w := sum_le_sum fun w _ => hv ▸ R.minDegree_le_degree w
    _ = _ := R.sum_degrees_eq_twice_card_edges
  have avg : ((m:ℝ)+1)*(R.degree v:ℝ) ≤ 2*(R.edgeFinset.card:ℝ) := by exact_mod_cast hav
  have ned : (R.induce {v}ᶜ).edgeFinset.card = R.edgeFinset.card - R.degree v := by
    simpa only [edgeFinset_card,← Nat.card_eq_fintype_card] using
      (R.card_edgeFinset_induce_compl_singleton v).trans (R.card_edgeFinset_deleteIncidenceSet v)
  refine ⟨v,(div_le_div_iff₀ ?_ ?_).mpr ?_⟩
  · exact_mod_cast Nat.choose_pos (by omega : 2 ≤ m+1)
  · exact_mod_cast Nat.choose_pos hm
  rw [ned,Nat.cast_sub (R.degree_le_card_edgeFinset v),Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_add_one]
  linarith only [mul_le_mul_of_nonneg_left avg (Nat.cast_nonneg m)]

universe u
/-- Finite, order-exact subcopy with density at least that of the input.
The construction is allowed to change its vertex type at each deletion. -/
theorem exists_dense_subcopy {t : ℕ} (ht : 2 ≤ t) (m : ℕ) :
    ∀ {C : Type u} [Fintype C] (R : SimpleGraph C), Fintype.card C = m → t ≤ m →
    ∃ J : SimpleGraph (Fin t), J ⊑ R ∧
      (R.edgeFinset.card:ℝ)/(m.choose 2:ℕ) ≤ (J.edgeFinset.card:ℝ)/(t.choose 2:ℕ) := by
  induction m with
  | zero => intro C _ R _ hm; omega
  | succ m ih =>
    intro C _ R hc hm
    by_cases eq : t = m+1
    · have ct : Fintype.card C = t := hc.trans eq.symm
      let J := R.overFin ct
      let e : R ≃g J := R.overFinIso ct
      refine ⟨J,⟨e.symm.toCopy⟩,?_⟩
      rw [e.card_edgeFinset_eq,congrArg (fun n : ℕ => n.choose 2) eq]
    · have tm : t ≤ m := by omega
      obtain ⟨v,hd⟩ := exists_delete R hc (ht.trans tm)
      let S : Set C := {v}ᶜ
      have cs : Fintype.card S = m := by dsimp [S]; rw [Fintype.card_compl_set,@Fintype.card_unique ({v} : Set C),hc]; omega
      obtain ⟨J,hJ,hh⟩ := ih (R.induce S) cs tm
      exact ⟨J,hJ.trans ⟨Copy.induce R S⟩,hd.trans hh⟩

end HeavyTag713.Resize
