import FormalConjecturesUtil
namespace Erdos184.OrbitDescents
open Equiv.Perm
variable {E L : Type*} [Fintype E] [DecidableEq E] [LinearOrder L]
theorem exists_descent_of_color (σ : Equiv.Perm E) (label : E → L) (side : E → Bool)
    (halt : ∀ e, side (σ e) ≠ side e) (hskip : ∀ e, label (σ (σ e)) ≠ label e)
    {c : Equiv.Perm E} (hc : c ∈ σ.cycleFactorsFinset) (b : Bool) :
    ∃ e ∈ c.support, side e = b ∧ label (σ (σ e)) < label e := by
  classical
  have hmem (e : E) := Equiv.Perm.mem_cycleFactorsFinset_support hc e
  obtain ⟨e₀,he₀⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
  have two_flips (a b c : Bool) (h₁ : a ≠ b) (h₂ : b ≠ c) : a = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have hh (e : E) : side (σ (σ e)) = side e := two_flips _ _ _ (halt (σ e)) (halt e)
  let S := c.support.filter (fun e => side e = b)
  have hne : S.Nonempty := by
    by_cases he : side e₀ = b
    · exact ⟨e₀, Finset.mem_filter.2 ⟨he₀,he⟩⟩
    · exact ⟨σ e₀, Finset.mem_filter.2 ⟨(hmem e₀).2 he₀, two_flips _ _ _ (halt e₀) he⟩⟩
  obtain ⟨e, he, hemax⟩ := S.exists_max_image label hne
  obtain ⟨hem, heb⟩ := Finset.mem_filter.1 he
  refine ⟨e, hem, heb, lt_of_le_of_ne (hemax _ ?_) (hskip e)⟩
  exact Finset.mem_filter.2 ⟨(hmem _).2 ((hmem _).2 hem), (hh e).trans heb⟩
theorem two_mul_card_cycleFactorsFinset_le (σ : Equiv.Perm E) (label : E → L) (side : E → Bool)
    (halt : ∀ e, side (σ e) ≠ side e) (hskip : ∀ e, label (σ (σ e)) ≠ label e) :
    2 * σ.cycleFactorsFinset.card ≤ (Finset.univ.filter fun e => label (σ (σ e)) < label e).card := by
  classical
  let T (c : Equiv.Perm E) := c.support.filter fun e => label (σ (σ e)) < label e
  have hc : ∀ c ∈ σ.cycleFactorsFinset, 2 ≤ (T c).card := by
    intro c hc
    obtain ⟨a,ha,has,had⟩ := exists_descent_of_color σ label side halt hskip hc false
    obtain ⟨b,hb,hbs,hbd⟩ := exists_descent_of_color σ label side halt hskip hc true
    exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.2 ⟨ha,had⟩,b,Finset.mem_filter.2 ⟨hb,hbd⟩,
      by rintro rfl; simp_all⟩
  have hdis : (σ.cycleFactorsFinset : Set (Equiv.Perm E)).PairwiseDisjoint T := by
    intro c hc d hd hcd
    exact ((σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd).disjoint_support).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc
    2 * σ.cycleFactorsFinset.card = ∑ _c ∈ σ.cycleFactorsFinset, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ σ.cycleFactorsFinset, (T c).card := Finset.sum_le_sum hc
    _ = (σ.cycleFactorsFinset.biUnion T).card := (Finset.card_biUnion hdis).symm
    _ ≤ _ := Finset.card_le_card (by
      intro e he
      obtain ⟨c,_hc,hc⟩ := Finset.mem_biUnion.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩)
end Erdos184.OrbitDescents
