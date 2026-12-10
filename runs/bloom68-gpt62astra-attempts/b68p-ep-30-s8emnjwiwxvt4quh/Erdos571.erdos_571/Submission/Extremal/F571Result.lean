import Submission.Extremal.F571Upper
import Submission.Extremal.F571Lower
import Submission.Extremal.F571Disjoint
import Submission.Algebraic.BCCaterpillar
import Submission.Algebraic.BCRationalParams

/-! # The Bukh–Conlon finite-family theorem at every rational exponent in `[1,2)` -/
namespace Family571
open BC SimpleGraph Fintype Finset Asymptotics Filter
noncomputable section
open Classical

/-- Both the whole family of labelled unions and its (possibly smaller)
bipartite subfamily give the matching exponent. One threshold works for
all larger multiplicities. The graph and the multiplicity are fixed in `n`. -/
theorem balanced_tree_family_theta {r a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (T : SimpleGraph (Vertex r a)) (tree : T.IsTree) (he : T.edgeFinset.card = b) (hbal : Balanced T b) :
    ∃ L : ℕ, ∀ t > L,
      ((fun n : ℕ ↦ (extremalNumberForFamily n (powerFamily T t) : ℝ)) =Θ[atTop]
        (fun n : ℕ ↦ (n:ℝ)^(2 - (a:ℝ)/b))) ∧
      ((fun n : ℕ ↦ (extremalNumberForFamily n (bipFamily T t) : ℝ)) =Θ[atTop]
        (fun n : ℕ ↦ (n:ℝ)^(2 - (a:ℝ)/b))) := by
  have hc : b+1 = r+a := by simpa [he,Vertex] using tree.card_edgeFinset
  have hr : 0 < r := by omega
  have : Nontrivial (Vertex r a) := Fintype.one_lt_card_iff_nontrivial.mp (by simp [Vertex]; omega)
  obtain ⟨L,hL⟩ := balanced_family_lower (by omega) (by omega) T he hbal tree.preconnected.exists_adj_of_nontrivial
  refine ⟨L,?_⟩; intro t ht
  refine ⟨⟨powerFamily_upper T tree he hr (by omega) (by omega),hL t ht⟩,
    bipFamily_upper T tree he hr (by omega) (by omega),(hL t ht).trans ?_⟩
  apply IsBigO.of_bound 1
  apply Filter.Eventually.of_forall; intro n
  simpa using extremal_power_le_bip r a t n T

/-- For every rational `1 ≤ α < 2`, an actual *nonempty finset* of finite
bipartite graphs on vertex types `Fin q` with the prescribed extremal order. -/
theorem all_rational_family_theta (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ F : Family, F.Nonempty ∧ (∀ H ∈ F, H.2.IsBipartite) ∧
      (fun n : ℕ ↦ (extremalNumberForFamily n F : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)^(α:ℝ)) := by
  obtain ⟨a,b,ha,hab,hexp⟩ := rational_parameters α h₁ h₂
  obtain ⟨r,T,ht,he,hb⟩ := Caterpillar.exists_balanced_tree ha hab
  obtain ⟨L,h⟩ := balanced_tree_family_theta ha hab T ht he hb
  let t := L+1
  exact ⟨bipFamily T t, ⟨_,powerLabel_mem_bip ha (by dsimp [t]; omega) ht.isBipartite⟩,
    fun _ hh ↦ (mem_bipFamily.mp hh).2,hexp ▸ (h t (by dsimp [t]; omega)).2⟩

/-- The `Θ` conclusion as positive two-sided constants at **all** sufficiently
large integer orders. The family is chosen before either the constants or `n`. -/
theorem all_rational_family_eventually (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ F : Family, F.Nonempty ∧ (∀ H ∈ F, H.2.IsBipartite) ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, ∀ n ≥ N, c * (n:ℝ)^(α:ℝ) ≤ (extremalNumberForFamily n F : ℝ) ∧
        (extremalNumberForFamily n F : ℝ) ≤ C * (n:ℝ)^(α:ℝ) := by
  obtain ⟨F,hF,hb,up,lo⟩ := all_rational_family_theta α h₁ h₂
  obtain ⟨C,hC,hu⟩ := isBigO_iff'.mp up
  obtain ⟨c,hc,hl⟩ := isBigO_iff''.mp lo
  refine ⟨F,hF,hb,c,C,hc,hC,eventually_atTop.mp ?_⟩
  filter_upwards [hl,hu] with n hn hn'
  simpa only [Real.norm_natCast,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using And.intro hn hn'

end
end Family571
