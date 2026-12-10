import Submission.PrefixLaw
import Submission.FaceBudgets
import Submission.TreeAssembly

/-! # Edge bound for a graph omitting a tree

Mark one tree edge. At a host arc, its two endpoints are reserved and
removed from the resource set. Disjoint successful rooted placements of
the two halves would reconstruct the tree. If the tree is absent, each
arc therefore costs one full unit of failure. Summing the rooted bounds
costs only the number of *unmarked vertices* times the host order.
-/

open Finset SimpleGraph
namespace Erdos548.Lists

variable {U V : Type}

private theorem marked_glue {T : SimpleGraph U} {G : SimpleGraph V}
    {S : Set U} {r t : U} (hr : r ∈ S) (ht : t ∈ Sᶜ)
    (cross : ∀ a b : U, a ∈ S → b ∈ Sᶜ → T.Adj a b → a = r ∧ b = t)
    {x y : V} (he : G.Adj x y) {P : Finset V} (hx : x ∉ P) (hy : y ∉ P) :
    box (rooted (T.induce S) ⟨r,hr⟩ G x) (rooted (T.induce Sᶜ) ⟨t,ht⟩ G y) P →
    T.IsContained G := by
  rintro ⟨A, hA, B, hB, hd, ⟨f, hfr, hf⟩, g, hgt, hg⟩
  have sep (a : S) (b : ↥Sᶜ) : f a ≠ g b := by
    intro eq
    by_cases ha : a = ⟨r,hr⟩ <;> by_cases hb : b = ⟨t,ht⟩
    · rw [ha, hfr, hb, hgt] at eq
      exact he.ne eq
    · rw [ha, hfr] at eq
      exact hx (eq ▸ hB (hg b hb))
    · rw [hb, hgt] at eq
      exact hy (eq ▸ hA (hf a ha))
    · exact disjoint_left.mp hd (hf a ha) (eq ▸ hg b hb)
  have bridge : G.Adj (f ⟨r,hr⟩) (g ⟨t,ht⟩) := by rwa [hfr, hgt]
  obtain ⟨F, _, _⟩ := glue_cut hr ht cross f g sep bridge
  exact ⟨F⟩

/-- Every graph omitting a given nontrivial tree has average degree at most
`|V(T)| - 2`, written without dividing by the host order. -/
theorem edge_bound [Fintype U] [Nontrivial U] [Fintype V]
    (T : SimpleGraph U) (hT : T.IsTree) (G : SimpleGraph V) (h : ¬ T.IsContained G) :
    2 * (G.edgeSet.ncard : ℚ) ≤ ((Fintype.card U : ℚ) - 2) * Fintype.card V := by
  classical
  let r : U := Classical.arbitrary U
  obtain ⟨t, ert⟩ := hT.preconnected.exists_adj_of_nontrivial r
  obtain ⟨S, hr, ht, hL, hR, cross⟩ := exists_cut_of_adj hT ert
  let L := rooted (T.induce S) ⟨r,hr⟩ G
  let R := rooted (T.induce Sᶜ) ⟨t,ht⟩ G
  let D := prefixLaw V
  have b := budgets D
  have arc (x y : V) (he : G.Adj x y) :
      1 ≤ D.d (ground x y) (L x) + D.d (ground y x) (R y) := by
    rw [show ground y x = ground x y from erase_right_comm]
    refine le_trans ?_ (b.split (ground x y) (L x) (R y) (up_rooted _ _ _ _) (up_rooted _ _ _ _))
    rw [← D.none (ground x y)]
    apply D.anti
    intro P hP ok
    exact h (marked_glue hr ht cross he (fun hx => notMem_erase x _ (mem_of_mem_erase (hP hx)))
      (fun hy => notMem_erase y _ (hP hy)) ok)
  have hones : (∑ x, ∑ _y ∈ G.neighborFinset x, (1 : ℚ)) = 2 * (G.edgeSet.ncard : ℚ) := by
    simp only [sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card, Set.fintypeCard_eq_ncard]
    push_cast
    rfl
  have hsum : 2 * (G.edgeSet.ncard : ℚ) ≤ total D G L + total D G R := calc
    _ = ∑ x, ∑ _y ∈ G.neighborFinset x, (1 : ℚ) := hones.symm
    _ ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (D.d (ground x y) (L x) + D.d (ground y x) (R y)) :=
      sum_le_sum fun x _ => sum_le_sum fun y hy => arc x y ((G.mem_neighborFinset x y).mp hy)
    _ = _ := by
      simp only [total, sum_add_distrib]
      congr 1
      exact sum_comm' (by simp [G.adj_comm])
  have il := total_rooted_le D b G (T.induce S) hL ⟨r,hr⟩
  have ir := total_rooted_le D b G (T.induce Sᶜ) hR ⟨t,ht⟩
  change total D G L ≤ _ at il
  change total D G R ≤ _ at ir
  have hc : Fintype.card S + Fintype.card ↥Sᶜ = Fintype.card U := by
    rw [Fintype.card_compl_set]
    have hle : Fintype.card S ≤ Fintype.card U :=
      Fintype.card_le_of_injective (Subtype.val : S → U) Subtype.val_injective
    omega
  have hc' : (Fintype.card S : ℚ) + Fintype.card ↥Sᶜ = Fintype.card U := by exact_mod_cast hc
  linarith only [hsum, il, ir, congrArg (· * (Fintype.card V : ℚ)) hc']

end Erdos548.Lists
