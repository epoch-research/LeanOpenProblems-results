import Submission.Algebraic.BCQuotas
import Submission.Algebraic.BCSpine
import Submission.Algebraic.BCCredits

/-! # Explicit balanced tree with `a` nonroots and `b` edges for every `1 ≤ a ≤ b`

Write `a=n+1`, `b=a+d`. Attach `leaves n d i` rooted leaves to vertex `i` of
a path on `a` vertices. Remainders split the `a` tokens of each spine edge
between its two endpoints so that every nonroot receives exactly `b` tokens.
-/
namespace BC.Caterpillar
open SimpleGraph Finset Fintype BC.Quota
noncomputable section
open Classical

abbrev Leaf (n d : ℕ) := Σ i : Fin (n+1), Fin (leaves n d i)
abbrev roots (n d : ℕ) := Fintype.card (Leaf n d)
def attach (n d : ℕ) (k : Fin (roots n d)) := ((equivFin (Leaf n d)).symm k).1
abbrev tree (n d : ℕ) := Spine.graph (attach n d)

theorem roots_eq (n d : ℕ) : roots n d = d+1 := by simp [roots, Leaf, leaves_sum]

theorem edges_eq (n d : ℕ) : (tree n d).edgeFinset.card = n+1+d := by
  rw [Spine.edge_card, roots_eq]; omega

def credit {n d : ℕ} : Fin n ⊕ Fin (roots n d) → Fin (n+1) → ℕ
  | .inl i, v => (if v = i.castSucc then rem n d ((i:ℕ)+1) else 0) +
                  (if v = i.succ then n+1-rem n d ((i:ℕ)+1) else 0)
  | .inr k, v => if v = attach n d k then n+1 else 0

theorem credit_support {n d : ℕ} (j : Fin n ⊕ Fin (roots n d)) (v : Fin (n+1)) :
    credit j v ≠ 0 → Sum.inr v ∈ Spine.edge (attach n d) j := by
  cases j <;> simp [credit, Spine.edge]; grind

theorem credit_cap {n d : ℕ} (j : Fin n ⊕ Fin (roots n d)) : ∑ v, credit j v ≤ n+1 := by
  cases j with
  | inl i => simp [credit, sum_add_distrib, Nat.add_sub_of_le (rem_le n d _)]
  | inr k => simp [credit]

theorem leaf_credit (n d : ℕ) (v : Fin (n+1)) :
    ∑ k : Fin (roots n d), credit (Sum.inr k) v = leaves n d v * (n+1) := by
  rw [← (equivFin (Leaf n d)).sum_comp, Fintype.sum_sigma]
  simp [credit, attach]

theorem credit_demand (n d : ℕ) (v : Fin (n+1)) :
    ∑ j : Fin n ⊕ Fin (roots n d), credit j v = n+1+d := by
  rw [Fintype.sum_sum_type, leaf_credit]
  simpa only [credit,sum_add_distrib, right_sum,left_sum] using (credit_eq n d v)

theorem balanced (n d : ℕ) : Balanced (tree n d) (n+1+d) :=
  balanced_of_credits _ ⟨_,Spine.edge_inj (attach n d)⟩ (Spine.edge_mem _) credit
    credit_support credit_cap (fun v ↦ (credit_demand n d v).ge)

/-- No coprimality or strict density assumption needed. -/
theorem exists_balanced_tree {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ r, ∃ T : SimpleGraph (Vertex r a), T.IsTree ∧ T.edgeFinset.card = b ∧ Balanced T b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ⟨_,tree n d,Spine.tree _,edges_eq n d,balanced n d⟩

end
end BC.Caterpillar
