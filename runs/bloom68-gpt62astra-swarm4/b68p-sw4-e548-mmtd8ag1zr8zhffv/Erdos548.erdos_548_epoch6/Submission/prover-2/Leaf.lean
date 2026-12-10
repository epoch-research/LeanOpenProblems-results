import Submission.CountBase

/-! Abstract averaged marked-edge leaf transition.  The only section-mass algebraic
input is the difference between summed positive and negative last-element sections. -/
namespace Erdos548
open Finset SimpleGraph
noncomputable section
open scoped Classical

universe u
variable {W : Type u} [DecidableEq W]

/-- Abstract version usable with any nonnegative mass L given by Lubell weights,
satisfying its two endpoint-section estimates. -/
theorem dart_leaf_local (X N : Finset W) (hNX : N ⊆ X)
    (L : Finset W → (Finset W → Prop) → ℕ)
    (hL : ∀ Y A, L Y A = ∑ S ∈ Y.powerset,
      if A S then S.card.factorial * (Y.card - S.card).factorial else 0)
    (hsections : ∀ C : Finset W → Prop,
        (∑ u ∈ X, L (X.erase u) (fun S => C (insert u S))) ≤
        (∑ u ∈ X, L (X.erase u) C) + X.card.factorial)
    (P Q : W → Finset W → Prop)
    (hl : ∀ u ∈ N, ∀ x S R, S ⊆ X.erase u → x ∈ S → R ⊆ S → P x R → Q u S) :
    (∑ u ∈ N, L (X.erase u) (fun S => ¬ Q u S)) ≤
    (∑ u ∈ N, L (X.erase u) (fun S => ¬ P u S)) + X.card.factorial := by
  classical
  let C : Finset W → Prop := fun S => ∃ x ∈ S, ∃ R ⊆ S, P x R
  have hm : Monotone C := by
    intro S Z hSZ
    rintro ⟨x, hx, R, hR, hp⟩
    exact ⟨x, hSZ hx, R, hR.trans hSZ, hp⟩
  let a := fun u => L (X.erase u) C
  let b := fun u => L (X.erase u) (fun S => C (insert u S))
  have hab (u : W) : a u ≤ b u := by
    dsimp only [a,b]
    rw [hL,hL]
    apply Finset.sum_le_sum
    intro S _
    by_cases h : C S
    · simp [h, hm (Finset.subset_insert u S) h]
    · simp [h]
  have hpoint (u : W) (hu : u ∈ N) :
      L (X.erase u) (fun S => ¬ Q u S) + a u ≤ L (X.erase u) (fun S => ¬ P u S) + b u := by
    dsimp only [a,b]
    rw [hL,hL,hL,hL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hsub := Finset.mem_powerset.mp hS
    have hCQ : C S → Q u S := by
      rintro ⟨x, hx, R, hR, hp⟩
      exact hl u hu x S R hsub hx hR hp
    have hPD : P u S → C (insert u S) := by
      intro hp
      exact ⟨u, Finset.mem_insert_self u S, S, Finset.subset_insert u S, hp⟩
    have hCD := hm (Finset.subset_insert u S)
    by_cases hc : C S
    · have hq := hCQ hc
      have hd := hCD hc
      simp [hc,hq,hd]
    · by_cases hp : P u S
      · have hd := hPD hp
        simp [hc,hp,hd] <;> split_ifs <;> omega
      · simp [hc,hp] <;> split_ifs <;> omega
  have hsum : (∑ u ∈ X, a u) + (∑ u ∈ X, (b u - a u)) = ∑ u ∈ X, b u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => Nat.add_sub_of_le (hab u))
  have hbd : (∑ u ∈ X, (b u - a u)) ≤ X.card.factorial := by
    have h := hsections C
    change (∑ u ∈ X, b u) ≤ (∑ u ∈ X, a u) + _ at h
    omega
  calc
    _ ≤ ∑ u ∈ N, (L (X.erase u) (fun S => ¬ P u S) + (b u - a u)) := by
      apply Finset.sum_le_sum
      intro u hu
      have := hpoint u hu
      omega
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left ((Finset.sum_le_sum_of_subset hNX).trans hbd) _

/-- Ordered-neighbor-sum leaf law; horizon is `(univ.erase u).erase v`. -/
theorem dart_leaf_sum [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (L : Finset W → (Finset W → Prop) → ℕ)
    (hL : ∀ Y A, L Y A = ∑ S ∈ Y.powerset,
      if A S then S.card.factorial * (Y.card - S.card).factorial else 0)
    (hsections : ∀ (X : Finset W) (C : Finset W → Prop),
        (∑ u ∈ X, L (X.erase u) (fun S => C (insert u S))) ≤
        (∑ u ∈ X, L (X.erase u) C) + X.card.factorial)
    (P Q : W → W → Finset W → Prop)
    (hl : ∀ u v x S R, G.Adj u v → u ∉ S → v ∉ S → x ∈ S → R ⊆ S → P x v R → Q u v S) :
    (∑ v, ∑ u ∈ G.neighborFinset v, L ((univ.erase u).erase v) (fun S => ¬Q u v S)) ≤
    (∑ v, ∑ u ∈ G.neighborFinset v, L ((univ.erase u).erase v) (fun S => ¬P u v S)) +
      Fintype.card W * (Fintype.card W - 1).factorial := by
  classical
  calc
    _ ≤ ∑ v, ((∑ u ∈ G.neighborFinset v, L ((univ.erase u).erase v) (fun S => ¬P u v S)) +
        (Fintype.card W - 1).factorial) := by
      apply Finset.sum_le_sum
      intro v _
      have hNX : G.neighborFinset v ⊆ univ.erase v := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨(G.mem_neighborFinset v u).mp hu |>.ne.symm, mem_univ _⟩
      have h := dart_leaf_local (univ.erase v) (G.neighborFinset v) hNX L hL
        (hsections _) (fun u => P u v) (fun u => Q u v) (by
          intro u hu x S R hsub hx hR hp
          have hv : v ∉ S := fun hv => Finset.notMem_erase v _ (Finset.erase_subset _ _ (hsub hv))
          have hnu : u ∉ S := fun h => Finset.notMem_erase u _ (hsub h)
          exact hl u v x S R ((G.mem_neighborFinset v u).mp hu).symm hnu hv hx hR hp)
      simpa only [Finset.erase_right_comm (a := v), Finset.card_erase_of_mem (mem_univ v),
        Finset.card_univ] using h
    _ = _ := by rw [Finset.sum_add_distrib]; simp

end
end Erdos548
namespace Erdos548
open Finset SimpleGraph
/-- Each marked-leaf step loses at most one trial per pivot per order. -/
theorem badCount_leaf {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (P Q : W → W → Finset W → Prop)
    (hl : ∀ u v x S R, G.Adj u v → u ∉ S → v ∉ S → x ∈ S → R ⊆ S → P x v R → Q u v S) :
    badCount G Q ≤ badCount G P + Fintype.card W * (Fintype.card W - 1).factorial := by
  classical
  apply dart_leaf_sum G lubCount (fun _ _ => rfl) _ P Q hl
  intro X C
  have hp := lubCount_sum_insert X C
  have hm := lubCount_sum_erase X C
  by_cases ht : C X <;> simp only [ht, if_true, if_false] at hm <;> omega
end Erdos548
