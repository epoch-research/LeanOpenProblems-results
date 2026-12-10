import Submission.Graph.RichAssemblyLayout

/-! Realization of the Euclidean layout as an explicit copy of the actual
`TwoHubComplete`, rather than an unnamed isomorphic graph. -/
namespace Erdos571Proof
namespace RichAssembly

open Function SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma routePoint_adj {s t q i j : ℕ} (hj : 1 ≤ j)
    (F : Layout s t q i j → V)
    (hsecond : ∀ u w, TreeChild (width s t) (i+1) u w →
      G.Adj (F (.inl (.second u))) (F (.inl (.second w))))
    (hlinks : ∀ e, ∀ z : Fin (j-1+1),
      G.Adj (F (linkPoint (linkLeft i) (linkRight i) e z.castSucc))
        (F (linkPoint (linkLeft i) (linkRight i) e z.succ)))
    (a : Fin s) (b : Fin t) (p : Fin (q*j+i)) :
    G.Adj (F (routePoint hj a b p.castSucc)) (F (routePoint hj a b p.succ)) := by
  by_cases hp : p.val < q*j
  · let r : Fin q := ⟨p.val/j, (Nat.div_lt_iff_lt_mul (by omega)).2 hp⟩
    let z : Fin (j-1+1) := ⟨p.val%j, by have := Nat.mod_lt p.val (by omega : 0<j); omega⟩
    have hleft := routePoint_link (i := i) hj a b r z.castSucc
    have hright := routePoint_link (i := i) hj a b r z.succ
    have he : r.val*j+z.val = p.val := by
      dsimp [r, z]
      simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div p.val j
    have hes : r.val*j+z.succ.val = p.val+1 := by
      simp only [Fin.val_succ, ← Nat.add_assoc, he]
    have hpL : (⟨r.val*j+z.castSucc.val, by
        simp only [Fin.val_castSucc, he]
        have := p.isLt
        omega⟩ : Fin (q*j+i+1)) = p.castSucc := Fin.ext he
    have hpR : (⟨r.val*j+z.succ.val, by
        have := p.isLt; omega⟩ : Fin (q*j+i+1)) = p.succ := Fin.ext hes
    rw [hpL] at hleft
    rw [hpR] at hright
    rw [hleft, hright]
    exact hlinks (a,b,r) z
  · have hpb := p.isLt
    rw [routePoint_tail hj a b p.castSucc (by simp only [Fin.val_castSucc]; omega),
      routePoint_tail hj a b p.succ (by simp only [Fin.val_succ]; omega)]
    let z : Fin i := ⟨q*j+i-(p.val+1), by omega⟩
    have hz0 : (⟨q*j+i-p.succ.val, by simp only [Fin.val_succ]; omega⟩ : Fin (i+1)) =
        z.castSucc := Fin.ext rfl
    have hz1 : (⟨q*j+i-p.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ : Fin (i+1)) =
        z.succ := Fin.ext (by dsimp [z]; omega)
    rw [hz0, hz1]
    exact (hsecond _ _ (tailNode_child a b z)).symm

/-- The final assembly map, checked against the named edges of `B`. -/
noncomputable def layoutCopy {s t q i j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (F : Layout s t q i j ↪ V)
    (hsecond : ∀ u w, TreeChild (width s t) (i+1) u w →
      G.Adj (F (.inl (.second u))) (F (.inl (.second w))))
    (hfirst : ∀ a, G.Adj (F (.inl (firstHub s t q i))) (F (.inl (firstBranch i a))))
    (hlinks : ∀ e, ∀ z : Fin (j-1+1),
      G.Adj (F (linkPoint (linkLeft i) (linkRight i) e z.castSucc))
        (F (linkPoint (linkLeft i) (linkRight i) e z.succ))) :
    (TwoHubComplete s t (q*j+i)).Copy G := by
  let k := q*j+i
  have hk : 1 ≤ k := by
    have : 1 ≤ q*j := Nat.mul_pos (by omega) (by omega)
    dsimp [k]; omega
  let base : (Fin 2 ⊕ (Fin s ⊕ Fin t)) ↪ V :=
    ⟨fun u => F (.inl (baseMap s t q i u)),
      F.injective.comp (Sum.inl_injective.comp (baseMap_injective s t q i))⟩
  let pair := (completeEdgeEquiv s t).symm
  let route : ColoredEdge.Edge (completeBipartiteGraph (Fin s) (Fin t)) (completeColoring s t) →
      Fin (k+1) → V := fun e p => F (routePoint hj (pair e).1 (pair e).2 p)
  apply copyTwoHub (completeBipartiteGraph (Fin s) (Fin t)) (completeColoring s t)
    hk G base route
  · intro e
    obtain ⟨⟨a,b⟩, rfl⟩ := (completeEdgeEquiv s t).surjective e
    change F (routePoint hj ((completeEdgeEquiv s t).symm _).1
      ((completeEdgeEquiv s t).symm _).2 0) = _
    simp only [Equiv.symm_apply_apply, routePoint_zero hq hj]
    rfl
  · intro e
    obtain ⟨⟨a,b⟩, rfl⟩ := (completeEdgeEquiv s t).surjective e
    change F (routePoint hj ((completeEdgeEquiv s t).symm _).1
      ((completeEdgeEquiv s t).symm _).2 (Fin.last k)) = _
    simp only [Equiv.symm_apply_apply, k, routePoint_last hj]
    rfl
  · rintro ⟨e,r⟩ ⟨f,z⟩ he
    have hr0 : 0 < r.val+1 := by omega
    have hrk : r.val+1 < q*j+i := by have := r.isLt; dsimp [k] at this; omega
    obtain ⟨hp, ha, hb⟩ := routePoint_eq hq hj (pair e).1 (pair f).1 (pair e).2 (pair f).2
      ⟨r.val+1, by omega⟩ ⟨z.val+1, by have := z.isLt; dsimp [k] at this; omega⟩
      (F.injective he)
    have hef : e = f := pair.injective (Prod.ext (ha (by dsimp; omega)) (hb (by dsimp; omega)))
    have hrz : r = z := Fin.ext (by have := congrArg Fin.val hp; dsimp at this; omega)
    exact Prod.ext hef hrz
  · intro e r u he
    exact routePoint_ne_base hq hj (pair e).1 (pair e).2 _ (by dsimp; omega)
      (by dsimp; have := r.isLt; dsimp [k] at this; omega) u (F.injective he)
  · intro e p
    exact routePoint_adj hj F hsecond hlinks (pair e).1 (pair e).2 p
  · intro u
    cases u with
    | inl a => exact hfirst a
    | inr b => exact hsecond _ _ (secondBranch_child i b)

end RichAssembly
end Erdos571Proof
