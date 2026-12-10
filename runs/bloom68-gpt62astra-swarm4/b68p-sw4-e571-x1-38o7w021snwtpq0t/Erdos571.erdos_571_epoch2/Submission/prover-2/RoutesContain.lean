import Submission.LiftDefs

namespace Erdos571.Lift.Routes

open SimpleGraph

variable {V W E : Type} {G : SimpleGraph V} {l r : E → W} {side : W → Bool} {k : ℕ}

/-- The lift numbers its interior vertices from zero; the row also includes the left endpoint. -/
private def innerIdx (i : Fin (k - 1)) : Fin (k + 1) := ⟨i.val + 1, by omega⟩

private def innerVertex (t : Routes G l r side k) (z : E × Fin (k - 1)) : V :=
  t.p z.1 (innerIdx z.2)

private def realize (t : Routes G l r side k) : UV W E k → V :=
  Sum.elim t.a (Sum.elim t.b (innerVertex t))

private theorem innerVertex_mem (t : Routes G l r side k) (e : E) (i : Fin (k - 1)) :
    innerVertex t (e, i) ∈ (t.p e).inner := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨innerIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  change 0 < i.val + 1 ∧ i.val + 1 < k
  omega

private theorem innerVertex_injective (t : Routes G l r side k) :
    Function.Injective (innerVertex t) := by
  intro ⟨e, i⟩ ⟨f, j⟩ h
  by_cases hef : e = f
  · subst f
    have hij : innerIdx i = innerIdx j := (t.walk e).2 h
    have hv : i.val + 1 = j.val + 1 := congrArg Fin.val hij
    exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel hv))
  · exact ((Finset.disjoint_left.mp (t.ii e f hef)) (innerVertex_mem t e i)
      (h.symm ▸ innerVertex_mem t f j)).elim

private theorem realize_injective (t : Routes G l r side k) : Function.Injective (realize t) := by
  apply Sum.elim_injective.mpr
  refine ⟨t.a.injective, Sum.elim_injective.mpr ⟨t.b.injective, innerVertex_injective t, ?_⟩, ?_⟩
  · intro w ⟨e, i⟩ h
    apply t.ib e w
    rw [h]
    exact innerVertex_mem t e i
  · intro c z
    rcases z with w | ⟨e, i⟩
    · exact t.ab c w
    · intro h
      apply t.ia e c
      rw [h]
      exact innerVertex_mem t e i

/-- At either endpoint use the route's endpoint equation; inside, undo the shift in `spot`. -/
private theorem realize_spot (t : Routes G l r side k) (hk : 0 < k) (e : E) (i : Fin (k + 1)) :
    realize t (spot l r k e i) = t.p e i := by
  by_cases hlt : i.val < k
  · by_cases h0 : i.val = 0
    · simp only [spot, dif_pos h0]
      have hi : i = 0 := Fin.ext h0
      rw [hi]
      exact (t.left e).symm
    · simp only [spot, dif_neg h0, dif_pos hlt]
      apply congrArg (t.p e)
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
  · have h0 : i.val ≠ 0 := by omega
    have hi : i = Fin.last k := Fin.ext (by change i.val = k; omega)
    simp only [spot, dif_neg h0, dif_neg hlt]
    rw [hi]
    exact (t.right e).symm

/-- The apices, branch vertices, and route interiors form a copy of the apex lift. -/
theorem contained (t : Routes G l r side k) (hk : 0 < k) : apexLift l r side k ⊑ G := by
  refine ⟨⟨⟨realize t, ?_⟩, realize_injective t⟩⟩
  intro x y hxy
  rcases ((fromEdgeSet_adj _).mp hxy).1 with ⟨w, hw⟩ | ⟨⟨e, i⟩, hei⟩
  · rcases Sym2.eq_iff.mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact t.spoke w
    · exact (t.spoke w).symm
  · have hadj : G.Adj (realize t (spot l r k e i.castSucc)) (realize t (spot l r k e i.succ)) := by
      rw [realize_spot t hk, realize_spot t hk]
      exact (t.walk e).1 i
    rcases Sym2.eq_iff.mp hei with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

end Erdos571.Lift.Routes
