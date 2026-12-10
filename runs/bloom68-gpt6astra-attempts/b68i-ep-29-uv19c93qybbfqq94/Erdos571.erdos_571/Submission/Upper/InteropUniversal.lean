import Submission.Upper.Negligibility
import Submission.Upper.AuxiliaryOrientation

/-! Every finite properly two-coloured core augmentation is contained in an
actual universal subdivided biclique. -/
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper
open Function SimpleGraph

namespace ApexSubdivision
variable {W : Type*}

@[simp] theorem chainVertex_inner (H : SimpleGraph W) (side : W → Bool) (k : ℕ)
    (e : Edge H side) (i : Fin k) :
    chainVertex H side k e (FPath.innerIndex k i) = .inl (.inr (e, i)) := by
  change chainVertex H side k e i.castSucc.succ = _
  simp only [chainVertex, Fin.cons_succ, Fin.snoc_castSucc]

/-- The augmentation contains its canonical, fully separated edge paths. -/
def canonical (H : SimpleGraph W) (side : W → Bool) (k : ℕ)
    (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y) :
    PathSystem H side k (graph H side k) where
  proper_side := hside
  core := ⟨fun w => .inl (.inl w), fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  apex := ⟨Sum.inr, Sum.inr_injective⟩
  core_apex := by intros; simp
  path e := ⟨⟨chainVertex H side k e, chain_adj H side k e⟩, chainVertex_injective H side k e⟩
  start e := by simp [FWalk.start, chainVertex]
  finish e := by
    change chainVertex H side k e (Fin.last k).succ = _
    simp only [chainVertex, Fin.cons_succ, Fin.snoc_last]
    rfl
  apex_adj := apex_adj H side k
  inner_core := by
    intro e i w
    change chainVertex H side k e (FPath.innerIndex k i) ≠ .inl (.inl w)
    simp only [chainVertex_inner, ne_eq, Sum.inl.injEq, Sum.inr_ne_inl, not_false_eq_true]
  inner_apex := by
    intro e i s
    change chainVertex H side k e (FPath.innerIndex k i) ≠ .inr s
    simp only [chainVertex_inner, ne_eq, Sum.inl_ne_inr, not_false_eq_true]
  inner_disjoint := by
    intro e f hef i j h
    change chainVertex H side k e (FPath.innerIndex k i) =
      chainVertex H side k f (FPath.innerIndex k j) at h
    rw [chainVertex_inner, chainVertex_inner] at h
    exact hef (congrArg Prod.fst (Sum.inr.inj (Sum.inl.inj h)))

/-- Transport an internal-vertex count, even though it occurs in the vertex type. -/
def copy_of_length_eq (H : SimpleGraph W) (side : W → Bool) {k l : ℕ} (h : k = l) :
    (graph H side k).Copy (graph H side l) := by
  subst l
  exact SimpleGraph.Copy.id _

/-- A side-preserving ordinary core copy extends to the full augmentation. -/
def copy_of_core_copy {A : Type*} {H : SimpleGraph W} {J : SimpleGraph A}
    {side : W → Bool} {color : A → Bool} (k : ℕ) (f : H.Copy J)
    (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y)
    (hcolor : ∀ ⦃x y⦄, J.Adj x y → color x ≠ color y)
    (hf : ∀ w, color (f w) = side w) :
    (graph H side k).Copy (graph J color k) :=
  ((canonical J color k hcolor).comap f hside hf).toCopy
end ApexSubdivision

/-- A uniform size bound for the universal host. An injection of the whole
core into `Fin m` is more than enough to embed each of its two parts. -/
theorem apexSubdivision_isContained_universal {W : Type*} [Fintype W]
    (H : SimpleGraph W) (side : W → Bool) (ell m : ℕ)
    (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y)
    (hm : Fintype.card W ≤ m) :
    ApexSubdivision.graph H side (ell - 1) ⊑ universalGraph ell m := by
  classical
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (by simpa using hm : Fintype.card W ≤ Fintype.card (Fin m))
  let f : W → Fin m ⊕ Fin m := fun w => if side w then .inr (e w) else .inl (e w)
  have hf : Injective f := by
    intro x y hxy
    cases hx : side x <;> cases hy : side y <;> simp only [f, hx, hy, Bool.false_eq_true,
      ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] at hxy
    all_goals exact e.injective hxy
  let core : H.Copy (completeBipartiteGraph (Fin m) (Fin m)) := {
    toHom := {
      toFun := f
      map_rel' := by
        intro x y hxy
        have hh := hside hxy
        cases hx : side x <;> cases hy : side y <;>
          simp_all [f, completeBipartiteGraph_adj] }
    injective' := hf }
  have hcolor : ∀ ⦃x y⦄, (completeBipartiteGraph (Fin m) (Fin m)).Adj x y →
      bicliqueSide m x ≠ bicliqueSide m y := by
    rintro (x | x) (y | y) h <;> simp_all [completeBipartiteGraph_adj, bicliqueSide]
  have hpreserve (w : W) : bicliqueSide m (core w) = side w := by
    cases hw : side w <;> simp [core, f, hw, bicliqueSide]
  exact ⟨ApexSubdivision.copy_of_core_copy (ell - 1) core hside hcolor hpreserve⟩

/-- Negligibility for the augmentation of every finite bipartite core, without
any extra hypotheses on connectedness or on the two part sizes. -/
theorem apexSubdivision_pathNegligible {W : Type*} [Fintype W]
    (H : SimpleGraph W) (side : W → Bool) (ell : ℕ)
    (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y) :
    PathNegligible (ApexSubdivision.graph H side (ell - 1)) ell := by
  apply pathNegligible_of_universal _ ell (Fintype.card W + 1) (by omega)
  exact apexSubdivision_isContained_universal H side ell _ hside (by omega)

end Erdos571.Upper
