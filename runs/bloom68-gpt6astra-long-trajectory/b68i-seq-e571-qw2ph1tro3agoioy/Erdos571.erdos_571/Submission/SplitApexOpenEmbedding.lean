import Submission.SplitApexOpenBasic

/-!
# Exact envelope embedding from physical paths

This standalone graph interface reproduces the elementary physical-envelope
construction, without importing the independent bad-path/forcing proof.
It maps every edge of the frozen `armedEdge` list and resolves all collisions.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Open
open Finset SimpleGraph OrientedTheta
variable {V W : Type*} {B : SimpleGraph V} {G : SimpleGraph W}

/-- The fully physical subdivision-and-arms data needed to map the frozen
`envelope` graph. All collision conditions refer to host vertices. -/
structure PhysicalEnvelope (σ : B.Coloring Bool) (n : ℕ) where
  old : V ↪ W
  apex : Bool ↪ W
  roots_separate : ∀ b v, apex b ≠ old v
  path : OEdge B σ → Path G (n+1)
  endpoints : ∀ e, (path e).first = old (OEdge.left σ e) ∧ (path e).last = old (OEdge.right σ e)
  interior_old : ∀ e v, old v ∉ (path e).interior
  interior_apex : ∀ e b, apex b ∉ (path e).interior
  disjoint : Pairwise (fun e f => Disjoint (path e).interior (path f).interior)
  arms : ∀ v, G.Adj (apex (σ v)) (old v)

namespace PhysicalEnvelope
variable {σ : B.Coloring Bool} {n : ℕ} (C : PhysicalEnvelope (G := G) σ n)

def vertex : ArmedVertex σ (Function.Embedding.refl V) n → W
  | .inl b => C.apex b.val
  | .inr (.inl v) => C.old v
  | .inr (.inr (e,k)) => C.path e (Path.inner n k)

theorem vertex_injective : Function.Injective C.vertex := by
  have hm (e : OEdge B σ) (k : Fin n) : C.path e (Path.inner n k) ∈ (C.path e).interior := by
    rw [Path.interior_eq_image]
    exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
  rintro (b | (v | ⟨e,k⟩)) (c | (u | ⟨f,l⟩)) he
  all_goals dsimp only [vertex] at he
  · exact congrArg Sum.inl (Subtype.ext (C.apex.injective he))
  · exact (C.roots_separate b.val u he).elim
  · exact (C.interior_apex f b.val (he.symm ▸ hm f l)).elim
  · exact (C.roots_separate c.val v he.symm).elim
  · exact congrArg (fun v => Sum.inr (Sum.inl v)) (C.old.injective he)
  · exact (C.interior_old f v (he.symm ▸ hm f l)).elim
  · exact (C.interior_apex e c.val (he ▸ hm e k)).elim
  · exact (C.interior_old e u (he ▸ hm e k)).elim
  · have hef : e = f := by
      by_contra hne
      exact Finset.disjoint_left.mp (C.disjoint hne) (hm e k) (he.symm ▸ hm f l)
    subst f
    have hkl : k = l := by
      have hh := congrArg Fin.val ((C.path e).injective he)
      apply Fin.ext
      change k.val+1 = l.val+1 at hh
      omega
    subst l
    rfl

/-- Every literal source position maps to its stored physical position. -/
theorem vertex_point (e : OEdge B σ) (i : Fin (n+2)) :
    C.vertex (.inr (point σ n e i)) = C.path e i := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    rw [point_zero]
    exact (C.endpoints e).1.symm
  by_cases h1 : i.val = n+1
  · have hi : i = Fin.last (n+1) := Fin.ext h1
    subst i
    rw [point_last]
    exact (C.endpoints e).2.symm
  · simp only [point,h0,h1,vertex]
    apply congrArg (C.path e)
    apply Fin.ext
    change i.val-1+1 = i.val
    omega

/-- Injective edge-preserving map of the EXACT frozen envelope definition. -/
def copy : Copy (envelope σ n) G where
  toHom := {
    toFun := C.vertex
    map_rel' := by
      intro x y hxy
      obtain ⟨i,hi⟩ := (armed_adj_iff σ (Function.Embedding.refl V) n x y).mp hxy
      change s(C.vertex x,C.vertex y) ∈ G.edgeSet
      have hmap : (armedEdge σ (Function.Embedding.refl V) n i).map C.vertex ∈ G.edgeSet := by
        cases i with
        | inl z =>
          rcases z with ⟨e,k⟩
          simp only [armedEdge,pathEdge,Sym2.map_mk,C.vertex_point]
          exact (C.path e).toHom.map_rel (show (pathGraph (n+2)).Adj k.castSucc k.succ by
            rw [pathGraph_adj]; exact Or.inl rfl)
        | inr v =>
          change G.Adj (C.apex (σ v)) (C.old v)
          exact C.arms v
      simpa only [hi,Sym2.map_mk] using hmap }
  injective' := C.vertex_injective

end PhysicalEnvelope

end Erdos571.SplitApex.Open
