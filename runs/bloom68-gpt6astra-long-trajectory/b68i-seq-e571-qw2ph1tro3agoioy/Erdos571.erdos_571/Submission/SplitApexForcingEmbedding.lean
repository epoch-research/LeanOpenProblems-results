import Submission.SplitApexForcingRelation

/-!
# Exact physical copy of the whole split-apex envelope

The map is an injective graph homomorphism (`Copy`), not an induced embedding.
The two Boolean apex labels have different physical images even when their
proper host colours coincide. Every old vertex, including an isolated one,
is represented once and receives its actual arm.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta Rich RootedPacking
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
  · simp only [point,h0,h1,dif_neg,vertex]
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

variable [Fintype V] [Fintype W] [DecidableRel G.Adj]

/-- Global restoration commits exactly one connector for each old target edge.
Per-edge certificates may overlap beforehand; only the committed interiors
enter the subsequent ledgers. -/
theorem copy_of_safe_packings (σ : B.Coloring Bool) (n Λ : ℕ)
    (old : V ↪ W) (apex : Bool ↪ W) (hsep : ∀ b v, apex b ≠ old v)
    (harms : ∀ v, G.Adj (apex (σ v)) (old v))
    (Z : Finset W) (hold : ∀ v, old v ∈ Z) (hroot : ∀ b, apex b ∈ Z)
    (hpack : ∀ e : OEdge B σ, SafePacking (G := G) (n+1) Λ
      (old (OEdge.left σ e)) (old (OEdge.right σ e)) Z)
    (hbudget : Fintype.card (OEdge B σ)*n < Λ) :
    Nonempty (Copy (envelope σ n) G) := by
  let E := Fintype.card (OEdge B σ)
  let idx : Fin E ≃ OEdge B σ := (Fintype.equivFin _).symm
  let prop (i : Fin E) (p : Path G (n+1)) :=
    p.first = old (OEdge.left σ (idx i)) ∧ p.last = old (OEdge.right σ (idx i)) ∧
      Disjoint p.interior Z
  have horacle (i : Fin E) (U : Finset W) (hU : U.card < Λ) :
      ∃ p, prop i p ∧ Disjoint p.interior U := by
    obtain ⟨p,hp,hd⟩ := hpack (idx i)
    have hd' : Pairwise (fun i k => Disjoint ((p i).interior : Set W) ((p k).interior : Set W)) := by
      intro i k hik
      exact Finset.disjoint_coe.mpr (hd hik)
    obtain ⟨k,hk⟩ := exists_disjoint_of_card_lt _ hd' U hU
    exact ⟨p k,hp k,Finset.disjoint_coe.mp hk⟩
  obtain ⟨p,hp,hd⟩ := select_paths n E Λ prop horacle ∅ (by simpa only [card_empty,Nat.zero_add] using hbudget)
  let q (e : OEdge B σ) := p (idx.symm e)
  have hq (e : OEdge B σ) : (q e).first = old (OEdge.left σ e) ∧
      (q e).last = old (OEdge.right σ e) ∧ Disjoint (q e).interior Z := by
    simpa only [prop,q,Equiv.apply_symm_apply] using (hp (idx.symm e)).1
  let C : PhysicalEnvelope (G := G) σ n := {
    old := old
    apex := apex
    roots_separate := hsep
    path := q
    endpoints := fun e => ⟨(hq e).1,(hq e).2.1⟩
    interior_old := fun e v hv => Finset.disjoint_left.mp (hq e).2.2 hv (hold v)
    interior_apex := fun e b hv => Finset.disjoint_left.mp (hq e).2.2 hv (hroot b)
    disjoint := fun e f hef => hd (fun he => hef (idx.symm.injective he))
    arms := harms }
  exact ⟨C.copy⟩

/-- A deliberately generous target-only bound on the number of old edges. -/
theorem oriented_edges_le_square (σ : B.Coloring Bool) :
    Fintype.card (OEdge B σ) ≤ (Fintype.card V)^2 := by
  have hh := Fintype.card_le_of_injective (Subtype.val : OEdge B σ → V × V) Subtype.val_injective
  simpa only [Fintype.card_prod,pow_two] using hh

end Erdos571.SplitApex.Forcing
