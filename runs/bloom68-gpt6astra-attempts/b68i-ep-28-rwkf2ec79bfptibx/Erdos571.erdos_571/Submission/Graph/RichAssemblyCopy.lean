import Submission.Graph.RichAssemblyPaths

/-! Conversion from private exact-length replacement routes to an ordinary
copy of the actual `TwoHub.graph` constructor (including its edge labels). -/
namespace Erdos571Proof
namespace RichAssembly

open Function SimpleGraph

variable {U V : Type*}

/-- An API for realizing the actual two-hub constructor. -/
def copyTwoHub (H : SimpleGraph U) (c : H.Coloring (Fin 2))
    {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph V)
    (base : (Fin 2 ⊕ U) ↪ V)
    (route : ColoredEdge.Edge H c → Fin (k + 1) → V)
    (hzero : ∀ e, route e 0 = base (.inr e.1.1))
    (hlast : ∀ e, route e (Fin.last k) = base (.inr e.1.2))
    (hprivate : Injective (fun p : ColoredEdge.Edge H c × Fin (k - 1) =>
      route p.1 ⟨p.2.val + 1, by have := p.2.isLt; omega⟩))
    (hnotbase : ∀ e (r : Fin (k - 1)) u,
      route e ⟨r.val + 1, by have := r.isLt; omega⟩ ≠ base u)
    (hadj : ∀ e (r : Fin k), G.Adj (route e r.castSucc) (route e r.succ))
    (hhub : ∀ u, G.Adj (base (.inl (c u))) (base (.inr u))) :
    (B H c k).Copy G := by
  let F : TwoHub.Vertex H c (k - 1) → V
    | .inl d => base (.inl d)
    | .inr (.inl u) => base (.inr u)
    | .inr (.inr p) => route p.1 ⟨p.2.val + 1, by have := p.2.isLt; omega⟩
  have hinj : Injective F := by
    rintro (a | (u | p)) (b | (v | q)) he
    · exact congrArg Sum.inl (Sum.inl.inj (base.injective he))
    · exact (Sum.inl_ne_inr (base.injective he)).elim
    · exact (hnotbase q.1 q.2 (.inl a) he.symm).elim
    · exact (Sum.inr_ne_inl (base.injective he)).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj (base.injective he))
    · exact (hnotbase q.1 q.2 (.inr u) he.symm).elim
    · exact (hnotbase p.1 p.2 (.inl b) he).elim
    · exact (hnotbase p.1 p.2 (.inr v) he).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (hprivate he)
  have hleft : ∀ e (r : Fin (k - 1 + 1)),
      F (.inr (Subdivision.leftPoint H c (k - 1) (e, r))) =
        route e ⟨r.val, by have := r.isLt; omega⟩ := by
    intro e r
    dsimp only [Subdivision.leftPoint]
    split_ifs with hr
    · change base (.inr e.1.1) = route e _
      have hz : (⟨r.val, by have := r.isLt; omega⟩ : Fin (k + 1)) = 0 := Fin.ext hr
      rw [hz, hzero]
    · change route e _ = route e _
      congr 1
      apply Fin.ext
      dsimp
      omega
  have hright : ∀ e (r : Fin (k - 1 + 1)),
      F (.inr (Subdivision.rightPoint H c (k - 1) (e, r))) =
        route e ⟨r.val + 1, by have := r.isLt; omega⟩ := by
    intro e r
    dsimp only [Subdivision.rightPoint]
    split_ifs with hr
    · change base (.inr e.1.2) = route e _
      have hz : (⟨r.val + 1, by have := r.isLt; omega⟩ : Fin (k + 1)) = Fin.last k :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hz, hlast]
    · rfl
  exact (TwoHub.model H c (k - 1) (fun _ => True)).copyTo G ⟨F, hinj⟩ (by
    intro e
    cases e with
    | inl p =>
      change G.Adj (F (.inr (Subdivision.leftPoint H c (k - 1) p)))
        (F (.inr (Subdivision.rightPoint H c (k - 1) p)))
      rw [hleft, hright]
      exact hadj p.1 ⟨p.2.val, by have := p.2.isLt; omega⟩
    | inr u => exact hhub u.val)

/-- The color-oriented edge type in the canonical complete bipartite graph
really is the cartesian product of the two specified parts. -/
def completeEdge {s t : ℕ} (p : Fin s × Fin t) :
    ColoredEdge.Edge (completeBipartiteGraph (Fin s) (Fin t)) (completeColoring s t) :=
  ⟨(.inl p.1, .inr p.2), by simp, rfl, rfl⟩

lemma completeEdge_injective {s t : ℕ} : Injective (@completeEdge s t) := by
  intro p q h
  have hh := congrArg Subtype.val h
  simpa only [completeEdge, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.ext_iff] using hh

lemma completeEdge_surjective {s t : ℕ} : Surjective (@completeEdge s t) := by
  rintro ⟨⟨a, b⟩, hab, ha, hb⟩
  cases a with
  | inr a => change (1 : Fin 2) = 0 at ha; norm_num at ha
  | inl a =>
    cases b with
    | inl b => change (0 : Fin 2) = 1 at hb; norm_num at hb
    | inr b => exact ⟨(a, b), rfl⟩

noncomputable def completeEdgeEquiv (s t : ℕ) :
    (Fin s × Fin t) ≃
      ColoredEdge.Edge (completeBipartiteGraph (Fin s) (Fin t)) (completeColoring s t) :=
  Equiv.ofBijective _ ⟨completeEdge_injective, completeEdge_surjective⟩

@[simp] lemma completeEdgeEquiv_apply {s t : ℕ} (p : Fin s × Fin t) :
    completeEdgeEquiv s t p = completeEdge p := rfl

end RichAssembly
end Erdos571Proof
