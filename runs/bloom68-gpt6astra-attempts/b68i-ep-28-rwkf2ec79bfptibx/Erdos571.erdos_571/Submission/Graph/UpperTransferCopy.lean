import Submission.Graph.UpperTransferBasic

/-! Actual copies of the named two-hub construction, including bipartition swaps. -/
namespace Erdos571Proof
namespace UpperTransfer

open Function SimpleGraph
open scoped Classical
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


@[simp] lemma opposite_opposite (i : Fin 2) : TwoHub.opposite (TwoHub.opposite i) = i := by
  fin_cases i <;> rfl

lemma opposite_injective : Injective TwoHub.opposite := by
  intro i j h
  have := congrArg TwoHub.opposite h
  simpa only [opposite_opposite] using this

/-- A connected graph has only the two possible specified two-colorings. -/
lemma coloring_alignment {J : SimpleGraph U} (hJ : J.Connected)
    (c d : J.Coloring (Fin 2)) :
    (∀ u, d u = c u) ∨ (∀ u, d u = TwoHub.opposite (c u)) := by
  have hstep : ∀ {u v}, J.Adj u v → (c u = d u ↔ c v = d v) := by
    intro u v huv
    have hc := c.valid huv
    have hd := d.valid huv
    omega
  have hwalk : ∀ {u v}, J.Walk u v → (c u = d u ↔ c v = d v) := by
    intro u v w
    induction w with
    | nil => rfl
    | cons h w ih => exact (hstep h).trans ih
  obtain ⟨u⟩ := hJ.nonempty
  by_cases hu : c u = d u
  · left
    intro v
    obtain ⟨w⟩ := hJ u v
    exact ((hwalk w).mp hu).symm
  · right
    intro v
    have hv : c v ≠ d v := by
      obtain ⟨w⟩ := hJ u v
      exact fun h => hu ((hwalk w).mpr h)
    have hc : c v = 0 ∨ c v = 1 := by omega
    rcases hc with hc | hc <;> simp [TwoHub.opposite, hc] <;> omega

/-- Swapping the specified colors swaps the hubs and reverses every private route. -/
noncomputable def recolorCopy {J : SimpleGraph U} (c d : J.Coloring (Fin 2))
    (hd : ∀ u, d u = TwoHub.opposite (c u)) {k : ℕ} (hk : 1 ≤ k) :
    (B J c k).Copy (B J d k) := by
  classical
  have hcopy : Nonempty ((B J c k).Copy (B J d k)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    refine ⟨?_⟩
    let edge : ColoredEdge.Edge J c → ColoredEdge.Edge J d := fun e =>
      ⟨(e.1.2, e.1.1), e.2.1.symm,
        by rw [hd, e.2.2.2]; rfl,
        by rw [hd, e.2.2.1]; rfl⟩
    have hedge : Injective edge := by
      intro e f h
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun a : ColoredEdge.Edge J d => a.1.2) h
      · exact congrArg (fun a : ColoredEdge.Edge J d => a.1.1) h
    let base : (Fin 2 ⊕ U) ↪ TwoHub.Vertex J d m :=
      ⟨Sum.elim (fun i => .inl (TwoHub.opposite i)) (fun u => .inr (.inl u)), by
        rintro (i | u) (j | v) h
        · exact congrArg Sum.inl (opposite_injective (Sum.inl.inj h))
        · exact (Sum.inl_ne_inr h).elim
        · exact (Sum.inr_ne_inl h).elim
        · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))⟩
    let route : ColoredEdge.Edge J c → Fin (m + 2) → TwoHub.Vertex J d m :=
      fun e i => .inr (Subdivision.pathVertex J d m (edge e) i.rev)
    have hinside : ∀ e (i : Fin m),
        route e ⟨i.val + 1, by omega⟩ = .inr (.inr (edge e, i.rev)) := by
      intro e i
      change Sum.inr (Subdivision.pathVertex J d m (edge e) i.succ.castSucc.rev) = _
      simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.succ_castSucc,
        Subdivision.pathVertex_internal]
    apply copyTwoHub J c hk (B J d (m + 1)) base route
    · intro e
      change Sum.inr (Subdivision.pathVertex J d m (edge e) (0 : Fin (m + 2)).rev) = _
      simp only [Fin.rev_zero, Subdivision.pathVertex_last]
      rfl
    · intro e
      change Sum.inr (Subdivision.pathVertex J d m (edge e) (Fin.last (m + 1)).rev) = _
      simp only [Fin.rev_last, Subdivision.pathVertex_zero]
      rfl
    · rintro ⟨e,i⟩ ⟨f,j⟩ h
      simp only [hinside, Sum.inr.injEq, Prod.mk.injEq] at h
      exact Prod.ext (hedge h.1) (Fin.rev_injective h.2)
    · intro e i u h
      rw [hinside] at h
      cases u with
      | inl j => exact Sum.inr_ne_inl h
      | inr v => exact Sum.inr_ne_inl (Sum.inr.inj h)
    · intro e i
      apply (TwoHub.adj_nonhub_iff J d m (fun _ => True) _ _).mpr
      change (Subdivision.graph J d m).Adj
        (Subdivision.pathVertex J d m (edge e) i.castSucc.rev)
        (Subdivision.pathVertex J d m (edge e) i.succ.rev)
      simpa only [Fin.rev_castSucc, Fin.rev_succ] using
        (Subdivision.pathVertex_adj J d m (edge e) i.rev).symm
    · intro u
      change (TwoHub.graph J d m (fun _ => True)).Adj
        (.inl (TwoHub.opposite (c u))) (.inr (.inl u))
      rw [← hd]
      exact TwoHub.hub_adj J d m (fun _ => True) trivial
  exact Classical.choice hcopy

/-- An ordinary copy of a connected bipartite graph lifts, whether its parts
align directly or are globally swapped. -/
noncomputable def connectedCopy {J : SimpleGraph U} {A : SimpleGraph V}
    (hJ : J.Connected) (c : J.Coloring (Fin 2)) (d : A.Coloring (Fin 2))
    (f : J.Copy A) {k : ℕ} (hk : 1 ≤ k) : (B J c k).Copy (B A d k) := by
  let c' : J.Coloring (Fin 2) := Coloring.mk (fun u => d (f u))
    (fun h => d.valid (f.toHom.map_rel h))
  classical
  by_cases h : ∀ u, c' u = c u
  · exact TwoHub.mapCopy f h (k - 1) (fun _ _ => trivial)
  · have h' := (coloring_alignment hJ c c').resolve_left h
    exact (TwoHub.mapCopy f (fun _ => rfl) (k - 1) (p := fun _ => True)
      (q := fun _ => True) (fun _ _ => trivial)).comp (recolorCopy c c' h' hk)

end UpperTransfer
end Erdos571Proof
