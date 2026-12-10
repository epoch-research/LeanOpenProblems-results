import Submission.Interfaces

/-!
# Pulling a capped layout back along a bipartite embedding

In a `Shape` the two colors orient each edge uniquely. Swapping colors
swaps the two caps and reverses all subdivision indices.
-/

namespace E571.LightLayoutAux

open Finset Function

theorem proper_colors (P : Shape) : ∀ ⦃a b⦄, P.graph.Adj a b → P.col a ≠ P.col b := by
  rintro a b ⟨_, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩ <;> simp [P.src_col, P.dst_col]

/-- No two edge-list entries describe the same unordered graph edge. -/
theorem edge_lower (P : Shape) [DecidableRel P.graph.Adj] : Fintype.card P.E ≤ P.graph.edgeFinset.card := by
  classical
  rw [← card_univ]
  apply card_le_card_of_injOn (fun e => s(P.src e, P.dst e))
  · intro e _
    apply SimpleGraph.mem_edgeFinset.mpr
    refine ⟨?_, Or.inl ⟨e, rfl, rfl⟩⟩
    intro h; simpa [P.src_col, P.dst_col] using congrArg P.col h
  · intro e _ d _ h
    rcases Sym2.eq_iff.mp h with h | h
    · exact P.simple (Prod.ext h.1 h.2)
    · have he := congrArg P.col h.1
      simp [P.src_col, P.dst_col] at he

private theorem oriented_edges (H P : Shape) (f : H.V ↪ P.V)
    (ha : ∀ e, P.graph.Adj (f (H.src e)) (f (H.dst e))) (flip : Bool)
    (hc : ∀ v, P.col (f v) = xor flip (H.col v)) : ∃ g : H.E ↪ P.E,
      (∀ e, P.src (g e) = if flip then f (H.dst e) else f (H.src e)) ∧
      (∀ e, P.dst (g e) = if flip then f (H.src e) else f (H.dst e)) := by
  classical
  have h (e) : ∃ d, P.src d = (if flip then f (H.dst e) else f (H.src e)) ∧
      P.dst d = (if flip then f (H.src e) else f (H.dst e)) := by
    rcases (ha e).2 with ⟨d, hs, hd⟩ | ⟨d, hs, hd⟩
    · cases flip
      · exact ⟨d, hs, hd⟩
      · have he := P.src_col d; simp [hs, hc, H.src_col] at he
    · cases flip
      · have he := P.src_col d; simp [hs, hc, H.dst_col] at he
      · exact ⟨d, hs, hd⟩
  choose g hs hd using h
  refine ⟨⟨g, ?_⟩, hs, hd⟩
  intro e d h
  have h₁ := (hs e).symm.trans ((congrArg P.src h).trans (hs d))
  have h₂ := (hd e).symm.trans ((congrArg P.dst h).trans (hd d))
  cases flip
  · exact H.simple (Prod.ext (f.injective h₁) (f.injective h₂))
  · exact H.simple (Prod.ext (f.injective h₂) (f.injective h₁))

private theorem step_start (P : Shape) (k : ℕ) (e : P.E) :
    P.stepV k e 0 = .inr (.inl (P.src e)) := rfl

private theorem step_finish (P : Shape) (k : ℕ) (e : P.E) :
    P.stepV k e (Fin.last (k+1)) = .inr (.inl (P.dst e)) := by
  rw [← Fin.succ_last, Shape.stepV, Fin.cases_succ, Fin.lastCases_last]

private theorem step_inside (P : Shape) (k : ℕ) (e : P.E) (i : Fin k) :
    P.stepV k e i.castSucc.succ = .inr (.inr (e,i)) := by
  rw [Shape.stepV, Fin.cases_succ, Fin.lastCases_castSucc]

private def indices (flip : Bool) (k : ℕ) : Fin k ↪ Fin k :=
  if flip then ⟨Fin.rev, Fin.rev_injective⟩ else Embedding.refl _

private theorem rev_inside {k : ℕ} (i : Fin k) : i.castSucc.succ.rev = i.rev.castSucc.succ := by
  rw [Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]

/-- Lift the embedding to all vertices of the capped subdivision. -/
theorem pull_layout (H P : Shape) {k : ℕ} {W : Type} {G : SimpleGraph W} (l : Layout P k G)
    (f : H.V ↪ P.V) (ha : ∀ e, P.graph.Adj (f (H.src e)) (f (H.dst e)))
    (flip : Bool) (hc : ∀ v, P.col (f v) = xor flip (H.col v)) : Nonempty (Layout H k G) := by
  obtain ⟨g, hs, hd⟩ := oriented_edges H P f ha flip hc
  let caps : Bool ↪ Bool := ⟨xor flip, fun _ _ h => Bool.xor_right_inj.mp h⟩
  let lift : H.CapV k ↪ P.CapV k := caps.sumMap (f.sumMap (g.prodMap (indices flip k)))
  have step (e : H.E) (i : Fin (k+2)) : lift (H.stepV k e i) =
      P.stepV k (g e) (if flip then i.rev else i) := by
    refine Fin.cases ?_ (fun b => Fin.lastCases ?_ (fun j => ?_) b) i
    · cases flip <;> simp [step_start, step_finish, hs, hd, lift]
    · cases flip <;> simp [step_start, step_finish, hs, hd, lift]
    · cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, rev_inside, step_inside] <;> rfl
  refine ⟨⟨lift.trans l.f, ?_, ?_⟩⟩
  · intro v
    change G.Adj (l.f (.inl (xor flip (H.col v)))) (l.f (.inr (.inl (f v))))
    rw [← hc]; exact l.cap_adj (f v)
  · intro e i
    change G.Adj (l.f (lift _)) (l.f (lift _))
    rw [step, step]
    cases flip
    · exact l.path_adj (g e) i
    · simpa only [↓reduceIte, Fin.rev_castSucc, Fin.rev_succ] using (l.path_adj (g e) i.rev).symm

end E571.LightLayoutAux
