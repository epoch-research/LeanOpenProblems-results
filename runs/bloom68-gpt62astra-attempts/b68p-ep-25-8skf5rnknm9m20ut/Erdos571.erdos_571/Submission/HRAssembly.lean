import Submission.HRConnector

/-! Reading the `m` interior positions of a path, and gluing packed interiors
to the terminals on the exact `CapV` domain. -/
namespace E571.HR
open SimpleGraph Finset Function

variable {V : Type} {G : SimpleGraph V} {m : ℕ}

/-- `f` in order is the entire interior of a route from `x` to `u`. -/
def Interior (G : SimpleGraph V) (x u : V) (f : Fin m → V) : Prop :=
  ∃ p : Seq V (m+1), Path G p ∧ p 0 = x ∧ p (.last (m+1)) = u ∧
    ∀ k, f k = p k.castSucc.succ

theorem interior_of_clean {x u : V} {B : Finset V} (hp : Clean G (m+1) x u B) :
    ∃ f : Fin m ↪ V, Interior G x u f ∧ ∀ k, f k ∉ B := by
  obtain ⟨p, hpath, h0, hend, hclean⟩ := hp
  let f : Fin m ↪ V := ⟨fun k ↦ p k.castSucc.succ,
    hpath.1.comp ((Fin.succ_injective _).comp (Fin.castSucc_injective _))⟩
  exact ⟨f, ⟨p, hpath, h0, hend, fun _ ↦ rfl⟩, fun k ↦
    hclean _ (Fin.succ_ne_zero _) (Fin.castSucc_ne_last k.succ)⟩

/-- Reassociate the terminal and interior embeddings and check `track` at its
first, interior and last positions. -/
theorem assemble (P : Pat) (b : Bool ⊕ P.Vert ↪ V) (f : Fin P.e × Fin m ↪ V)
    (sep : ∀ a i, b a ≠ f i)
    (hL : ∀ i : Fin P.l, G.Adj (b (.inl false)) (b (.inr (.inl i))))
    (hR : ∀ i : Fin P.r, G.Adj (b (.inl true)) (b (.inr (.inr i))))
    (paths : ∀ e, Interior G (b (.inr (.inl (P.left e)))) (b (.inr (.inr (P.right e))))
      (fun k ↦ f (e,k))) : Route P m G := by
  let both : (Bool ⊕ P.Vert) ⊕ (Fin P.e × Fin m) ↪ V :=
    ⟨Sum.elim b f, b.injective.sumElim f.injective sep⟩
  let z : CapV P m ↪ V := (Equiv.sumAssoc _ _ _).symm.toEmbedding.trans both
  have zport (v : P.Vert) : z (port v) = b (.inr v) := rfl
  have zmid (e : Fin P.e) (k : Fin m) : z (mid e k) = f (e,k) := rfl
  refine ⟨z, hL, hR, ?_⟩
  intro e i
  obtain ⟨p, hp, h0, hend, hmid⟩ := paths e
  have htrack (a : Fin (m+1+1)) : z (track P m e a) = p a := by
    induction a using Fin.cases with
    | zero => simpa only [track, Fin.cases_zero, zport] using h0.symm
    | succ a =>
      induction a using Fin.lastCases with
      | last =>
        rw [track, Fin.cases_succ, Fin.lastCases_last, zport, Fin.succ_last]
        exact hend.symm
      | cast k => simpa only [track, Fin.cases_succ, Fin.lastCases_castSucc, zmid] using hmid k
  rw [htrack, htrack]
  exact hp.2 i

end E571.HR
