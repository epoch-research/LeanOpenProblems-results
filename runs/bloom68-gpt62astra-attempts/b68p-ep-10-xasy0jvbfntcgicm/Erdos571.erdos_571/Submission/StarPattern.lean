import Submission.HubPattern

/-! The star seed and its linear upper bound. -/

namespace Erdos571
open Function

/-- One centre and `t` leaves. -/
def star (t : ℕ) : Pat where
  V := Unit ⊕ Fin t
  E := Fin t
  l _ := .inl ()
  r i := .inr i
  side := Sum.elim (fun _ => false) (fun _ => true)
  side_l _ := rfl
  side_r _ := rfl

theorem star_simple (t : ℕ) : (star t).Simple := fun _ _ h => Sum.inr.inj (Prod.mk.inj h).2

theorem star_aligned (t : ℕ) : (star t).Aligned := by
  intro c hc
  refine ⟨c (.inl ()), fun x => ?_⟩
  rcases x with ⟨⟩ | i
  · simp [star]
  · have h : c (.inl ()) ≠ c (.inr i) := hc i
    change c (.inr i) = (c (.inl ()) ^^ true)
    cases hc₁ : c (.inl ()) <;> cases hc₂ : c (.inr i) <;> simp_all

theorem star_edge (t : ℕ) (ht : 0 < t) : Nonempty (star t).E := ⟨⟨0,ht⟩⟩

/-- A vertex with at least `t` neighbours supplies a star. -/
theorem star_in_of_degree {t : ℕ} {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (x : X) (hd : t ≤ G.degree x) : (star t).In G := by
  classical
  obtain ⟨u⟩ : Nonempty (Fin t ↪ G.neighborSet x) :=
    Embedding.nonempty_of_card_le (by simpa [G.card_neighborSet_eq_degree] using hd)
  let f : (star t).V → X := Sum.elim (fun _ => x) (fun i => (u i).val)
  have ha (i : Fin t) : G.Adj x (u i).val := (u i).property
  refine ⟨f, ?_, ha⟩
  intro i j he
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
  · rfl
  · exact False.elim ((ha j).ne he)
  · exact False.elim ((ha i).ne he.symm)
  · exact congrArg Sum.inr (u.injective (Subtype.ext he))

/-- A linear threshold suffices, uniformly over all finite hosts (also empty ones). -/
theorem star_upper (t : ℕ) (ht : 0 < t) : (star t).Upper 0 := by
  classical
  refine ⟨(t : ℝ), by exact_mod_cast ht, ?_⟩
  intro X _ G he
  have hc : t * Fintype.card X < G.edgeFinset.card := by
    exact_mod_cast (show (t : ℝ) * Fintype.card X < G.edgeFinset.card by simpa using he)
  by_contra hn
  have hd (x : X) : G.degree x ≤ t := Nat.le_of_lt <| lt_of_not_ge fun h => hn (star_in_of_degree G x h)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => hd x)
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  simp [Nat.mul_comm] at hsum
  omega

end Erdos571
