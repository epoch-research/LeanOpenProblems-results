import Submission.Erdos571RootPower

/-! # Transporting a proper bipartition across an uncolored graph copy -/

open SimpleGraph

namespace Erdos571.Orient

/-- An edgewise locally constant label is unchanged along every reachable pair. -/
theorem eq_of_reachable {V L : Type*} {G : SimpleGraph V} (label : V → L)
    (edge_const : ∀ ⦃u v⦄, G.Adj u v → label u = label v)
    {u v : V} (p : G.Reachable u v) : label u = label v := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => rfl
  | cons h _ ih => exact (edge_const h).trans ih

/-- Proper two-colorings of a preconnected graph agree up to one global flip. -/
theorem proper_eq_xor {V : Type*} {G : SimpleGraph V} (hG : G.Preconnected)
    {c d : V → Bool} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (hd : ∀ ⦃u v⦄, G.Adj u v → d u ≠ d v) : ∃ b : Bool, ∀ v, d v = c v ^^ b := by
  cases isEmpty_or_nonempty V with
  | inl hi => exact ⟨false,fun v => isEmptyElim v⟩
  | inr he =>
    obtain ⟨w⟩ := he
    let z (v : V) : Bool := c v ^^ d v
    have hz : ∀ ⦃u v⦄, G.Adj u v → z u = z v := by
      intro u v ha
      have h₁ := hc ha
      have h₂ := hd ha
      dsimp only [z]
      revert h₁ h₂; cases c u <;> cases c v <;> cases d u <;> cases d v <;> decide
    refine ⟨z w, fun v => ?_⟩
    rw [eq_of_reachable z hz (hG w v)]
    dsimp [z]; cases c v <;> cases d v <;> rfl

/-- Pull a bipartite host coloring back to a copy, recovering its source coloring
up to a single switch. This requires preconnectedness only of the source. -/
theorem copy_eq_xor {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Copy H) (hG : G.Preconnected) {c : V → Bool} {d : W → Bool}
    (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (hd : ∀ ⦃u v⦄, H.Adj u v → d u ≠ d v) : ∃ b : Bool, ∀ v, d (f v) = c v ^^ b :=
  proper_eq_xor hG hc (fun {_ _} h => hd <| f.toHom.map_rel h)

/-- If a connected template has a root, each positive root power is connected. -/
theorem rootPower_connected {R A : Type*} {T : SimpleGraph (R ⊕ A)} (hT : T.Preconnected)
    (r : R) {l : ℕ} (hl : 0 < l) : (RootPower.graph T l).Connected := by
  refine (connected_iff_exists_forall_reachable (RootPower.graph T l)).mpr ⟨.inl r, ?_⟩
  rintro (r'|⟨i,a⟩)
  · exact (hT (.inl r) (.inl r')).map (RootPower.inclCopy T (⟨0, hl⟩ : Fin l)).toHom
  · exact (hT (.inl r) (.inr a)).map (RootPower.inclCopy T i).toHom

end Erdos571.Orient
