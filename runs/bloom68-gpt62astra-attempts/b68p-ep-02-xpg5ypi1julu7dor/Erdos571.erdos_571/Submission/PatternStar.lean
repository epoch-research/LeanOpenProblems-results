import Submission.Common

/-! The starting pattern: a star with `t` leaves and its `t` one-edge strands. -/

namespace E571

/-- The center is `none`, and the leaves are indexed by `Fin t`. -/
def starPat (t : ℕ) : Pattern where
  V := Option (Fin t)
  E := Fin t
  src _ := none
  dst := some
  side := Option.isSome
  opposite _ := by simp
  simple := by intro i j h; simpa using h

theorem star_edge (t : ℕ) (ht : 0 < t) : Nonempty (starPat t).E := ⟨⟨0,ht⟩⟩

-- In fact a single center still has a unique coloring up to swap when t = 0.
set_option linter.unusedVariables false in
theorem star_rigid (t : ℕ) (ht : 0 < t) : Rigid (starPat t) := by
  intro c hc
  have leaf (i : Fin t) : c (some i) = !(c none) := Bool.eq_not_of_ne (hc i).symm
  cases h : c none with
  | false =>
    left
    intro v
    cases v with
    | none => exact h
    | some i => simpa [starPat, h] using leaf i
  | true =>
    right
    intro v
    cases v with
    | none => exact h
    | some i => simpa [starPat, h] using leaf i

/-- The degree sum gives a center with at least `t` neighbors. -/
theorem star_upper (t : ℕ) (ht : 0 < t) : Upper (starPat t) 0 := by
  refine ⟨(t : ℝ), by exact_mod_cast ht, ?_⟩
  intro V _ G _ h
  have heR : (t : ℝ) * (Fintype.card V : ℝ) < G.edgeFinset.card := by simpa using h
  have he : t * Fintype.card V < G.edgeFinset.card := by exact_mod_cast heR
  have hv : ∃ v : V, t ≤ G.degree v := by
    by_contra! hdeg
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ (hdeg v).le)
    rw [G.sum_degrees_eq_twice_card_edges] at hs
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm (Fintype.card V) t] at hs
    omega
  obtain ⟨v,hv⟩ := hv
  have hcard : Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet v) := by
    simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using hv
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g : Option (Fin t) → V := fun w ↦ w.elim v (fun i ↦ (f i : V))
  have hf (i : Fin t) : G.Adj v (f i) := (f i).property
  refine ⟨⟨g,?_⟩, fun i ↦ hf i⟩
  rintro (_ | i) (_ | j) h'
  · rfl
  · exact ((hf j).ne h').elim
  · exact ((hf i).ne h'.symm).elim
  · exact congrArg some (f.injective (Subtype.ext h'))

private def starVertex {t : ℕ} : Fin 1 ⊕ (Fin t × Fin 1) → Option (Fin t)
  | .inl _ => none
  | .inr (i,_) => some i

def star_strands (t : ℕ) : Strands (starPat t) t 1 1 1 where
  vertices := ⟨starVertex, by
    rintro (u | ⟨i,u⟩) (v | ⟨j,v⟩) h
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · cases h
    · cases h
    · obtain rfl : i = j := Option.some.inj h
      exact congrArg (fun x : Fin 1 ↦ Sum.inr (i,x)) (Subsingleton.elim u v)⟩
  edges := ⟨Prod.fst, by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    exact Prod.ext h (Subsingleton.elim u v)⟩
  localSrc _ _ := Or.inl ⟨0,rfl⟩
  localDst _ _ := Or.inr ⟨0,rfl⟩

end E571
