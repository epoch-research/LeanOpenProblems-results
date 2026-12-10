import Submission.Construction.Defs

/-! # Simplicity and two-colorings of flowers -/

namespace TuranLift

/-- The designated sides of a proper pattern give a two-coloring of its graph. -/
theorem proper_bipartite {W E : Type} {P : Pattern W E} (hp : P.Proper) : P.graph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => finTwoEquiv.symm (P.side v)) ?_⟩
  rintro v w ⟨⟨e, he⟩, _⟩
  apply finTwoEquiv.symm.injective.ne
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp e
  · exact (hp e).symm

variable {R A E : Type} {T : Template R A E} {L : ℕ}

@[simp] theorem forget_onPetal (j : Fin L) (v : R ⊕ A) : forget (onPetal j v) = v := by
  cases v <;> rfl

theorem flower_proper (hp : T.Proper) (L : ℕ) : (flower T L).Proper := by
  rintro ⟨j, e⟩
  simpa only [flower, forget_onPetal] using hp e

private theorem petal_index {i j : Fin L} {a : A} {v : R ⊕ A}
    (h : Sum.inr (i, a) = onPetal j v) : i = j := by
  cases v with
  | inl r => cases h
  | inr b => exact congrArg Prod.fst (Sum.inr.inj h)

variable [Fintype A] [Fintype E]

/-- Forgetting petal indices recovers the old edge ID. A nonroot endpoint of
that edge then recovers the petal, regardless of the ordering of the endpoints. -/
theorem flower_simple (f : Fit T) (L : ℕ) : (flower T L).Simple := by
  rintro ⟨i, e⟩ ⟨j, d⟩ h
  change s(onPetal i (T.lo e), onPetal i (T.hi e)) = s(onPetal j (T.lo d), onPetal j (T.hi d)) at h
  have hed : e = d := f.simple (by
    simpa only [Sym2.map_mk, forget_onPetal] using congrArg (Sym2.map forget) h)
  obtain ⟨a, ha⟩ : ∃ a : A, Sum.inr (i, a) ∈ s(onPetal i (T.lo e), onPetal i (T.hi e)) := by
    rcases f.live e with ⟨a, hlo⟩ | ⟨a, hhi⟩
    · rw [hlo]; exact ⟨a, Sym2.mem_mk_left _ _⟩
    · rw [hhi]; exact ⟨a, Sym2.mem_mk_right _ _⟩
  rw [h, Sym2.mem_iff] at ha
  exact Prod.ext (ha.elim petal_index petal_index) hed

private theorem xor_eq_of_flips {a b x y : Bool} (hab : a ≠ b) (hxy : x ≠ y) :
    (a ^^ x) = (b ^^ y) := by
  rw [Bool.eq_not_of_ne hab, Bool.eq_not_of_ne hxy, Bool.not_xor_not]

/-- Two proper colorings differ by a constant bit on each petal. All petals
contain the same root, so these constants define a single permutation of `Bool`. -/
theorem flower_rigid (f : Fit T) (hL : 0 < L) : (flower T L).Rigid := by
  intro c hc
  obtain ⟨r⟩ := f.root
  let diff (w : R ⊕ Fin L × A) := c w ^^ (flower T L).side w
  have onCopy (j : Fin L) (v : R ⊕ A) : diff (onPetal j v) = diff (.inl r) :=
    f.conn (fun u => diff (onPetal j u))
      (fun e => xor_eq_of_flips (hc (j, e)) (flower_proper f.proper L (j, e))) v (.inl r)
  have constant : ∀ w, diff w = diff (.inl r) := by
    rintro (s | ⟨j, a⟩)
    · exact onCopy ⟨0, hL⟩ (.inl s)
    · exact onCopy j (.inr a)
  cases hb : diff (.inl r) with
  | false => exact ⟨Equiv.refl _, fun w => bne_eq_false_iff_eq.mp ((constant w).trans hb)⟩
  | true => exact ⟨Equiv.boolNot, fun w => Bool.eq_not_of_ne (bne_iff_ne.mp ((constant w).trans hb))⟩

theorem flower_properties (f : Fit T) (hL : 0 < L) :
    (flower T L).Simple ∧ (flower T L).Proper ∧ (flower T L).Rigid :=
  ⟨flower_simple f L, flower_proper f.proper L, flower_rigid f hL⟩

/-- Bipartiteness, unlike rigidity, does not require a positive petal count. -/
theorem flower_bipartite (f : Fit T) (L : ℕ) : (flower T L).graph.IsBipartite :=
  proper_bipartite (flower_proper f.proper L)

end TuranLift
