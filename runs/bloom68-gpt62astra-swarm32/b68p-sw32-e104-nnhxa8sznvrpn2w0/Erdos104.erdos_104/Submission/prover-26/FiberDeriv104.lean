import Submission.IndepDeriv

/-! # One derivation detecting a finite family of transcendental coordinates

Evaluation at a transcendental coordinate is a nonzero linear functional on
`Derivation F X X`. Over the infinite field `X`, finitely many such functionals
are simultaneously nonzero somewhere. The coordinates need not be independent.
-/

namespace Erdos104.FiberDeriv

variable (F : Type*) {X : Type*} [Field F] [Field X] [Algebra F X] [CharZero X]

/-- One may normalize the derivative of a single transcendental element to `1`. -/
theorem exists_derivation_eq_one {x : X} (hx : Transcendental F x) :
    ∃ D : Derivation F X X, D x = 1 := by
  have h : AlgebraicIndependent F (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.2 hx
  obtain ⟨D, hD⟩ := h.exists_derivation (fun _ => 1)
  exact ⟨D, hD ()⟩

/-- For any finite family, one `F`-derivation moves *all* of its transcendental coordinates. -/
theorem exists_derivation_ne_zero {ι : Type*} [Finite ι] (x : ι → X) :
    ∃ D : Derivation F X X, ∀ i, Transcendental F (x i) → D (x i) ≠ 0 := by
  let I := {i : ι // Transcendental F (x i)}
  let ev (i : I) : Module.Dual X (Derivation F X X) :=
    { toFun := fun D => D (x i.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h (i : I) : ∃ D, ev i D ≠ 0 := by
    obtain ⟨D, hD⟩ := exists_derivation_eq_one F i.property
    exact ⟨D, hD.trans_ne one_ne_zero⟩
  obtain ⟨D, hD⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists ev h
  exact ⟨D, fun i hi => hD ⟨i, hi⟩⟩

/-- Zero derivative implies algebraicity on the given family (in particular for `ι = Fin n`). -/
theorem exists_derivation_isAlgebraic {ι : Type*} [Finite ι] (x : ι → X) :
    ∃ D : Derivation F X X, ∀ i, D (x i) = 0 → IsAlgebraic F (x i) := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero F x
  exact ⟨D, fun i hi => Classical.byContradiction fun ht => hD i ht hi⟩

/-- Finset form of `exists_derivation_isAlgebraic`. -/
theorem exists_derivation_finset (s : Finset X) :
    ∃ D : Derivation F X X, ∀ x ∈ s, D x = 0 → IsAlgebraic F x := by
  obtain ⟨D, hD⟩ := exists_derivation_isAlgebraic F (fun i : s => i.val)
  exact ⟨D, fun x hx => hD ⟨x, hx⟩⟩

/-- List form of `exists_derivation_isAlgebraic`; repetitions are allowed. -/
theorem exists_derivation_list (xs : List X) :
    ∃ D : Derivation F X X, ∀ x ∈ xs, D x = 0 → IsAlgebraic F x := by
  classical
  simpa only [List.mem_toFinset] using exists_derivation_finset F xs.toFinset

end Erdos104.FiberDeriv
