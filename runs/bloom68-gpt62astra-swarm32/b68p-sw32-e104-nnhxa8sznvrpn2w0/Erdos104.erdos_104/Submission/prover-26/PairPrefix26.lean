import Submission.ColGeneric25

/-! Joint (rather than separate coordinate) injectivity on the actual endpoint columns
suffices for the one-transcendental f338 classifier. We keep the window and row tests
in precisely the supported prefix ultrafilter of `ColGeneric25`. -/

namespace Erdos104.FixedPalette26
open Filter ColGeneric25

variable {F R L : Type*} {M : ℕ}

/-- Escaping each finite set of *pairs* in an ultrafilter forces at least one
marginal to escape every finite set. Does not assert that both do. -/
theorem tendsto_cofinite_left_or_right {T α β : Type*} (V : Ultrafilter T)
    (z : T → α) (w : T → β) (hp : Tendsto (fun x => (z x, w x)) V cofinite) :
    Tendsto z V cofinite ∨ Tendsto w V cofinite := by
  classical
  by_cases hz : Tendsto z V cofinite
  · exact Or.inl hz
  right
  change ¬ map z (V : Filter T) ≤ cofinite at hz
  rw [le_cofinite_iff_eventually_ne] at hz
  push Not at hz
  obtain ⟨a, ha⟩ := hz
  have hza : ∀ᶠ x in V, z x = a := by
    exact Ultrafilter.frequently_iff_eventually.mp ha
  apply le_cofinite_iff_eventually_ne.mpr
  intro b
  have avoid : ∀ᶠ x in V, (z x, w x) ≠ (a,b) := le_cofinite_iff_eventually_ne.mp hp (a,b)
  change ∀ᶠ x in V, w x ≠ b
  filter_upwards [avoid, hza] with x h hx
  exact fun he => h (Prod.ext hx he)

variable [Field F] {U : Ultrafilter R} {X : Slot M → R × L → F}

/-- Like `exists_generic_of_prefixMany`, but for injective *pairs*, possibly with
one constant coordinate. On the same prefix ultrafilter the generated field has a
transcendental coordinate, and every marked row's discriminant is square inside it. -/
theorem pairGeneric_of_prefixMany (window : R → Finset L) (P : ℕ → R × L → Prop)
    (h : PrefixMany U (truePrefix window P))
    (hinj : ∀ᶠ r in U, Set.InjOn (fun b => (X .z (r,b), X .w (r,b))) (window r))
    (a : ℕ → Pin F) (A : ℕ → Finset F)
    (hrow : ∀ i, ∀ᶠ r in U, ∀ b ∈ window r, P i (r,b) → Row (a i) (A i) (fun s => X s (r,b))) :
    ∃ V, let pair := fun x => (X .z x, X .w x)
      Supported U (truePrefix window P) pair pair V ∧
      (Transcendental F (coord V X .z) ∨ Transcendental F (coord V X .w)) ∧
      ∀ i, Row (a i) (A i) (coord V X) := by
  classical
  let H := truePrefix window P
  let pair (x : R × L) := (X .z x, X .w x)
  have esc : Escapes U H pair pair := by
    intro k C
    filter_upwards [h k C.card, hinj] with r hr he
    have hj : Set.InjOn (fun b => pair (r,b)) (H k r) := he.mono fun _ hb => (mem_truePrefix.mp hb).1
    by_contra! hall
    apply hr.not_ge
    apply Finset.card_le_card_of_injOn (fun b => pair (r,b)) _ hj
    intro b hb
    by_contra hc
    exact hc (hall b hb hc)
  obtain ⟨V, hv⟩ := exists_supported (H := H)
    (fun _ _ hij => .of_forall fun r => truePrefix_antitone window P r hij) esc
  refine ⟨V, hv, ?_, fun i => row_of_eventually V X _ _ ?_⟩
  · exact (tendsto_cofinite_left_or_right V (X .z) (X .w) hv.z_cofinite).imp
      (transcendental_coord V X .z) (transcendental_coord V X .w)
  · apply hv.eventually_of_prefix (i+1)
    filter_upwards [hrow i] with r hr
    intro b hb
    have h' := mem_truePrefix.mp hb
    exact hr b h'.1 (h'.2 _ (Nat.lt_succ_self i))

/-- Transfer the excluded fixed circle in the pair-injective version, without changing
its ultrafilter or field. The pair support uses the original z and w scalar generators. -/
theorem off_unit_of_eventually {V : Ultrafilter (R × L)} (o o' : F)
    (outside : ∀ᶠ x in V, (X .z x - o) * (X .w x - o') ≠ 1) :
    (coord V X .z - algebraMap F (generated V X) o) *
      (coord V X .w - algebraMap F (generated V X) o') ≠ 1 := by
  let p : MvPolynomial (Slot M) F :=
    (MvPolynomial.X .z - MvPolynomial.C o) * (MvPolynomial.X .w - MvPolynomial.C o')
  simpa [p] using (aeval_ne_iff V X p 1).2 (by simpa [p] using outside)

end Erdos104.FixedPalette26
