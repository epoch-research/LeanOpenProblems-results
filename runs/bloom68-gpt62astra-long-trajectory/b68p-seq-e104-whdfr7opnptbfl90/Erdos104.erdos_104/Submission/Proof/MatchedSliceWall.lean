import Submission.Proof.MatchedSliceReading

/-! Every polynomial over the *output field*, not merely over its constants.
Normalize/reduce at the line place, then at the last physical place. The
wall is chosen before its zeros, with no integrality test on its coefficients. -/
namespace Audit104.MatchedSlice.Model
noncomputable section
open MvPolynomial JetDeform LayerWall
open scoped Audit104.JetDeform Audit104.SliceLine
variable {k : Type} [Field k] [Algebra k ℂ] {b : ℕ} {ι τ I E : Type*} {s : Fin b → ℂ}
  {D : Derivation k ℂ ℂ} {f : ι → Row b k} (M : Model s D f)

theorem flag_iff {x : M.field} {a : ℂ} : M.mark.Matches x a ↔
    ∃ y : M.lift.field, Reads M.line.place x (M.embed y) ∧ Reads M.lift.place y (algebraMap ℂ (Large ℂ) a) := by
  refine ⟨?_,fun ⟨_,h,g⟩ ↦ M.match_two h g⟩
  intro h
  obtain ⟨r,hr,ha⟩ := (Mark.matches_chain_iff ..).mp h
  have hn : M.lastMark.Matches (r : M.lift.field) a := ⟨r,rfl,ha⟩
  exact ⟨r,(Mark.matches_ofPlace_iff _).mp hr,(Mark.matches_ofPlace_iff _).mp ((Mark.matches_pull_iff ..).mp hn)⟩

/-- One common wall on *all* matched zeros, even for coefficients above the
slice. The two degree inequalities compose. `η` is an embedding OUT to the
coefficient field, never a map to the physical mark. -/
theorem specialize_over {Ω : Type*} [Field Ω] (η : M.field →+* Ω) {H : MvPolynomial τ Ω} (hn : H ≠ 0) :
    ∃ h : MvPolynomial τ ℂ, h ≠ 0 ∧ h.totalDegree ≤ H.totalDegree ∧ ∀ (x : τ → M.field) (a : τ → ℂ),
      (∀ u, M.mark.Matches (x u) (a u)) → eval (η ∘ x) H = 0 → eval a h = 0 := by
  obtain ⟨p,hp,hd,hs⟩ := specialize_physical M.line.place η M.embed.toRingHom hn
  obtain ⟨h,hh,hd',hs'⟩ := specialize_physical M.lift.place (RingHom.id _) (algebraMap ℂ (Large ℂ)) hp
  refine ⟨h,hh,hd'.trans hd,fun x a hm hz ↦ ?_⟩
  choose y hy ha using fun u ↦ M.flag_iff.mp (hm u)
  exact hs' y a ha (hs x y hy hz)

/-- In particular: every nonzero wall over `M.field` has a nonzero wall on
the physical complex numbers, independent of the tuples to be tested. -/
theorem specialize_wall {H : MvPolynomial τ M.field} (hn : H ≠ 0) :
    ∃ h : MvPolynomial τ ℂ, h ≠ 0 ∧ h.totalDegree ≤ H.totalDegree ∧ ∀ (x : τ → M.field) (a : τ → ℂ),
      (∀ u, M.mark.Matches (x u) (a u)) → eval x H = 0 → eval a h = 0 := M.specialize_over (RingHom.id _) hn

/-- Arbitrary arity; one wall works simultaneously for all regular lists
of rational seed functions and their actual clock derivatives. -/
theorem specialize_first_jet {H : MvPolynomial (τ ⊕ τ) M.field} (hn : H ≠ 0) :
    ∃ h : MvPolynomial (τ ⊕ τ) ℂ, h ≠ 0 ∧ h.totalDegree ≤ H.totalDegree ∧ ∀ r : τ → Fraction b k,
      (∀ i, (r i).regular s) → let x := M.val ∘ r; let a := fun i ↦ (r i).atSeed s
      eval (Sum.elim x (M.dt ∘ x)) H = 0 → eval (Sum.elim a (D ∘ a)) h = 0 := by
  obtain ⟨h,hh,hd,hs⟩ := M.specialize_wall hn
  refine ⟨h,hh,hd,fun r hr ↦ hs _ _ ?_⟩
  rintro (u | u)
  · exact (M.jet _ (hr u)).1
  · exact (M.jet _ (hr u)).2

/-- The `Fin 2` position/velocity wall format used by ordinary incidence
consumers. A single `h` catches pins AND sites, at the *original* jet. -/
theorem reading_wall {pos : I → ℂ} {center : E → ℂ} {edge : I → E → Prop} (A : Chart s f pos center edge)
    {H : MvPolynomial (Fin 2) M.field} (hn : H ≠ 0) :
    ∃ h : MvPolynomial (Fin 2) ℂ, h ≠ 0 ∧ h.totalDegree ≤ H.totalDegree ∧
      (∀ i, let x := ((M.reading A).pin i).x
        eval ![x,M.dt x] H = 0 → eval ![pos i,D (pos i)] h = 0) ∧
       ∀ e, let x := ((M.reading A).site e).x
        eval ![x,M.dt x] H = 0 → eval ![center e,D (center e)] h = 0 := by
  obtain ⟨h,hh,hd,hs⟩ := M.specialize_wall hn
  have each {p : Split b k} {z : ℂ} (fit : Split.Fits p s z) :
      eval ![M.val p.x,M.dt (M.val p.x)] H = 0 → eval ![z,D z] h = 0 := by
    apply hs; intro i; fin_cases i
    · exact (M.split_jet fit).1.1
    · exact (M.split_jet fit).2.1
  exact ⟨h,hh,hd,fun i ↦ each (A.pin_fits i), fun e ↦ each (A.site_fits e)⟩
end
end Audit104.MatchedSlice.Model
