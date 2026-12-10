import Submission.Proof.Work12.PadAmbient
import Submission.Proof.Work12.PadCarrier

/-! # Canonical lifts into the balanced ambient space

For each actual red carrier, the full inverse image has vector dimension `B-P+e+2`.
Its marked site selects either that whole space or a surjecting totally null hyperplane
of it. Both choices have the same projective grade. This is a geometric realization,
not a population or cap assertion for the lifted family.
-/

namespace Erdos1083.Pad12
open PolarClaims5 QuadraticMap
open Module (finrank)

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Realize every admissible compressed family in signature `(B+1,B+1)`. No
nondegeneracy of `Q`, lower bound on `P`, or upper bound on `e` is required. -/
theorem exists_model {P B e : ℕ} (m : Mode) (Q : QuadraticForm ℝ V)
    (hd : finrank ℝ V = P + B + 1) (hPB : P ≤ B) {X : Finset (Space (Dual V))}
    (hX : ∀ U ∈ X, LinearCarrier e U) (hA : Admissible m P B Q X) :
    Nonempty (Model P B e Q X) := by
  classical
  have hmin : P ≤ min (sigPos Q) (sigNeg Q) := by
    cases m with
    | witt => exact hA.1
    | neg => rw [hA.1, hA.2.1]; omega
  obtain ⟨A⟩ := exists_frame Q hd (hmin.trans (min_le_left ..)) (hmin.trans (min_le_right ..))
  have hk := A.pi.finrank_range_add_finrank_ker
  rw [A.pi.range_eq_top_of_surjective A.surj, finrank_top, Subspace.dual_finrank_eq, hd, A.dim] at hk
  have hlift (U : Space (Dual V)) (hu : U ∈ X) :
      ∃ L : Space A.W, L.map A.pi = U ∧ RealCanon (associated A.Q') (B-P+e) L := by
    have hr : finrank ℝ U = e+1 := hX U hu
    have hJ := finrank_fiber A.pi A.surj U
    obtain ⟨x, k, hx, hker, hxx, hxk⟩ := A.fiber_site m hPB hA U hu
    exact exists_carrier_of_site _ ⟨associated_isSymm ℝ _⟩ A.pi A.surj U (by omega) hx hker hxx hxk
  let lift (U : Space (Dual V)) : Space A.W := if hu : U ∈ X then (hlift U hu).choose else ⊥
  have hl (U : Space (Dual V)) (hu : U ∈ X) :
      (lift U).map A.pi = U ∧ RealCanon (associated A.Q') (B-P+e) (lift U) := by
    simpa only [lift, dif_pos hu] using (hlift U hu).choose_spec
  exact ⟨{ W := A.W, Q' := A.Q', dim := A.dim, pos := A.pos, neg := A.neg,
           j := A.j, inj := A.inj, form := A.form, pi := A.pi, pair := A.pair, lift := lift,
           recover := fun U hu => (hl U hu).1, canon := fun U hu => (hl U hu).2 }⟩

end Erdos1083.Pad12
