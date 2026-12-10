import Submission.Proof.SliceLineField

/-! # Rational readouts in the actual seed variables

No separate denominator is inverted in the defining equations. A denominator
nonzero at the input becomes a unit at the reading place. Ordinary values and
clock derivatives of the quotients are read by the same place as the seeds.
-/
namespace Audit104.SliceLine.LineSlice
noncomputable section
open MvPolynomial SeedSeparator Audit104.Height LocalDeriv LayerWall
variable {k E K : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K] {b : ℕ}
  {s : Fin b → E} {j : E →ₐ[k] K} {D : Derivation k E E} (S : LineSlice s j D)

/-- Evaluate the same polynomial in the sliced seeds over `K(T)`. -/
def value (p : Poly b k) : S.field := aeval S.seed (map (coeffMap k K) p)

theorem transport_aeval (p : Poly b k) : S.transport (aeval (seeds k s) p) = S.value p := by
  have he : S.transport.comp (aeval (seeds k s)).toRingHom =
      (aeval S.seed).toRingHom.comp (map (coeffMap k K)) := by
    apply ringHom_ext <;> intro a <;> simp [S.transport_const]
  exact RingHom.congr_fun he p

private theorem coe_aeval (p : Poly b k) : (aeval (seeds k s) p : E) = aeval s p :=
  comp_aeval_apply (seeds k s) (SeedField k s).val p

theorem value_ne_zero_iff (p : Poly b k) : S.value p ≠ 0 ↔ aeval s p ≠ 0 := by
  rw [← transport_aeval, map_ne_zero_iff _ S.transport.injective, ← coe_aeval (s := s) p]
  exact Subtype.coe_ne_coe.symm

theorem reads_seed [IsAlgClosed K] [CharZero K] (i : Fin b) :
    Reads S.place (S.seed i) (j (s i)) ∧ Reads S.place (clockDeriv K S.field (S.seed i)) (j (D (s i))) :=
  S.reads (seeds k s i)

/-- The denominator and its inverse are integral at the place, not merely
nonzero in the generic field. -/
theorem regular_denominator [IsAlgClosed K] [CharZero K] (q : Poly b k) (hq : aeval s q ≠ 0) :
    S.value q ≠ 0 ∧ Reads S.place (S.value q) (j (aeval s q)) ∧
      Reads S.place (S.value q)⁻¹ (j (aeval s q))⁻¹ := by
  have hd := (S.reads (aeval (seeds k s) q)).1
  have hi := (S.reads (aeval (seeds k s) q)⁻¹).1
  rw [S.transport_aeval, coe_aeval] at hd
  simpa only [map_inv₀, transport_aeval, IntermediateField.coe_inv, coe_aeval] using
    And.intro ((S.value_ne_zero_iff q).mpr hq) (And.intro hd hi)

/-- The user-facing first jet of a numerical rational expression. Applying
`regular_denominator` excludes Lean's totalized division at zero. -/
theorem reads_fraction [IsAlgClosed K] [CharZero K] (p q : Poly b k) :
    Reads S.place (S.value p / S.value q) (j (aeval s p / aeval s q)) ∧
    Reads S.place (clockDeriv K S.field (S.value p / S.value q)) (j (D (aeval s p / aeval s q))) := by
  simpa only [map_div₀,transport_aeval,IntermediateField.coe_div,coe_aeval] using
    S.reads (aeval (seeds k s) p / aeval (seeds k s) q)

/-- Nonstationarity at this very reading implies nonstationarity in the
function field. This implication is simultaneous for any family of readouts. -/
theorem moves_fraction [IsAlgClosed K] [CharZero K] {p q : Poly b k} (h : D (aeval s p / aeval s q) ≠ 0) :
    clockDeriv K S.field (S.value p / S.value q) ≠ 0 := by
  have hr := (S.reads_fraction p q).2
  intro hz
  rw [Reads,hz,zero_sub,S.place.valuation.map_neg,S.place.isTrivialOn.eq_one _ ((map_ne_zero_iff j j.injective).mpr h)] at hr
  exact lt_irrefl _ hr

end
end Audit104.SliceLine.LineSlice
