import Mathlib

/-!
# Norm-one powers in a complex number field

The algebraic input to the random-subspace lemma. `adjoin_unitPowers_eq_top` is
an equality of **subalgebras**, not just of intermediate fields. We compare two
embeddings fixing the powers. Testing them on `(n+b)/(n+conj b)` at the natural
numbers gives a polynomial identity. Its value at `-f b` forces `f b = g b`
for every nonreal `b`, without any choice of a primitive element.
-/

noncomputable section

open Set Function Polynomial
open scoped ComplexConjugate

namespace HNWork.SubspaceRigidity

private theorem embeddings_agree_of_ratios {K E : Type*} [Field K] [Field E] [CharZero E]
    (f g : K →+* E) {b c : K} (hbc : b ≠ c) {N : ℕ} (hN : N ≠ 0)
    (hd : ∀ n : ℕ, (n : K) + c ≠ 0)
    (h : ∀ n : ℕ, f ((((n : K) + b) / (n + c)) ^ N) =
      g ((((n : K) + b) / (n + c)) ^ N)) : f b = g b := by
  let P (v : E) : E[X] := (X + C v) ^ N
  have hp : P (f b) * P (g c) = P (g b) * P (f c) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := E))).mono
    rintro _ ⟨n, rfl⟩
    have hn (e : K →+* E) : (n : E) + e c ≠ 0 := by
      simpa only [map_add, map_natCast] using ((_root_.map_ne_zero e).2 (hd n))
    have hh := h n
    simp only [map_pow, map_div₀, map_add, map_natCast, div_pow] at hh
    simpa [P] using (div_eq_div_iff (pow_ne_zero N (hn f)) (pow_ne_zero N (hn g))).mp hh
  have he := congrArg (Polynomial.eval (-f b)) hp
  have hfc : -f b + f c ≠ 0 := fun he ↦ hbc (f.injective (neg_add_eq_zero.mp he))
  apply neg_add_eq_zero.mp
  simpa [P, zero_pow hN, hfc, hN, eq_comm (a := (0 : E))] using he

/-- The set of `N`th powers of physical norm-one elements of `K`. -/
def unitPowers (K : IntermediateField ℚ ℂ) (N : ℕ) : Set K :=
  {v | ∃ u : K, ‖(u : ℂ)‖ = 1 ∧ u ^ N = v}

/-- **Power generation.** If `K` is a finite complex number field containing `i`
and stable under complex conjugation, then `ℚ[U(K)^N] = K` for every `N ≠ 0`. -/
theorem adjoin_unitPowers_eq_top (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hI : Complex.I ∈ K) (hc : ∀ b ∈ K, conj b ∈ K) {N : ℕ} (hN : N ≠ 0) :
    Algebra.adjoin ℚ (unitPowers K N) = ⊤ := by
  let L := IntermediateField.adjoin ℚ (unitPowers K N)
  apply Algebra.adjoin_eq_top_of_intermediateField (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)
  change L = ⊤
  apply IntermediateField.finrank_eq_one_iff_eq_top.mp
  let : FiniteDimensional L K := FiniteDimensional.right ℚ L K
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable, Field.finSepDegree,
    Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g ↦ ?_⟩, inferInstance⟩
  have hnreal (b : K) (hb : (b : ℂ).im ≠ 0) : f b = g b := by
    let c : K := ⟨conj (b : ℂ), hc _ b.2⟩
    have hbc : b ≠ c := by
      intro he
      have hi := congrArg (fun k : K ↦ (k : ℂ).im) he
      change (b : ℂ).im = (conj (b : ℂ)).im at hi
      rw [Complex.conj_im] at hi
      exact hb (by linarith)
    have hd (n : ℕ) : (n : K) + c ≠ 0 := by
      intro he
      have hi := congrArg (fun k : K ↦ (k : ℂ).im) he
      exact hb (by simpa [c] using hi)
    apply embeddings_agree_of_ratios f.toRingHom g.toRingHom hbc hN hd
    intro n
    let u : K := ((n : K) + b) / (n + c)
    have hu : ‖(u : ℂ)‖ = 1 := by
      have hne : (n : ℂ) + (c : ℂ) ≠ 0 := fun he ↦ hd n (Subtype.ext he)
      change ‖((n : ℂ) + (b : ℂ)) / ((n : ℂ) + conj (b : ℂ))‖ = 1
      rw [norm_div, ← Complex.norm_conj ((n : ℂ) + (b : ℂ)), map_add, Complex.conj_natCast]
      exact div_self (norm_ne_zero_iff.mpr hne)
    let v : L := ⟨u ^ N, IntermediateField.subset_adjoin ℚ _ ⟨u, hu, rfl⟩⟩
    exact (f.commutes v).trans (g.commutes v).symm
  apply AlgHom.ext
  intro b
  by_cases hb : (b : ℂ).im = 0
  · let i : K := ⟨Complex.I, hI⟩
    have hi : f i = g i := hnreal i (by simp [i])
    have hh := hnreal (b + i) (by simp [i, hb])
    simpa only [map_add, hi, add_left_inj] using hh
  · exact hnreal b hb

/-- A rational subspace closed under multiplication by the `N`th powers of all
physical units in such a field is either zero or the entire field. -/
theorem eq_bot_or_top_of_unitPowers (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hI : Complex.I ∈ K) (hc : ∀ b ∈ K, conj b ∈ K) (S : Submodule ℚ K)
    {N : ℕ} (hN : N ≠ 0) (hs : ∀ u : K, ‖(u : ℂ)‖ = 1 → ∀ w ∈ S, u ^ N * w ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  let A : Subalgebra ℚ K := {
    carrier := {v | ∀ w ∈ S, v * w ∈ S}
    zero_mem' := fun w _ ↦ by simp
    one_mem' := fun w hw ↦ by simpa using hw
    add_mem' := fun hx hy w hw ↦ by simpa [add_mul] using S.add_mem (hx w hw) (hy w hw)
    mul_mem' := fun hx hy w hw ↦ by simpa [mul_assoc] using hx _ (hy w hw)
    algebraMap_mem' := fun q w hw ↦ by simpa [Algebra.smul_def] using S.smul_mem q hw }
  have hA : Algebra.adjoin ℚ (unitPowers K N) ≤ A :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact hs u hu)
  rw [adjoin_unitPowers_eq_top K hI hc hN] at hA
  by_cases hb : S = ⊥
  · exact Or.inl hb
  obtain ⟨w, hw, hw0⟩ := S.ne_bot_iff.mp hb
  refine Or.inr (Submodule.eq_top_iff'.mpr fun y ↦ ?_)
  have ha : y / w ∈ A := hA trivial
  simpa [hw0] using ha w hw

end HNWork.SubspaceRigidity
