import Submission.E773.GramSelection
import Submission.E773.WeylSlice
import Submission.E773.WeylInterval

/-!
# Weyl estimates for torus-valued Gram phases

The physical order is `(L₁,L₄)` minus `(L₂,L₃)`. We first expand the phase on the
additive circle, then lift its five coefficients (not the atoms) to apply the real
slice estimate. It gives a single denominator for all five circle coefficients.
The generic lemmas take `Weyl25.IntervalLaw` as an argument. The public `measured`
and `scalarMaj_of_mean` specialize them to its verified proof `Weyl25.intervalLaw`.
-/

namespace E773.GramPhys22
noncomputable section

open GramElim
open scoped BigOperators

/-- Ordered phase of the two planar atoms in the signed frame `ori`. -/
def phase (ori w : Ang) (p p' : PlanarAtom) : T :=
  ((L₁ ori w) ^ 2 • p.α + L₁ ori w • p.β) + ((L₄ ori w) ^ 2 • p.c + L₄ ori w • p.γ) -
    (((L₂ ori w) ^ 2 • p'.α + L₂ ori w • p'.β) + ((L₃ ori w) ^ 2 • p'.c + L₃ ori w • p'.γ))

/-- Bivariate polynomial with five torus coefficients and zero constant term. -/
def torusPoly (A B C F G : T) (w : Ang) : T :=
  (w.1 ^ 2 • A + (w.1 * w.2) • B + w.2 ^ 2 • C) + (w.1 • F + w.2 • G)

/-- Both ordered-slot identities applied to the actual integer forms. -/
theorem phase_eq_torusPoly (ori w : Ang) (p p' : PlanarAtom) :
    phase ori w p p' = torusPoly (quadA ori.1 ori.2 p.ani p'.ani (p.c-p'.c))
      (quadB ori.1 ori.2 p.ani p'.ani) (quadC ori.1 ori.2 p.ani p'.ani (p.c-p'.c))
      (linL ori.1 ori.2 p.β p.γ p'.β p'.γ) (linV ori.1 ori.2 p.β p.γ p'.β p'.γ) w := by
  have h₃ : L₃ ori w = ori.1 * w.2 + ori.2 * w.1 := add_comm ..
  have h₄ : L₄ ori w = ori.1 * w.2 - ori.2 * w.1 := by unfold L₄; ring
  simp only [phase, torusPoly, PlanarAtom.ani, h₃, h₄, L₁, L₂]
  rw [← quad_slots_expand, ← lin_slots_expand]
  abel

/-- The real character in the Weyl estimate is precisely the pullback of `E773.e`. -/
theorem e_coe_eq_E (x : ℝ) : e (x : T) = Weyl25.E x := by
  change (AddCircle.toCircle (x : T) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Weyl25.E, mul_comm]

/-- Any choices of real lifts give the same character at each lattice point. -/
theorem e_torusPoly_coe (A B C F G : ℝ) (w : Ang) :
    e (torusPoly (A : T) B C F G w) = Weyl25.wave A B C F G 0 w := by
  simp only [torusPoly, torus_zsmul_coe, Int.cast_pow, Int.cast_mul, ← AddCircle.coe_add,
    e_coe_eq_E, Weyl25.wave]
  congr 1
  ring

/-- An integer near-witness for a real lift bounds the norm of the same multiple
of the torus coefficient, without any choice of representative afterwards. -/
theorem norm_zsmul_le_of_near {q : ℕ} {x scale budget : ℝ} (hs : 0 < scale)
    (h : Weyl25.Near q x scale budget) : ‖(q : ℤ) • (x : T)‖ ≤ budget / scale := by
  obtain ⟨z, hz⟩ := h
  have heq : (q : ℤ) • (x : T) = (↑((q : ℝ) * x - (z : ℝ)) : T) := by
    rw [torus_zsmul_coe, Int.cast_natCast, AddCircle.coe_sub, torus_coe_int, sub_zero]
  rw [heq]
  exact (torus_norm_coe_le _).trans ((le_div_iff₀ hs).2 hz)

/-- Torus-native three-slice inverse. The common denominator controls all five
*raw* residuals: the right-hand sides have no factor `q`. -/
theorem torusInverse_of_intervalLaw (inv : Weyl25.IntervalLaw) {X K : ℕ} {S : Finset Ang}
    {A B C F G : T} (hK : 8 ≤ K) (hX : K ^ 24 ≤ X)
    (hbox : ∀ w ∈ S, |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) (hconv : Weyl25.sliceIntervals S)
    (hbig : (X : ℝ) ^ 2 ≤ (K : ℝ) * ‖∑ w ∈ S, e (torusPoly A B C F G w)‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ^ 36 ∧
      ‖(q : ℤ) • A‖ ≤ (K : ℝ) ^ 100 / (X : ℝ) ^ 2 ∧
      ‖(q : ℤ) • B‖ ≤ (K : ℝ) ^ 100 / (X : ℝ) ^ 2 ∧
      ‖(q : ℤ) • C‖ ≤ (K : ℝ) ^ 100 / (X : ℝ) ^ 2 ∧
      ‖(q : ℤ) • F‖ ≤ (K : ℝ) ^ 100 / X ∧ ‖(q : ℤ) • G‖ ≤ (K : ℝ) ^ 100 / X := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective A
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective B
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective C
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective F
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective G
  have hbig' : (X : ℝ) ^ 2 ≤ (K : ℝ) * ‖∑ w ∈ S, Weyl25.wave a b c f g 0 w‖ := by
    simpa only [e_torusPoly_coe] using hbig
  obtain ⟨q, hq, hQ, ha, hb, hc, hf, hg⟩ :=
    Weyl25.sliceInverse_of_intervalLaw inv hK hX hbox hconv hbig'
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr <| (pow_pos (by omega : 0 < K) 24).trans_le hX
  have hx₂ := sq_pos_of_pos hx
  exact ⟨q, hq, hQ, norm_zsmul_le_of_near hx₂ ha, norm_zsmul_le_of_near hx₂ hb,
    norm_zsmul_le_of_near hx₂ hc, norm_zsmul_le_of_near hx hf, norm_zsmul_le_of_near hx hg⟩

/-- A large actual sum in a signed frame supplies the `Measured` hypothesis
of Gram selection. Both fields are witnessed by the very same denominator. -/
theorem measured_of_intervalLaw (inv : Weyl25.IntervalLaw) {X K : ℕ} {S : Finset Ang}
    {p p' : PlanarAtom} {ori : Ang} (hK : 8 ≤ K) (hX : K ^ 24 ≤ X)
    (hbox : ∀ w ∈ S, |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) (hconv : Weyl25.sliceIntervals S)
    (hbig : (X : ℝ) ^ 2 ≤ (K : ℝ) * ‖∑ w ∈ S, e (phase ori w p p')‖) :
    Measured (K ^ 36) ((K : ℝ) ^ 100 / (X : ℝ) ^ 2) ((K : ℝ) ^ 100 / X) p p' ori := by
  simp only [phase_eq_torusPoly] at hbig
  obtain ⟨q, hq, hQ, ha, hb, hc, hf, hg⟩ := torusInverse_of_intervalLaw inv hK hX hbox hconv hbig
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from hq)
  have h₂ := le_mul_of_one_le_left (show 0 ≤ (K : ℝ) ^ 100 / (X : ℝ) ^ 2 by positivity) hq1
  have h₁ := le_mul_of_one_le_left (show 0 ≤ (K : ℝ) ^ 100 / X by positivity) hq1
  exact ⟨⟨q, hq, hQ, ha.trans h₂, hb.trans h₂, hc.trans h₂⟩, ⟨q, hq, hQ, hf.trans h₁, hg.trans h₁⟩⟩

/-- One-dimensional version on any allowed interval; again `q` is common,
and the residual bounds do not include an extra factor `q`. -/
theorem scalarInverse_of_intervalLaw (inv : Weyl25.IntervalLaw) {X K : ℕ} {lo hi : ℤ}
    {α β : T} (hK : 8 ≤ K) (hX : K ^ 8 ≤ X) (hcard : (Finset.Icc lo hi).card ≤ X)
    (hbox : ∀ n ∈ Finset.Icc lo hi, |n| ≤ (X : ℤ))
    (hbig : (X : ℝ) ≤ (K : ℝ) * ‖∑ n ∈ Finset.Icc lo hi, chirp α β n‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ^ 4 ∧ ‖(q : ℤ) • α‖ ≤ (K : ℝ) ^ 13 / (X : ℝ) ^ 2 ∧
      ‖(q : ℤ) • β‖ ≤ (K : ℝ) ^ 16 / X := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective α
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective β
  have hchirp (n : ℤ) : chirp (a : T) b n = Weyl25.E (a * (n : ℝ) ^ 2 + b * n + 0) := by
    rw [chirp, torus_chirp_coe, e_coe_eq_E, mul_comm a, mul_comm b, add_zero]
  simp only [hchirp] at hbig
  obtain ⟨q, hq, hQ, ha, hb⟩ := inv hK hX hcard hbox hbig
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr <| (pow_pos (by omega : 0 < K) 8).trans_le hX
  exact ⟨q, hq, hQ, norm_zsmul_le_of_near (sq_pos_of_pos hx) ha, norm_zsmul_le_of_near hx hb⟩

/-- A large normalized scalar chirp mean on `[1,X]` gives precisely the two
major-arc inputs used by `GramElim.ineligible_mean`. -/
theorem scalarMaj_of_mean_of_intervalLaw (inv : Weyl25.IntervalLaw) {X K : ℕ} {α β : T}
    (hK : 8 ≤ K) (hX : K ^ 8 ≤ X)
    (hbig : 1 / (K : ℝ) ≤ ‖(∑ n ∈ pos X, chirp α β n) / (X : ℂ)‖) :
    Maj (K ^ 4) ((K : ℝ) ^ 13 / (X : ℝ) ^ 2) α ∧ Maj (K ^ 4) ((K : ℝ) ^ 16 / X) β := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr <| (pow_pos (by omega : 0 < K) 8).trans_le hX
  rw [norm_div, Complex.norm_natCast] at hbig
  have hsum : (X : ℝ) ≤ (K : ℝ) * ‖∑ n ∈ pos X, chirp α β n‖ := by
    simpa only [one_mul, mul_comm _ (K : ℝ)] using (div_le_div_iff₀ hk hx).mp hbig
  have hcard : (pos X).card ≤ X := by simp [pos, Int.card_Icc]
  have hbox : ∀ n ∈ pos X, |n| ≤ (X : ℤ) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    exact abs_le.mpr ⟨by omega, hhi⟩
  obtain ⟨q, hq, hQ, ha, hb⟩ := scalarInverse_of_intervalLaw inv hK hX hcard hbox hsum
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from hq)
  exact ⟨⟨q, hq, hQ, ha.trans (le_mul_of_one_le_left (by positivity) hq1)⟩,
    ⟨q, hq, hQ, hb.trans (le_mul_of_one_le_left (by positivity) hq1)⟩⟩

/-- Unconditional common denominator for the five raw torus residuals. -/
theorem torusInverse {X K : ℕ} {S : Finset Ang}
    {A B C F G : T} (hK : 8 ≤ K) (hX : K ^ 24 ≤ X)
    (hbox : ∀ w ∈ S, |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) (hconv : Weyl25.sliceIntervals S)
    (hbig : (X : ℝ) ^ 2 ≤ (K : ℝ) * ‖∑ w ∈ S, e (torusPoly A B C F G w)‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ^ 36 ∧
      ‖(q : ℤ) • A‖ ≤ (K : ℝ) ^ 100 / (X : ℝ) ^ 2 ∧
      ‖(q : ℤ) • B‖ ≤ (K : ℝ) ^ 100 / (X : ℝ) ^ 2 ∧
      ‖(q : ℤ) • C‖ ≤ (K : ℝ) ^ 100 / (X : ℝ) ^ 2 ∧
      ‖(q : ℤ) • F‖ ≤ (K : ℝ) ^ 100 / X ∧ ‖(q : ℤ) • G‖ ≤ (K : ℝ) ^ 100 / X :=
  torusInverse_of_intervalLaw Weyl25.intervalLaw hK hX hbox hconv hbig

/-- Unconditional physical-to-Gram measurement on any box-bounded three-slice domain. -/
theorem measured {X K : ℕ} {S : Finset Ang}
    {p p' : PlanarAtom} {ori : Ang} (hK : 8 ≤ K) (hX : K ^ 24 ≤ X)
    (hbox : ∀ w ∈ S, |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) (hconv : Weyl25.sliceIntervals S)
    (hbig : (X : ℝ) ^ 2 ≤ (K : ℝ) * ‖∑ w ∈ S, e (phase ori w p p')‖) :
    Measured (K ^ 36) ((K : ℝ) ^ 100 / (X : ℝ) ^ 2) ((K : ℝ) ^ 100 / X) p p' ori :=
  measured_of_intervalLaw Weyl25.intervalLaw hK hX hbox hconv hbig

/-- Unconditional scalar inverse on a translated integer interval. -/
theorem scalarInverse {X K : ℕ} {lo hi : ℤ}
    {α β : T} (hK : 8 ≤ K) (hX : K ^ 8 ≤ X) (hcard : (Finset.Icc lo hi).card ≤ X)
    (hbox : ∀ n ∈ Finset.Icc lo hi, |n| ≤ (X : ℤ))
    (hbig : (X : ℝ) ≤ (K : ℝ) * ‖∑ n ∈ Finset.Icc lo hi, chirp α β n‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ^ 4 ∧ ‖(q : ℤ) • α‖ ≤ (K : ℝ) ^ 13 / (X : ℝ) ^ 2 ∧
      ‖(q : ℤ) • β‖ ≤ (K : ℝ) ^ 16 / X :=
  scalarInverse_of_intervalLaw Weyl25.intervalLaw hK hX hcard hbox hbig

/-- Unconditional scalar major-arc tests from the normalized mean on `[1,X]`. -/
theorem scalarMaj_of_mean {X K : ℕ} {α β : T}
    (hK : 8 ≤ K) (hX : K ^ 8 ≤ X)
    (hbig : 1 / (K : ℝ) ≤ ‖(∑ n ∈ pos X, chirp α β n) / (X : ℂ)‖) :
    Maj (K ^ 4) ((K : ℝ) ^ 13 / (X : ℝ) ^ 2) α ∧ Maj (K ^ 4) ((K : ℝ) ^ 16 / X) β :=
  scalarMaj_of_mean_of_intervalLaw Weyl25.intervalLaw hK hX hbig

end
end E773.GramPhys22
