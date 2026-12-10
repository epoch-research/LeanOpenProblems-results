import Submission.FrameRectBadRows

/-! # The bad-rectangle estimate for the signed Pythagorean lags

`DrawLaw.frame_bad_rectangle_le` keeps independent budgets for the row sieve and
lag atom. `DrawLaw.f118_normalized` specializes to `D=M²` and `N=D*H₀` and derives
both divisor envelopes from the determinant and conditional lag height bounds.
Use `mass4_bad_eq_four` to obtain the identity-order formula with the six literal tests.
-/

noncomputable section
namespace Erdos773.FrameRectBad
open Finset FrameLag
open scoped BigOperators

/-- Geometry needed by the fixed-modulus sieve. `R` is the integer box radius,
`M` the short scale and `B` the cutoff in the six gcd tests. -/
structure SieveBox (U : Finset Row) (R M B : ℕ) (Kbox : ℝ) : Prop where
  M_pos : 0 < M
  B_pos : 0 < B
  cutoff : B^2 ≤ R
  box : U ⊆ FrameBox.box R ×ˢ FrameBox.box R
  good : ∀ u ∈ U, FrameBox.Good u
  Kbox_nonneg : 0 ≤ Kbox
  radius : (R:ℝ) ≤ Kbox*M

variable {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ} {q : Row → ℤ → ℝ}
variable {R M B : ℕ} {K D H₀ N Kbox C τMax T : ℝ}

/-- The unconditioned bad-and-rectangle mass of four actual independent triples. `T`
and `τMax` need only dominate divisor counts at supported lags and row keys respectively. -/
theorem DrawLaw.frame_bad_rectangle_le (L : DrawLaw U A p q K D H₀ N) (S : SieveBox U R M B Kbox)
    (i : Fin 3) (σ : Equiv.Perm (Fin 4)) (W : Row → ℝ) (hC : 0 ≤ C)
    (hW : ∀ u ∈ U, rowMass A p q u ≤ W u) (hcap : ∀ u ∈ U, W u ≤ C/(M:ℝ)^2)
    (hkey : ∀ u ∈ U, FrameBox.key u ≠ 0) (hτ : ∀ u ∈ U, ((FrameBox.key u).divisors.card:ℝ) ≤ τMax)
    (hnz : ∀ x ∈ triplesOf U A, lag i x ≠ 0)
    (hT : ∀ x ∈ triplesOf U A, ((lag i x).natAbs.divisors.card:ℝ) ≤ T) :
    mass4 (triplesOf U A) (joint p q) (fun v ↦ rectangle (lag i) σ v ∧ sixBad (gcdBad B) v) ≤
      6 * (54 * Kbox^2 * C * τMax^4 / B) * (4 * T^2 * K^2 / N) := by
  have hN := L.N_pos
  refine sixBad_rectangle_le _ _ _ _ L.joint_nonneg L.joint_subprob (by positivity) (by positivity)
    (fun y hy ↦ ?_) (L.lag_atom_le i hnz hT) σ
  exact L.bad_atom_le S.M_pos S.B_pos S.cutoff S.box S.good S.Kbox_nonneg S.radius hC W hW hcap
    y (hkey _ (mem_triplesOf.mp hy).1) (hτ _ (mem_triplesOf.mp hy).1)

/-- Identity-order rectangle written as the unrestricted nested sum over all four
original triples, with the six named pairs. -/
theorem DrawLaw.frame_bad_four_le (L : DrawLaw U A p q K D H₀ N) (S : SieveBox U R M B Kbox)
    (i : Fin 3) (W : Row → ℝ) (hC : 0 ≤ C)
    (hW : ∀ u ∈ U, rowMass A p q u ≤ W u) (hcap : ∀ u ∈ U, W u ≤ C/(M:ℝ)^2)
    (hkey : ∀ u ∈ U, FrameBox.key u ≠ 0) (hτ : ∀ u ∈ U, ((FrameBox.key u).divisors.card:ℝ) ≤ τMax)
    (hnz : ∀ x ∈ triplesOf U A, lag i x ≠ 0)
    (hT : ∀ x ∈ triplesOf U A, ((lag i x).natAbs.divisors.card:ℝ) ≤ T) :
    let X := triplesOf U A; let w := joint p q; let bad := gcdBad B
    (∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X,
      if lag i a + lag i d = lag i b + lag i c ∧
        (bad a b ∨ bad a c ∨ bad a d ∨ bad b c ∨ bad b d ∨ bad c d) then
        w a * w b * w c * w d else 0) ≤
      6 * (54 * Kbox^2 * C * τMax^4 / B) * (4 * T^2 * K^2 / N) := by
  simpa only [mass4_bad_eq_four] using
    L.frame_bad_rectangle_le S i (Equiv.refl _) W hC hW hcap hkey hτ hnz hT

/-- Relate the sieve key to the very same three signed coefficients used in `lag`. -/
theorem key_eq_coeff_product (u : Row) : FrameBox.key u =
    (coeff 0 u.1 u.2).natAbs * (coeff 1 u.1 u.2).natAbs * (coeff 2 u.1 u.2).natAbs := by
  change ((coeff 0 u.1 u.2 * coeff 1 u.1 u.2) * coeff 2 u.1 u.2).natAbs = _
  rw [Int.natAbs_mul, Int.natAbs_mul]

/-- Uniform over all slots and all permutations. Numeric height inputs suffice: if
`1 ≤ |e_j| ≤ J` and `0 < |a| ≤ Z`, then keys use `maxTau (J³)` and lags use `maxTau (J*Z)`.
The sieve envelope may be larger than, or equal to, the actual marginal. -/
theorem DrawLaw.frame_bad_rectangle_of_heights (L : DrawLaw U A p q K D H₀ N)
    (S : SieveBox U R M B Kbox) (i : Fin 3) (σ : Equiv.Perm (Fin 4)) (W : Row → ℝ) (hC : 0 ≤ C)
    (hW : ∀ u ∈ U, rowMass A p q u ≤ W u) (hcap : ∀ u ∈ U, W u ≤ C/(M:ℝ)^2) {J Z : ℕ}
    (hd : ∀ u ∈ U, ∀ j : Fin 3, 0 < (coeff j u.1 u.2).natAbs ∧ (coeff j u.1 u.2).natAbs ≤ J)
    (ha : ∀ u ∈ U, ∀ a ∈ A u, a ≠ 0 ∧ a.natAbs ≤ Z) :
    mass4 (triplesOf U A) (joint p q) (fun v ↦ rectangle (lag i) σ v ∧ sixBad (gcdBad B) v) ≤
      6 * (54 * Kbox^2 * C * (maxTau (J^3):ℝ)^4 / B) * (4 * (maxTau (J*Z):ℝ)^2 * K^2 / N) := by
  have hk u (hu : u ∈ U) : 0 < FrameBox.key u := by
    rw [key_eq_coeff_product]; exact Nat.mul_pos (Nat.mul_pos (hd u hu 0).1 (hd u hu 1).1) (hd u hu 2).1
  have hnz x (hx : x ∈ triplesOf U A) : lag i x ≠ 0 := by
    obtain ⟨hu,hm⟩ := mem_triplesOf.mp hx
    exact mul_ne_zero (Int.natAbs_pos.mp (hd _ hu i).1) (ha _ hu _ hm).1
  apply L.frame_bad_rectangle_le S i σ W hC hW hcap (fun u hu ↦ (hk u hu).ne') _ hnz
  · intro x hx
    obtain ⟨hu,hm⟩ := mem_triplesOf.mp hx
    apply Nat.cast_le.mpr (card_divisors_le_maxTau (hnz x hx) ?_)
    rw [lag, Int.natAbs_mul]; exact Nat.mul_le_mul (hd _ hu i).2 (ha _ hu _ hm).2
  · intro u hu
    have hbound : FrameBox.key u ≤ J^3 := by
      rw [key_eq_coeff_product, pow_succ, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (hd u hu 0).2 (hd u hu 1).2) (hd u hu 2).2
    exact Nat.cast_le.mpr (le_sup (f := fun k : ℕ ↦ k.divisors.card) (mem_Icc.mpr ⟨hk u hu, hbound⟩))

/-- Literal §2 scale form. The inputs are the original row/conditional subprobabilities,
box/good constraints, determinant bounds `[D/K,KD]` and `0<|a|≤K*H₀`; there are **no**
bad-gcd, lag-marginal, divisor-count or rectangle estimates among the assumptions.
Ceilings are only used to form the two explicit finite divisor maxima. -/
theorem DrawLaw.f118_normalized (L : DrawLaw U A p q K ((M:ℝ)^2) H₀ N) (i : Fin 3)
    (σ : Equiv.Perm (Fin 4)) (hM : 0 < M) (hB : 0 < B) (hBR : B^2 ≤ R)
    (hbox : U ⊆ FrameBox.box R ×ˢ FrameBox.box R) (hg : ∀ u ∈ U, FrameBox.Good u)
    (hK : 0 < K) (hR : (R:ℝ) ≤ K*M)
    (hd : ∀ u ∈ U, ∀ j : Fin 3, (M:ℝ)^2 / K ≤ ((coeff j u.1 u.2).natAbs:ℝ) ∧
      ((coeff j u.1 u.2).natAbs:ℝ) ≤ K*(M:ℝ)^2)
    (ha : ∀ u ∈ U, ∀ a ∈ A u, a ≠ 0 ∧ (a.natAbs:ℝ) ≤ K*H₀) :
    let J := ⌈K*(M:ℝ)^2⌉₊; let Z := ⌈K*H₀⌉₊
    N * mass4 (triplesOf U A) (joint p q) (fun v ↦ rectangle (lag i) σ v ∧ sixBad (gcdBad B) v) ≤
      1296 * K^5 * (maxTau (J^3):ℝ)^4 * (maxTau (J*Z):ℝ)^2 / B := by
  let J := ⌈K*(M:ℝ)^2⌉₊
  let Z := ⌈K*H₀⌉₊
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have S : SieveBox U R M B K := ⟨hM, hB, hBR, hbox, hg, hK.le, hR⟩
  have det u (hu : u ∈ U) j : 0 < (coeff j u.1 u.2).natAbs ∧ (coeff j u.1 u.2).natAbs ≤ J := by
    refine ⟨?_, Nat.cast_le.mp ((hd u hu j).2.trans (Nat.le_ceil _))⟩
    exact_mod_cast (div_pos (sq_pos_of_pos hm) hK).trans_le (hd u hu j).1
  have lags u (hu : u ∈ U) a (ha' : a ∈ A u) : a ≠ 0 ∧ a.natAbs ≤ Z :=
    ⟨(ha u hu a ha').1, Nat.cast_le.mp ((ha u hu a ha').2.trans (Nat.le_ceil _))⟩
  have H := L.frame_bad_rectangle_of_heights S i σ p hK.le L.rowMass_le L.row_cap det lags
  apply (mul_le_mul_of_nonneg_left H L.N_pos.le).trans_eq
  have hN := L.N_pos.ne'
  field_simp; ring

end Erdos773.FrameRectBad
end
