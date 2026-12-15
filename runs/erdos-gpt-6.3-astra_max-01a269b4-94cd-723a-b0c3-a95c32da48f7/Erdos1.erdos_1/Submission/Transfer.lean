import Submission.Blocks
import Submission.Coordinates
import Submission.Radix

/-!
# From the augmented lattice to a single integer linear form

Suppose `(z, w · z)` for `z` in the column lattice of `A` has no nonzero
ternary point. We construct an integer linear form in one more variable than
the size of `A`, with no nonzero relation having coordinates smaller in
absolute value than `2 n`. Its coefficients are bounded by
`2 (n + E)^d |det A|`, where the overhead `E` is independent of `n`.

Write the lattice in the form `U (a * y)` with `U` unimodular and `*`
coordinatewise. The form on `(v,g)` is

`c · U⁻¹ v + C (g - w · v)`,

where `(c,C)` are the place values for radices `(n + E) * a i`. A short
relation yields carries bounded independently of `n`. Thus `(v,g)` differs
from `(n + E)` times an augmented lattice point by bounded errors. Choosing
`E` to absorb these errors makes that lattice point ternary, so it vanishes.
-/

open Matrix

namespace Erdos1

variable {I : Type} [Fintype I]

/-- No nonzero relation with coefficients strictly smaller in magnitude than `q`. -/
def FreeUpTo (b : I → ℤ) (q : ℤ) : Prop :=
  ∀ x : I → ℤ, (∀ i, |x i| < q) → b ⬝ᵥ x = 0 → x = 0

private lemma small_coord {v y n E : ℤ} (hm : 0 < n + E) (hv : |v| < 2 * n)
    (he : |v - (n + E) * y| ≤ 2 * E) : |y| ≤ 1 := by
  have h := abs_sub_abs_le_abs_sub ((n + E) * y) v
  rw [abs_sub_comm, abs_mul, abs_of_pos hm] at h
  by_contra! hn
  have : 2 ≤ |y| := by omega
  linarith [mul_le_mul_of_nonneg_left this hm.le]

private lemma eliminate_carries {A : Matrix I I ℤ} {w : I → ℤ}
    (hw : ∀ i, |w i| ≤ 1) (hA : Avoids A w)
    (U : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (T : Matrix I I ℤ) (hT : ∀ x, T *ᵥ x = U x)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0) (hu : ∀ y, ∃ x, A *ᵥ x = U (a * y))
    {K E n : ℤ} (hK : 0 ≤ K) (hm : 0 < n + E)
    (hE : mass T * K ≤ 2 * E) (hE' : K + Fintype.card I * (mass T * K) ≤ 2 * E)
    {v : I → ℤ} {g : ℤ} (hv : ∀ i, |v i| < 2 * n) (hg : |g| < 2 * n)
    (ht : |g - w ⬝ᵥ v| ≤ K) (y : I → ℤ)
    (hy : ∀ i, |U.symm v i - (n + E) * (a i * y i)| ≤ K) : y = 0 := by
  obtain ⟨x, hx⟩ := hu y
  have herr : ∀ i, |(v - (n + E) • (A *ᵥ x)) i| ≤ mass T * K := by
    intro i
    have e := mulVec_bound T (x := U.symm v - (n + E) • (a * y)) hK hy i
    rw [hT, map_sub, U.apply_symm_apply, U.map_smul, ← hx] at e
    exact e
  have hz (i : I) : |(A *ᵥ x) i| ≤ 1 :=
    small_coord hm (hv i) ((herr i).trans hE)
  have hlast : |w ⬝ᵥ (A *ᵥ x)| ≤ 1 := by
    apply small_coord hm hg
    rw [show g - (n + E) * (w ⬝ᵥ (A *ᵥ x)) =
        (g - w ⬝ᵥ v) + w ⬝ᵥ (v - (n + E) • (A *ᵥ x)) by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring]
    exact (abs_add_le _ _).trans ((add_le_add ht (dot_bound hw herr)).trans hE')
  rw [hA x hz hlast, mulVec_zero] at hx
  have he := U.map_eq_zero_iff.mp hx.symm
  ext i
  exact (mul_eq_zero.mp (show a i * y i = 0 from congrFun he i)).resolve_left (ha i)

private lemma coeff_bound {R : Matrix I I ℤ} {w c : I → ℤ} {m C : ℤ}
    (hw : ∀ i, |w i| ≤ 1) (hm : 0 < m) (hR : mass Rᵀ ≤ m)
    (hc : ∀ i, |c i| * m ≤ |C|) (i : I) :
    |((c ᵥ* R) - C • w) i| ≤ 2 * |C| := by
  have hm' (j : I) : |(m • c) j| ≤ |C| := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hm, mul_comm]
    exact hc j
  have e := mulVec_bound Rᵀ (abs_nonneg C) hm' i
  rw [mulVec_smul, mulVec_transpose, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hm] at e
  have h₁ : |(c ᵥ* R) i| ≤ |C| :=
    le_of_mul_le_mul_left (e.trans (mul_le_mul_of_nonneg_right hR (abs_nonneg _))) hm
  have h₂ : |(C • w) i| ≤ |C| := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw i)
  rw [Pi.sub_apply, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

lemma transfer [DecidableEq I] (A : Matrix I I ℤ) (w : I → ℤ) (hdet : A.det ≠ 0)
    (hw : ∀ i, |w i| ≤ 1) (hA : Avoids A w) :
    ∃ E : ℤ, 1 ≤ E ∧ ∀ n : ℤ, 0 < n → ∃ b : I ⊕ Unit → ℤ,
      FreeUpTo b (2 * n) ∧ ∀ i, |b i| ≤ 2 * (n + E) ^ Fintype.card I * |A.det| := by
  obtain ⟨U, a, ha, hd, hu⟩ := coordinates A hdet
  let R := LinearMap.toMatrix' U.symm.toLinearMap
  let T := LinearMap.toMatrix' U.toLinearMap
  have hR (v : I → ℤ) : R *ᵥ v = U.symm v := LinearMap.toMatrix'_mulVec _ _
  have hT (v : I → ℤ) : T *ᵥ v = U v := LinearMap.toMatrix'_mulVec _ _
  let K := 2 * mass R
  let L := mass T * K
  let E := 1 + mass Rᵀ + L + K + Fintype.card I * L
  have hK : 0 ≤ K := mul_nonneg (by decide) (mass_nonneg _)
  have hL : 0 ≤ L := mul_nonneg (mass_nonneg _) hK
  have hL' := mul_nonneg (Int.natCast_nonneg (Fintype.card I)) hL
  have hE : 1 + mass Rᵀ ≤ E := by unfold E; omega
  have hE₀ : 1 ≤ E := by linarith [mass_nonneg Rᵀ]
  have hE₁ : L ≤ 2 * E := by unfold E; linarith [mass_nonneg Rᵀ]
  have hE₂ : K + Fintype.card I * L ≤ 2 * E := by unfold E; linarith [mass_nonneg Rᵀ]
  refine ⟨E, hE₀, ?_⟩
  intro n hn
  have hm : 0 < n + E := by omega
  obtain ⟨c, C, hc, hci, hrel⟩ := radix (show 1 ≤ n + E by omega) a ha
  let b₀ := c ᵥ* R - C • w
  let b := Sum.elim b₀ (fun _ : Unit => C)
  refine ⟨b, ?_, ?_⟩
  · intro x hx he
    let v := x ∘ Sum.inl (β := Unit)
    let g := x (Sum.inr ())
    have hv (i : I) : |v i| < 2 * n := hx (.inl i)
    have hg : |g| < 2 * n := hx (.inr ())
    have hz (i : I) : |U.symm v i| ≤ (n + E - 1) * K := by
      rw [← hR]
      apply (mulVec_bound R (show 0 ≤ 2 * n by omega) (fun j => (hv j).le) i).trans
      unfold K
      linarith [mul_nonneg (sub_nonneg.mpr hE₀) (mass_nonneg R)]
    have e : b ⬝ᵥ x = b₀ ⬝ᵥ v + C * g := by simp [b, dotProduct, v, g]
    have hsum : c ⬝ᵥ (U.symm v) + C * (g - w ⬝ᵥ v) = 0 := by
      rw [e] at he
      unfold b₀ at he
      rw [sub_dotProduct, ← dotProduct_mulVec, hR, smul_dotProduct, smul_eq_mul] at he
      linarith
    obtain ⟨ht, y, hy, hy₀⟩ := hrel _ _ _ hK hz hsum
    have h := eliminate_carries hw hA U T hT a ha hu hK hm hE₁ hE₂ hv hg ht y hy
    obtain ⟨hv₀, hg₀⟩ := hy₀ h
    have hv' := U.symm.map_eq_zero_iff.mp hv₀
    rw [hv', dotProduct_zero, sub_zero] at hg₀
    ext i
    cases i with
    | inl i => exact congrFun hv' i
    | inr i => exact hg₀
  · intro i
    rw [mul_assoc, ← hd, ← hc]
    cases i with
    | inl i => exact coeff_bound hw hm (show mass Rᵀ ≤ n + E by omega) hci i
    | inr i => exact (show |C| ≤ 2 * |C| by linarith [abs_nonneg C])

/-- The overhead costs at most a factor two when `n` is large. This is
Bernoulli's inequality, cleared of denominators. -/
private lemma overhead {n E : ℤ} (hn : 0 < n) (hE : 0 ≤ E) (d : ℕ)
    (hd : 2 * d * E ≤ n) : (n + E) ^ d ≤ 2 * n ^ d := by
  have h (k : ℕ) : (n + E - k * E) * (n + E) ^ k ≤ (n + E) * n ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ, pow_succ]
      have h₁ := mul_le_mul_of_nonneg_right ih hn.le
      have h₂ : (0 : ℤ) ≤ k * E ^ 2 * (n + E) ^ k := by positivity
      linarith
  apply le_of_mul_le_mul_left _ (show 0 < n + E by omega)
  have h₁ := mul_le_mul_of_nonneg_right hd (show 0 ≤ (n + E) ^ d by positivity)
  have h₂ : 0 ≤ E * (n + E) ^ d := by positivity
  linarith [h d]

/-- By first making the normalized determinant small, then taking a large
power-of-two alphabet, we can beat any fixed factor `r`. -/
theorem small_form (r : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (b : J → ℤ) (k : ℕ),
      Nonempty J ∧ 0 < k ∧ FreeUpTo b (2 ^ k) ∧
        ∀ i, r * |b i| * 2 ^ k ≤ (2 : ℤ) ^ (Fintype.card J * k) := by
  obtain ⟨I, _, _, A, w, ha, hd, hw, hs⟩ := small_lattice (4 * r)
  obtain ⟨E, hE, h⟩ := transfer A w ha hw hs
  let k := (2 * (Fintype.card I : ℤ) * E).toNat
  let n : ℤ := 2 ^ k
  have hn : 0 < n := by unfold n; positivity
  have hl : 2 * (Fintype.card I : ℤ) * E ≤ n := by
    apply (Int.self_le_toNat _).trans
    change (k : ℤ) ≤ 2 ^ k
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have he := overhead hn (show 0 ≤ E by omega) (Fintype.card I) hl
  obtain ⟨b, hb, hbi⟩ := h n hn
  have hq : (2 : ℤ) ^ (k + 1) = 2 * n := pow_succ' 2 k
  refine ⟨I ⊕ Unit, inferInstance, b, k + 1, ⟨.inr ()⟩, Nat.succ_pos _, hq.symm ▸ hb, ?_⟩
  intro i
  have hi : r * |b i| ≤ ((2 : ℤ) ^ (k + 1)) ^ Fintype.card I := by
    push_cast at hd
    rw [hq, mul_pow]
    calc
      _ ≤ r * (2 * (n + E) ^ Fintype.card I * |A.det|) :=
        mul_le_mul_of_nonneg_left (hbi i) (Int.natCast_nonneg _)
      _ ≤ 4 * r * |A.det| * n ^ Fintype.card I := by
        linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ (r : ℤ) * |A.det| by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
  rw [Fintype.card_sum, Fintype.card_unit, add_mul, one_mul, pow_add _ (Fintype.card I * _),
    mul_comm (Fintype.card I) (k + 1), pow_mul]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

end Erdos1
