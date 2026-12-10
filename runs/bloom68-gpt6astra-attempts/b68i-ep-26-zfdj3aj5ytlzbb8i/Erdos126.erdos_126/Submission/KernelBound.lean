import FormalConjecturesUtil

/-!
# An elementary bound for sign-switched positive semidefinite kernels

These finite-dimensional, real-variable lemmas are independent of the arithmetic
construction of kernels for Erdős Problem 126. Positive semidefiniteness is expressed
using finite sums, and no spectral theory is used.

If `K = ∑ p, K p` has nonpositive off-diagonal entries, every `K p` is positive
semidefinite, and `K p i i ≤ M`, then any diagonal sign switches `H p` satisfy
`Q (∑ p, H p) v ≤ 2 * (card P)^2 * M * ∑ i, (v i)^2`.
In fact, symmetry, entrywise nonnegativity of `H p`, and positivity of `M` are not
needed for this quadratic-form estimate.

For symmetric, entrywise-nonnegative `H = ∑ p, H p`, the additional two-anchor
condition `M / 4 ≤ H x z + H y z` for every `z ≠ x, y`, with `x ≠ y` and
`M > 0`, gives `card I ≤ 128 * (card P + 1)^4 + 2`.
-/

namespace Erdos126

/-- The quadratic form of a finite real kernel. -/
def kernelQuadraticForm {I : Type*} [Fintype I]
    (K : I → I → ℝ) (v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * K i j * v j

/-- Positive semidefiniteness in quadratic-form terms. Symmetry is not bundled. -/
def KernelPSD {I : Type*} [Fintype I] (K : I → I → ℝ) : Prop :=
  ∀ v : I → ℝ, 0 ≤ kernelQuadraticForm K v

section QuadraticForms

variable {I P : Type*} [Fintype I] [Fintype P]

/-- A finite sum of kernels gives the sum of their quadratic forms. -/
lemma kernelQuadraticForm_sum (K : P → I → I → ℝ) (v : I → ℝ) :
    kernelQuadraticForm (fun i j => ∑ p, K p i j) v =
      ∑ p, kernelQuadraticForm (K p) v := by
  classical
  simp only [kernelQuadraticForm, Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ p, v i * K p i j * v j) =
        ∑ i, ∑ p, ∑ j, v i * K p i j * v j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, v i * K p i j * v j := Finset.sum_comm

/-- Finite sums preserve positive semidefiniteness. -/
lemma kernelPSD_sum {K : P → I → I → ℝ} (hK : ∀ p, KernelPSD (K p)) :
    KernelPSD (fun i j => ∑ p, K p i j) := by
  intro v
  rw [kernelQuadraticForm_sum]
  exact Finset.sum_nonneg (fun p _ => hK p v)

/-- Each positive semidefinite summand is bounded by the total quadratic form. -/
lemma kernelQuadraticForm_le_sum {K : P → I → I → ℝ}
    (hK : ∀ p, KernelPSD (K p)) (p : P) (v : I → ℝ) :
    kernelQuadraticForm (K p) v ≤
      kernelQuadraticForm (fun i j => ∑ q, K q i j) v := by
  classical
  rw [kernelQuadraticForm_sum]
  exact Finset.single_le_sum (fun q _ => hK q v) (Finset.mem_univ p)

/-- Conjugating a kernel by a real diagonal matrix changes the vector instead. -/
lemma kernelQuadraticForm_diagonal_switch (K : I → I → ℝ) (s v : I → ℝ) :
    kernelQuadraticForm (fun i j => s i * K i j * s j) v =
      kernelQuadraticForm K (fun i => s i * v i) := by
  unfold kernelQuadraticForm
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Diagonal conjugation preserves positive semidefiniteness. -/
lemma kernelPSD_diagonal_switch {K : I → I → ℝ} (hK : KernelPSD K) (s : I → ℝ) :
    KernelPSD (fun i j => s i * K i j * s j) := by
  intro v
  rw [kernelQuadraticForm_diagonal_switch]
  exact hK _

/-- The key off-diagonal estimate, before using positive semidefiniteness. -/
lemma kernelQuadraticForm_add_abs_le (K : I → I → ℝ)
    (hoff : ∀ i j, i ≠ j → K i j ≤ 0) (v : I → ℝ) :
    kernelQuadraticForm K v + kernelQuadraticForm K (fun i => |v i|) ≤
      2 * ∑ i, K i i * (v i) ^ 2 := by
  classical
  have hentry (i j : I) :
      v i * K i j * v j + |v i| * K i j * |v j| ≤
        if j = i then 2 * K i i * (v i) ^ 2 else 0 := by
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
      calc
        v i * K i i * v i + |v i| * K i i * |v i| =
            K i i * ((v i) ^ 2 + |v i| ^ 2) := by ring
        _ = 2 * K i i * (v i) ^ 2 := by rw [sq_abs]; ring
        _ ≤ 2 * K i i * (v i) ^ 2 := le_rfl
    · rw [if_neg hji]
      have habs : 0 ≤ v i * v j + |v i| * |v j| := by
        have h := neg_abs_le (v i * v j)
        rw [abs_mul] at h
        linarith
      calc
        v i * K i j * v j + |v i| * K i j * |v j| =
            K i j * (v i * v j + |v i| * |v j|) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hoff i j (Ne.symm hji)) habs
  calc
    kernelQuadraticForm K v + kernelQuadraticForm K (fun i => |v i|) =
        ∑ i, ∑ j, (v i * K i j * v j + |v i| * K i j * |v j|) := by
      simp only [kernelQuadraticForm, Finset.sum_add_distrib]
    _ ≤ ∑ i, ∑ j, if j = i then 2 * K i i * (v i) ^ 2 else 0 := by
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
    _ = 2 * ∑ i, K i i * (v i) ^ 2 := by
      simp [Finset.mul_sum, mul_assoc]

/-- A PSD kernel with nonpositive off-diagonal entries is bounded by twice its diagonal. -/
lemma kernelQuadraticForm_le_two_diagonal {K : I → I → ℝ}
    (hK : KernelPSD K) (hoff : ∀ i j, i ≠ j → K i j ≤ 0) (v : I → ℝ) :
    kernelQuadraticForm K v ≤ 2 * ∑ i, K i i * (v i) ^ 2 := by
  have h := kernelQuadraticForm_add_abs_le K hoff v
  have hnonneg := hK (fun i => |v i|)
  linarith

/-- A uniform diagonal bound gives an elementary quadratic-form bound. -/
theorem kernelQuadraticForm_le_of_diagonal_bound {K : I → I → ℝ} {d : ℝ}
    (hK : KernelPSD K) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hdiag : ∀ i, K i i ≤ d) (v : I → ℝ) :
    kernelQuadraticForm K v ≤ 2 * d * ∑ i, (v i) ^ 2 := by
  calc
    kernelQuadraticForm K v ≤ 2 * ∑ i, K i i * (v i) ^ 2 :=
      kernelQuadraticForm_le_two_diagonal hK hoff v
    _ ≤ 2 * ∑ i, d * (v i) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg (v i)))
    _ = 2 * d * ∑ i, (v i) ^ 2 := by rw [← Finset.mul_sum]; ring

/--
The abstract kernel bound. Each `H p` is obtained from `K p` by a diagonal sign
switch; the sign condition is encoded as `(s p i)^2 = 1`. No symmetry or
entrywise nonnegativity hypotheses are needed here, and `M` may be any real.
-/
theorem kernel_sum_signSwitch_bound
    (K H : P → I → I → ℝ) (s : P → I → ℝ) (M : ℝ)
    (hK : ∀ p, KernelPSD (K p))
    (hsign : ∀ p i, (s p i) ^ 2 = 1)
    (hswitch : ∀ p i j, H p i j = s p i * K p i j * s p j)
    (hoff : ∀ i j, i ≠ j → (∑ p, K p i j) ≤ 0)
    (hdiag : ∀ p i, K p i i ≤ M) (v : I → ℝ) :
    kernelQuadraticForm (fun i j => ∑ p, H p i j) v ≤
      2 * (Fintype.card P : ℝ) ^ 2 * M * ∑ i, (v i) ^ 2 := by
  classical
  have hsumdiag (i : I) : (∑ p, K p i i) ≤ (Fintype.card P : ℝ) * M := by
    calc
      (∑ p, K p i i) ≤ ∑ _p : P, M := Finset.sum_le_sum (fun p _ => hdiag p i)
      _ = (Fintype.card P : ℝ) * M := by simp
  have hbound (w : I → ℝ) :
      kernelQuadraticForm (fun i j => ∑ p, K p i j) w ≤
        2 * ((Fintype.card P : ℝ) * M) * ∑ i, (w i) ^ 2 :=
    kernelQuadraticForm_le_of_diagonal_bound (kernelPSD_sum hK) hoff hsumdiag w
  have hpbound (p : P) :
      kernelQuadraticForm (H p) v ≤
        2 * (Fintype.card P : ℝ) * M * ∑ i, (v i) ^ 2 := by
    calc
      kernelQuadraticForm (H p) v =
          kernelQuadraticForm (K p) (fun i => s p i * v i) := by
        simp_rw [show H p = (fun i j => s p i * K p i j * s p j) from
          funext (fun i => funext (fun j => hswitch p i j))]
        exact kernelQuadraticForm_diagonal_switch (K p) (s p) v
      _ ≤ kernelQuadraticForm (fun i j => ∑ q, K q i j)
          (fun i => s p i * v i) := kernelQuadraticForm_le_sum hK p _
      _ ≤ 2 * ((Fintype.card P : ℝ) * M) * ∑ i, (s p i * v i) ^ 2 := hbound _
      _ = 2 * (Fintype.card P : ℝ) * M * ∑ i, (v i) ^ 2 := by
        simp_rw [mul_pow, hsign, one_mul]
        ring
  calc
    kernelQuadraticForm (fun i j => ∑ p, H p i j) v =
        ∑ p, kernelQuadraticForm (H p) v := kernelQuadraticForm_sum H v
    _ ≤ ∑ _p : P, 2 * (Fintype.card P : ℝ) * M * ∑ i, (v i) ^ 2 :=
      Finset.sum_le_sum (fun p _ => hpbound p)
    _ = 2 * (Fintype.card P : ℝ) ^ 2 * M * ∑ i, (v i) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- A version of the kernel bound with literal `±1` sign hypotheses. -/
theorem kernel_sum_pmOne_bound
    (K H : P → I → I → ℝ) (s : P → I → ℝ) (M : ℝ)
    (hK : ∀ p, KernelPSD (K p))
    (hsign : ∀ p i, s p i = 1 ∨ s p i = -1)
    (hswitch : ∀ p i j, H p i j = s p i * K p i j * s p j)
    (hoff : ∀ i j, i ≠ j → (∑ p, K p i j) ≤ 0)
    (hdiag : ∀ p i, K p i i ≤ M) (v : I → ℝ) :
    kernelQuadraticForm (fun i j => ∑ p, H p i j) v ≤
      2 * (Fintype.card P : ℝ) ^ 2 * M * ∑ i, (v i) ^ 2 := by
  apply kernel_sum_signSwitch_bound K H s M hK _ hswitch hoff hdiag v
  intro p i
  rcases hsign p i with h | h <;> rw [h] <;> norm_num

end QuadraticForms

section Cardinality

variable {I : Type*} [Fintype I]

/--
A symmetric entrywise-nonnegative kernel with quadratic bound `2 * R² * M`
has at most `128 * R⁴ + 2` indices if two distinct anchor rows have total entry
at least `M / 4` at every other index. The test vector is `8 * R²` at the two
anchors and `1` elsewhere; in particular, no spectral theorem is needed.
-/
theorem kernel_card_bound_of_quadratic_bound
    (H : I → I → ℝ) (R M : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hsymm : ∀ i j, H i j = H j i)
    (hentry : ∀ i j, 0 ≤ H i j)
    (hbound : ∀ v : I → ℝ,
      kernelQuadraticForm H v ≤ 2 * R ^ 2 * M * ∑ i, (v i) ^ 2)
    (x y : I) (hxy : x ≠ y)
    (hanchor : ∀ z, z ≠ x → z ≠ y → M / 4 ≤ H x z + H y z) :
    (Fintype.card I : ℝ) ≤ 128 * R ^ 4 + 2 := by
  classical
  let S : Finset I := Finset.univ \ {x, y}
  let a : ℝ := 8 * R ^ 2
  let v : I → ℝ := fun i => if i = x ∨ i = y then a else 1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hmem (z : I) : z ∈ S ↔ z ≠ x ∧ z ≠ y := by simp [S, not_or]
  have hvx : v x = a := by simp [v]
  have hvy : v y = a := by simp [v]
  have hvS (z : I) (hz : z ∈ S) : v z = 1 := by
    obtain ⟨hzx, hzy⟩ := (hmem z).mp hz
    simp [v, hzx, hzy]
  have hvnonneg (i : I) : 0 ≤ v i := by
    dsimp [v]
    split_ifs <;> positivity
  have hterm (i j : I) : 0 ≤ v i * H i j * v j :=
    mul_nonneg (mul_nonneg (hvnonneg i) (hentry i j)) (hvnonneg j)
  have hsplit (f : I → ℝ) : (∑ i, f i) = f x + f y + ∑ i ∈ S, f i := by
    have h := Finset.sum_sdiff (f := f) (Finset.subset_univ ({x, y} : Finset I))
    rw [Finset.sum_pair hxy] at h
    change (∑ i ∈ S, f i) + (f x + f y) = ∑ i, f i at h
    linarith
  have hScard : (S.card : ℝ) = (Fintype.card I : ℝ) - 2 := by
    simpa [S, Finset.card_pair hxy] using
      (Finset.cast_card_sdiff (R := ℝ) (Finset.subset_univ ({x, y} : Finset I)))
  -- The two anchor coordinates contribute `2 * (8 * R²)²`.
  have hnorm : (∑ i, (v i) ^ 2) = 128 * R ^ 4 + (Fintype.card I : ℝ) - 2 := by
    rw [hsplit (fun i => (v i) ^ 2), hvx, hvy]
    have hrest : (∑ i ∈ S, (v i) ^ 2) = (S.card : ℝ) := by
      calc
        (∑ i ∈ S, (v i) ^ 2) = ∑ _i ∈ S, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hvS i hi]
          norm_num
        _ = (S.card : ℝ) := by simp
    rw [hrest, hScard]
    dsimp [a]
    ring
  have hrestrict (i : I) :
      (∑ j ∈ S, v i * H i j * v j) ≤ ∑ j, v i * H i j * v j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => hterm i j)
  have hpair (i : I) :
      v i * H i x * v x + v i * H i y * v y ≤ ∑ j, v i * H i j * v j := by
    calc
      v i * H i x * v x + v i * H i y * v y =
          ∑ j ∈ {x, y}, v i * H i j * v j :=
            (Finset.sum_pair (f := fun j => v i * H i j * v j) hxy).symm
      _ ≤ ∑ j, v i * H i j * v j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => hterm i j)
  -- Keep both orientations of the anchor-to-complement entries.
  have hcross : 2 * a * (∑ z ∈ S, (H x z + H y z)) ≤ kernelQuadraticForm H v := by
    calc
      2 * a * (∑ z ∈ S, (H x z + H y z)) =
          ∑ z ∈ S, ((v x * H x z * v z + v y * H y z * v z) +
            (v z * H z x * v x + v z * H z y * v y)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [hvx, hvy, hvS z hz, hsymm z x, hsymm z y]
        ring
      _ = (∑ z ∈ S, v x * H x z * v z) + (∑ z ∈ S, v y * H y z * v z) +
          ∑ z ∈ S, (v z * H z x * v x + v z * H z y * v y) := by
        simp only [Finset.sum_add_distrib]
      _ ≤ (∑ j, v x * H x j * v j) + (∑ j, v y * H y j * v j) +
          ∑ i ∈ S, ∑ j, v i * H i j * v j :=
        add_le_add (add_le_add (hrestrict x) (hrestrict y))
          (Finset.sum_le_sum (fun i _ => hpair i))
      _ = kernelQuadraticForm H v := (hsplit (fun i => ∑ j, v i * H i j * v j)).symm
  have hanchors : ((Fintype.card I : ℝ) - 2) * (M / 4) ≤
      ∑ z ∈ S, (H x z + H y z) := by
    calc
      ((Fintype.card I : ℝ) - 2) * (M / 4) = ∑ _z ∈ S, M / 4 := by
        simp [hScard]
      _ ≤ ∑ z ∈ S, (H x z + H y z) := by
        apply Finset.sum_le_sum
        intro z hz
        exact hanchor z ((hmem z).mp hz).1 ((hmem z).mp hz).2
  have hlower : 4 * R ^ 2 * M * ((Fintype.card I : ℝ) - 2) ≤ kernelQuadraticForm H v := by
    calc
      4 * R ^ 2 * M * ((Fintype.card I : ℝ) - 2) =
          2 * a * (((Fintype.card I : ℝ) - 2) * (M / 4)) := by dsimp [a]; ring
      _ ≤ 2 * a * (∑ z ∈ S, (H x z + H y z)) :=
        mul_le_mul_of_nonneg_left hanchors (by positivity)
      _ ≤ kernelQuadraticForm H v := hcross
  -- Compare the two bounds and cancel the strictly positive coefficient.
  have hcombined := hlower.trans (hbound v)
  rw [hnorm] at hcombined
  have hcoeff : 0 < 2 * R ^ 2 * M := by positivity
  have hfactor :
      (2 * R ^ 2 * M) * (2 * ((Fintype.card I : ℝ) - 2)) ≤
        (2 * R ^ 2 * M) * (128 * R ^ 4 + (Fintype.card I : ℝ) - 2) := by
    calc
      _ = 4 * R ^ 2 * M * ((Fintype.card I : ℝ) - 2) := by ring
      _ ≤ _ := hcombined
  have hcancel := (mul_le_mul_iff_right₀ hcoeff).mp hfactor
  linarith

/-- The natural-number version enlarges `r` to `r + 1`, avoiding a separate zero case. -/
theorem kernel_card_bound_of_quadratic_bound_nat
    (H : I → I → ℝ) (r : ℕ) (M : ℝ) (hM : 0 < M)
    (hsymm : ∀ i j, H i j = H j i)
    (hentry : ∀ i j, 0 ≤ H i j)
    (hbound : ∀ v : I → ℝ,
      kernelQuadraticForm H v ≤ 2 * (r : ℝ) ^ 2 * M * ∑ i, (v i) ^ 2)
    (x y : I) (hxy : x ≠ y)
    (hanchor : ∀ z, z ≠ x → z ≠ y → M / 4 ≤ H x z + H y z) :
    Fintype.card I ≤ 128 * (r + 1) ^ 4 + 2 := by
  have hbound' (v : I → ℝ) :
      kernelQuadraticForm H v ≤ 2 * ((r : ℝ) + 1) ^ 2 * M * ∑ i, (v i) ^ 2 := by
    calc
      kernelQuadraticForm H v ≤ 2 * (r : ℝ) ^ 2 * M * ∑ i, (v i) ^ 2 := hbound v
      _ ≤ 2 * ((r : ℝ) + 1) ^ 2 * M * ∑ i, (v i) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun i _ => sq_nonneg (v i)))
        apply mul_le_mul_of_nonneg_right _ hM.le
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hr : 0 ≤ (r : ℝ) := by positivity
        nlinarith
  have h := kernel_card_bound_of_quadratic_bound H ((r : ℝ) + 1) M (by positivity)
    hM hsymm hentry hbound' x y hxy hanchor
  exact_mod_cast h

/-- The two-anchor cardinality bound for a finite family of sign-switched PSD kernels. -/
theorem kernel_sum_card_bound {P : Type*} [Fintype P]
    (K H : P → I → I → ℝ) (s : P → I → ℝ) (M : ℝ) (hM : 0 < M)
    (hK : ∀ p, KernelPSD (K p))
    (hsign : ∀ p i, s p i = 1 ∨ s p i = -1)
    (hswitch : ∀ p i j, H p i j = s p i * K p i j * s p j)
    (hoff : ∀ i j, i ≠ j → (∑ p, K p i j) ≤ 0)
    (hdiag : ∀ p i, K p i i ≤ M)
    (hsymm : ∀ p i j, H p i j = H p j i)
    (hentry : ∀ p i j, 0 ≤ H p i j)
    (x y : I) (hxy : x ≠ y)
    (hanchor : ∀ z, z ≠ x → z ≠ y →
      M / 4 ≤ (∑ p, H p x z) + (∑ p, H p y z)) :
    Fintype.card I ≤ 128 * (Fintype.card P + 1) ^ 4 + 2 := by
  apply kernel_card_bound_of_quadratic_bound_nat (fun i j => ∑ p, H p i j)
    (Fintype.card P) M hM _ _ _ x y hxy hanchor
  · intro i j
    exact Finset.sum_congr rfl (fun p _ => hsymm p i j)
  · intro i j
    exact Finset.sum_nonneg (fun p _ => hentry p i j)
  · exact kernel_sum_pmOne_bound K H s M hK hsign hswitch hoff hdiag

end Cardinality

end Erdos126

#print axioms Erdos126.kernelQuadraticForm_add_abs_le
#print axioms Erdos126.kernelQuadraticForm_le_of_diagonal_bound
#print axioms Erdos126.kernel_sum_signSwitch_bound
#print axioms Erdos126.kernel_sum_pmOne_bound
#print axioms Erdos126.kernel_card_bound_of_quadratic_bound
#print axioms Erdos126.kernel_card_bound_of_quadratic_bound_nat
#print axioms Erdos126.kernel_sum_card_bound
