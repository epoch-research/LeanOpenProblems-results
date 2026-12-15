import FormalConjecturesUtil

/-!
Arithmetic components of the cross-prime incidence-code investigation.
No import of `Submission.Spec`; no projective plane existence or
prime-power conclusion is assumed. The combinatorial moment equations and
incidence identities are external hypotheses here.
-/

open Finset
open scoped BigOperators
namespace Erdos723CouplingArithmetic

set_option maxHeartbeats 0

/-- Every integer lies outside the open interval (0,1). -/
lemma integer_quad_nonnegative (a : ℤ) : 0 ≤ a * (a - 1) := by
  by_cases h : a ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

/--
If a Boolean point vector lies in the *integral* line lattice, the incidence
Gram law and its coordinate sum yield this equation for its line coefficients.
The only possibilities are zero coefficients or a single coefficient 1.
This lemma proves the essential coefficient arithmetic, for arbitrary finite
index type and positive n.
-/
theorem integral_lattice_coefficient_rigidity {ι : Type} [Fintype ι]
    (n : ℤ) (hn : 0 < n) (c : ι → ℤ)
    (h : n * (∑ i, (c i)^2) + (∑ i, c i)^2 = (n + 1) * (∑ i, c i)) :
    ((∑ i, c i) = 0 ∨ (∑ i, c i) = 1) ∧
      ∀ i, c i = 0 ∨ c i = 1 := by
  classical
  let k : ℤ := ∑ i, c i
  let u : ℤ := ∑ i, c i * (c i - 1)
  have hu : 0 ≤ u := by
    dsimp [u]
    exact Finset.sum_nonneg (by intro i hi; exact integer_quad_nonnegative (c i))
  have hk : 0 ≤ k * (k - 1) := integer_quad_nonnegative k
  have he : n * u + k * (k - 1) = 0 := by
    dsimp [u, k]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hs : (∑ i, c i * c i) = ∑ i, (c i)^2 := by simp [pow_two]
    rw [hs]
    nlinarith [h]
  have hu0 : u = 0 := by
    have hnu : 0 ≤ n * u := mul_nonneg (le_of_lt hn) hu
    nlinarith
  have hk0 : k * (k - 1) = 0 := by nlinarith
  constructor
  · rcases mul_eq_zero.mp hk0 with hk0 | hk1
    · exact Or.inl hk0
    · exact Or.inr (sub_eq_zero.mp hk1)
  · intro i
    have hii : c i * (c i - 1) = 0 := by
      apply le_antisymm ?_ (integer_quad_nonnegative (c i))
      have hsingle := Finset.single_le_sum (f := fun j : ι => c j * (c j - 1))
        (fun j _ => integer_quad_nonnegative (c j)) (Finset.mem_univ i)
      simpa [← hu0, u] using hsingle
    rcases mul_eq_zero.mp hii with hi | hi
    · exact Or.inl hi
    · exact Or.inr (sub_eq_zero.mp hi)

/-- The integral coefficients are either all zero or one standard basis vector. -/
theorem integral_lattice_atom {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ℤ) (hn : 0 < n) (c : ι → ℤ)
    (h : n * (∑ i, (c i)^2) + (∑ i, c i)^2 = (n + 1) * (∑ i, c i)) :
    c = 0 ∨ ∃ j, c = Pi.single j 1 := by
  classical
  obtain ⟨hk, hall⟩ := integral_lattice_coefficient_rigidity n hn c h
  let S : Finset ι := Finset.univ.filter fun i => c i = 1
  have hpoint (i : ι) : c i = if i ∈ S then 1 else 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hall i with hi | hi <;> simp [hi]
  have hsum : (∑ i, c i) = (S.card : ℤ) := by
    calc
      _ = ∑ i, (if i ∈ S then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hpoint i
      _ = (S.card : ℤ) := by simp
  rcases hk with hk0 | hk1
  · have hc : S.card = 0 := by exact_mod_cast (hsum.symm.trans hk0)
    have hz : S = ∅ := Finset.card_eq_zero.mp hc
    left
    funext i
    rw [hpoint i, hz]
    simp
  · have hc : S.card = 1 := by exact_mod_cast (hsum.symm.trans hk1)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
    right
    refine ⟨j, ?_⟩
    funext i
    rw [hpoint i, hj]
    simp [Pi.single_apply]

/-! The preceding rigidity applies to *any* integral matrix with the
plane's column Gram law and constant column sums, not just a field plane. -/
section MatrixLattice
open Matrix
variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq L]

theorem matrix_sum_mulVec (A : Matrix P L ℤ) (n : ℤ)
    (hcol : ∀ l, (∑ p, A p l) = n+1) (c : L → ℤ) :
    (∑ p, (A *ᵥ c) p) = (n+1) * (∑ l, c l) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hcol]
  rw [Finset.mul_sum]

/-- The transpose sends a line combination to its Gram coefficients. -/
theorem matrix_transpose_mulVec (A : Matrix P L ℤ) (n : ℤ)
    (hg : Aᵀ * A = n • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ => 1)) (c : L → ℤ) :
    Aᵀ *ᵥ (A *ᵥ c) = fun l => n * c l + ∑ j, c j := by
  classical
  rw [Matrix.mulVec_mulVec, hg]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext l
  simp [Matrix.mulVec, dotProduct]

theorem matrix_norm_mulVec (A : Matrix P L ℤ) (n : ℤ)
    (hg : Aᵀ * A = n • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ => 1)) (c : L → ℤ) :
    (∑ p, (A *ᵥ c) p ^ 2) = n * (∑ l, (c l)^2) + (∑ l, c l)^2 := by
  classical
  have hvec : Aᵀ *ᵥ (A *ᵥ c) = fun l => n * c l + ∑ j, c j := by
    rw [Matrix.mulVec_mulVec, hg]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext l
    simp [Matrix.mulVec, dotProduct]
  have hh := Matrix.dotProduct_transpose_mulVec A c (A *ᵥ c)
  rw [hvec] at hh
  simp only [dotProduct] at hh
  simp only [pow_two]
  rw [← hh]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

/-- Boolean vectors in a plane-Gram integral column lattice are 0 or a column. -/
theorem boolean_integral_lattice_zero_or_column (A : Matrix P L ℤ) (n : ℤ)
    (hn : 0 < n)
    (hcol : ∀ l, (∑ p, A p l) = n+1)
    (hg : Aᵀ * A = n • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ => 1))
    (c : L → ℤ) (hbool : ∀ p, (A *ᵥ c) p = 0 ∨ (A *ᵥ c) p = 1) :
    A *ᵥ c = 0 ∨ ∃ l, A *ᵥ c = A.col l := by
  classical
  have hb : (∑ p, (A *ᵥ c) p ^ 2) = ∑ p, (A *ᵥ c) p := by
    apply Finset.sum_congr rfl
    intro p hp
    rcases hbool p with h | h <;> simp [h]
  have hm := matrix_norm_mulVec A n hg c
  rw [hb, matrix_sum_mulVec A n hcol c] at hm
  have heq : n * (∑ i, (c i)^2) + (∑ i, c i)^2 = (n + 1) * (∑ i, c i) := hm.symm
  rcases integral_lattice_atom n hn c heq with hc | ⟨l, hc⟩
  · left
    simp [hc]
  · right
    refine ⟨l, ?_⟩
    simp [hc, Matrix.mulVec_single]

/--
Full-order CRT reconstruction: if every coordinate of `Aᵀx - sum(x)·1`
is divisible by `n` with quotient `y`, then `A y = x - sum(x)·1`.
The statement only uses the plane row Gram and constant row sums.
-/
theorem full_modulus_reconstruction [DecidableEq P]
    (A : Matrix P L ℤ) (n : ℤ) (hn : n ≠ 0)
    (hrow : ∀ p, (∑ l, A p l) = n + 1)
    (hg : A * Aᵀ = n • (1 : Matrix P P ℤ) + Matrix.of (fun _ _ => 1))
    (x : P → ℤ) (y : L → ℤ)
    (hy : ∀ l, n * y l = (Aᵀ *ᵥ x) l - ∑ p, x p) :
    ∀ p, (A *ᵥ y) p = x p - ∑ q, x q := by
  classical
  have hAAx : A *ᵥ (Aᵀ *ᵥ x) = fun p => n * x p + ∑ q, x q := by
    rw [Matrix.mulVec_mulVec, hg, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext p
    simp [Matrix.mulVec, dotProduct]
  have hconst : A *ᵥ (fun _ : L => ∑ p, x p) =
      fun _ : P => (n + 1) * (∑ p, x p) := by
    ext p
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow]
  have hyvec : n • y = (Aᵀ *ᵥ x) - fun _ : L => ∑ p, x p := by
    ext l
    simpa using hy l
  have heq : n • (A *ᵥ y) =
      (fun p => n * x p + ∑ q, x q) - fun _ : P => (n + 1) * (∑ q, x q) := by
    calc
      _ = A *ᵥ (n • y) := (Matrix.mulVec_smul A n y).symm
      _ = A *ᵥ ((Aᵀ *ᵥ x) - fun _ : L => ∑ p, x p) := by rw [hyvec]
      _ = _ := by rw [Matrix.mulVec_sub, hAAx, hconst]
  intro p
  have hp := congrFun heq p
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hp
  apply mul_left_cancel₀ hn
  nlinarith [hp]

end MatrixLattice

/--
The arithmetic contradiction used to rule out an intermediate residue in the
n=2r intersection-moment argument. The point pencil count gives 1 ≤ y ≤ 2r−2.
-/
theorem intermediate_residue_impossible (r a y : ℤ)
    (hr : 3 ≤ r) (hy0 : 1 ≤ y) (hy1 : y ≤ 2 * r - 2)
    (heq : r * y * (2 * r - 1 - y) = 2 * a * (r + 1 - a)) : False := by
  have hyprod : 0 ≤ (y - 1) * (2 * r - 2 - y) :=
    mul_nonneg (by linarith) (by linarith)
  have hybound : 0 ≤ y * (2 * r - 1 - y) - (2 * r - 2) := by
    nlinarith [hyprod]
  have hmul : 0 ≤ r * (y * (2 * r - 1 - y) - (2 * r - 2)) :=
    mul_nonneg (by linarith) hybound
  have ha : 0 ≤ (2 * a - (r + 1)) ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg (r - 3)]

/--
Order-12 moment sieve in the residue-zero case. `h` is the support size
in units of six; `z,s,t` count lines meeting it in 0, 6, 12 points.
The final congruence is the independent binary doubly-even condition.
-/
theorem order12_residue_zero_sieve (h z s t : ℕ)
    (hh : h ≤ 26)
    (hc : z + s + t = 157)
    (hm1 : 6 * s + 12 * t = 78 * h)
    (hm2 : 30 * s + 132 * t = (6 * h) * (6 * h - 1))
    (hbinary : (6 * h) % 4 = 0 ∨ (6 * h) % 4 = 1) :
    h = 0 ∨ h = 12 ∨ h = 24 := by
  interval_cases h <;> norm_num at * <;> omega

end Erdos723CouplingArithmetic
