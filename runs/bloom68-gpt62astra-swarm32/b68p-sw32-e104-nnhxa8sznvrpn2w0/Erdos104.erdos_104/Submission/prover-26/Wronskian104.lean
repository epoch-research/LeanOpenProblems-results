import FormalConjecturesUtil

/-! # Scaling a Wronskian over a differential field -/

namespace Erdos104.Wronskian

open Finset

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (D : Derivation K F F) {n : ℕ}

/-- The rows are the successive derivatives of the tuple, starting with the tuple itself. -/
def mat (f : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ D^[i.val] (f j)

/-- The Wronskian of a finite tuple with respect to `D`. -/
noncomputable def wr (f : Fin n → F) : F := (mat D f).det

/-- The iterated product rule, with the order of differentiation of `x` indexed by `k`. -/
private theorem iterate_mul_fin (i : Fin n) (g x : F) :
    D^[i.val] (g * x) = ∑ k : Fin n,
      (i.val.choose k.val : F) * D^[i.val - k.val] g * D^[k.val] x := by
  have prod_rule (a b : F) : D (a * b) = D a * b + a * D b := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    ac_rfl
  have leib (m : ℕ) : D^[m] (g * x) = ∑ p ∈ antidiagonal m,
      m.choose p.1 • (D^[p.2] g * D^[p.1] x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_antidiagonal_choose_succ_nsmul (fun k l ↦ D^[l] g * D^[k] x) m]
      simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, prod_rule, smul_add,
        sum_add_distrib, add_right_inj]
      refine sum_congr rfl fun ⟨k, l⟩ hkl ↦ ?_
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hkl).symm]
  rw [leib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ i.val.choose k • (D^[l] g * D^[k] x)),
    Fin.sum_univ_eq_sum_range (fun k ↦ (i.val.choose k : F) * D^[i.val - k] g * D^[k] x)]
  simp only [nsmul_eq_mul, mul_assoc]
  apply sum_subset (range_mono i.isLt)
  intro k _ hk
  rw [mem_range] at hk
  simp [Nat.choose_eq_zero_of_lt (show i.val < k by omega)]

/-- Scaling every entry of an `n`-tuple by `g` scales its Wronskian by `g ^ n`. -/
theorem wr_scale (g : F) (f : Fin n → F) :
    wr D (fun j ↦ g * f j) = g ^ n * wr D f := by
  let L : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i k ↦ (i.val.choose k.val : F) * D^[i.val - k.val] g
  have hmat : mat D (fun j ↦ g * f j) = L * mat D f := by
    ext i j
    simpa only [mat, L, Matrix.mul_apply, Matrix.of_apply] using iterate_mul_fin D i g (f j)
  have hL : L.IsLowerTriangular := by
    intro i k hik
    change i.val < k.val at hik
    simp [L, Nat.choose_eq_zero_of_lt hik]
  rw [wr, hmat, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL]
  simp [L, wr]


/-- If the first entry is `1`, the first column of the Wronskian is a standard basis
vector and may be expanded away. -/
theorem wr_one_head {f : Fin (n+1) → F} (hf : f 0 = 1) :
    wr D f = wr D (fun j : Fin n ↦ D (f j.succ)) := by
  have col (i : Fin n) : mat D f i.succ 0 = 0 := by
    simp only [mat, Matrix.of_apply, hf, Fin.val_succ, Function.iterate_succ_apply,
      Derivation.map_one_eq_zero]
    exact Function.iterate_fixed (map_zero D) i.val
  have minor : (mat D f).submatrix (0 : Fin (n+1)).succAbove Fin.succ =
      mat D (fun j : Fin n ↦ D (f j.succ)) := by
    ext i j
    simp [mat, Function.iterate_succ_apply]
  rw [wr, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h00 : mat D f 0 0 = 1 := by simpa [mat] using hf
  simp only [col, h00, minor, Fin.val_zero, pow_zero, one_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, wr]

/-- The subsystem of derivatives, after normalization by the first entry, is independent
if the kernel of `D` consists exactly of base-field constants. -/
theorem linearIndependent_deriv_tail {f : Fin (n+1) → F} (hf : LinearIndependent K f)
    (h0 : f 0 = 1) (hconst : ∀ x : F, D x = 0 → ∃ c : K, algebraMap K F c = x) :
    LinearIndependent K (fun j : Fin n ↦ D (f j.succ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hd : D (∑ j : Fin n, c j • f j.succ) = 0 := by simpa using hc
  obtain ⟨k,hk⟩ := hconst _ hd
  have sum : ∑ i : Fin (n+1), Fin.cons (α := fun _ : Fin (n+1) => K) (-k) c i • f i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, h0, neg_smul]
    rw [Algebra.smul_def, mul_one, hk, neg_add_cancel]
  intro j
  exact Fintype.linearIndependent_iff.mp hf _ sum j.succ

/-- Nonvanishing criterion for differential-field Wronskians. The only differential field
hypothesis is that its constants are in the image of the base field. -/
theorem wr_ne_zero_of_linearIndependent
    (hconst : ∀ x : F, D x = 0 → ∃ c : K, algebraMap K F c = x)
    {f : Fin n → F} (hf : LinearIndependent K f) : wr D f ≠ 0 := by
  induction n with
  | zero => simp [wr]
  | succ n ih =>
    have h0 := hf.ne_zero (0 : Fin (n+1))
    let g := (f 0)⁻¹
    let s := fun i : Fin (n+1) => g * f i
    have hs0 : s 0 = 1 := inv_mul_cancel₀ h0
    have hsind : LinearIndependent K s := by
      have hg : Function.Injective (fun x : F => g*x) := mul_right_injective₀ (inv_ne_zero h0)
      exact hf.map' (Algebra.lmul K F g) ((LinearMap.ker_eq_bot).2 hg)
    have mm := ih (linearIndependent_deriv_tail D hsind hs0 hconst)
    have hsne : wr D s ≠ 0 := (wr_one_head D hs0).symm ▸ mm
    change wr D (fun i => g * f i) ≠ 0 at hsne
    rw [wr_scale] at hsne
    exact right_ne_zero_of_mul hsne

end Erdos104.Wronskian
