import FormalConjecturesUtil

/-! # Dimension-sensitive trace bounds for wire-state multigraphs

We use log-convexity of the squared Frobenius norms of powers of a symmetric
matrix and of the squared norms of its action on one vector. This requires no
eigenvalue or singular-value machinery and applies to arbitrary real entries.
-/
namespace Erdos713.WireTrace
open Finset Matrix
open scoped Matrix
variable {I J : Type*} [Fintype I] [DecidableEq I]

def halfTrace (A : Matrix I I ℝ) (k : ℕ) : ℝ := ∑ i, ∑ j, ((A^k) i j)^2

def moment (A : Matrix I I ℝ) (u : I → ℝ) (k : ℕ) : ℝ := ∑ i, ((A^k *ᵥ u) i)^2

lemma halfTrace_nonneg (A : Matrix I I ℝ) (k : ℕ) : 0 ≤ halfTrace A k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma halfTrace_zero (A : Matrix I I ℝ) : halfTrace A 0 = Fintype.card I := by
  simp [halfTrace,Matrix.one_apply,ite_pow]

lemma trace_pair {A : Matrix I I ℝ} (sym : A.IsSymm) (k l : ℕ) :
    (A^(k+l)).trace = ∑ i, ∑ j, (A^k) i j * (A^l) i j := by
  rw [pow_add]; simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  rw [(sym.pow l).apply]

lemma halfTrace_eq_trace {A : Matrix I I ℝ} (sym : A.IsSymm) (k : ℕ) :
    halfTrace A k = (A^(2*k)).trace := by simp [two_mul,trace_pair sym,halfTrace,pow_two]

lemma halfTrace_logconvex {A : Matrix I I ℝ} (sym : A.IsSymm) (k : ℕ) :
    halfTrace A (k+1)^2 ≤ halfTrace A k * halfTrace A (k+2) := by
  rw [halfTrace_eq_trace sym (k+1),show 2*(k+1) = k+(k+2) by omega,trace_pair sym]
  simpa only [Fintype.sum_prod_type,halfTrace] using
    sum_mul_sq_le_sq_mul_sq univ (fun x : I×I => (A^k) x.1 x.2) (fun x : I×I => (A^(k+2)) x.1 x.2)

private lemma upper_seq (t : ℕ → ℝ) (nonneg : ∀ k, 0 ≤ t k)
    (lc : ∀ k, t (k+1)^2 ≤ t k * t (k+2)) {B : ℝ} (hB : 0 ≤ B) (k : ℕ)
    (last : t (k+1) ≤ B * t k) : t (k+1) ≤ t 0 * B^(k+1) := by
  induction k with
  | zero => simpa [mul_comm] using last
  | succ k ih =>
    have hprev : t (k+1) ≤ B * t k := by
      by_contra! h
      have hy : 0 < t (k+1) := (mul_nonneg hB (nonneg k)).trans_lt h
      have := mul_le_mul_of_nonneg_left last (nonneg k)
      nlinarith [lc k, mul_lt_mul_of_pos_right h hy]
    have hstep := mul_le_mul_of_nonneg_left (ih hprev) hB
    exact last.trans (hstep.trans_eq (by ring))

/-- No clean walk implies a bounded adjacent trace ratio. This lemma makes the
cost of that bound at most the *first power* of the state count `card I`. -/
theorem ratio_of_last {A : Matrix I I ℝ} (sym : A.IsSymm) {B : ℝ} (hB : 0 ≤ B)
    (k : ℕ) (last : halfTrace A (k+1) ≤ B * halfTrace A k) :
    halfTrace A (k+1) ≤ Fintype.card I * B^(k+1) := by
  simpa only [halfTrace_zero] using upper_seq (halfTrace A) (halfTrace_nonneg A)
    (halfTrace_logconvex sym) hB k last

omit [DecidableEq I] in
private lemma dot_move {A : Matrix I I ℝ} (sym : A.IsSymm) (x y : I → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec,← mulVec_transpose,sym.eq]

lemma moment_logconvex {A : Matrix I I ℝ} (sym : A.IsSymm) (u : I → ℝ) (k : ℕ) :
    moment A u (k+1)^2 ≤ moment A u k * moment A u (k+2) := by
  have idOT : moment A u (k+1) = (A^k *ᵥ u) ⬝ᵥ (A^(k+2) *ᵥ u) := by
    simp only [moment,pow_two]
    change ((A^(k+1) *ᵥ u) ⬝ᵥ (A^(k+1) *ᵥ u)) = _
    rw [pow_succ' A k,← mulVec_mulVec,dot_move sym,mulVec_mulVec,mulVec_mulVec,mul_assoc,← pow_succ',← pow_succ']
  rw [idOT]
  exact sum_mul_sq_le_sq_mul_sq univ (A^k *ᵥ u) (A^(k+2) *ᵥ u)

lemma moment_le {A : Matrix I I ℝ} (u : I → ℝ) (k : ℕ) :
    moment A u k ≤ halfTrace A k * moment A u 0 := by
  simp only [moment,pow_zero,one_mulVec,halfTrace,sum_mul]
  apply sum_le_sum; intro i _; rw [← sum_mul]; exact sum_mul_sq_le_sq_mul_sq univ ((A^k) i) u

private lemma lower_seq (t : ℕ → ℝ) (hn : ∀ k, 0 ≤ t k) (h0 : 0 < t 0)
    (lc : ∀ k, t (k+1)^2 ≤ t k * t (k+2)) {B : ℝ} (hB : 0 ≤ B)
    (first : B * t 0 ≤ t 1) (k : ℕ) : t 0 * B^k ≤ t k := by
  by_cases hb : B = 0
  · subst B; cases k <;> simp [hn]
  have hb' := lt_of_le_of_ne hB (Ne.symm hb)
  have bound (j : ℕ) : 0 < t j ∧ B * t j ≤ t (j+1) := by
    induction j with
    | zero => exact ⟨h0,first⟩
    | succ j ih =>
      refine ⟨(mul_pos hb' ih.1).trans_le ih.2,?_⟩
      by_contra! h
      nlinarith [lc j,mul_lt_mul_of_pos_left h ih.1,mul_le_mul_of_nonneg_right ih.2 (hn (j+1))]
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = B * (t 0 * B^k) := by ring
      _ ≤ B * t k := mul_le_mul_of_nonneg_left ih hB
      _ ≤ _ := (bound k).2

/-- A Rayleigh-quotient lower bound without taking square roots. -/
theorem halfTrace_ge_of_moment {A : Matrix I I ℝ} (sym : A.IsSymm) (u : I → ℝ)
    (h0 : 0 < moment A u 0) {r : ℝ} (hr : 0 ≤ r) (h1 : r * moment A u 0 ≤ moment A u 1)
    (k : ℕ) : r^k ≤ halfTrace A k := by
  have hl := lower_seq (moment A u) (fun j => sum_nonneg (fun i _ => sq_nonneg _)) h0
    (moment_logconvex sym u) hr h1 k
  have ht := hl.trans (moment_le u k)
  rw [mul_comm (halfTrace A k) _] at ht
  exact (mul_le_mul_iff_right₀ h0).mp ht

section Bip
variable [Fintype J] [DecidableEq J]

def bipAdj (X : Matrix I J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ := Matrix.fromBlocks 0 X Xᵀ 0

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem bip_symm (X : Matrix I J ℝ) : (bipAdj X).IsSymm := by
  change _ᵀ = _; simp [bipAdj,fromBlocks_transpose]

/-- Lower bound using the rectangular average: `E²/(L R)`, not
`4E²/(L+R)²`. Parallel edges or zero degree states are allowed. -/
theorem bip_lower_div [Nonempty I] [Nonempty J] (X : Matrix I J ℝ) (k : ℕ) :
    ((∑ i, ∑ j, X i j)^2 / ((Fintype.card I:ℝ) * (Fintype.card J:ℝ)))^k ≤ halfTrace (bipAdj X) k := by
  let u : I ⊕ J → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have h₀ : moment (bipAdj X) u 0 = Fintype.card I := by simp [moment,u,Fintype.sum_sum_type]
  have hv (p : I⊕J) : (bipAdj X *ᵥ u) p = p.elim (fun _ => 0) (fun j => ∑ i, X i j) := by
    rcases p with i|j <;> simp [bipAdj,u,mulVec,dotProduct,Fintype.sum_sum_type]
  have h₁ : moment (bipAdj X) u 1 = ∑ j, (∑ i, X i j)^2 := by
    simp [moment,hv,Fintype.sum_sum_type]
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  apply halfTrace_ge_of_moment (bip_symm X) u (h₀ ▸ hI) (by positivity) _ k
  rw [h₀,h₁,Finset.sum_comm (f := fun i j => X i j)]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ)) (fun j => ∑ i, X i j)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs
  field_simp [ne_of_gt hI,ne_of_gt hJ]
  nlinarith [hcs]

theorem bip_lower [Nonempty I] [Nonempty J] (X : Matrix I J ℝ) (k : ℕ) :
    (∑ i, ∑ j, X i j)^(2*k) ≤ ((Fintype.card I:ℝ) * (Fintype.card J:ℝ))^k * halfTrace (bipAdj X) k := by
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := bip_lower_div X k
  rw [div_pow,div_le_iff₀ (by positivity),← pow_mul,mul_comm (halfTrace _ _)] at h
  exact h

end Bip
end Erdos713.WireTrace
