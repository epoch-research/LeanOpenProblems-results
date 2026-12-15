import FormalConjecturesUtil

/-!
# Polynomial matrices for counting projections

On a family of algebraic fibres parametrized by `t`, represent multiplication by a
function using a matrix of polynomials in `t`. Evaluating on a basis above a single
parameter proves that the determinant is nonzero. This bounds the number of parameters
where the function vanishes at some point of the fibre.
-/

namespace Erdos478
noncomputable section
open Finset Polynomial Matrix

variable {K : Type*} [Field K]

/-- A univariate polynomial function of bounded degree. -/
def Deg (f : K → K) (n : ℕ) : Prop :=
  ∃ P : Polynomial K, P.natDegree ≤ n ∧ ∀ t, P.eval t = f t

namespace Deg
variable {f g : K → K} {m n : ℕ}

lemma mono (hf : Deg f n) (h : n ≤ m) : Deg f m := by
  obtain ⟨p, hp, e⟩ := hf
  exact ⟨p, hp.trans h, e⟩

lemma const (c : K) : Deg (fun _ : K => c) 0 :=
  ⟨C c, by simp, by simp⟩

lemma power (K : Type*) [Field K] (n : ℕ) : Deg (fun t : K => t^n) n :=
  ⟨X^n, by simp, by simp⟩

lemma add (hf : Deg f n) (hg : Deg g n) : Deg (fun t => f t + g t) n := by
  obtain ⟨p, hp, e⟩ := hf
  obtain ⟨q, hq, e'⟩ := hg
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), by simp [e, e']⟩

lemma sub (hf : Deg f n) (hg : Deg g n) : Deg (fun t => f t - g t) n := by
  obtain ⟨p, hp, e⟩ := hf
  obtain ⟨q, hq, e'⟩ := hg
  exact ⟨p - q, (natDegree_sub_le _ _).trans (max_le hp hq), by simp [e, e']⟩

lemma mul (hf : Deg f m) (hg : Deg g n) : Deg (fun t => f t * g t) (m + n) := by
  obtain ⟨p, hp, e⟩ := hf
  obtain ⟨q, hq, e'⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), by simp [e, e']⟩

lemma sum {ι : Type*} (s : Finset ι) (F : ι → K → K) (h : ∀ i, Deg (F i) n) :
    Deg (fun t => ∑ i ∈ s, F i t) n := by
  unfold Deg at h
  choose P hp he using h
  exact ⟨∑ i ∈ s, P i, natDegree_sum_le_of_forall_le s P fun i _ => hp i,
    by simp [eval_finsetSum, he]⟩

lemma prod {ι : Type*} (s : Finset ι) (F : ι → K → K) (h : ∀ i, Deg (F i) n) :
    Deg (fun t => ∏ i ∈ s, F i t) (#s * n) := by
  unfold Deg at h
  choose P hp he using h
  refine ⟨∏ i ∈ s, P i, (natDegree_prod_le s P).trans ?_, by simp [eval_prod, he]⟩
  simpa using Finset.sum_le_sum (s := s) (fun i _ => hp i)

lemma det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : K → Matrix ι ι K}
    (h : ∀ i j, Deg (fun t => M t i j) n) :
    Deg (fun t => (M t).det) (Fintype.card ι * n) := by
  unfold Deg at h
  choose P hp he using h
  let A : Matrix ι ι K[X] := Matrix.of P
  refine ⟨A.det, ?_, ?_⟩
  · rw [det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    have hex : (∏ i, A (σ i) i).natDegree ≤ Fintype.card ι * n := by
      refine (natDegree_prod_le _ _).trans ?_
      simpa [A] using Finset.sum_le_sum (s := univ) (fun i _ => hp (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs, hex]
  · intro t
    change (evalRingHom t) A.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact he i j t

lemma zero_set (hf : Deg f n) (hn : f 0 ≠ 0) :
    ∃ S : Finset K, #S ≤ n ∧ ∀ t, f t = 0 → t ∈ S := by
  classical
  obtain ⟨p, hp, e⟩ := hf
  have hp' : p ≠ 0 := by rintro rfl; exact hn (by rw [← e]; simp)
  refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hp), ?_⟩
  intro t ht
  rw [Multiset.mem_toFinset, mem_roots hp']
  exact (e _).trans ht

end Deg

variable {α ι : Type*} [Fintype ι]

/-- On a point `(t,x)` with `R t x`, we use the right eigenvector `e t x` for
multiplication by `f t x`. The entries of the matrix have degree at most `n` in `t`. -/
def Act (R : K → α → Prop) (e : K → α → ι → K) (f : K → α → K) (n : ℕ) : Prop :=
  ∃ M : K → Matrix ι ι K, (∀ i j, Deg (fun t => M t i j) n) ∧
    ∀ t x, R t x → (M t) *ᵥ e t x = f t x • e t x

namespace Act
variable {R : K → α → Prop} {e : K → α → ι → K} {f g : K → α → K} {m n : ℕ}

lemma mono (hf : Act R e f n) (h : n ≤ m) : Act R e f m := by
  obtain ⟨M, hM, hm⟩ := hf
  exact ⟨M, fun i j => (hM i j).mono h, hm⟩

lemma congr (hf : Act R e f n) (h : ∀ t x, R t x → f t x = g t x) : Act R e g n := by
  obtain ⟨M, hM, hm⟩ := hf
  exact ⟨M, hM, fun t x hx => by rw [hm t x hx, h t x hx]⟩

variable [DecidableEq ι]

lemma scalar {a : K → K} (ha : Deg a n) : Act R e (fun t _ => a t) n := by
  refine ⟨fun t => a t • (1 : Matrix ι ι K), ?_, fun t x _ => by
    simp only [smul_mulVec, one_mulVec]⟩
  intro i j
  simpa only [Matrix.smul_apply, smul_eq_mul, Nat.add_zero] using
    ha.mul (Deg.const ((1 : Matrix ι ι K) i j))

lemma const (a : K) : Act R e (fun _ _ => a) 0 := scalar (Deg.const a)

lemma power (m : ℕ) : Act R e (fun t _ => t^m) m := scalar (Deg.power K m)

omit [DecidableEq ι] in
lemma add (hf : Act R e f n) (hg : Act R e g n) : Act R e (fun t x => f t x + g t x) n := by
  obtain ⟨M, hM, hm⟩ := hf
  obtain ⟨N, hN, hn⟩ := hg
  exact ⟨fun t => M t + N t, fun i j => (hM i j).add (hN i j), fun t x hx => by
    rw [Matrix.add_mulVec, hm t x hx, hn t x hx, add_smul]⟩

omit [DecidableEq ι] in
lemma sub (hf : Act R e f n) (hg : Act R e g n) : Act R e (fun t x => f t x - g t x) n := by
  obtain ⟨M, hM, hm⟩ := hf
  obtain ⟨N, hN, hn⟩ := hg
  exact ⟨fun t => M t - N t, fun i j => (hM i j).sub (hN i j), fun t x hx => by
    rw [Matrix.sub_mulVec, hm t x hx, hn t x hx, sub_smul]⟩

omit [DecidableEq ι] in
lemma mul (hf : Act R e f m) (hg : Act R e g n) :
    Act R e (fun t x => f t x * g t x) (m + n) := by
  obtain ⟨M, hM, hm⟩ := hf
  obtain ⟨N, hN, hn⟩ := hg
  refine ⟨fun t => M t * N t, ?_, ?_⟩
  · intro i j
    exact Deg.sum univ (fun k t => M t i k * N t k j) fun k => (hM i k).mul (hN k j)
  · intro t x hx
    rw [← mulVec_mulVec, hn t x hx, Matrix.mulVec_smul, hm t x hx, smul_smul, mul_comm (g t x)]

lemma mul_const (hf : Act R e f n) (c : K) : Act R e (fun t x => f t x * c) n := by
  simpa using hf.mul (const c)

lemma const_mul (c : K) (hf : Act R e f n) : Act R e (fun t x => c * f t x) n := by
  simpa using (const c).mul hf

lemma pow (hf : Act R e f n) (m : ℕ) : Act R e (fun t x => f t x ^ m) (m * n) := by
  induction m with
  | zero => simpa using (const (R := R) (e := e) 1)
  | succ m ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul hf

/-- Use a basis above `0` to certify a finite exceptional set. -/
lemma zero_set (hf : Act R e f n) (x₀ : ι → α) (hr : ∀ i, R 0 (x₀ i))
    (hb : (Matrix.of fun i j => e 0 (x₀ j) i).det ≠ 0)
    (hn : ∀ i, f 0 (x₀ i) ≠ 0) :
    ∃ S : Finset K, #S ≤ Fintype.card ι * n ∧
      ∀ t x, R t x → e t x ≠ 0 → f t x = 0 → t ∈ S := by
  obtain ⟨M, hM, hm⟩ := hf
  let B := Matrix.of fun i j => e 0 (x₀ j) i
  have hm0 : M 0 * B = B * diagonal (fun i => f 0 (x₀ i)) := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (hm 0 (x₀ j) (hr j)) i
  have hdet := congrArg Matrix.det hm0
  rw [det_mul, det_mul, det_diagonal] at hdet
  have hz : (M 0).det ≠ 0 := fun h => by
    rw [h, zero_mul] at hdet
    exact (mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => hn i)) hdet.symm
  obtain ⟨S, hS, hs⟩ := (Deg.det hM).zero_set hz
  refine ⟨S, hS, ?_⟩
  intro t x hx he hf
  apply hs
  by_contra h
  exact he ((mulVec_injective_iff_isUnit.mpr ((M t).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr h))) (by rw [mulVec_zero, hm t x hx, hf, zero_smul]))

end Act
end
end Erdos478
