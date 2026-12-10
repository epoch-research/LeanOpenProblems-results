import Submission.Proof.HamPartitionPool

/-! # Partition with an arbitrary target factor `b`

This is the `N/b` parameterization of the same finite theorem. The degree
bound is given without real roots: `degree^d ≤ (4*d²)^d * b`.
-/
namespace HamPartition
noncomputable section
variable {I : Type*} {d b : ℕ}

def blocksFor (d b : ℕ) := Nat.clog (2^d) b

private theorem blocks_size (hd : 0 < d) (hb : 0 < b) :
    b ≤ 2^(d*blocksFor d b) ∧ 2^(d*blocksFor d b) ≤ 2^d*b := by
  have hbase : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  rw [pow_mul]
  refine ⟨Nat.le_pow_clog hbase b, ?_⟩
  cases h : blocksFor d b with
  | zero => exact Nat.mul_pos (by positivity) hb
  | succ t =>
    have hlt : t < Nat.clog (2^d) b := by change t < blocksFor d b; omega
    have hpow := Nat.pow_lt_of_lt_clog hlt
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hpow.le

/-- `O_d(b)` sign bins, each of mass at most `N/b`, and a nonzero polynomial
of degree `O_d(b^(1/d))` in the explicit `d`-th-power formulation. -/
theorem finite_pool_factor (P : Finset I) (x : I → V d) (w : I → ℝ) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hd : 0 < d) (hb : 0 < b) : ∃ f : Fin (d*blocksFor d b) → Poly d,
      IsPartition P x w f (2*d^2*(2^blocksFor d b-1)) b ∧
      (wall f).totalDegree^d ≤ (4*d^2)^d*b ∧ 2^(d*blocksFor d b) ≤ 2^d*b := by
  let q := blocksFor d b
  obtain ⟨S⟩ := dyadic_stages (fun i : P => x i) (fun i : P => w i) (fun i => hw _ i.property) q
  have spec := blocks_size hd hb
  have h := S.toPool hw hb spec.1
  refine ⟨S.factor,h,?_,spec.2⟩
  calc
    _ ≤ (2*d^2*2^q)^d := Nat.pow_le_pow_left (h.degree.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))) _
    _ = (2*d^2)^d*2^(d*q) := by rw [mul_pow, Nat.pow_mul']
    _ ≤ (2*d^2)^d*(2^d*b) := Nat.mul_le_mul_left _ spec.2
    _ = (4*d^2)^d*b := by rw [← mul_assoc, ← mul_pow]; ring_nf

end
end HamPartition
