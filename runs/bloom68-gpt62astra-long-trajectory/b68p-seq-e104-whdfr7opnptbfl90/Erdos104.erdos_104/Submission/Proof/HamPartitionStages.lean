import Submission.Proof.HamPartitionSigns
import Submission.Proof.HamPartitionPoly

/-! # Simultaneous sign-bin refinement

At stage `n`, the measures are exactly the masked weights of *all* `2^n`
bins. Thus one polynomial halves every bin at once, with no integer rounding
loss. A block of `d` stages starting at stage `d*t` uses side length `2^(t+1)`
for its monomial box. Summing the block costs gives a geometric series.
-/
namespace HamPartition
noncomputable section
open MvPolynomial
open scoped Classical
variable {I : Type*} [Fintype I] {d n D : ℕ}

def masked (x : I → V d) (w : I → ℝ) (f : Fin n → Poly d) (b : Bin n) (i : I) : ℝ :=
  if x i ∈ leaf f b then w i else 0

def binMass (x : I → V d) (w : I → ℝ) (f : Fin n → Poly d) (b : Bin n) : ℝ := ∑ i, masked x w f b i

theorem binMass_cons (x : I → V d) (w : I → ℝ) (f : Fin n → Poly d) (p : Poly d) (b : Bin (n+1)) :
    binMass x w (Fin.cons p f) b = ∑ i, if OpenSign (b 0) (eval (x i) p) then masked x w f (Fin.tail b) i else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : OpenSign (b 0) (eval (x i) p) <;> simp [masked, leaf_cons, h]

structure Stage (x : I → V d) (w : I → ℝ) (n D : ℕ) where
  factor : Fin n → Poly d
  nz : ∀ j, factor j ≠ 0
  deg : (∑ j, (factor j).totalDegree) ≤ D
  cap : ∀ b, (2:ℝ)^n * binMass x w factor b ≤ ∑ i, w i

private def initial (x : I → V d) (w : I → ℝ) : Stage x w 0 0 where
  factor := Fin.elim0
  nz j := j.elim0
  deg := by simp
  cap b := by simp [binMass, masked, leaf]

/-- Inductive step: no assumption that any bin is occupied. -/
theorem Stage.next {x : I → V d} {w : I → ℝ} (S : Stage x w n D) (hw : ∀ i, 0 ≤ w i)
    (k : ℕ) (hk : 2^n < k^d) : Nonempty (Stage x w (n+1) (D + d*k)) := by
  obtain ⟨p,hp,hd,hb⟩ := box_bisection x (masked x w S.factor)
    (fun b i => by simp only [masked]; split <;> simp [hw i]) (k := k) (by simpa [Bin] using hk)
  refine ⟨Fin.cons p S.factor, Fin.cases hp S.nz, ?_, ?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hd' := hd.trans (Nat.mul_le_mul_left d (Nat.sub_le k 1))
    have := S.deg
    omega
  · intro b
    rw [binMass_cons]
    have hhalf : 2 * (∑ i, if OpenSign (b 0) (eval (x i) p) then masked x w S.factor (Fin.tail b) i else 0)
        ≤ binMass x w S.factor (Fin.tail b) := by
      cases he : b 0
      · exact (hb (Fin.tail b)).2
      · exact (hb (Fin.tail b)).1
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hhalf (by positivity)).trans (S.cap _)

private theorem block {x : I → V d} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (t : ℕ)
    (start : Nonempty (Stage x w (d*t) D)) (i : ℕ) (hi : i ≤ d) :
    Nonempty (Stage x w (d*t+i) (D + i*(d*2^(t+1)))) := by
  induction i with
  | zero => simpa using start
  | succ i ih =>
    have hdim : 2^(d*t+i) < (2^(t+1))^d := by
      rw [← pow_mul]
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      rw [Nat.add_mul, Nat.mul_comm t d, one_mul]; omega
    obtain ⟨S⟩ := ih (by omega)
    simpa [Nat.succ_mul, Nat.add_assoc] using S.next hw (2^(t+1)) hdim

/-- Exact stage count and a closed-form bound on the sum of factor degrees. -/
theorem dyadic_stages (x : I → V d) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℕ) :
    Nonempty (Stage x w (d*q) (2*d^2*(2^q-1))) := by
  induction q with
  | zero => simpa using (show Nonempty (Stage x w 0 0) from ⟨initial ..⟩)
  | succ q ih =>
    have h : 2^(q+1)-1 = (2^q-1) + 2^q := by
      have hp : 0 < 2^q := by positivity
      rw [pow_succ]; omega
    have budget : 2*d^2*(2^q-1) + d*(d*2^(q+1)) = 2*d^2*(2^(q+1)-1) := by rw [h, pow_succ]; ring
    rw [Nat.mul_succ, ← budget]
    exact block hw q ih d le_rfl

def steps (d r : ℕ) := d * Nat.clog 2 r

theorem dyadic_lt_twice {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r < 2 * r := by
  cases h : Nat.clog 2 r with
  | zero => simp; omega
  | succ t =>
    have hp : 2^t < r := Nat.pow_lt_of_lt_clog (b := 2) (by omega)
    rw [pow_succ]; omega

theorem steps_spec (d r : ℕ) (hr : 0 < r) : r^d ≤ 2^steps d r ∧ 2^steps d r ≤ (2*r)^d := by
  rw [steps, Nat.mul_comm, pow_mul]
  exact ⟨Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _,
    Nat.pow_le_pow_left (dyadic_lt_twice hr).le _⟩

theorem stages (x : I → V d) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {r : ℕ} (hr : 0 < r) :
    Nonempty (Stage x w (steps d r) (4*d^2*r)) := by
  obtain ⟨S⟩ := dyadic_stages x w hw (Nat.clog 2 r)
  refine ⟨S.factor, S.nz, S.deg.trans ?_, S.cap⟩
  calc
    _ ≤ 2*d^2*(2*r) := Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (dyadic_lt_twice hr).le)
    _ = _ := by ring

end
end HamPartition
