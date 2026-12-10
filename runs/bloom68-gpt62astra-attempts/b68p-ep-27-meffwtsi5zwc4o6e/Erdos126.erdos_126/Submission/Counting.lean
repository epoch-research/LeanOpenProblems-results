import Submission.LocalIdentity
import Submission.Positivity
import Submission.Mass
import Submission.Height

/-!
# Counting by quadratic forms

For an anchor `a` and a prime `p`, use the set of points where the `p`-block
of the kernel at `a` is negative. Its energy in that block is bounded above by
its energy in the full kernel (all blocks are positive semidefinite). But the
full kernel has nonpositive off-diagonal entries. This controls the total
negative part in terms of the diagonal bound and the size of the set.
-/

namespace Erdos126

private noncomputable def energy (H p : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ x ∈ I, ∑ y ∈ I, block H p x y

/-- Give the anchor weight `r` and each point of `I` weight one. -/
private theorem anchor_energy (H p a : ℕ) (hp : p.Prime) (I : Finset ℕ) (ha : a ∉ I) (r : ℝ) :
    2 * r * (∑ b ∈ I, -block H p a b) ≤ energy H p I + r^2 * block H p a a := by
  let w (x : ℕ) : ℝ := if x = a then r else 1
  have hw0 : w a = r := by simp [w]
  have hw (x : ℕ) (hx : x ∈ I) : w x = 1 := if_neg (fun (h : x = a) => ha (h ▸ hx))
  have hq := block_nonneg H p hp (insert a I) w
  simp only [Finset.sum_insert ha, Finset.sum_add_distrib, hw0] at hq
  have h₁ : ∑ x ∈ I, r * w x * block H p a x = r * ∑ x ∈ I, block H p a x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hw x hx, mul_one]
  have h₂ : ∑ x ∈ I, w x * r * block H p x a = r * ∑ x ∈ I, block H p a x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hw x hx, one_mul, block_comm H p x a]
  have h₃ : ∑ x ∈ I, ∑ y ∈ I, w x * w y * block H p x y = energy H p I := by
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
      rw [hw x hx, hw y hy, one_mul, one_mul]
  rw [h₁, h₂, h₃] at hq
  rw [Finset.sum_neg_distrib]
  linarith only [hq]

/-- The energy in an individual block is bounded by the sum of the diagonals of
all blocks if the full kernel is nonpositive off the diagonal. -/
private theorem energy_le {H : ℕ} (hH : 0 < H) (S I : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hoff : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∑ p ∈ S, block H p x y ≤ 0)
    {p : ℕ} (hp : p ∈ S) :
    energy H p I ≤ I.card * S.card * Real.log (2 * (H : ℝ)) := by
  let U := Real.log (2 * (H : ℝ))
  have en (q : ℕ) (hq : q ∈ S) : 0 ≤ energy H q I := by
    simpa only [energy, one_mul] using (block_nonneg H q (hS q hq) I (fun _ => 1))
  have diag (x : ℕ) : ∑ q ∈ S, block H q x x ≤ S.card * U := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) fun q hq => block_diag_le hH (hS q hq) x)
  calc
    energy H p I ≤ ∑ q ∈ S, energy H q I := Finset.single_le_sum en hp
    _ = ∑ x ∈ I, ∑ y ∈ I, ∑ q ∈ S, block H q x y := by
      unfold energy
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, if x = y then S.card * U else 0 := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      split_ifs with h
      · subst y; exact diag x
      · exact hoff x hx y hy h
    _ = _ := by
      simp [Finset.sum_ite_eq, U, mul_assoc]

/-- Far pairs have negative mass comparable to the single-block diagonal bound. -/
private theorem far_mass {H a b : ℕ} (hH : 16 ≤ H) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hle : height a b ≤ H) (hfar : H ≤ (height a b)^2)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (hsmooth : (a+b).primeFactors ⊆ S) :
    Real.log (2 * (H : ℝ)) ≤ 5 * ∑ p ∈ S, max 0 (-block H p a b) := by
  have hpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have h₁ : Real.log ((2 : ℝ)^4) ≤ Real.log H := Real.log_le_log (by norm_num) (by
    norm_num; exact_mod_cast hH)
  have h₂ : Real.log H ≤ Real.log ((height a b : ℝ)^2) :=
    Real.log_le_log hpos (by exact_mod_cast hfar)
  rw [Real.log_pow] at h₁ h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have hk : (∑ p ∈ S, max 0 (-block H p a b)) = ∑ p ∈ S, max 0 (-delta p a b) := by
    exact Finset.sum_congr rfl fun p hp => by rw [block_eq_delta (hS p hp) ha hb hab hle]
  rw [hk, Real.log_mul (by norm_num) hpos.ne']
  linarith only [h₁, h₂, delta_neg_lower ha hb hab hS hsmooth]

/-- Bound the size of a set of far neighbors by summing a quadratic-form
estimate over the primes. -/
private theorem far_card_le {H a : ℕ} (hH : 0 < H) (B S : Finset ℕ) (ha : a ∉ B)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hoff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∑ p ∈ S, block H p x y ≤ 0)
    (hfar : ∀ b ∈ B, Real.log (2 * (H : ℝ)) ≤ 5 * ∑ p ∈ S, max 0 (-block H p a b)) :
    B.card ≤ 25 * S.card^3 := by
  classical
  let U := Real.log (2 * (H : ℝ))
  have hU : 0 < U := Real.log_pos (by exact_mod_cast (show 1 < 2*H by omega))
  let I (p : ℕ) := B.filter (fun b => block H p a b < 0)
  have hI (p : ℕ) : I p ⊆ B := Finset.filter_subset _ _
  -- Only keep neighbors with a negative contribution at this prime.
  have part (p : ℕ) : ∑ b ∈ I p, -block H p a b = ∑ b ∈ B, max 0 (-block H p a b) := by
    simp only [I, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with h
    · exact (max_eq_right (by linarith only [h])).symm
    · exact (max_eq_left (by linarith only [h])).symm
  have per (r : ℝ) (p : ℕ) (hp : p ∈ S) : 2*r*(∑ b ∈ B, max 0 (-block H p a b)) ≤
      ((B.card : ℝ) * S.card + r^2) * U := by
    have h₁ := anchor_energy H p a (hS p hp) (I p) (fun h => ha (hI p h)) r
    rw [part] at h₁
    have h₂ := energy_le hH S (I p) hS (fun x hx y hy => hoff x (hI p hx) y (hI p hy)) hp
    have hcard : ((I p).card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card (hI p)
    have h₃ : (I p).card * (S.card : ℝ) * U ≤ B.card * (S.card : ℝ) * U := by
      gcongr
    have h₄ : r^2 * block H p a a ≤ r^2 * U :=
      mul_le_mul_of_nonneg_left (block_diag_le hH (hS p hp) a) (sq_nonneg r)
    exact h₁.trans <| (add_le_add (h₂.trans h₃) h₄).trans_eq (add_mul _ _ _).symm
  have hmass : (B.card : ℝ) * U ≤ 5 * ∑ p ∈ S, ∑ b ∈ B, max 0 (-block H p a b) := by
    calc
      _ = ∑ _b ∈ B, U := by simp
      _ ≤ ∑ b ∈ B, 5 * ∑ p ∈ S, max 0 (-block H p a b) := Finset.sum_le_sum hfar
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have total (r : ℝ) (hr : 0 ≤ r) : 2*r*B.card ≤ 5*S.card*((B.card : ℝ)*S.card+r^2) := by
    have hsum := Finset.sum_le_sum (s := S) (per r)
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    apply le_of_mul_le_mul_right (a := U) _ hU
    nlinarith only [mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2*r by positivity), hsum]
  by_cases hz : S.card = 0
  · have hz' := total 1 zero_le_one
    rw [hz] at hz' ⊢
    norm_num at hz' ⊢
    apply Finset.card_eq_zero.mp
    exact_mod_cast (show (B.card : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) B.card])
  · have hpos : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have ht := total (5*(S.card : ℝ)^2) (by positivity)
    have hbound : (B.card : ℝ) ≤ 25*(S.card : ℝ)^3 := by
      apply le_of_mul_le_mul_right (a := 5*(S.card : ℝ)^2) _ (by positivity)
      nlinarith only [ht]
    exact_mod_cast hbound

/-- A uniform cubic bound for a large set of positive integers whose
restricted pair sums are supported on a given set of primes. -/
theorem card_le_of_smooth (T S : Finset ℕ) (hpos : ∀ x ∈ T, 0 < x) (hc : 256 < T.card)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hsmooth : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x+y).primeFactors ⊆ S) :
    T.card ≤ 50 * S.card^3 := by
  obtain ⟨H, a, B, h16, ha, hBT, hcard, hH, hB⟩ := large_height_anchor T hpos hc
  have hnot : a ∉ B := fun hb => (hB a hb).1 rfl
  have hoff (x : ℕ) (hx : x ∈ B) (y : ℕ) (hy : y ∈ B) (hxy : x ≠ y) :
      ∑ p ∈ S, block H p x y ≤ 0 := by
    have hx' := hBT hx
    have hy' := hBT hy
    calc
      _ = ∑ p ∈ S, delta p x y := Finset.sum_congr rfl fun p hp =>
        block_eq_delta (hS p hp) (hpos x hx') (hpos y hy') hxy (hH x hx' y hy')
      _ ≤ 0 := delta_sum_nonpos (hpos x hx') (hpos y hy') hxy hS (hsmooth x hx' y hy' hxy)
  have hbound := far_card_le (show 0 < H by omega) B S hnot hS hoff fun b hb =>
    far_mass h16 (hpos a ha) (hpos b (hBT hb)) (hB b hb).1 (hH a ha b (hBT hb)) (hB b hb).2
      hS (hsmooth a ha b (hBT hb) (hB b hb).1)
  omega

end Erdos126
