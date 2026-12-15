import Submission.Blend

/-! Bounds, smoothness and reciprocal mass of the full block family. -/
namespace E821.Blocks
open Finset Real
variable {a : Frame} {b : Blocks a} {r N M : ℕ}

private lemma chain_bounds {i d : ℕ} (hi : i ≤ b.m) (hd : d ∈ chain b.W i) :
    (∏ j ∈ range i, b.L j) ≤ d ∧ d ≤ ∏ j ∈ range i, b.B j := by
  induction i generalizing d with
  | zero =>
    simp [chain] at hd
    simp [hd]
  | succ i ih =>
    obtain ⟨x, hx, p, hp, rfl⟩ := mem_blend hd
    obtain ⟨hl, hu⟩ := ih (Nat.le_of_succ_le hi) hx
    rw [prod_range_succ, prod_range_succ]
    exact ⟨Nat.mul_le_mul hl (b.lo i hi p hp), Nat.mul_le_mul hu (b.hi i hi p hp)⟩

theorem Ready.stock (hr : b.Ready r) : a.Stock b.family := by
  refine ⟨fun _ hd => b.chain_large le_rfl hd, ?_⟩
  intro d hd
  exact (Nat.mul_le_mul_right _ (chain_bounds (b := b) le_rfl hd).2).trans hr.room

theorem Ready.smooth (hr : b.Ready r) (hr' : 1 ≤ r) : a.Smooth b.family r := by
  rintro d hd u hu hx ⟨v, rfl⟩ q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  rcases hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with h | h
  · obtain ⟨j, hj, hq'⟩ := b.chain_factor le_rfl hd hp h
    exact (Nat.pow_le_pow_left (b.hi j hj q hq') r).trans (hr.small j hj)
  · have hlow : a.X^(r-1) ≤ d^r :=
      hr.size.trans (Nat.pow_le_pow_left (chain_bounds (b := b) le_rfl hd).1 r)
    refine (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hu) h) r).trans ?_
    apply Nat.le_of_mul_le_mul_left _ (pow_pos a.xpos (r-1))
    calc
      a.X^(r-1)*v^r ≤ d^r*v^r := Nat.mul_le_mul_right _ hlow
      _ = (d*v)^r := (mul_pow _ _ _).symm
      _ ≤ a.X^r := Nat.pow_le_pow_left hx r
      _ = a.X^(r-1)*a.X := by rw [← pow_succ, Nat.sub_add_cancel hr']

private lemma chain_harm {i : ℕ} (hi : i ≤ b.m) :
    E821.harm (chain b.W i) = ∏ j ∈ range i, E821.harm (b.W j) := by
  induction i with
  | zero => simp [chain, E821.harm]
  | succ i ih =>
    rw [prod_range_succ, ← ih (Nat.le_of_succ_le hi)]
    unfold E821.harm
    rw [b.chain_sum hi]
    simp only [Nat.cast_mul, mul_inv, ← mul_sum, ← sum_mul]

theorem Ready.harm (hr : b.Ready r) : 1/(a.K:ℝ) ≤ E821.harm b.family :=
  hr.mass.trans_eq (chain_harm (b := b) le_rfl).symm

theorem Ready.start (hr : b.Ready r) (h : a.Tile N M) (hm : N ≤ M) :
    b.Scan N b.m {1} {1} := by
  have hf : b.Fresh b.m {1} := by
    refine ⟨by simp [a.large_one], ?_⟩
    simp only [mem_singleton, forall_eq]
    exact fun j hj p hp => (b.prime j hj p hp).not_dvd_one
  refine ⟨le_rfl, hf, hf, ?_, ?_, ?_⟩ <;> simp only [mem_singleton, forall_eq, one_mul]
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (pow_pos a.kpos 10000))
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      N^2 = N*N := sq N
      _ ≤ N*M := Nat.mul_le_mul_left _ hm
      _ ≤ a.X := h.hi
      _ ≤ _ := hr.big
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      2*a.K^2000 ≤ a.K*a.K^2000 := Nat.mul_le_mul_right _ (le_trans (by decide) a.kbig)
      _ ≤ a.K^200000 := by rw [← pow_succ']; exact pow_le_pow_right₀ a.kpos (by decide)
      _ ≤ 2*N := a.kU.trans h.u
  · exact hr.stock.room

end E821.Blocks
