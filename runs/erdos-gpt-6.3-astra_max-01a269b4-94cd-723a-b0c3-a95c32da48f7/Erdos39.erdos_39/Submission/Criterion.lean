import Submission.Packing

/-!
# An equivalent system of finite difference packings

The scales can be fixed in advance. For necessity, split the increasing enumeration
of a Sidon set by the exact power of two dividing its index. Thus no assumptions
on its growth in short intervals are needed.
-/

namespace Erdos39
open Filter Finset

def blocks (i : ℕ) := 2 ^ (2*i+1)

theorem slots_blocks (n : ℕ) : slots blocks n = 2 ^ (n^2) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    unfold slots at *
    rw [prod_range_succ, ih, blocks, ← pow_add]
    congr 1
    ring

private def idx (n j : ℕ) := 2^n * (2*j+1)

private theorem idx_ne {n m i j : ℕ} (h : n < m) : idx n i ≠ idx m j := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold idx
  rw [show n+1+l = n+(1+l) by omega, pow_add, pow_add, pow_one, mul_assoc (2^n),
    mul_assoc 2]
  intro e
  have := Nat.eq_of_mul_eq_mul_left (show 0 < 2^n by positivity) e
  omega

private noncomputable def cnt (A : Set ℕ) (n : ℕ) := (Set.Icc 1 (2^(n^2)) ∩ A).ncard

private theorem packets {A : Set ℕ} (hi : A.Infinite) (hs : IsSidon A) :
    FinitePacks blocks (fun n ↦ cnt A n / 2^(n+1)) := by
  classical
  let f := Nat.nth (fun a ↦ a ∈ A)
  have fi : Function.Injective f := (Nat.nth_strictMono (p := fun a ↦ a ∈ A) hi).injective
  have fm : ∀ i, f i ∈ A := Nat.nth_mem_of_infinite (p := fun a ↦ a ∈ A) hi
  intro k
  let S := fun n ↦ (range (cnt A n / 2^(n+1))).image (fun i ↦ f (idx n i))
  refine ⟨S, ?_, ?_⟩
  · intro n _
    constructor
    · intro a ha
      obtain ⟨i,h,rfl⟩ := mem_image.mp ha
      have ei : idx n i < cnt A n := by
        have h' := Nat.mul_le_mul_left (2^(n+1)) (Nat.succ_le_of_lt (mem_range.mp h))
        refine lt_of_lt_of_le ?_ (h'.trans (Nat.mul_div_le _ _))
        unfold idx
        rw [pow_succ, mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      apply mem_range.mpr
      apply Nat.nth_lt_of_lt_count
      apply lt_of_lt_of_le ei
      rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
      rintro x ⟨⟨_,hx⟩,ha⟩
      have hpow : 2^(n^2) < slots blocks (n+1) := by
        rw [slots_blocks]
        apply pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
        nlinarith
      exact mem_filter.mpr ⟨mem_range.mpr (hx.trans_lt hpow),ha⟩
    · unfold S
      rw [card_image_of_injective, card_range]
      intro i j h
      have e := Nat.eq_of_mul_eq_mul_left (show 0 < 2^n by positivity) (fi h)
      omega
  · intro n _ m _ a ha b hb c hc d hd e
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    obtain ⟨s,_,rfl⟩ := mem_image.mp hc
    obtain ⟨t,_,rfl⟩ := mem_image.mp hd
    rcases hs _ (fm _) _ (fm _) _ (fm _) _ (fm _) e with h | ⟨h,g⟩
    · exact Or.inl h
    refine Or.inr ⟨?_,h,g⟩
    exact le_antisymm (le_of_not_gt fun l ↦ idx_ne l (fi h).symm)
      (le_of_not_gt fun l ↦ idx_ne l (fi h))

private theorem cost {d : ℝ} (hd : 0 < d) (he : d ≤ 1/2) {n : ℕ} (hn : 2 ≤ n)
    (hx : 40 ≤ d * n) :
    (2:ℝ)^(2*n+2) * ((6^(n+2)*slots blocks (n+2) : ℕ) : ℝ)^(1/2-d) ≤
      ((2^(n^2) : ℕ) : ℝ)^(1/2-d/2) := by
  rw [slots_blocks]
  have ha : (6:ℕ)^(n+2)*2^((n+2)^2) ≤ 2^(3*(n+2)+(n+2)^2) := by
    rw [pow_add 2, pow_mul 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) _)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr ha) (sub_nonneg.mpr he)) (by positivity)) ?_
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  push_cast
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) n)]

/-- Near-square-root growth is equivalent to simultaneous feasibility of these
finite instances, with a single sequence `w` of required cardinalities. -/
theorem criterion :
    (∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ᵉ (ε > (0 : ℝ)), (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop]
        fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ↔
    ∃ w : ℕ → ℕ, FinitePacks blocks w ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((6^(n+2) * slots blocks (n+2) : ℕ) : ℝ) ^ (1 / 2 - δ) ≤ (w n : ℝ) := by
  constructor
  · rintro ⟨A,hi,hs,hg⟩
    refine ⟨_, packets hi hs, ?_⟩
    intro δ hδ
    let d := min δ (1/2)
    have hd : 0 < d := lt_min hδ (by norm_num)
    have he : d ≤ 1/2 := min_le_right _ _
    obtain ⟨C,_,hC⟩ := (hg (d/2) (by positivity)).exists_pos
    obtain ⟨L,hL⟩ := eventually_atTop.mp hC.bound
    obtain ⟨M,hM⟩ := exists_nat_gt (max C (40/d))
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop L, eventually_ge_atTop 2]
      with n hn hl hn2
    have hN : n < 2^(n^2) := (Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_right (by decide) (show n ≤ n^2 by nlinarith))
    have h := hL _ (hl.trans hN.le)
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    change ((2^(n^2) : ℕ) : ℝ)^(1/2-d/2) ≤ C * cnt A n at h
    have hn' := hM.le.trans (Nat.cast_le.mpr hn)
    have hCn : C ≤ (2:ℝ)^n := by
      refine (le_max_left _ _).trans (hn'.trans ?_)
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hx : 40 ≤ d * n := by
      rw [mul_comm]
      exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans hn')
    let U : ℕ := 6^(n+2)*slots blocks (n+2)
    have hU : (1:ℝ) ≤ U := by
      have hu : 0 < U := by unfold U; rw [slots_blocks]; positivity
      exact_mod_cast hu
    refine (Real.rpow_le_rpow_of_exponent_le hU (sub_le_sub_left
      (show d ≤ δ from min_le_left _ _) _)).trans ?_
    let T := (U:ℝ)^(1/2-d)
    have hT : 1 ≤ T := Real.one_le_rpow hU (sub_nonneg.mpr he)
    have hc : (2:ℝ)^(2*n+2)*T ≤ 2^n * (cnt A n : ℝ) :=
      (cost hd he hn2 hx).trans (h.trans (mul_le_mul_of_nonneg_right hCn (by positivity)))
    have hh : (2:ℝ)^(n+1)*(2*T) ≤ cnt A n := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_succ]
      simpa only [show n+(n+1)+1 = 2*n+2 by omega] using hc
    have hu : cnt A n < 2^(n+1)*(cnt A n / 2^(n+1)+1) := by
      rw [mul_add, mul_one]
      have := Nat.mod_add_div (cnt A n) (2^(n+1))
      have := Nat.mod_lt (cnt A n) (show 0 < 2^(n+1) by positivity)
      omega
    have hu' : (cnt A n : ℝ) < 2^(n+1)*((↑(cnt A n / 2^(n+1)) : ℝ)+1) := by
      exact_mod_cast hu
    have hh' := lt_of_mul_lt_mul_left (hh.trans_lt hu') (by positivity)
    change T ≤ _
    linarith
  · rintro ⟨w, hw, hg⟩
    obtain ⟨P,hP⟩ := packing_of_finite (fun i ↦ by unfold blocks; positivity) hw hg
    exact ⟨P.result, P.infinite hP, P.sidon, fun _ h ↦ P.growth hP h⟩

end Erdos39
