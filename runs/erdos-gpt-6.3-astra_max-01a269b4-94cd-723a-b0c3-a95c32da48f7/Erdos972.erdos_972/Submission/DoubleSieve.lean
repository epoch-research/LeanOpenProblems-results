import Submission.SieveBlocks

/-!
# An upper sieve allowing two forbidden residues per prime

Only primes at least five are used here. As in the single-residue version,
the estimate depends polynomially on the sifting limit.
-/

noncomputable section
namespace Erdos972.Sieve
open Finset

variable {s t : Finset ℕ} {x : Vec} {z : ℕ}

private lemma big_block_lower (hu : ∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) (1/2))
    (h : ∑ i ∈ s, x i ≤ 8) : (1/2 : ℝ)^32 ≤ sift s x := by
  let y : Vec := fun p => x p * (1/16)
  have hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    obtain ⟨hl,hr⟩ := hu i hi
    exact ⟨by unfold y; positivity, by unfold y; linarith⟩
  have h' : (1/2 : ℝ) ≤ 1 - ∑ i ∈ s, y i := by
    dsimp [y]
    rw [← sum_mul]
    linarith
  refine (pow_le_pow_left₀ (by norm_num) (h'.trans (one_sub_sum_le hy)) 32).trans ?_
  rw [sift, ← prod_pow, sift]
  refine prod_le_prod (fun i hi => pow_nonneg (sub_nonneg.mpr (hy i hi).2) _) (fun i hi => ?_)
  obtain ⟨hl,hr⟩ := hu i hi
  have h₁ : 1 + 2*x i ≤ (1+y i)^32 := by
    have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ y i by linarith [(hy i hi).1]) 32
    norm_num at ht
    unfold y at *
    linarith only [ht]
  have h₂ : 1 ≤ (1-x i)*(1+2*x i) := by nlinarith
  have h₃ := sub_nonneg.mpr (hy i hi).2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+2*x i)
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (pow_nonneg h₃ 32)) ?_
  rw [← mul_pow]
  exact (pow_le_one₀ (mul_nonneg h₃ (by linarith [(hy i hi).1])) (by nlinarith only [sq_nonneg (y i)])).trans h₂

private lemma big_tail (hl : ∀ p ∈ s, 0 ≤ x p) (h : ∑ i ∈ s, x i ≤ 8) (j : ℕ) :
    elem s (16+j) x ≤ 16 * (1/2 : ℝ)^j := by
  have h₁ (n : ℕ) : ((n:ℝ)+1) * elem s (n+1) x ≤ 8 * elem s n x :=
    (succ_mul_elem_le hl n).trans (mul_le_mul_of_nonneg_right h (elem_nonneg hl _))
  induction j with
  | zero =>
    have hf (n : ℕ) : (n.factorial:ℝ) * elem s n x ≤ 8^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        linarith only [ih, mul_le_mul_of_nonneg_left (h₁ n) (Nat.cast_nonneg n.factorial)]
    have ht := hf 16
    norm_num [Nat.factorial] at ht ⊢
    linarith
  | succ j ih =>
    have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (elem_nonneg hl (16+j+1))
    have hu := h₁ (16+j)
    push_cast at hu
    rw [pow_succ, ← add_assoc 16 j 1]
    linarith only [h₀, hu, ih, elem_nonneg hl (16+j+1)]

private structure Upper (s : Finset ℕ) (x : Vec) (δ C : ℝ) (A : Weight) : Prop where
  cost : Cost s C A
  approx : ∀ y : Vec, (∀ p ∈ s, y p ∈ Set.Icc (0:ℝ) 1) → sift s y ≤ A y
  small : A x - sift s x ≤ δ * A x

private lemma upper_block (hz : 1 < z) (hs : s ⊆ z.primesLE)
    (hu : ∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) (1/2)) (h : ∑ i ∈ s, x i ≤ 8) (j : ℕ) :
    Upper s x ((1/2 : ℝ)^j / 8) ((z:ℝ)^(2 * level (j+14))) (part s (level (j+14))) := by
  have hw := pow_le_pow_left₀ (by positivity) (total_weight hz hs) (level (j+14))
  rw [← pow_mul] at hw
  refine ⟨(cost_part _ _).mono hw, fun _ hy => (sandwich hy (level_even _)).1, ?_⟩
  have hx : ∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) 1 := fun p hp =>
    ⟨(hu p hp).1,(hu p hp).2.trans (by norm_num)⟩
  have ha := sandwich hx (level_even (j+14))
  refine ha.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    ((big_block_lower hu h).trans ha.1) (by positivity)))
  rw [show level (j+14) = 16 + (40 + 2*j) by unfold level; omega]
  refine (big_tail (fun p hp => (hu p hp).1) h _).trans ?_
  rw [pow_add]
  have hs' := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)
    (show j ≤ 2*j by omega)
  linarith only [hs', show 0 ≤ (1/2:ℝ)^j by positivity]

/-- Sift only primes at least five, for the two-dimensional upper bound. -/
def big (z : ℕ) := z.primesLE.filter (5 ≤ ·)

lemma mem_big {p : ℕ} : p ∈ big z ↔ p ≤ z ∧ p.Prime ∧ 5 ≤ p := by
  simp [big,Nat.mem_primesLE,and_assoc]

private lemma upper_levels (n j : ℕ) (hx : ∀ p ∈ big (cutoff n), 0 ≤ x p ∧ x p ≤ 2 * model p) :
    ∃ A, Upper (big (cutoff n)) x ((1/2:ℝ)^j/4) ((cutoff n:ℝ)^(8*(j+14)+122)) A := by
  induction n generalizing j with
  | zero =>
    have he : big (cutoff 0) = ∅ := by decide
    rw [he]
    refine ⟨part ∅ 0, (cost_part _ _).mono ?_, ?_, ?_⟩
    · simp only [pow_zero]
      exact one_le_pow₀ (by norm_num [cutoff])
    · simp [sift]
    · simp [sift]; positivity
  | succ n ih =>
    let z := cutoff n
    let s := big z
    let t := big (z^2) \ s
    have hz : 1 < z := cutoff_ge n
    have hzz := Nat.le_self_pow (by decide : 2 ≠ 0) z
    have hs : s ⊆ big (z^2) := filter_subset_filter _ (Nat.primesLE_mono hzz)
    have ht : t ⊆ big (z^2) := sdiff_subset
    have he : s ∪ t = big (cutoff (n+1)) := union_sdiff_of_subset hs
    have hu : ∀ p ∈ big (z^2), x p ∈ Set.Icc (0:ℝ) (1/2) := by
      intro p hp
      refine ⟨(hx p hp).1,(hx p hp).2.trans ?_⟩
      have hp' : (5:ℝ) ≤ p := by exact_mod_cast (mem_big.mp hp).2.2
      rw [model, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hl : ∀ p ∈ big (z^2), x p ∈ Set.Icc (0:ℝ) 1 := fun p hp =>
      ⟨(hu p hp).1,(hu p hp).2.trans (by norm_num)⟩
    have hm := sum_block hz (s := t) (fun p hp => (mem_big.mp (ht hp)).2.1) (by
      intro p hp
      have h := (mem_big.mp (ht hp)).2
      exact lt_of_not_ge fun hh => (mem_sdiff.mp hp).2 (mem_big.mpr ⟨hh,h⟩))
      (fun p hp => (mem_big.mp (ht hp)).1)
    have hb : ∑ p ∈ t, x p ≤ 8 := by
      refine (sum_le_sum fun p hp => (hx p (ht hp)).2).trans ?_
      rw [← mul_sum]
      linarith
    obtain ⟨A,hA⟩ := ih (j+1) (fun p hp => hx p (hs hp))
    let B := part t (level (j+14))
    have hB : Upper t x _ _ B := upper_block (hz.trans_le hzz)
      (ht.trans (filter_subset _ _)) (fun p hp => hu p (ht hp)) hb j
    have hd : Disjoint s t := disjoint_sdiff
    refine ⟨A*B, ?_⟩
    rw [← he]
    refine ⟨(hA.cost.mul hB.cost (by positivity) hd).mono ?_, ?_, ?_⟩
    · change (z:ℝ)^_ * (↑(z^2:ℕ):ℝ)^_ ≤ (↑(z^2:ℕ):ℝ)^_
      rw [Nat.cast_pow, show j+1+14 = j+14+1 by omega]
      exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num))
        (cost_exponents (j+14) (by exact_mod_cast cutoff_ge n))
    · intro y hy
      have hy₁ : ∀ i ∈ s, y i ∈ Set.Icc (0:ℝ) 1 := fun i hi => hy i (mem_union_left _ hi)
      have hy₂ : ∀ i ∈ t, y i ∈ Set.Icc (0:ℝ) 1 := fun i hi => hy i (mem_union_right _ hi)
      have e : sift (s ∪ t) y = sift s y * sift t y := prod_union hd
      rw [e,Pi.mul_apply]
      exact mul_le_mul (hA.approx y hy₁) (hB.approx y hy₂) (sift_nonneg fun p hp =>
        (hy₂ p hp).2) ((sift_nonneg fun p hp => (hy₁ p hp).2).trans (hA.approx y hy₁))
    · have ha := hA.approx x (fun p hp => hl p (hs hp))
      have hb := hB.approx x (fun p hp => hl p (ht hp))
      have h₁ := (sift_nonneg fun p hp => (hl p (hs hp)).2).trans ha
      have h₂ := (sift_nonneg fun p hp => (hl p (ht hp)).2).trans hb
      have e : sift (s ∪ t) x = sift s x * sift t x := prod_union hd
      rw [e,Pi.mul_apply]
      have ha' := hA.small
      rw [pow_succ] at ha'
      change A x - sift s x ≤ _ at ha'
      change sift s x ≤ _ at ha
      linarith only [mul_le_mul_of_nonneg_right ha' h₂,
        mul_le_mul_of_nonneg_left hB.small h₁,
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- Polynomial majorant for arbitrary densities up to `2/p`. -/
theorem two_weights (n : ℕ) (hx : ∀ p ∈ big (cutoff n), 0 ≤ x p ∧ x p ≤ 2 * model p) :
    ∃ A, Cost (big (cutoff n)) ((cutoff n:ℝ)^234) A ∧
      (∀ y : Vec, (∀ p ∈ big (cutoff n), y p ∈ Set.Icc (0:ℝ) 1) → sift (big (cutoff n)) y ≤ A y) ∧
      A x ≤ 2 * sift (big (cutoff n)) x := by
  obtain ⟨A,hA⟩ := upper_levels n 0 hx
  refine ⟨A,hA.cost,hA.approx,?_⟩
  have hs : 0 ≤ sift (big (cutoff n)) x := by
    apply sift_nonneg
    intro p hp
    linarith [(hx _ hp).2, model_le_half (mem_big.mp hp).2.1]
  have := hA.small
  rw [pow_zero] at this
  linarith

end Erdos972.Sieve
