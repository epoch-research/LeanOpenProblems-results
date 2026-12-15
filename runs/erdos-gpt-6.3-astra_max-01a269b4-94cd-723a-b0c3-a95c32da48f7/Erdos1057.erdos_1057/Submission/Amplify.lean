import Submission.Weights

/-!
# Amplifying divisor weights along coprime extensions

If every small product has enough admissible extensions, the weights of the
terminal products add up to at least one. The convolution bound controls all
ways of reaching a given terminal product.
-/

namespace Erdos1057
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

private lemma four_mul_divWeight_le (C : ℕ) {f : ℕ} (hf : 1 < f) :
    4 * divWeight C f ≤ divWeight (4 * C) f := by
  have hp : (4 : ℝ) ≤ 4 ^ Ω f :=
    le_self_pow₀ (by norm_num) (cardFactors_pos_iff_one_lt.mpr hf).ne'
  simp only [divWeight, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hp (divWeight_nonneg C f)

/-- The positive factors by which `R` can be completed to an element of `G`. -/
private def completions (G : Finset ℕ) (R : ℕ) : Finset ℕ :=
  (Icc 1 (G.sup id)).filter fun d => R * d ∈ G

private lemma mem_completions {G : Finset ℕ} {R d : ℕ} (hR : 0 < R) :
    d ∈ completions G R ↔ 0 < d ∧ R * d ∈ G := by
  rw [completions, mem_filter, mem_Icc]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  exact (Nat.le_mul_of_pos_left d hR).trans (le_sup (f := id) h.2)

private lemma terminal_weight (a : ℕ) {G : Finset ℕ} {R : ℕ} (hR : 0 < R) (hg : R ∈ G) :
    1 ≤ ∑ d ∈ completions G R, divWeight a d := by
  have h1 : 1 ∈ completions G R :=
    (mem_completions hR).mpr ⟨Nat.zero_lt_one, by simpa only [mul_one] using hg⟩
  simpa only [divWeight_one] using
    single_le_sum (f := divWeight a) (fun d _ => divWeight_nonneg a d) h1

/-- Group the first step and the remaining completion by their product. -/
private lemma completion_weight_conv (a b : ℕ) {R : ℕ} (hR : 0 < R)
    (F G : Finset ℕ) (hF : ∀ f ∈ F, 0 < f) :
    (∑ f ∈ F, divWeight a f * ∑ d ∈ completions G (R * f), divWeight b d) ≤
      ∑ h ∈ completions G R, divWeight (a + b) h := by
  let P := (F ×ˢ Icc 1 (G.sup id)).filter fun p => R * p.1 * p.2 ∈ G
  let w (p : ℕ × ℕ) := divWeight a p.1 * divWeight b p.2
  have hP (p : ℕ × ℕ) : p ∈ P ↔ p.1 ∈ F ∧ p.2 ∈ completions G (R * p.1) := by
    simp only [P, completions, mem_filter, mem_product, and_assoc]
  have hmap : ∀ p ∈ P, p.1 * p.2 ∈ completions G R := by
    intro p hp
    obtain ⟨hf, hd⟩ := (hP p).mp hp
    have hf' := hF _ hf
    obtain ⟨hd', hg⟩ := (mem_completions (Nat.mul_pos hR hf')).mp hd
    exact (mem_completions hR).mpr ⟨Nat.mul_pos hf' hd', by rwa [← mul_assoc]⟩
  calc
    _ = ∑ p ∈ P, w p := by
      rw [sum_finset_product P F (fun f => completions G (R * f)) hP]
      simp only [mul_sum, w]
    _ = ∑ h ∈ completions G R, ∑ p ∈ P with p.1 * p.2 = h, w p :=
      (sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) hmap w).symm
    _ ≤ _ := by
      refine sum_le_sum fun h hh => le_trans ?_ (divWeight_conv a b h)
      refine sum_le_sum_of_subset_of_nonneg ?_
        (fun p _ _ => mul_nonneg (divWeight_nonneg ..) (divWeight_nonneg ..))
      intro p hp
      exact Nat.mem_divisorsAntidiagonal.mpr
        ⟨(mem_filter.mp hp).2, ((mem_completions hR).mp hh).1.ne'⟩

/-- If the terminal products have small total weight, some positive `R < W`
has little weight among the factors coprime to it. -/
theorem weight_cover {n C J W : ℕ} (hn : 2 ≤ n) (hW : W ≤ n ^ J)
    (F G : Finset ℕ) (B : ℕ → ℕ → Prop) (hF : ∀ f ∈ F, n ≤ f) (hstart : B 0 1)
    (hstep : ∀ i R, i < J → 0 < R → R < W → B i R →
      ∀ f ∈ F, R.Coprime f → B (i + 1) (R * f))
    (hend : ∀ i R, i ≤ J → 0 < R → W ≤ R → B i R → R ∈ G)
    (hG : (∑ g ∈ G, divWeight (4 * C * J) g) < 1) :
    ∃ R : ℕ, 0 < R ∧ R < W ∧ (∑ f ∈ F with R.Coprime f, divWeight C f) < 1 / 4 := by
  by_contra! h
  have hn' : 0 < n := by omega
  have hmass (R : ℕ) (hR : 0 < R) (hlt : R < W) :
      1 ≤ ∑ f ∈ F with R.Coprime f, divWeight (4 * C) f := by
    calc
      (1 : ℝ) = 4 * (1 / 4) := by norm_num
      _ ≤ 4 * ∑ f ∈ F with R.Coprime f, divWeight C f :=
        mul_le_mul_of_nonneg_left (h R hR hlt) (by norm_num)
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun f hf => four_mul_divWeight_le C (hn.trans (hF f (mem_filter.mp hf).1))
  -- At depth i there are at most J-i factors left to take.
  have hback (i : ℕ) (hi : i ≤ J) : ∀ R : ℕ, n ^ i ≤ R → B i R →
      1 ≤ ∑ d ∈ completions G R, divWeight (4 * C * (J - i)) d := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro R hR hB
      have hpos := (Nat.pow_pos hn').trans_le hR
      exact terminal_weight _ hpos (hend J R le_rfl hpos (hW.trans hR) hB)
    | of_succ i hi ih =>
      intro R hR hB
      have hpos := (Nat.pow_pos hn').trans_le hR
      by_cases hw : W ≤ R
      · exact terminal_weight _ hpos (hend i R hi.le hpos hw hB)
      have hlt := lt_of_not_ge hw
      let S := F.filter fun f => R.Coprime f
      have hcoeff : 4 * C * (J - i) = 4 * C + 4 * C * (J - (i + 1)) := by
        rw [show J - i = 1 + (J - (i + 1)) by omega, Nat.mul_add, Nat.mul_one]
      rw [hcoeff]
      calc
        1 ≤ ∑ f ∈ S, divWeight (4 * C) f := hmass R hpos hlt
        _ ≤ ∑ f ∈ S, divWeight (4 * C) f *
            ∑ d ∈ completions G (R * f), divWeight (4 * C * (J - (i + 1))) d := by
          refine sum_le_sum fun f hf => le_mul_of_one_le_right (divWeight_nonneg ..) ?_
          obtain ⟨hf, hcop⟩ := mem_filter.mp hf
          apply ih (R * f) _ (hstep i R hi hpos hlt hB f hf hcop)
          rw [pow_succ]
          exact Nat.mul_le_mul hR (hF f hf)
        _ ≤ _ := completion_weight_conv _ _ hpos S G
          (fun f hf => hn'.trans_le (hF f (mem_filter.mp hf).1))
  have htop : 1 ≤ ∑ d ∈ completions G 1, divWeight (4 * C * J) d := by
    simpa only [Nat.sub_zero] using hback 0 (Nat.zero_le J) 1 (by simp) hstart
  refine hG.not_ge (htop.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => divWeight_nonneg ..)))
  intro d hd
  simpa only [one_mul] using ((mem_completions Nat.zero_lt_one).mp hd).2

end Erdos1057
