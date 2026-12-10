import Submission.EdgeSamplingModel

/-! # Hereditary sparsity of the sampled edge union

The one-set binomial witness bound has base at most `1/√t`: indeed
`b^(1/2000) ≤ 2√t` for `1 ≤ b ≤ 2*t^1000`. A violating set of `b` vertices
requires at least `10000*b` successes. Thus, even after paying `|A|^b` for
all sets of that order, the failure probability is at most `|A|/t^5000`.
The estimates here use only the one-set upper tail, not independence between
induced graphs on different vertex sets.
-/

namespace EG184.Local.EdgeSampling

open MeasureTheory Sampling SparseCost

noncomputable section

private def cap (b : ℕ) : ℝ := 10000 * (b : ℝ)^(2 - 1/2000 : ℝ)

private lemma witness_bound {t b k : ℕ} (ht : 20 ≤ t) (hb : 0 < b)
    (hbt : b ≤ 2*t^1000) (hk : cap b ≤ k) :
    (Real.exp 1 * (b : ℝ)^2 * (t : ℝ)⁻¹ / k)^k ≤ (((t : ℝ)^5000)⁻¹)^b := by
  let s := Real.sqrt t
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ht₀ : (0 : ℝ) < t := zero_lt_one.trans_le ht₁
  have hs₁ : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt ht₁
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have hs₂ : s^2 = t := Real.sq_sqrt ht₀.le
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb₁
  have hbt' : (b : ℝ) ≤ 2*(t : ℝ)^1000 := by exact_mod_cast hbt
  have hroot : (b : ℝ)^(1/2000 : ℝ) ≤ 2*s := calc
    _ ≤ (2*(t : ℝ)^1000)^(1/2000 : ℝ) := Real.rpow_le_rpow hb₀.le hbt' (by norm_num)
    _ = (2 : ℝ)^(1/2000 : ℝ) * s := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.rpow_natCast_mul ht₀.le]
      norm_num [s, Real.sqrt_eq_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/2000:ℝ) ≤ 1)) hs₀.le
  have hlin : 10000*b ≤ k := by
    have hbpow : (b : ℝ) ≤ (b : ℝ)^(2-1/2000 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb₁
        (by norm_num : (1:ℝ) ≤ 2-1/2000)
    exact_mod_cast (mul_le_mul_of_nonneg_left hbpow (by norm_num : (0:ℝ) ≤ 10000)).trans hk
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : Real.exp 1 * (b : ℝ)^2 ≤ k*s := calc
    _ = (Real.exp 1 * (b : ℝ)^(1/2000 : ℝ)) * (b : ℝ)^(2-1/2000 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hb₀]; norm_num
    _ ≤ (3*(2*s)) * (b : ℝ)^(2-1/2000 : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul Real.exp_one_lt_three.le hroot (by positivity) (by norm_num)) (by positivity)
    _ ≤ (10000*s) * (b : ℝ)^(2-1/2000 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = cap b * s := by unfold cap; ring
    _ ≤ k*s := mul_le_mul_of_nonneg_right hk hs₀.le
  have hbase : Real.exp 1 * (b : ℝ)^2 * (t : ℝ)⁻¹ / k ≤ s⁻¹ := calc
    _ ≤ (k*s) * (t : ℝ)⁻¹ / k := by gcongr
    _ = s / t := by field_simp
    _ = s⁻¹ := by rw [← hs₂]; field_simp
  have hpow : (s⁻¹)^10000 = ((t : ℝ)^5000)⁻¹ := by
    rw [inv_pow, show 10000 = 2*5000 by decide, pow_mul, hs₂]
  calc
    _ ≤ (s⁻¹)^k := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (s⁻¹)^(10000*b) := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hs₁) hlin
    _ = _ := by rw [pow_mul, hpow]

/-- Given the one-set binomial upper tail at edge density `1/t`, the probability
of *any* vertex subset violating the power bound is at most `1/5`. -/
theorem powerSparse_failure_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {t : ℕ} (ht : 20 ≤ t) (A : Finset ℕ) (hhi : A.card ≤ 2*t^1000)
    (G : Ω → Edges) (htail : ∀ B ⊆ A, ∀ k : ℕ, 0 < k →
      P.real {ω | k ≤ (inducedEdges B (G ω)).card} ≤
        (Real.exp 1 * (B.card : ℝ)^2 * (t : ℝ)⁻¹ / k)^k) :
    P.real {ω | ¬PowerSparse (1/2000) 10000 A (G ω)} ≤ 1/5 := by
  classical
  let bad (B : Finset ℕ) := {ω | cap B.card < ((inducedEdges B (G ω)).card : ℝ)}
  let q := ((t : ℝ)^5000)⁻¹
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hB (B) (hBA : B ⊆ A) (hb : 0 < B.card) : P.real (bad B) ≤ q^B.card := by
    let k := ⌊cap B.card⌋₊ + 1
    have hcap : 0 ≤ cap B.card := by unfold cap; positivity
    have hsub : bad B ⊆ {ω | k ≤ (inducedEdges B (G ω)).card} := fun _ h =>
      Nat.succ_le_of_lt ((Nat.floor_lt hcap).mpr h)
    have hk : cap B.card ≤ k := (Nat.lt_succ_floor _).le
    exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (htail B hBA k (Nat.succ_pos _))).trans
      (witness_bound ht hb ((Finset.card_le_card hBA).trans hhi) hk)
  let group (i : ℕ) := ⋃ B ∈ A.powersetCard (i+1), bad B
  have ht' : (20 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₁ : (1 : ℝ) ≤ t := by linarith only [ht']
  have ht₀ : (0 : ℝ) < t := zero_lt_one.trans_le ht₁
  have hn : (A.card : ℝ) ≤ 2*(t : ℝ)^1000 := by exact_mod_cast hhi
  have hbig : 5*(A.card : ℝ)^2 ≤ (t : ℝ)^5000 := calc
    _ ≤ 5*(2*(t : ℝ)^1000)^2 := by gcongr
    _ = 20*(t : ℝ)^2000 := by ring
    _ ≤ (t : ℝ)*(t : ℝ)^2000 := mul_le_mul_of_nonneg_right ht' (by positivity)
    _ = (t : ℝ)^2001 := (pow_succ' _ 2000).symm
    _ ≤ _ := pow_le_pow_right₀ ht₁ (by decide)
  have hbudget : (A.card : ℝ)^2*q ≤ 1/5 := by
    change (A.card : ℝ)^2*((t : ℝ)^5000)⁻¹ ≤ _
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hbig]
  have hratio : (A.card : ℝ)*q ≤ 1 := calc
    _ ≤ (A.card : ℝ)^2*q := by
      gcongr
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) A.card
    _ ≤ 1/5 := hbudget
    _ ≤ _ := by norm_num
  have hg (i : ℕ) : P.real (group i) ≤ A.card*q := calc
    _ ≤ ∑ _B ∈ A.powersetCard (i+1), q^(i+1) := by
      apply prob_any_bad_le
      intro B h
      obtain ⟨hs, heq⟩ := Finset.mem_powersetCard.mp h
      simpa only [heq] using hB B hs (by omega)
    _ = (A.card.choose (i+1) : ℝ)*q^(i+1) := by simp [Finset.card_powersetCard]
    _ ≤ (A.card : ℝ)^(i+1) * q^(i+1) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_pow A.card (i+1)) (pow_nonneg hq _)
    _ = ((A.card : ℝ)*q)^(i+1) := (mul_pow ..).symm
    _ ≤ A.card*q := by
      simpa only [pow_one] using pow_le_pow_of_le_one (mul_nonneg (Nat.cast_nonneg _) hq) hratio
        (by omega : 1 ≤ i+1)
  have hsub : {ω | ¬PowerSparse (1/2000) 10000 A (G ω)} ⊆ ⋃ i ∈ Finset.range A.card, group i := by
    intro ω h
    change ¬ (∀ B ⊆ A, ((inducedEdges B (G ω)).card : ℝ) ≤ cap B.card) at h
    push Not at h
    obtain ⟨B, hs, hf⟩ := h
    have hcard := Finset.card_le_card hs
    cases he : B.card with
    | zero =>
      obtain rfl := Finset.card_eq_zero.mp he
      simp [inducedEdges, cap] at hf
      exact (not_lt_of_ge (by positivity) hf).elim
    | succ i =>
      simp only [group, Set.mem_iUnion, exists_prop]
      exact ⟨i, Finset.mem_range.mpr (by omega), B, Finset.mem_powersetCard.mpr ⟨hs,he⟩, hf⟩
  calc
    _ ≤ P.real (⋃ i ∈ Finset.range A.card, group i) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ _i ∈ Finset.range A.card, (A.card : ℝ)*q := prob_any_bad_le P _ group (fun i _ => hg i)
    _ = (A.card : ℝ)^2*q := by simp [sq, mul_assoc]
    _ ≤ _ := hbudget

/-- Hereditary failure budget in the very same experiment as the hue-specific
block tests. The host need not be the complete graph or even be loopless. -/
theorem prob_not_sparse {t : ℕ} [NeZero t] (ht : 20 ≤ t) (A : Finset ℕ)
    (hhi : A.card ≤ 2*t^1000) (E : Edges) :
    (law t E).real {ω | ¬PowerSparse (1/2000) 10000 A (Finset.univ.biUnion (part ω))} ≤ 1/5 := by
  simp_rw [union_part]
  exact powerSparse_failure_le (law t E) ht A hhi _ (fun B _ k hk => induced_upper_tail E B k hk)

/-- With probability at least `4/5`, all induced edge counts of the sampled union
satisfy the prescribed power law simultaneously. -/
theorem prob_sparse_ge {t : ℕ} [NeZero t] (ht : 20 ≤ t) (A : Finset ℕ)
    (hhi : A.card ≤ 2*t^1000) (E : Edges) :
    4/5 ≤ (law t E).real {ω | PowerSparse (1/2000) 10000 A (Finset.univ.biUnion (part ω))} := by
  let G := {ω : Draw t E | PowerSparse (1/2000) 10000 A (Finset.univ.biUnion (part ω))}
  have hb : (law t E).real Gᶜ ≤ 1/5 := prob_not_sparse ht A hhi E
  have hu := measureReal_union_le (μ := law t E) G Gᶜ
  rw [Set.union_compl_self, probReal_univ] at hu
  change 4/5 ≤ (law t E).real G
  linarith only [hu, hb]

end
end EG184.Local.EdgeSampling
