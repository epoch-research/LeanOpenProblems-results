import FormalConjecturesUtil
import Submission.Linear

/-!
# General Polynomial Congruence Counting and Multiplicativity for Erdős Problem 975

For an arbitrary polynomial `f : ℤ[X]` of any degree `g ≥ 1`, this module establishes:
1. Two-sided polynomial growth bounds `f.leadingCoeff * n ^ g ≤ 2 * f.eval n` and
   `f.eval n ≤ 2 * f.leadingCoeff * n ^ g` for all sufficiently large integers `n`.
2. Exact block-periodicity and interval counting bounds for the modular root count
   `modRootCount f d = #{r < d : (d : ℤ) ∣ f.eval r}`.
3. Multiplicativity of `modRootCount f` across coprime moduli `Nat.Coprime d₁ d₂`.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Finset Topology

namespace Erdos975

/- Section 1: General polynomial growth bounds for arbitrary degree `g ≥ 1` -/

/-- Two-sided leading-term growth bounds for any polynomial `f : ℤ[X]` of degree `g ≥ 1`
with positive leading coefficient. -/
theorem eval_two_sided_bounds {f : ℤ[X]} (hf_deg : f.natDegree ≠ 0)
    (hlead : 1 ≤ f.leadingCoeff) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℤ, (N₀ : ℤ) ≤ n →
      f.leadingCoeff * n ^ f.natDegree ≤ 2 * f.eval n ∧
      f.eval n ≤ 2 * f.leadingCoeff * n ^ f.natDegree := by
  let g : ℕ := f.natDegree
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hf_deg
  let S : ℤ := ∑ i ∈ Finset.range g, |f.coeff i|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let N₀ : ℕ := (2 * S + 2).toNat
  have hN0_z : (N₀ : ℤ) = 2 * S + 2 := Int.toNat_of_nonneg (by omega)
  have hN0_pos : 1 ≤ N₀ := by omega
  refine ⟨N₀, hN0_pos, fun n hn ↦ ?_⟩
  have hn_ge2 : 2 * S + 2 ≤ n := by linarith
  have hn1 : 1 ≤ n := by omega
  have heval_eq :
      f.eval n = (∑ i ∈ Finset.range g, f.coeff i * n ^ i) + f.leadingCoeff * n ^ g := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  have habs_low : |∑ i ∈ Finset.range g, f.coeff i * n ^ i| ≤ S * n ^ (g - 1) := by
    calc
      |∑ i ∈ Finset.range g, f.coeff i * n ^ i|
          ≤ ∑ i ∈ Finset.range g, |f.coeff i * n ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range g, |f.coeff i| * n ^ (g - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : i < g := Finset.mem_range.mp hi
        have hpow_nonneg : 0 ≤ n ^ i := pow_nonneg (by omega) i
        have hpow_le : n ^ i ≤ n ^ (g - 1) := pow_le_pow_right₀ hn1 (by omega)
        rw [abs_mul, abs_of_nonneg hpow_nonneg]
        exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = S * n ^ (g - 1) := by rw [← Finset.sum_mul]
  have hng : n * n ^ (g - 1) = n ^ g := by
    conv_rhs => rw [← Nat.sub_add_cancel hg, pow_succ']
  have hpow_nonneg : 0 ≤ n ^ (g - 1) := pow_nonneg (by omega) (g - 1)
  have h2S_le_ng : 2 * (S * n ^ (g - 1)) ≤ f.leadingCoeff * n ^ g := by
    calc
      2 * (S * n ^ (g - 1)) = (2 * S) * n ^ (g - 1) := by ring
      _ ≤ n * n ^ (g - 1) := mul_le_mul_of_nonneg_right (by omega) hpow_nonneg
      _ = 1 * n ^ g := by rw [hng, one_mul]
      _ ≤ f.leadingCoeff * n ^ g := mul_le_mul_of_nonneg_right hlead (pow_nonneg (by omega) g)
  have hlow_ge' : -(S * n ^ (g - 1)) ≤ ∑ i ∈ Finset.range g, f.coeff i * n ^ i := by
    have h1 := neg_abs_le (∑ i ∈ Finset.range g, f.coeff i * n ^ i)
    linarith
  have hlow_le' : ∑ i ∈ Finset.range g, f.coeff i * n ^ i ≤ S * n ^ (g - 1) :=
    (le_abs_self _).trans habs_low
  have hpowg_nonneg : 0 ≤ n ^ g := pow_nonneg (by omega) g
  have hlead_ng_nonneg : 0 ≤ f.leadingCoeff * n ^ g := mul_nonneg (by omega) hpowg_nonneg
  constructor <;> dsimp [g] at * <;> linarith

/- Section 2: Modular root count `modRootCount f d` and interval congruence bounds -/

/-- Number of residue classes `r ∈ {0, ..., d - 1}` with `(d : ℤ) ∣ f.eval r`. -/
def modRootCount (f : ℤ[X]) (d : ℕ) : ℕ :=
  #((Finset.range d).filter fun r : ℕ ↦ (d : ℤ) ∣ f.eval (r : ℤ))

theorem dvd_eval_mod_iff (f : ℤ[X]) {d : ℕ} (z : ℤ) :
    (d : ℤ) ∣ f.eval (z % (d : ℤ)) ↔ (d : ℤ) ∣ f.eval z := by
  have hmod : (d : ℤ) ∣ z - z % (d : ℤ) := by
    use z / (d : ℤ)
    linarith [Int.emod_add_mul_ediv z (d : ℤ)]
  have hdvd_diff : (d : ℤ) ∣ f.eval z - f.eval (z % (d : ℤ)) :=
    dvd_trans hmod (Polynomial.sub_dvd_eval_sub z (z % (d : ℤ)) f)
  constructor
  · intro h
    have := dvd_add hdvd_diff h
    simpa using this
  · intro h
    have := dvd_sub h hdvd_diff
    simpa using this

/-- On any block `[B, B + d)` of length `d ≥ 1`, the number of `n` with `d ∣ f(n)` equals
`modRootCount f d`. -/
theorem card_Ico_add_dvd_eval_eq (f : ℤ[X]) {d : ℕ} (hd : 1 ≤ d) (B : ℕ) :
    #((Finset.Ico B (B + d)).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) =
      modRootCount f d := by
  let φ : ℕ → ℕ := fun n ↦ ((n : ℤ) % (d : ℤ)).toNat
  have hd_z : (0 : ℤ) < (d : ℤ) := by omega
  have hφ_cast : ∀ n : ℕ, ((φ n : ℕ) : ℤ) = (n : ℤ) % (d : ℤ) := fun n ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hd_z.ne')
  refine Finset.card_bij (fun n _ ↦ φ n) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_)
    (fun r hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    have hlt_z : ((φ n : ℕ) : ℤ) < (d : ℤ) := by
      rw [hφ_cast]
      exact Int.emod_lt_of_pos _ hd_z
    have hlt : φ n < d := by exact_mod_cast hlt_z
    have hdvd : (d : ℤ) ∣ f.eval ((φ n : ℕ) : ℤ) := by
      rw [hφ_cast]
      exact (dvd_eval_mod_iff f (n : ℤ)).mpr hn.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hdvd⟩
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have hmod_eq : (n₁ : ℤ) % (d : ℤ) = (n₂ : ℤ) % (d : ℤ) := by
      rw [← hφ_cast n₁, ← hφ_cast n₂, heq]
    have hdvd_diff : (d : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    have hnat_dvd : d ∣ ((n₁ : ℤ) - (n₂ : ℤ)).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_diff)
    by_contra hne
    have hpos : 0 < ((n₁ : ℤ) - (n₂ : ℤ)).natAbs := by omega
    have hlt : ((n₁ : ℤ) - (n₂ : ℤ)).natAbs < d := by omega
    exact absurd (Nat.le_of_dvd hpos hnat_dvd) (by omega)
  · simp only [Finset.mem_filter, Finset.mem_range] at hr
    -- Unique `n ∈ [B, B + d)` congruent to `r` mod `d`:
    let k : ℕ := (d + r - B % d) % d
    let n : ℕ := B + k
    have hk_lt : k < d := Nat.mod_lt _ (by omega)
    have hn_mem : n ∈ Finset.Ico B (B + d) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hn_mod_nat : n % d = r := by
      have hB_lt : B % d < d := Nat.mod_lt B (by omega)
      have h1 : (B + (d + r - B % d) % d) % d = (B % d + (d + r - B % d)) % d := by
        simp only [Nat.add_mod, Nat.mod_mod]
      have h2 : B % d + (d + r - B % d) = d + r := by omega
      have h3 : (d + r) % d = r := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr.1]
      dsimp [n, k]
      rw [h1, h2, h3]
    have hφn : φ n = r := by
      have hz : ((φ n : ℕ) : ℤ) = (r : ℤ) := by
        rw [hφ_cast, ← Int.natCast_emod, hn_mod_nat]
      exact_mod_cast hz
    have hdvd_n : (d : ℤ) ∣ f.eval (n : ℤ) := by
      rw [← dvd_eval_mod_iff f (n : ℤ), ← hφ_cast, hφn]
      exact hr.2
    exact ⟨n, Finset.mem_filter.mpr ⟨hn_mem, hdvd_n⟩, hφn⟩

theorem card_Ico_mul_dvd_eval_eq (f : ℤ[X]) {d : ℕ} (hd : 1 ≤ d) (L Q : ℕ) :
    #((Finset.Ico L (L + Q * d)).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) =
      Q * modRootCount f d := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : Finset.Ico L (L + (Q + 1) * d) =
        Finset.Ico L (L + Q * d) ∪ Finset.Ico (L + Q * d) (L + Q * d + d) := by
      have heq : L + (Q + 1) * d = L + Q * d + d := by ring
      rw [heq, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    have hdisj : Disjoint (Finset.Ico L (L + Q * d)) (Finset.Ico (L + Q * d) (L + Q * d + d)) := by
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      simp only [Finset.mem_Ico] at hn₁ hn₂
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, card_Ico_add_dvd_eval_eq f hd (L + Q * d)]
    ring

/-- General interval congruence counting sandwich for any polynomial `f : ℤ[X]` of any degree. -/
theorem card_Icc_dvd_eval_bounds (f : ℤ[X]) {d L N : ℕ} (hd : 1 ≤ d) (hLN : L ≤ N) :
    (((N + 1 - L : ℕ) : ℝ) / (d : ℝ) - 1) * (modRootCount f d : ℝ) ≤
      (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) ∧
    (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) ≤
      (((N + 1 - L : ℕ) : ℝ) / (d : ℝ) + 1) * (modRootCount f d : ℝ) := by
  let P : ℕ → Prop := fun n ↦ (d : ℤ) ∣ f.eval (n : ℤ)
  let Q : ℕ := (N + 1 - L) / d
  have hQd_le : Q * d ≤ N + 1 - L := Nat.div_mul_le_self (N + 1 - L) d
  have hQd_gt : N + 1 - L < (Q + 1) * d := by
    simpa [Q, mul_comm] using Nat.lt_mul_div_succ (N + 1 - L) (by omega : 0 < d)
  have hsub_lo : (Finset.Ico L (L + Q * d)).filter P ⊆ (Finset.Icc L N).filter P :=
    Finset.filter_subset_filter P (Finset.Ico_subset_Ico_right (by omega))
  have hsub_hi : (Finset.Icc L N).filter P ⊆ (Finset.Ico L (L + (Q + 1) * d)).filter P :=
    Finset.filter_subset_filter P (Finset.Ico_subset_Ico_right (by omega))
  have hcard_lo : Q * modRootCount f d ≤ #((Finset.Icc L N).filter P) := by
    rw [← card_Ico_mul_dvd_eval_eq f hd L Q]
    exact Finset.card_le_card hsub_lo
  have hcard_hi : #((Finset.Icc L N).filter P) ≤ (Q + 1) * modRootCount f d := by
    rw [← card_Ico_mul_dvd_eval_eq f hd L (Q + 1)]
    exact Finset.card_le_card hsub_hi
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hrho_nonneg : 0 ≤ (modRootCount f d : ℝ) := by positivity
  have hQ_lo : ((N + 1 - L : ℕ) : ℝ) / (d : ℝ) - 1 ≤ (Q : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have hcast : ((N + 1 - L : ℕ) : ℝ) ≤ (((Q + 1) * d : ℕ) : ℝ) := by exact_mod_cast hQd_gt.le
    push_cast at hcast
    linarith
  have hQ_hi : ((Q + 1 : ℕ) : ℝ) ≤ ((N + 1 - L : ℕ) : ℝ) / (d : ℝ) + 1 := by
    have hdiv : (Q : ℝ) ≤ ((N + 1 - L : ℕ) : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast hQd_le
    push_cast
    linarith
  constructor
  · calc
      (((N + 1 - L : ℕ) : ℝ) / (d : ℝ) - 1) * (modRootCount f d : ℝ)
          ≤ (Q : ℝ) * (modRootCount f d : ℝ) := mul_le_mul_of_nonneg_right hQ_lo hrho_nonneg
      _ ≤ (#((Finset.Icc L N).filter P) : ℝ) := by exact_mod_cast hcard_lo
  · calc
      (#((Finset.Icc L N).filter P) : ℝ)
          ≤ (((Q + 1) * modRootCount f d : ℕ) : ℝ) := by exact_mod_cast hcard_hi
      _ = ((Q + 1 : ℕ) : ℝ) * (modRootCount f d : ℝ) := by push_cast; rfl
      _ ≤ (((N + 1 - L : ℕ) : ℝ) / (d : ℝ) + 1) * (modRootCount f d : ℝ) :=
        mul_le_mul_of_nonneg_right hQ_hi hrho_nonneg

/- Section 3: Chinese Remainder multiplicativity of `modRootCount f` -/

/-- Multiplicativity of `modRootCount f` across coprime moduli. -/
theorem modRootCount_mul_of_coprime (f : ℤ[X]) {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂) :
    modRootCount f (d₁ * d₂) = modRootCount f d₁ * modRootCount f d₂ := by
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · simp [modRootCount]
  rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
  · simp [modRootCount]
  let S₁ := (Finset.range d₁).filter fun r : ℕ ↦ (d₁ : ℤ) ∣ f.eval (r : ℤ)
  let S₂ := (Finset.range d₂).filter fun r : ℕ ↦ (d₂ : ℤ) ∣ f.eval (r : ℤ)
  let S₁₂ := (Finset.range (d₁ * d₂)).filter fun r : ℕ ↦ ((d₁ * d₂ : ℕ) : ℤ) ∣ f.eval (r : ℤ)
  change #S₁₂ = #S₁ * #S₂
  rw [← Finset.card_product]
  have hmul_dvd_int : ∀ z : ℤ, (d₁ : ℤ) ∣ z → (d₂ : ℤ) ∣ z → ((d₁ * d₂ : ℕ) : ℤ) ∣ z := by
    intro z hz1 hz2
    have hn1 : d₁ ∣ z.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hz1)
    have hn2 : d₂ ∣ z.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hz2)
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hcop.mul_dvd_of_dvd_of_dvd hn1 hn2))
  -- First show `r ↦ (r % d₁, r % d₂)` is a bijection on `range (d₁ * d₂) → range d₁ ×ˢ range d₂`
  let proj : ℕ → ℕ × ℕ := fun r ↦ (r % d₁, r % d₂)
  have hproj_inj : Set.InjOn proj (Finset.range (d₁ * d₂) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have h1 : (d₁ : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      refine Int.dvd_of_emod_eq_zero ?_
      have heq1 : a % d₁ = b % d₁ := congr_arg Prod.fst hab
      rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, heq1, sub_self, Int.zero_emod]
    have h2 : (d₂ : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      refine Int.dvd_of_emod_eq_zero ?_
      have heq2 : a % d₂ = b % d₂ := congr_arg Prod.snd hab
      rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, heq2, sub_self, Int.zero_emod]
    have hnat_dvd : d₁ * d₂ ∣ ((a : ℤ) - (b : ℤ)).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hmul_dvd_int _ h1 h2))
    by_contra hne
    have hpos : 0 < ((a : ℤ) - (b : ℤ)).natAbs := by omega
    have hlt : ((a : ℤ) - (b : ℤ)).natAbs < d₁ * d₂ := by omega
    exact absurd (Nat.le_of_dvd hpos hnat_dvd) (by omega)
  have hproj_img_sub :
      (Finset.range (d₁ * d₂)).image proj ⊆ Finset.range d₁ ×ˢ Finset.range d₂ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt r hd₁), Finset.mem_range.mpr (Nat.mod_lt r hd₂)⟩
  have hproj_img_eq :
      (Finset.range (d₁ * d₂)).image proj = Finset.range d₁ ×ˢ Finset.range d₂ := by
    refine Finset.eq_of_subset_of_card_le hproj_img_sub ?_
    rw [Finset.card_image_of_injOn hproj_inj, Finset.card_product, Finset.card_range,
      Finset.card_range, Finset.card_range]
  refine Finset.card_bij (fun r _ ↦ proj r) (fun r hr ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [S₁₂, Finset.mem_filter, Finset.mem_range] at hr
    have hdvd1 : (d₁ : ℤ) ∣ f.eval (r : ℤ) :=
      dvd_trans ⟨(d₂ : ℤ), by push_cast; ring⟩ hr.2
    have hdvd2 : (d₂ : ℤ) ∣ f.eval (r : ℤ) :=
      dvd_trans ⟨(d₁ : ℤ), by push_cast; ring⟩ hr.2
    have hm1 : (d₁ : ℤ) ∣ f.eval ((r % d₁ : ℕ) : ℤ) := by
      rw [Int.natCast_emod]
      exact (dvd_eval_mod_iff f (r : ℤ)).mpr hdvd1
    have hm2 : (d₂ : ℤ) ∣ f.eval ((r % d₂ : ℕ) : ℤ) := by
      rw [Int.natCast_emod]
      exact (dvd_eval_mod_iff f (r : ℤ)).mpr hdvd2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd₁), hm1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd₂), hm2⟩⟩
  · exact hproj_inj (Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1) hab
  · rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    simp only [S₁, S₂, Finset.mem_filter] at hp₁ hp₂
    have hp_prod : p ∈ (Finset.range (d₁ * d₂)).image proj := by
      rw [hproj_img_eq]
      exact Finset.mem_product.mpr ⟨hp₁.1, hp₂.1⟩
    rcases Finset.mem_image.mp hp_prod with ⟨r, hr_range, hprojr⟩
    have hr1 : r % d₁ = p.1 := congr_arg Prod.fst hprojr
    have hr2 : r % d₂ = p.2 := congr_arg Prod.snd hprojr
    have hdvd1 : (d₁ : ℤ) ∣ f.eval (r : ℤ) := by
      rw [← dvd_eval_mod_iff f (r : ℤ), ← Int.natCast_emod, hr1]
      exact hp₁.2
    have hdvd2 : (d₂ : ℤ) ∣ f.eval (r : ℤ) := by
      rw [← dvd_eval_mod_iff f (r : ℤ), ← Int.natCast_emod, hr2]
      exact hp₂.2
    have hdvd12 : ((d₁ * d₂ : ℕ) : ℤ) ∣ f.eval (r : ℤ) := hmul_dvd_int _ hdvd1 hdvd2
    exact ⟨r, Finset.mem_filter.mpr ⟨hr_range, hdvd12⟩, hprojr⟩

end Erdos975
