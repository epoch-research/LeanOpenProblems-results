import Submission.SweepMarks
set_option autoImplicit false
namespace Erdos104.RankSweep
open Finset
theorem grid_size {n R N K : ℕ} (hK : K ≤ N) (hn : n ≤ N) (hR : R ≤ N) :
    (grid n R K).card * K^2 ≤ 6*N^2 := by
  have h₁ : (n/K+1)*K ≤ 2*N := by rw [add_mul, one_mul]; have := Nat.div_mul_le_self n K; omega
  have h₂ : (R/K+2)*K ≤ 3*N := by rw [add_mul]; have := Nat.div_mul_le_self R K; omega
  calc
    _ = ((n/K+1)*K)*((R/K+2)*K) := by simp [grid]; ring
    _ ≤ (2*N)*(3*N) := Nat.mul_le_mul h₁ h₂
    _ = _ := by ring
noncomputable def retained {ι : Type*} (s : Finset ι) (mass occ : ι → ℕ) (U : ℕ) (V : ℝ) :=
  s.filter fun b => occ b ≤ U ∧ V ≤ (mass b : ℝ)
theorem truncation_budget {ι : Type*} (s : Finset ι) (mass occ : ι → ℕ) {U : ℕ} {V a : ℝ}
    (ha : 0 ≤ a) (hV : 0 ≤ V) (hc : ∀ b ∈ s, (mass b : ℝ) ≤ a*U) :
    ((∑ b ∈ s, mass b : ℕ) : ℝ) ≤ ((∑ b ∈ retained s mass occ U V, mass b : ℕ) : ℝ) +
      a*((∑ b ∈ s, occ b : ℕ) : ℝ) + V*s.card := by
  classical
  have point (b) (hb : b ∈ s) : (mass b : ℝ) ≤
      (if occ b ≤ U ∧ V ≤ (mass b : ℝ) then (mass b : ℝ) else 0) + a*occ b + V := by
    have hp : 0 ≤ a*(occ b : ℝ) := by positivity
    by_cases ho : occ b ≤ U
    · by_cases hm : V ≤ (mass b : ℝ) <;> simp [ho, hm] <;> linarith
    · have hu : (U:ℝ) ≤ occ b := by exact_mod_cast Nat.le_of_not_ge ho
      have hh := (hc b hb).trans (mul_le_mul_of_nonneg_left hu ha)
      simp [ho]; linarith
  simpa only [Nat.cast_sum, retained, sum_filter, sum_add_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, mul_comm V, Nat.cast_ite, Nat.cast_zero] using sum_le_sum point
noncomputable def width (H G : ℕ) (δ : ℝ) : ℕ := ⌈32*(H:ℝ)*G/δ⌉₊
variable {α μ : Type*} [DecidableEq α] {n R : ℕ} {D : Trace α n R}
namespace Marks
variable (M : Marks D μ)
noncomputable def dense (K l H G : ℕ) (δ : ℝ) : Finset Block :=
  retained (grid n R K) (fun b => (M.owned K l b).card) (fun b => (occupants D.row K l n b).card)
    (width H G δ * K) (δ/48 * (K:ℝ)^2)
@[simp] theorem mem_dense {b : Block} {K l H G : ℕ} {δ : ℝ} : b ∈ M.dense K l H G δ ↔
    b ∈ grid n R K ∧ (occupants D.row K l n b).card ≤ width H G δ * K ∧
      δ/48 * (K:ℝ)^2 ≤ (M.owned K l b).card := mem_filter
theorem quarter_of_bounds {N K l H G : ℕ} {δ : ℝ} (hK : 0 < K) (hl : l < K)
    (hKN : K ≤ N) (hn : n ≤ N) (hR : R ≤ N) (hG : 0 < G) (hδ : 0 < δ)
    (hd : δ*(N:ℝ)^2 ≤ M.all.card) (hcap : M.RankCap H)
    (hkeep : M.all.card ≤ 2*(M.assigned K l).card) (hload : K*D.load K l ≤ 4*G*N^2) :
    M.all.card ≤ 4 * ∑ b ∈ M.dense K l H G δ, (M.owned K l b).card := by
  let a : ℝ := δ*K/(32*G)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have gpos : 0 < (G:ℝ) := by exact_mod_cast hG
  have wbound := Nat.le_ceil (32*(H:ℝ)*G/δ)
  change 32*(H:ℝ)*G/δ ≤ (width H G δ : ℝ) at wbound
  have maxmass : (H:ℝ)*(K:ℝ)^2 ≤ a*((width H G δ * K : ℕ):ℝ) := by
    push_cast
    calc
      _ = a*((32*(H:ℝ)*G/δ)*K) := by dsimp [a]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right wbound (Nat.cast_nonneg _)) ha
  have trunc := truncation_budget (grid n R K) (fun b => (M.owned K l b).card)
    (fun b => (occupants D.row K l n b).card) ha (show 0 ≤ δ/48*(K:ℝ)^2 by positivity)
    (fun b _ => (show ((M.owned K l b).card:ℝ) ≤ (H:ℝ)*(K:ℝ)^2 by
      exact_mod_cast M.card_owned_le hcap hK l b).trans maxmass)
  rw [M.sum_owned_card hl] at trunc
  change ((M.assigned K l).card:ℝ) ≤
    ((∑ b ∈ M.dense K l H G δ, (M.owned K l b).card : ℕ):ℝ) + a*(D.load K l:ℝ) +
      (δ/48*(K:ℝ)^2)*(grid n R K).card at trunc
  have cost : (K:ℝ)*(D.load K l:ℝ) ≤ 4*(G:ℝ)*(N:ℝ)^2 := by exact_mod_cast hload
  have heavy : a*(D.load K l:ℝ) ≤ δ*(N:ℝ)^2/8 := by
    calc
      _ = (δ/(32*(G:ℝ)))*((K:ℝ)*(D.load K l:ℝ)) := by dsimp [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cost (by positivity)
      _ = _ := by field_simp; ring
  have gridcap : ((grid n R K).card:ℝ)*(K:ℝ)^2 ≤ 6*(N:ℝ)^2 := by exact_mod_cast grid_size hKN hn hR
  have light : (δ/48*(K:ℝ)^2)*(grid n R K).card ≤ δ*(N:ℝ)^2/8 := by
    calc
      _ = (δ/48)*(((grid n R K).card:ℝ)*(K:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left gridcap (by positivity)
      _ = _ := by ring
  have keep : (M.all.card:ℝ) ≤ 2*((M.assigned K l).card:ℝ) := by exact_mod_cast hkeep
  exact_mod_cast (show (M.all.card:ℝ) ≤ 4*((∑ b ∈ M.dense K l H G δ, (M.owned K l b).card : ℕ):ℝ) by
    linarith only [hd, keep, heavy, light, trunc])
structure DenseSweep (N K l H G : ℕ) (δ : ℝ) : Prop where
  offset_lt : l < K
  half : M.all.card ≤ 2*(M.assigned K l).card
  cheap : K*D.load K l ≤ 4*(N^2 + D.S + N*D.C)
  quarter : M.all.card ≤ 4 * ∑ b ∈ M.dense K l H G δ, (M.owned K l b).card
  many : M.all.card ≤ 4*H*K^2*(M.dense K l H G δ).card
theorem exists_dense_sweep {N K H G : ℕ} {δ : ℝ} (hK : 2 ≤ K) (hKN : K ≤ N)
    (hn : n ≤ N) (hR : R ≤ N) (hδ : 0 < δ) (hd : δ*(N:ℝ)^2 ≤ M.all.card)
    (hcap : M.RankCap H) (hbudget : N^2 + D.S + N*D.C ≤ G*N^2) :
    ∃ l, M.DenseSweep N K l H G δ := by
  have hG : 0 < G := by
    by_contra! h
    have : G = 0 := by omega
    rw [this, zero_mul] at hbudget
    nlinarith
  obtain ⟨l, hl, keep, cheap⟩ := D.exists_offset_at_scale M hK hKN hn hR
  have cost : K*D.load K l ≤ 4*G*N^2 := by
    simpa only [mul_assoc] using cheap.trans (Nat.mul_le_mul_left 4 hbudget)
  have quarter := M.quarter_of_bounds (by omega) hl hKN hn hR hG hδ hd hcap keep cost
  refine ⟨l, hl, keep, cheap, quarter, quarter.trans ?_⟩
  calc
    _ ≤ 4 * ∑ _b ∈ M.dense K l H G δ, H*K^2 :=
      Nat.mul_le_mul_left _ (sum_le_sum fun b _ => M.card_owned_le hcap (by omega) l b)
    _ = _ := by simp; ring
end Marks
end Erdos104.RankSweep
