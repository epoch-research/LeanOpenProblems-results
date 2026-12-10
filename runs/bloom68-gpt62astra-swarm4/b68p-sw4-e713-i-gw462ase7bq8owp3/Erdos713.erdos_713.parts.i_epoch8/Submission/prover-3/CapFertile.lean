import Submission.CapFertileLimits
import Submission.CapStats

/-! The weighted barrier and closure in the common `Cap713.Stats` normalization,
for arbitrary order nets tending to infinity. The conditional statements explicitly
accept the bounded-pool lemma; the prepared versions discharge it by screened grafts. -/
namespace Cap713.Sample
open Finset SimpleGraph Filter
open scoped Classical Topology
noncomputable section
variable {n : ℕ}

lemma stats_high_eq (G : Graph n) : Stats.high t G = rootWeight G (fun p q => t+2 ≤ code G p q)/(n:ℝ)^2 := rfl
lemma stats_low_eq (G : Graph n) : Stats.low G = rootWeight G (fun p q => code G p q ≤ 2)/(n:ℝ)^2 := rfl

lemma stats_openMass_eq (G : Graph n) : Stats.openMass t G = openWeight G / ((t:ℝ)*(n:ℝ)^2) := by
  unfold Stats.openMass Stats.wedge Stats.avg2 openWeight rootSum
  rw [← div_div]; congr 1; rw [sum_div]; apply sum_congr rfl; intro p _
  rw [sum_div]; apply sum_congr rfl; intro q _
  change (if RegularCode G p q then _ / (t:ℝ) else 0) = (if RegularCode G p q then _ else 0) / t
  by_cases h : RegularCode G p q <;> simp only [h,if_true,if_false,zero_div]
  rfl

lemma normalized_high_le {G : Graph n} {ε : ℝ} (hn : 0<n)
    (h : rootWeight G (fun p q => t+2 ≤ code G p q) ≤ 16*rootWeight G (fun p q => code G p q ≤ 2) + ε*(n:ℝ)^2) :
    Stats.high t G ≤ 16*Stats.low G + ε := by
  rw [stats_high_eq,stats_low_eq]
  apply (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma normalized_open_le {G : Graph n} {ε : ℝ} (hn : 0<n) (h : openWeight G ≤ ε*(n:ℝ)^2) :
    openWeight G/(n:ℝ)^2 ≤ ε := (div_le_iff₀ (by positivity)).mpr h

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}

/-- The conditional high-barrier in *unnormalized* ordered wedge weight. -/
theorem high_weight_of_sparsePools (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (C : ℝ → ℕ) (hp : ∀ᶠ i in F, Prepared (G i) a b C)
    (hsparse : SparsePools F G) (ε : ℝ) (hε : 0<ε) : ∀ᶠ i in F,
      rootWeight (G i) (fun p q => t+2 ≤ code (G i) p q) ≤
        16*rootWeight (G i) (fun p q => code (G i) p q ≤ 2) + ε*(N i:ℝ)^2 := by
  obtain ⟨K,η,β,hη,hβ,h⟩ := eventually_high_reduction a b ε ha hb hε C
  filter_upwards [hn.eventually h,hp,hsparse K η β hη hβ] with i hi hp' hd
  exact hi _ hp' hd

/-- The ordered-pair bounded-pool lemma suffices for an estimate in *wedge weight*,
even when diverging codegrees carry potentially nonnegligible weight. -/
theorem high_of_sparsePools (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (C : ℝ → ℕ) (hp : ∀ᶠ i in F, Prepared (G i) a b C)
    (hsparse : SparsePools F G) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ i in F, Stats.high t (G i) ≤ 16*Stats.low (G i) + ε := by
  filter_upwards [high_weight_of_sparsePools G hn a b ha hb C hp hsparse ε hε,hn.eventually_gt_atTop 0] with i hi hpos
  exact normalized_high_le hpos hi

/-- Closure before dividing by the fixed cap: the sum of open fractions is o(n²).
Only the two degree bounds and bounded-pool sparsity are required here. -/
theorem tendsto_openWeight_of_sparsePools (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (a b : ℝ) (ha : 0<a) (hl : ∀ᶠ i in F, ∀ v, 0<(G i).degree v → a*Real.sqrt (N i) ≤ (G i).degree v)
    (hu : ∀ᶠ i in F, ∀ v, (G i).degree v ≤ b*Real.sqrt (N i)) (hsparse : SparsePools F G) :
    Tendsto (fun i => openWeight (G i)/(N i:ℝ)^2) F (𝓝 0) := by
  apply tendsto_order.mpr; constructor
  · intro c hc; exact Eventually.of_forall (fun i => hc.trans_le (div_nonneg (openWeight_nonneg _) (sq_nonneg _)))
  intro ε hε
  obtain ⟨η,β,hη,hβ,h⟩ := eventually_open_reduction a b (ε/2) ha (half_pos hε)
  filter_upwards [hn.eventually h,hl,hu,hsparse (t+1) η β hη hβ,hn.eventually_gt_atTop 0] with i hi hlo hhi hd hpos
  exact (normalized_open_le hpos (hi _ hlo hhi hd)).trans_lt (half_lt_self hε)

theorem tendsto_openMass_of_sparsePools (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (a b : ℝ) (ha : 0<a) (hl : ∀ᶠ i in F, ∀ v, 0<(G i).degree v → a*Real.sqrt (N i) ≤ (G i).degree v)
    (hu : ∀ᶠ i in F, ∀ v, (G i).degree v ≤ b*Real.sqrt (N i)) (hsparse : SparsePools F G) :
    Tendsto (fun i => Stats.openMass t (G i)) F (𝓝 0) := by
  have h := (tendsto_openWeight_of_sparsePools G hn a b ha hl hu hsparse).div_const (t:ℝ)
  simpa only [stats_openMass_eq,div_div,mul_comm (t:ℝ),zero_div] using h

/-- Actual prepared-net barrier (the bounded-pool estimate has been discharged). -/
theorem prepared_barrier (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (C : ℝ → ℕ) (hp : ∀ᶠ i in F, Prepared (G i) a b C) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ i in F, Stats.high t (G i) ≤ 16*Stats.low (G i) + ε :=
  high_of_sparsePools G hn a b ha hb C hp (sparsePools_prepared G hn a b ha hb C hp)

/-- Actual prepared-net closure (the bounded-pool estimate has been discharged). -/
theorem prepared_openMass (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (C : ℝ → ℕ) (hp : ∀ᶠ i in F, Prepared (G i) a b C) :
    Tendsto (fun i => Stats.openMass t (G i)) F (𝓝 0) :=
  tendsto_openMass_of_sparsePools G hn a b ha (hp.mono fun _ h => h.lower) (hp.mono fun _ h => h.upper)
    (sparsePools_prepared G hn a b ha hb C hp)

/-- Uniform finite-order version, useful when diagonalizing the degree-preparation
losses. Neither the order threshold nor the dense-pool choices depend on the host. -/
theorem eventually_prepared_barrier (a b ε : ℝ) (ha : 0<a) (hb : 0<b) (hε : 0<ε) (C : ℝ → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, Prepared G a b C → Stats.high t G ≤ 16*Stats.low G + ε := by
  obtain ⟨K,η,β,hη,hβ,h⟩ := eventually_high_reduction a b ε ha hb hε C
  filter_upwards [h,eventually_prepared_sparse a b ha hb C K η β hη hβ,eventually_gt_atTop (0:ℕ)] with n hi hd hn
  intro G hp; exact normalized_high_le hn (hi _ hp (hd _ hp))

theorem eventually_prepared_openMass (a b ε : ℝ) (ha : 0<a) (hb : 0<b) (hε : 0<ε) (C : ℝ → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, Prepared G a b C → Stats.openMass t G ≤ ε := by
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr (by decide)
  obtain ⟨η,β,hη,hβ,h⟩ := eventually_open_reduction a b (ε*t) ha (mul_pos hε ht)
  filter_upwards [h,eventually_prepared_sparse a b ha hb C (t+1) η β hη hβ,eventually_gt_atTop (0:ℕ)] with n hi hd hn
  intro G hp; rw [stats_openMass_eq,div_le_iff₀ (mul_pos ht (by positivity))]
  exact (hi G hp.lower hp.upper (hd G hp)).trans_eq (mul_assoc ..)

end
end Cap713.Sample
