import FormalConjecturesUtil

/-!
# Upper Bound and Asymptotic Reduction for Erdős Problem 1083

This file establishes basic properties of `minimalDistinctDistances (ℝ^d) n`, constructs the
finite integer grid `G(d, m) ⊆ ℝ^d` to prove the polynomial and asymptotic upper bounds on
`minimalDistinctDistances (ℝ^d) n`, and proves the asymptotic reduction theorem relating
lower bounds of the form `n ^ (2 / d - ε)` to the `n ^ (2 / d - o(1))` formulation in
Erdős Problem 1083.
-/

open Filter
open scoped EuclideanGeometry Finset

namespace Erdos1083

theorem infinite_euclideanSpace {d : ℕ} (hd : 1 ≤ d) : Infinite (ℝ^d) := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine Infinite.of_injective (fun k : ℕ ↦ WithLp.toLp 2 (fun _ : Fin d ↦ (k : ℝ))) ?_
  intro a b hab
  have h := congr_fun (congr_arg WithLp.ofLp hab) i₀
  exact Nat.cast_injective h

theorem minimalDistinctDistances_set_nonempty {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    {m : ℕ | ∃ points : Finset (ℝ^d), #points = n ∧ distinctDistances points = m}.Nonempty := by
  have : Infinite (ℝ^d) := infinite_euclideanSpace hd
  obtain ⟨points, hcard⟩ := Infinite.exists_subset_card_eq (ℝ^d) n
  exact ⟨distinctDistances points, points, hcard, rfl⟩

theorem minimalDistinctDistances_le {X : Type*} [MetricSpace X] (points : Finset X) :
    minimalDistinctDistances X (#points) ≤ distinctDistances points :=
  Nat.sInf_le ⟨points, rfl, rfl⟩

theorem minimalDistinctDistances_le_of_card_eq {X : Type*} [MetricSpace X] {n : ℕ}
    (points : Finset X) (h : #points = n) :
    minimalDistinctDistances X n ≤ distinctDistances points :=
  h ▸ minimalDistinctDistances_le points

theorem distinctDistances_mono {X : Type*} [MetricSpace X] {s t : Finset X} (h : s ⊆ t) :
    distinctDistances s ≤ distinctDistances t := by
  unfold distinctDistances distanceSet
  exact Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono h))

theorem one_le_distinctDistances {X : Type*} [MetricSpace X] {points : Finset X}
    (h : 2 ≤ #points) : 1 ≤ distinctDistances points := by
  rw [distinctDistances, distanceSet, Finset.one_le_card]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  exact Finset.Nonempty.image ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩ _

theorem one_le_minimalDistinctDistances {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    1 ≤ minimalDistinctDistances (ℝ^d) n := by
  rw [minimalDistinctDistances]
  refine le_csInf (minimalDistinctDistances_set_nonempty hd n) ?_
  rintro m ⟨points, rfl, rfl⟩
  exact one_le_distinctDistances hn

open Classical in
/-- The finite `d`-dimensional grid `G(d, m)` of points in `ℝ^d` whose coordinates lie in
`{0, 1, ..., m - 1}`. -/
noncomputable def grid (d m : ℕ) : Finset (ℝ^d) :=
  (Fintype.piFinset fun _ : Fin d ↦ (Finset.range m).image (Nat.cast : ℕ → ℝ)).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm.toEmbedding

/-- Notation alias `G(d, m)` for `grid d m`. -/
noncomputable abbrev G (d m : ℕ) : Finset (ℝ^d) := grid d m

open Classical in
theorem mem_grid_iff {d m : ℕ} {x : ℝ^d} :
    x ∈ grid d m ↔ ∀ i : Fin d, x.ofLp i ∈ (Finset.range m).image (Nat.cast : ℕ → ℝ) := by
  simp [grid, Fintype.mem_piFinset]

theorem card_grid (d m : ℕ) : #(grid d m) = m ^ d := by
  classical
  rw [grid, Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

lemma natCast_sub_sq_mem {m a b : ℕ} (ha : a < m) (hb : b < m) :
    ∃ k : ℕ, k ≤ m ^ 2 ∧ ((a : ℝ) - (b : ℝ)) ^ 2 = (k : ℝ) := by
  rcases le_total a b with hab | hba
  · refine ⟨(b - a) ^ 2, ?_, ?_⟩
    · exact Nat.pow_le_pow_left (by omega) 2
    · have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
      push_cast
      rw [hsub]
      ring
  · refine ⟨(a - b) ^ 2, ?_, ?_⟩
    · exact Nat.pow_le_pow_left (by omega) 2
    · have hsub : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
      push_cast
      rw [hsub]

open Classical in
theorem dist_sq_mem_image_range_of_mem_grid {d m : ℕ} {x y : ℝ^d}
    (hx : x ∈ grid d m) (hy : y ∈ grid d m) :
    (dist x y) ^ 2 ∈ (Finset.range (d * m ^ 2 + 1)).image (Nat.cast : ℕ → ℝ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have hcoord : ∀ i : Fin d, ∃ k : ℕ, k ≤ m ^ 2 ∧ dist (x.ofLp i) (y.ofLp i) ^ 2 = (k : ℝ) := by
    intro i
    have hxi := mem_grid_iff.mp hx i
    have hyi := mem_grid_iff.mp hy i
    rw [Finset.mem_image] at hxi hyi
    obtain ⟨a, ha, hxa⟩ := hxi
    obtain ⟨b, hb, hyb⟩ := hyi
    rw [Finset.mem_range] at ha hb
    rw [← hxa, ← hyb, Real.dist_eq, sq_abs]
    exact natCast_sub_sq_mem ha hb
  choose k hk_le hk_eq using hcoord
  rw [Finset.mem_image]
  refine ⟨∑ i : Fin d, k i, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    calc ∑ i : Fin d, k i
        ≤ ∑ _i : Fin d, m ^ 2 := Finset.sum_le_sum fun i _ ↦ hk_le i
      _ = d * m ^ 2 := by simp
  · push_cast
    exact (Finset.sum_congr rfl fun i _ ↦ hk_eq i).symm

theorem distinctDistances_le_of_subset_grid {d m : ℕ} {points : Finset (ℝ^d)}
    (hsub : points ⊆ grid d m) :
    distinctDistances points ≤ d * m ^ 2 + 1 := by
  classical
  have hdist_sub : distanceSet points ⊆
      ((Finset.range (d * m ^ 2 + 1)).image (Nat.cast : ℕ → ℝ)).image Real.sqrt := by
    intro r hr
    rw [distanceSet, Finset.mem_image] at hr
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hr
    rw [Finset.mem_offDiag] at hxy
    have hsq := dist_sq_mem_image_range_of_mem_grid (hsub hxy.1) (hsub hxy.2.1)
    rw [Finset.mem_image]
    exact ⟨(dist x y) ^ 2, hsq, Real.sqrt_sq dist_nonneg⟩
  calc distinctDistances points
      ≤ #(((Finset.range (d * m ^ 2 + 1)).image (Nat.cast : ℕ → ℝ)).image Real.sqrt) :=
        Finset.card_le_card hdist_sub
    _ ≤ #((Finset.range (d * m ^ 2 + 1)).image (Nat.cast : ℕ → ℝ)) := Finset.card_image_le
    _ ≤ #(Finset.range (d * m ^ 2 + 1)) := Finset.card_image_le
    _ = d * m ^ 2 + 1 := Finset.card_range _

theorem minimalDistinctDistances_le_of_le_pow {d m n : ℕ} (h : n ≤ m ^ d) :
    minimalDistinctDistances (ℝ^d) n ≤ d * m ^ 2 + 1 := by
  rw [← card_grid d m] at h
  obtain ⟨points, hsub, hcard⟩ := Finset.exists_subset_card_eq h
  exact (minimalDistinctDistances_le_of_card_eq points hcard).trans
    (distinctDistances_le_of_subset_grid hsub)

lemma le_floor_rpow_add_one_pow {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n ≤ (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) + 1) ^ d := by
  set m := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm_ge : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one _)
  have hpow : (n : ℝ) ≤ (m : ℝ) ^ (d : ℝ) := by
    calc (n : ℝ)
        = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (n : ℝ) ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
          rw [div_mul_cancel₀ 1 (ne_of_gt hd_pos)]
      _ = ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
          Real.rpow_mul (Nat.cast_nonneg n) _ _
      _ ≤ (m : ℝ) ^ (d : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hm_ge (le_of_lt hd_pos)
  rw [Real.rpow_natCast, ← Nat.cast_pow] at hpow
  exact Nat.cast_le.mp hpow

theorem minimalDistinctDistances_upper_bound {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (_hn : 1 ≤ n) :
    (minimalDistinctDistances (ℝ^d) n : ℝ) ≤
      (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ 2 + 1 := by
  set m := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) + 1
  have hnat : minimalDistinctDistances (ℝ^d) n ≤ d * m ^ 2 + 1 :=
    minimalDistinctDistances_le_of_le_pow (le_floor_rpow_add_one_pow hd n)
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1 := by
    dsimp [m]
    push_cast
    gcongr
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc (minimalDistinctDistances (ℝ^d) n : ℝ)
      ≤ ((d * m ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (d : ℝ) * (m : ℝ) ^ 2 + 1 := by push_cast; ring
    _ ≤ (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ 2 + 1 := by gcongr

theorem eventually_minimalDistinctDistances_le_rpow {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) + ε) := by
  have hev_rpow : ∀ᶠ n : ℕ in atTop, 4 * (d : ℝ) + 1 ≤ (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * (d : ℝ) + 1)
  filter_upwards [eventually_ge_atTop 1, hev_rpow] with n hn hlarge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow hn_ge_one (by positivity)
  have hsq : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1 ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by linarith
    have h2 : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ 2 ≤
        (2 * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := by
      gcongr
    have h3 : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      push_cast
      ring_nf
    calc ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ 2
        ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := h2
      _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := by ring
      _ = 4 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by rw [h3]
  have hrpow2_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow hn_ge_one (by positivity)
  calc (minimalDistinctDistances (ℝ^d) n : ℝ)
      ≤ (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ 2 + 1 :=
        minimalDistinctDistances_upper_bound hd hn
    _ ≤ (d : ℝ) * (4 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ))) + (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
        gcongr
    _ = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (4 * (d : ℝ) + 1) := by ring
    _ ≤ (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ε := by gcongr
    _ = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) + ε) := (Real.rpow_add hn_pos _ _).symm

/-- The exponent error term `o(d, n) = 2 / d - log f_d(n) / log n` in Erdős Problem 1083. -/
noncomputable def o (d : ℕ) (n : ℕ) : ℝ :=
  (2 : ℝ) / (d : ℝ) - Real.log (minimalDistinctDistances (ℝ^d) n : ℝ) / Real.log (n : ℝ)

theorem minimalDistinctDistances_eq_rpow_sub_o {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o d n) := by
  have hM_ge_one : 1 ≤ minimalDistinctDistances (ℝ^d) n :=
    one_le_minimalDistinctDistances hd hn
  have hM_pos : (0 : ℝ) < (minimalDistinctDistances (ℝ^d) n : ℝ) := by positivity
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hsub : (2 : ℝ) / (d : ℝ) - o d n =
      Real.log (minimalDistinctDistances (ℝ^d) n : ℝ) / Real.log (n : ℝ) := by
    unfold o
    ring
  rw [hsub, Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ (ne_of_gt hlog_pos),
    Real.exp_log hM_pos]

theorem eventually_minimalDistinctDistances_eq_rpow_sub_o {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o d n) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact minimalDistinctDistances_eq_rpow_sub_o hd hn

theorem o_isLittleO_one_of_eventually_ge_rpow {d : ℕ} (hd : 1 ≤ d)
    (h_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ)) :
    o d =o[atTop] (1 : ℕ → ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,
    eventually_minimalDistinctDistances_le_rpow hd hε,
    h_lower ε hε] with n hn h_up h_low
  have hM_ge_one : 1 ≤ minimalDistinctDistances (ℝ^d) n :=
    one_le_minimalDistinctDistances hd hn
  have hM_pos : (0 : ℝ) < (minimalDistinctDistances (ℝ^d) n : ℝ) := by positivity
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have h_log_up : Real.log (minimalDistinctDistances (ℝ^d) n : ℝ) / Real.log (n : ℝ) ≤
      (2 : ℝ) / (d : ℝ) + ε := by
    rw [div_le_iff₀ hlog_pos, ← Real.log_rpow hn_pos]
    exact Real.log_le_log hM_pos h_up
  have h_log_low : (2 : ℝ) / (d : ℝ) - ε ≤
      Real.log (minimalDistinctDistances (ℝ^d) n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos, ← Real.log_rpow hn_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) h_low
  simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_le]
  unfold o
  constructor <;> linarith

theorem erdos_1083_of_eventually_ge_rpow {d : ℕ} (hd : 3 ≤ d)
    (h_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) := by
  have hd1 : 1 ≤ d := by omega
  exact ⟨o d, o_isLittleO_one_of_eventually_ge_rpow hd1 h_lower,
    eventually_minimalDistinctDistances_eq_rpow_sub_o hd1⟩

end Erdos1083
