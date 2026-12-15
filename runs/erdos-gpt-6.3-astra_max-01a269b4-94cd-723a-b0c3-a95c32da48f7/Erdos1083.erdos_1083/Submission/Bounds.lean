import FormalConjecturesUtil

/-! # The grid construction and the passage from bounds to the exponent -/

open Filter Finset
open scoped EuclideanGeometry

namespace Erdos1083

private theorem grid_coord {k : ℕ} (x y : Fin k) :
    ∃ a : ℕ, a ≤ k ∧ (a : ℝ) = dist (x.val : ℝ) (y.val : ℝ) := by
  rw [Real.dist_eq]
  rcases le_total x.val y.val with h | h
  · refine ⟨y.val - x.val, by omega, ?_⟩
    rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · refine ⟨x.val - y.val, by omega, ?_⟩
    rw [Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

/-- One can take any `n` of the `k^d` lattice points; the squared distances
are integers in `[0, d * k^2]`. -/
theorem grid {n k d : ℕ} (h : n ≤ k ^ d) :
    ∃ s : Finset (ℝ^d), #s = n ∧ distinctDistances s ≤ d * k ^ 2 + 1 := by
  classical
  let g : (Fin d → Fin k) → ℝ^d := fun x => WithLp.toLp 2 fun i => ((x i).val : ℝ)
  have ginj : Function.Injective g := by
    intro x y e
    funext i
    apply Fin.ext
    have h' : ((x i).val : ℝ) = (y i).val := congrArg (fun z : ℝ^d => z i) e
    exact_mod_cast h'
  have hn : n ≤ #(univ.image g) := by
    rw [card_image_of_injective _ ginj]
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using h
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq hn
  refine ⟨s, hc, ?_⟩
  let t := (range (d * k ^ 2 + 1)).image fun j : ℕ => Real.sqrt (j : ℝ)
  have ht : distanceSet s ⊆ t := by
    intro r hr
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hr
    obtain ⟨hx, hy, -⟩ := mem_offDiag.mp hxy
    obtain ⟨u, -, rfl⟩ := mem_image.mp (hs hx)
    obtain ⟨v, -, rfl⟩ := mem_image.mp (hs hy)
    choose a ha he using fun i => grid_coord (u i) (v i)
    apply mem_image.mpr
    refine ⟨∑ i, a i ^ 2, mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
        (sum_le_card_nsmul univ (fun i => a i ^ 2) (k ^ 2) fun i _ => Nat.pow_le_pow_left (ha i) 2)
    · simp only [g, EuclideanSpace.dist_eq, Nat.cast_sum, Nat.cast_pow, he]
  exact (card_le_card ht).trans (card_image_le.trans_eq (card_range _))

/-- An explicit upper bound, using side length `⌈n^(1/d)⌉`. -/
theorem grid_bound {n d : ℕ} (hd : 0 < d) (hn : 1 ≤ n) :
    (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ (4 * d + 1 : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) := by
  let r : ℝ := (n : ℝ) ^ (d : ℝ)⁻¹
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hr' : 0 ≤ r := by linarith
  have hk : n ≤ ⌈r⌉₊ ^ d := by
    have hh : (n : ℝ) ≤ (⌈r⌉₊ : ℝ) ^ d := calc
      (n : ℝ) = r ^ d := (Real.rpow_inv_natCast_pow (by positivity) hd.ne').symm
      _ ≤ _ := pow_le_pow_left₀ hr' (Nat.le_ceil r) _
    exact_mod_cast hh
  obtain ⟨s, hs, hs'⟩ := grid hk
  have hb : minimalDistinctDistances (ℝ^d) n ≤ d * ⌈r⌉₊ ^ 2 + 1 :=
    (Nat.sInf_le (show distinctDistances s ∈ {a : ℕ | ∃ s : Finset (ℝ^d),
      #s = n ∧ distinctDistances s = a} from ⟨s, hs, rfl⟩)).trans hs'
  have he : (n : ℝ) ^ (2 / (d : ℝ)) = r ^ 2 := by
    rw [show 2 / (d : ℝ) = (d : ℝ)⁻¹ * (↑(2 : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_mul_natCast (by positivity) _ _
  rw [he]
  calc
    _ ≤ (d : ℝ) * (⌈r⌉₊ : ℝ) ^ 2 + 1 := by exact_mod_cast hb
    _ ≤ (d : ℝ) * (2 * r) ^ 2 + r ^ 2 := by
      gcongr
      · linarith [Nat.ceil_lt_add_one hr']
      · nlinarith
    _ = _ := by ring

/-- A lower bound for every finite set in a dimension suffices. -/
theorem asymptotic_of_lower {d : ℕ} (hd : 0 < d)
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ s : Finset (ℝ^d), #s = n → (n : ℝ) ^ ((2 : ℝ) / d - ε) ≤ distinctDistances s) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / d - o n) := by
  let f : ℕ → ℝ := fun n => minimalDistinctDistances (ℝ^d) n
  let a : ℝ := 2 / d
  have hlo (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - ε) ≤ f n := by
    filter_upwards [lower ε hε] with n hn
    have hex : {m : ℕ | ∃ s : Finset (ℝ^d), #s = n ∧ distinctDistances s = m}.Nonempty := by
      obtain ⟨s, hs, -⟩ := grid (show n ≤ n ^ d from Nat.le_self_pow hd.ne' _)
      exact ⟨_, s, hs, rfl⟩
    obtain ⟨s, hs, he⟩ := Nat.sInf_mem hex
    have : f n = (distinctDistances s : ℝ) := congrArg Nat.cast he.symm
    rw [this]
    exact hn s hs
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < f n := by
    filter_upwards [hlo 1 one_pos, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hn
  have hup (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ) ^ (a + ε) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (4 * (d : ℝ) + 1)),
      eventually_ge_atTop (1 : ℕ)] with n hn hn'
    rw [Real.rpow_add (by positivity), mul_comm]
    exact (grid_bound hd hn').trans (mul_le_mul_of_nonneg_right hn (by positivity))
  refine ⟨fun n => a - Real.log (f n) / Real.log n, ?_, ?_⟩
  · apply (Asymptotics.isLittleO_one_iff ℝ).mpr
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hlo (ε/2) (half_pos hε), hup (ε/2) (half_pos hε), hpos,
      eventually_gt_atTop (1 : ℕ)] with n hn hN hfn hn'
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn'
    have hn0 : 0 < (n : ℝ) := by linarith
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hn
    have hu := Real.log_le_log hfn hN
    rw [Real.log_rpow hn0] at hl hu
    have hl' := (le_div_iff₀ (Real.log_pos hn1)).mpr hl
    have hu' := (div_le_iff₀ (Real.log_pos hn1)).mpr hu
    rw [Real.dist_eq, sub_zero, abs_sub_lt_iff]
    constructor <;> linarith
  · filter_upwards [hpos, eventually_gt_atTop (1 : ℕ)] with n hfn hn
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
    change f n = (n : ℝ) ^ (a - (a - Real.log (f n) / Real.log n))
    rw [sub_sub_cancel, Real.rpow_def_of_pos (by linarith : 0 < (n : ℝ)),
      mul_div_cancel₀ _ (Real.log_pos hn1).ne', Real.exp_log hfn]

end Erdos1083
