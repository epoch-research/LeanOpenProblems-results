import FormalConjecturesUtil

/-! Summable decreasing vertex weights and a cardinality estimate for a set of small weight. -/

open Filter

namespace Erdos184.Weighting

noncomputable section

abbrev p : ℝ := 4001 / 4000
abbrev q : ℝ := 999 / 1000

def w (d : ℕ) : ℝ := ((d : ℝ) + 1) ^ (-p)

theorem w_pos (d : ℕ) : 0 < w d := Real.rpow_pos_of_pos (by positivity) _
theorem w_antitone : Antitone w := by
  intro i j hij
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (Nat.succ_le_succ hij)) (by norm_num [p])

def Phi (d : ℕ) : ℝ := ∑ i ∈ Finset.range d, w (i + 1)

theorem Phi_nonneg (d : ℕ) : 0 ≤ Phi d := Finset.sum_nonneg fun _ _ ↦ (w_pos _).le

theorem Phi_mono : Monotone Phi := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ (w_pos _).le

@[simp] theorem Phi_succ (d : ℕ) : Phi (d+1) = Phi d + w (d+1) := Finset.sum_range_succ _ _

theorem Phi_drop {b d : ℕ} (h : b < d) : Phi b + w d ≤ Phi d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  rw [Phi_succ]
  exact add_le_add_left (Phi_mono (Nat.le_of_lt_succ h)) _

def M : ℝ := ∑' i : ℕ, w (i + 1)

theorem Phi_le_M (d : ℕ) : Phi d ≤ M := by
  apply Summable.sum_le_tsum _ (fun i _ ↦ (w_pos _).le)
  have hs := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-p)) 2).mpr
    (Real.summable_nat_rpow.mpr (by norm_num [p]))
  simpa only [w, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, Nat.reduceAdd,
    one_add_one_eq_two] using hs

theorem M_nonneg : 0 ≤ M := (Phi_nonneg 0).trans (Phi_le_M 0)

def threshold (r : ℕ) : ℝ := 1000 * (16 * (r : ℝ)) ^ q

private theorem threshold_asymp : ∀ᶠ r : ℕ in atTop, 4 * (threshold r + 1) ^ p ≤ r := by
  let C : ℝ := 1000 * (16:ℝ)^q + 1
  have hgap : 0 < 1 - q*p := by norm_num [q,p]
  have ht : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ (1 - q*p)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop (4 * C^p)] with r hr hbig
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hr1
  have hT : threshold r + 1 ≤ C * (r:ℝ)^q := by
    dsimp [threshold,C]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hr0.le]
    nlinarith [Real.one_le_rpow hr1 (by norm_num [q] : 0 ≤ q)]
  calc
    4 * (threshold r + 1)^p ≤ 4 * (C*(r:ℝ)^q)^p := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow _ hT (by norm_num [p]); unfold threshold; positivity
    _ = 4 * C^p * (r:ℝ)^(q*p) := by
      rw [Real.mul_rpow (by dsimp [C]; positivity) (Real.rpow_nonneg hr0.le _),
        ← Real.rpow_mul hr0.le, mul_assoc]
    _ ≤ (r:ℝ)^(1 - q*p) * (r:ℝ)^(q*p) :=
      mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hr0.le _)
    _ = r := by rw [← Real.rpow_add hr0]; simp

/-- There is a uniform cutoff: in any sufficiently large finite set of weight at most two,
    at least half the vertices have parameter above `threshold`. -/
theorem exists_cutoff : ∃ N : ℕ, ∀ {V : Type*} (R : Finset V) (d : V → ℕ),
    N ≤ R.card → (∑ v ∈ R, w (d v)) ≤ 2 →
    ∃ S ⊆ R, R.card ≤ 2 * S.card ∧ ∀ v ∈ S, threshold R.card ≤ d v := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp threshold_asymp
  refine ⟨N, ?_⟩
  intro V R d hR hsum
  let S := R.filter fun v ↦ threshold R.card ≤ d v
  let B := R.filter fun v ↦ ¬threshold R.card ≤ d v
  have hSB : S.card + B.card = R.card := Finset.card_filter_add_card_filter_not _
  let F := (threshold R.card + 1)^p
  have hF : 0 < F := by unfold F threshold; positivity
  have hsmall : (B.card : ℝ) ≤ 2 * F := by
    have hB : ∑ v ∈ B, F⁻¹ ≤ ∑ v ∈ R, w (d v) := calc
      _ ≤ ∑ v ∈ B, w (d v) := by
        apply Finset.sum_le_sum
        intro v hv
        have h := lt_of_not_ge (Finset.mem_filter.mp hv).2
        dsimp [F]; unfold w
        rw [← Real.rpow_neg (by unfold threshold; positivity : 0 ≤ threshold R.card + 1)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num [p])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ (w_pos _).le
    have hb' := hB.trans hsum
    simpa only [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_iff₀ hF] using hb'
  have hlarge := hN R.card hR
  change 4*F ≤ (R.card:ℝ) at hlarge
  have hcard : 2 * B.card ≤ R.card := by exact_mod_cast (show 2*(B.card:ℝ) ≤ (R.card:ℝ) by linarith)
  exact ⟨S, Finset.filter_subset _ _, by omega, fun v hv ↦ (Finset.mem_filter.mp hv).2⟩

end
end Erdos184.Weighting
