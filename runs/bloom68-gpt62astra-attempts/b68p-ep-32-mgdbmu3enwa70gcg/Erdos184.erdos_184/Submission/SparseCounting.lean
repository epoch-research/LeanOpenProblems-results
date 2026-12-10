import Submission.LocalDefs

/-!
# Counting stars in a biclique-free graph

The centers lie in `X` and their neighborhoods lie in `U`. Count each center
along with an unordered set of `k+1` leaves. At most `k` centers can give the
same set of leaves. For `k = 31`, this rules out the logarithmic degree scale
on a quarter of an arbitrarily large `U`.
-/

open SimpleGraph Filter

universe u
namespace Weighted184

open Classical in
/-- A lower degree bound at the centers gives a lower bound on the number of
stars, while `BicFree` gives an upper bound for the same count. -/
theorem bicFree_star_count {V : Type u} [Fintype V] {G : SimpleGraph V} {k d : ℕ}
    (hf : BicFree G (k+1)) {U X : Finset V}
    (hU : ∀ x ∈ X, G.neighborSet x ⊆ U) (hd : ∀ x ∈ X, d ≤ G.degree x) :
    X.card * d.choose (k+1) ≤ U.card.choose (k+1) * k := by
  let r (x : V) (B : Finset V) := B ⊆ G.neighborFinset x
  rw [← Finset.card_powersetCard (k+1) U]
  apply Finset.card_mul_le_card_mul r
  · intro x hx
    have hsub : G.neighborFinset x ⊆ U := fun y hy => hU x hx ((G.mem_neighborFinset x y).mp hy)
    calc
      d.choose (k+1) ≤ (G.degree x).choose (k+1) := Nat.choose_le_choose _ (hd x hx)
      _ = ((G.neighborFinset x).powersetCard (k+1)).card := by simp
      _ ≤ _ := Finset.card_le_card fun B hB => (Finset.mem_bipartiteAbove r).mpr
        ⟨Finset.powersetCard_mono hsub hB, (Finset.mem_powersetCard.mp hB).1⟩
  · intro B hB
    by_contra! h
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq h
    exact hf A B hcard (Finset.mem_powersetCard.mp hB).2 fun x hx y hy =>
      (G.mem_neighborFinset x y).mp (((Finset.mem_bipartiteBelow r).mp (hA hx)).2 hy)

/-- Cancel the common factorial in the star count, and use the lower and
upper power bounds on the falling factorials of `d` and `b`. -/
private lemma power_bound_of_count {b n d : ℕ} (hb : 0 < b) (hsize : b ≤ 4*n)
    (hc : n * d.choose 32 ≤ b.choose 32 * 31) :
    (d + 1 - 32)^32 ≤ 124 * b^31 := by
  have hchoose : b * d.choose 32 ≤ 124 * b.choose 32 := calc
    _ ≤ (4*n) * d.choose 32 := Nat.mul_le_mul_right _ hsize
    _ = 4 * (n * d.choose 32) := Nat.mul_assoc ..
    _ ≤ 4 * (b.choose 32 * 31) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    b * (d + 1 - 32)^32 ≤ b * d.descFactorial 32 := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
    _ = (32 : ℕ).factorial * (b * d.choose 32) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ (32 : ℕ).factorial * (124 * b.choose 32) := Nat.mul_le_mul_left _ hchoose
    _ = 124 * b.descFactorial 32 := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ 124 * b^32 := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)
    _ = b * (124 * b^31) := by ring

private lemma eventually_mul_log_pow_lt (c : ℝ) (n : ℕ) :
    ∀ᶠ b : ℕ in atTop, c * Real.log ((b : ℝ)+2)^n < b := by
  have ht : Tendsto (fun b : ℕ => (b : ℝ)+2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ho := ((Real.isLittleO_pow_log_id_atTop (n := n)).const_mul_left c).comp_tendsto ht
  filter_upwards [ho.def (show (0 : ℝ) < 1/2 by norm_num), eventually_gt_atTop (2 : ℕ)] with b h hb
  change ‖c * Real.log ((b : ℝ)+2)^n‖ ≤ 1/2 * ‖(b : ℝ)+2‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)+2)] at h
  have hb' : (2 : ℝ) < b := by exact_mod_cast hb
  exact (le_abs_self _).trans_lt (h.trans_lt (by linarith))

/-- For large `b` the bound from counting is incompatible with
`d ≥ b / (24 * log(b+2)^2)`. -/
private lemma eventually_not_sparse_scale :
    ∀ᶠ b : ℕ in atTop, ∀ d : ℕ, logScale 2 b d → ¬ (d+1-32)^32 ≤ 124 * b^31 := by
  filter_upwards [eventually_mul_log_pow_lt (24*62) 2,
    eventually_mul_log_pow_lt (124*48^32) 64, eventually_gt_atTop (0 : ℕ)] with b hsmall hlarge hb
  intro d hs hc
  let L := Real.log ((b : ℝ)+2)
  change 24*62*L^2 < (b : ℝ) at hsmall
  change 124*48^32*L^64 < (b : ℝ) at hlarge
  have hs' : (b : ℝ) ≤ 24 * (d : ℝ) * L^2 := by simpa only [logScale, Real.rpow_two] using hs
  have hd : 62 ≤ d := by
    by_contra! h
    have h' : (d : ℝ) ≤ 62 := by exact_mod_cast h.le
    exact hsmall.not_ge (hs'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h' (by norm_num)) (sq_nonneg L)))
  let a := d+1-32
  have hda : d ≤ 2*a := by dsimp [a]; omega
  have hda' : (d : ℝ) ≤ 2*(a : ℝ) := by exact_mod_cast hda
  have hba : (b : ℝ) ≤ (a : ℝ)*(48*L^2) := calc
    _ ≤ 24 * (d : ℝ) * L^2 := hs'
    _ ≤ 24 * (2*(a : ℝ)) * L^2 := by gcongr
    _ = _ := by ring
  have hca : (a : ℝ)^32 ≤ 124*(b : ℝ)^31 := by exact_mod_cast hc
  have hp : (b : ℝ)^31 * b ≤ (b : ℝ)^31 * (124*48^32*L^64) := calc
    _ = (b : ℝ)^32 := (pow_succ _ 31).symm
    _ ≤ ((a : ℝ)*(48*L^2))^32 := pow_le_pow_left₀ (Nat.cast_nonneg _) hba _
    _ = (a : ℝ)^32 * (48*L^2)^32 := mul_pow ..
    _ ≤ (124*(b : ℝ)^31) * (48*L^2)^32 := mul_le_mul_of_nonneg_right hca (by positivity)
    _ = _ := by ring
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  exact hlarge.not_ge (le_of_mul_le_mul_left hp (by positivity))

open Classical in
/-- Uniform bound on the order of a closed neighborhood region if a quarter
of its vertices are targets meeting `logScale 2`. One need not induce a new
graph: the degrees in this statement are ambient degrees. -/
theorem bicFree_logScale_bound : ∃ B : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    BicFree G 32 → ∀ U X : Finset V, U.card ≤ 4*X.card →
    (∀ x ∈ X, G.neighborSet x ⊆ U ∧ logScale 2 U.card (G.degree x)) → U.card ≤ B := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp eventually_not_sparse_scale
  refine ⟨B, ?_⟩
  intro V _ G hf U X hsize ht
  by_contra! h
  have hb : 0 < U.card := by omega
  obtain ⟨x, hx, hmin⟩ := X.exists_min_image (fun x => G.degree x) (Finset.card_pos.mp (by omega))
  exact hB _ h.le _ (ht x hx).2 (power_bound_of_count hb hsize
    (bicFree_star_count (k := 31) hf (fun y hy => (ht y hy).1) hmin))

end Weighted184
