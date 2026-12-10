import FormalConjecturesUtil

/-!
# Degree potential and the high-degree set

The price of removing an incidence at degree `d` is `weight d`. The cumulative
price at a vertex is bounded by a convergent p-series, regardless of its degree.
-/

open Filter
open scoped BigOperators

namespace EG

/-- Price charged when a vertex of degree `d` loses an incident edge. -/
noncomputable def weight (d : ℕ) : ℝ := ((d : ℝ) + 1) ^ (-(1001 / 1000 : ℝ))

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]

theorem weight_pos (d : ℕ) : 0 < weight d := by
  unfold weight
  positivity

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := (weight_pos d).le

/-- On degrees at most `D`, `weight D` is a positive lower bound for every price. -/
theorem weight_antitone : Antitone weight := by
  intro d D hd
  exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (d : ℝ) + 1)
    (by exact_mod_cast Nat.add_le_add_right hd 1) (by norm_num)

theorem weight_le_one (d : ℕ) : weight d ≤ 1 := by
  simpa only [weight_zero] using weight_antitone (Nat.zero_le d)

/-- Total price at a vertex of degree `d`: weights of degrees `1` through `d`, inclusive. -/
noncomputable def potential (d : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 d, weight j

@[simp] theorem potential_zero : potential 0 = 0 := by simp [potential]

theorem potential_nonneg (d : ℕ) : 0 ≤ potential d :=
  Finset.sum_nonneg fun j _ ↦ weight_nonneg j

theorem potential_succ (d : ℕ) : potential (d + 1) = potential d + weight (d + 1) :=
  Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le d)) weight

theorem potential_strictMono : StrictMono potential := by
  apply strictMono_nat_of_lt_succ
  intro d
  rw [potential_succ]
  exact lt_add_of_pos_right _ (weight_pos _)

theorem potential_mono : Monotone potential := potential_strictMono.monotone

/-- Any strict degree drop pays for at least the price of the old degree. -/
theorem potential_drop {d' d : ℕ} (h : d' < d) : potential d' + weight d ≤ potential d := by
  cases d with
  | zero => omega
  | succ n =>
    rw [potential_succ n]
    exact add_le_add (potential_mono (Nat.le_of_lt_succ h)) le_rfl

/-- The shift by one removes the zero base without changing convergence of the p-series. -/
theorem summable_weight : Summable weight := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : -(1001 / 1000 : ℝ) < -1)
  unfold weight
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- An absolute constant bounding the potential at every degree. -/
noncomputable def potentialBound : ℝ := ∑' j : ℕ, weight j

theorem potential_le_bound (d : ℕ) : potential d ≤ potentialBound :=
  summable_weight.sum_le_tsum _ fun j _ ↦ weight_nonneg j

theorem potentialBound_pos : 0 < potentialBound :=
  (weight_pos 0).trans_le (summable_weight.le_tsum 0 (fun j _ ↦ weight_nonneg j))

/-- Eventually every vertex below the high-degree cutoff has weight at least `36 / m`.
The gap `1 - (995 / 1000) * (1001 / 1000) > 0` absorbs the constant factors. -/
theorem eventually_low_degree_price : ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
    (d : ℝ) < (m : ℝ) ^ (995 / 1000 : ℝ) → 36 ≤ (m : ℝ) * weight d := by
  let a : ℝ := 995 / 1000
  let p : ℝ := 1001 / 1000
  have ha : 0 ≤ a := by norm_num [a]
  have hp : 0 ≤ p := by norm_num [p]
  have hgap : 0 < 1 - a * p := by norm_num [a, p]
  have hlarge : ∀ᶠ m : ℕ in atTop, 36 * (2 : ℝ) ^ p ≤ (m : ℝ) ^ (1 - a * p) :=
    ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlarge] with m hm hlarge_m
  intro d hd
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
  change (d : ℝ) < (m : ℝ) ^ a at hd
  have hbase : (d : ℝ) + 1 ≤ 2 * (m : ℝ) ^ a := by linarith [Real.one_le_rpow hm₁ ha]
  change 36 ≤ (m : ℝ) * (((d : ℝ) + 1) ^ (-p))
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    36 * ((d : ℝ) + 1) ^ p ≤ 36 * (2 * (m : ℝ) ^ a) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hp) (by norm_num)
    _ = (36 * (2 : ℝ) ^ p) * (m : ℝ) ^ (a * p) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hm₀.le a),
        ← Real.rpow_mul hm₀.le, mul_assoc]
    _ ≤ (m : ℝ) ^ (1 - a * p) * (m : ℝ) ^ (a * p) :=
      mul_le_mul_of_nonneg_right hlarge_m (Real.rpow_nonneg hm₀.le _)
    _ = (m : ℝ) := by rw [← Real.rpow_add hm₀, sub_add_cancel, Real.rpow_one]

/-- An absolute threshold; in particular it is independent of the vertex type and the degrees. -/
noncomputable def highSetThreshold : ℕ := (eventually_atTop.1 eventually_low_degree_price).choose

theorem low_degree_price {m d : ℕ} (hm : highSetThreshold ≤ m)
    (hd : (d : ℝ) < (m : ℝ) ^ (995 / 1000 : ℝ)) : 36 ≤ (m : ℝ) * weight d :=
  (eventually_atTop.1 eventually_low_degree_price).choose_spec m hm d hd

/-- The high-degree vertices of `X`, at scale `m`. -/
noncomputable def highSet {V : Type*} (m : ℕ) (X : Finset V) (d : V → ℕ) : Finset V :=
  X.filter fun x ↦ (m : ℝ) ^ (995 / 1000 : ℝ) ≤ (d x : ℝ)

@[simp] theorem mem_highSet {V : Type*} {m : ℕ} {X : Finset V} {d : V → ℕ} {x : V} :
    x ∈ highSet m X d ↔ x ∈ X ∧ (m : ℝ) ^ (995 / 1000 : ℝ) ≤ (d x : ℝ) :=
  Finset.mem_filter

theorem highSet_subset {V : Type*} (m : ℕ) (X : Finset V) (d : V → ℕ) : highSet m X d ⊆ X :=
  Finset.filter_subset _ _

/-- If `X` occupies at least one third of a set of size `m` and has total weight at most three,
then its high-degree vertices account for at least one quarter of `m`. No ambient set is needed. -/
theorem highSet_card {V : Type*} {m : ℕ} (X : Finset V) (d : V → ℕ)
    (hm : highSetThreshold ≤ m) (hcard : m ≤ 3 * X.card) (hsum : (∑ x ∈ X, weight (d x)) ≤ 3) :
    m ≤ 4 * (highSet m X d).card := by
  let L := X.filter fun x ↦ ¬ ((m : ℝ) ^ (995 / 1000 : ℝ) ≤ (d x : ℝ))
  have hlow (x : V) (hx : x ∈ L) : (36 : ℝ) ≤ (m : ℝ) * weight (d x) :=
    low_degree_price hm (lt_of_not_ge (Finset.mem_filter.mp hx).2)
  have hL : (∑ x ∈ L, weight (d x)) ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ ↦ weight_nonneg (d x))).trans hsum
  have hcount : (L.card : ℝ) * 36 ≤ (m : ℝ) * 3 := calc
    (L.card : ℝ) * 36 = ∑ _x ∈ L, (36 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ L, (m : ℝ) * weight (d x) := Finset.sum_le_sum hlow
    _ = (m : ℝ) * ∑ x ∈ L, weight (d x) := (Finset.mul_sum ..).symm
    _ ≤ (m : ℝ) * 3 := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg m)
  have hnat : 12 * L.card ≤ m := by
    exact_mod_cast (show (12 : ℝ) * L.card ≤ m by linarith)
  have hpartition : (highSet m X d).card + L.card = X.card :=
    Finset.card_filter_add_card_filter_not (fun x : V ↦ (m : ℝ) ^ (995 / 1000 : ℝ) ≤ (d x : ℝ))
  omega

end EG
