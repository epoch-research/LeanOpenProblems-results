import Mathlib

/-!
Checked reductions for the sparse-half problem. This file does NOT prove Erdos128.
It does not import Submission, and it has no admitted lemmas.

`energy` counts each unordered edge once, by dividing the ordered adjacency sum by two.
The greedy and separator results below explicitly state their analytic hypotheses:
they do not silently assume the conjecture for smaller graphs.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SparseHalfLocal

open Finset

variable {V : Type*} [Fintype V]

noncomputable def coeff (G : SimpleGraph V) (u v : V) : ℝ := by
  classical
  exact if G.Adj u v then 1 else 0

noncomputable def bilin (G : SimpleGraph V) (x y : V → ℝ) : ℝ :=
  ∑ u, ∑ v, coeff G u v * x u * y v

noncomputable def energy (G : SimpleGraph V) (x : V → ℝ) : ℝ :=
  bilin G x x / 2

def Half (w x : V → ℝ) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v ≤ w v) ∧ ∑ v, x v = 1 / 2

lemma bilin_symm (G : SimpleGraph V) (x y : V → ℝ) :
    bilin G x y = bilin G y x := by
  classical
  unfold bilin
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [coeff, G.adj_comm]
  ring

lemma bilin_add_right (G : SimpleGraph V) (x y z : V → ℝ) :
    bilin G x (fun v ↦ y v + z v) = bilin G x y + bilin G x z := by
  simp only [bilin, mul_add, Finset.sum_add_distrib]

lemma bilin_add_left (G : SimpleGraph V) (x y z : V → ℝ) :
    bilin G (fun v ↦ x v + y v) z = bilin G x z + bilin G y z := by
  simp only [bilin, mul_add, add_mul, Finset.sum_add_distrib]

lemma bilin_smul_right (G : SimpleGraph V) (x y : V → ℝ) (r : ℝ) :
    bilin G x (fun v ↦ r * y v) = r * bilin G x y := by
  unfold bilin
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

lemma bilin_smul_left (G : SimpleGraph V) (x y : V → ℝ) (r : ℝ) :
    bilin G (fun v ↦ r * x v) y = r * bilin G x y := by
  rw [bilin_symm, bilin_smul_right, bilin_symm G y x]

lemma energy_smul (G : SimpleGraph V) (x : V → ℝ) (r : ℝ) :
    energy G (fun v ↦ r * x v) = r ^ 2 * energy G x := by
  unfold energy
  rw [bilin_smul_left, bilin_smul_right]
  ring

lemma energy_add (G : SimpleGraph V) (x y : V → ℝ) :
    energy G (fun v ↦ x v + y v) = energy G x + energy G y + bilin G x y := by
  unfold energy
  rw [bilin_add_left, bilin_add_right, bilin_add_right, bilin_symm G y x]
  ring

lemma energy_sub (G : SimpleGraph V) (x y : V → ℝ) :
    energy G (fun v ↦ x v - y v) = energy G x + energy G y - bilin G x y := by
  have h : (fun v ↦ x v - y v) = (fun v ↦ x v + (-1) * y v) := by
    ext v
    ring
  rw [h, energy_add, energy_smul, bilin_smul_right]
  ring

lemma energy_independent (G : SimpleGraph V) (I : Set V) (x : V → ℝ)
    (hI : G.IsIndepSet I) (hx : ∀ v, x v ≠ 0 → v ∈ I) : energy G x = 0 := by
  classical
  unfold energy bilin
  suffices (∑ u, ∑ v, coeff G u v * x u * x v) = 0 by rw [this]; norm_num
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  by_cases h : G.Adj u v
  · by_cases hu : x u = 0
    · simp [hu]
    by_cases hv : x v = 0
    · simp [hv]
    exact (hI (hx u hu) (hx v hv) h.ne h).elim
  · simp [coeff, h]

lemma bilin_le_mass_product (G : SimpleGraph V) (x y : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) :
    bilin G x y ≤ (∑ v, x v) * (∑ v, y v) := by
  classical
  unfold bilin
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : G.Adj u v
  · simp [coeff, h]
  · simp only [coeff, h, ↓reduceIte, zero_mul]
    exact mul_nonneg (hx u) (hy v)

lemma half_plus_minus (w z : V → ℝ) (hw : ∑ v, w v = 1)
    (hz : ∑ v, z v = 0) (hb : ∀ v, |z v| ≤ w v / 2) :
    Half w (fun v ↦ w v / 2 + z v) ∧ Half w (fun v ↦ w v / 2 - z v) := by
  have hb' (v : V) := abs_le.mp (hb v)
  have hm : (∑ v, w v / 2) = 1 / 2 := by rw [← Finset.sum_div, hw]
  constructor
  · constructor
    · intro v
      constructor <;> linarith [hb' v]
    · rw [Finset.sum_add_distrib, hm, hz, add_zero]
  · constructor
    · intro v
      constructor <;> linarith [hb' v]
    · rw [Finset.sum_sub_distrib, hm, hz, sub_zero]

lemma energy_half_plus (G : SimpleGraph V) (w z : V → ℝ) :
    energy G (fun v ↦ w v / 2 + z v) =
      energy G w / 4 + energy G z + bilin G w z / 2 := by
  have h : (fun v ↦ w v / 2) = (fun v ↦ (1 / 2 : ℝ) * w v) := by
    ext v
    ring
  rw [energy_add, h, energy_smul, bilin_smul_left]
  ring

lemma energy_half_minus (G : SimpleGraph V) (w z : V → ℝ) :
    energy G (fun v ↦ w v / 2 - z v) =
      energy G w / 4 + energy G z - bilin G w z / 2 := by
  have h : (fun v ↦ w v / 2) = (fun v ↦ (1 / 2 : ℝ) * w v) := by
    ext v
    ring
  rw [energy_sub, h, energy_smul, bilin_smul_left]
  ring

/-- The signed degree term is essential: taking only the mean drops `|bilin G w z|/2`. -/
theorem dense_half_signed_obstruction (G : SimpleGraph V) (w z : V → ℝ) (c : ℝ)
    (hw : ∑ v, w v = 1) (hz : ∑ v, z v = 0)
    (hb : ∀ v, |z v| ≤ w v / 2)
    (hdense : ∀ x, Half w x → c < energy G x) :
    c < energy G w / 4 + energy G z - |bilin G w z| / 2 := by
  obtain ⟨hp, hm⟩ := half_plus_minus w z hw hz hb
  have hp' := hdense _ hp
  have hm' := hdense _ hm
  rw [energy_half_plus] at hp'
  rw [energy_half_minus] at hm'
  by_cases h : 0 ≤ bilin G w z
  · simpa [abs_of_nonneg h] using hm'
  · rw [abs_of_neg (lt_of_not_ge h)]
    linarith

/-- Combining two already available sparse pieces. The hypotheses are explicit,
so this is an induction step, not a proof of their existence. -/
theorem two_block_energy (G : SimpleGraph V) (x y : V → ℝ) (p q c : ℝ)
    (hpq : p + q = 1) (hx : energy G x ≤ c * p ^ 2)
    (hy : energy G y ≤ c * q ^ 2) (hxy : bilin G x y ≤ 2 * c * p * q) :
    energy G (fun v ↦ x v + y v) ≤ c := by
  rw [energy_add]
  have hid : c * p ^ 2 + c * q ^ 2 + 2 * c * p * q = c := by
    calc
      _ = c * (p + q) ^ 2 := by ring
      _ = c := by rw [hpq]; ring
  linarith

/-- In a triangle-free graph with no length-three augmenting path through `uv`,
one endpoint has no neighbors in the unmatched set `U`. Maximum matchings
supply the no-augmentation premise. -/
theorem safe_matching_endpoint (G : SimpleGraph V) (U : Set V) (u v : V)
    (htri : G.CliqueFree 3) (huv : G.Adj u v)
    (haug : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ (G.Adj u x ∧ G.Adj v y)) :
    (∀ x ∈ U, ¬ G.Adj u x) ∨ (∀ y ∈ U, ¬ G.Adj v y) := by
  classical
  by_cases hu : ∀ x ∈ U, ¬ G.Adj u x
  · exact Or.inl hu
  push Not at hu
  obtain ⟨x, hx, hux⟩ := hu
  right
  intro y hy hvy
  have hxy : x ≠ y := by
    intro heq
    subst y
    exact (G.isIndepSet_neighborSet_of_triangleFree htri x)
      hux.symm hvy.symm huv.ne huv
  exact haug x hx y hy hxy ⟨hux, hvy⟩

/-- Elementary Mantel-based matching threshold: a safe completion needs at most
`7n/25` vertices when the matching has at most `39n/100` edges. -/
theorem matching_completion_arithmetic (n r t e : ℝ)
    (hn : 0 ≤ n) (hr : r ≤ 39 * n / 100) (ht : 0 ≤ t)
    (ht' : t ≤ 2 * r - n / 2) (he : e ≤ t ^ 2 / 4) :
    e ≤ 49 * n ^ 2 / 2500 ∧ e ≤ n ^ 2 / 50 := by
  have htub : t ≤ 7 * n / 25 := by linarith
  have hsq : t ^ 2 ≤ (7 * n / 25) ^ 2 := by
    exact sq_le_sq₀ ht (by positivity) |>.2 htub
  constructor <;> nlinarith [sq_nonneg n]

/-- At the larger `2n/5` threshold, the supplied unbalanced local-density bound
for the safe subgraph has this exact arithmetic consequence. -/
theorem matching_unbalanced_arithmetic (n r e : ℝ)
    (hn : 0 ≤ n) (hr0 : 3 * n / 8 ≤ r) (hr1 : r ≤ 2 * n / 5)
    (he : e ≤ (3 * r ^ 2 - n * r) / 4) : e ≤ n ^ 2 / 50 := by
  have hprod : 0 ≤ (2 * n / 5 - r) * (3 * r + n / 5) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- A balanced separator of mass at most 11/200 is excluded in a
minimum-support counterexample, provided the recursive sparse pieces and
maximum-degree cross-edge bound have been obtained. -/
theorem separator_arithmetic (s q e : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 11 / 200)
    (hq : q ≤ (1 - s) ^ 2 / 2)
    (he : e ≤ (s ^ 2 + q) / 50 + s / 5) :
    e ≤ 1 / 50 - 37 / 4000000 := by
  have hsq : s ^ 2 ≤ (11 / 200 : ℝ) ^ 2 := by
    exact sq_le_sq₀ hs0 (by norm_num) |>.2 hs1
  nlinarith

noncomputable def closureBound (a b : ℝ) : ℝ :=
  (1 / 2 - a) * (b - a) + b / 2 * (1 / 2 - b)

noncomputable def closureSecondBound (a b : ℝ) : ℝ :=
  13 / 16 * a ^ 2 - 9 / 8 * a * b - 3 / 16 * b ^ 2 - a / 4 + b / 2

lemma closure_second_le_first (a b : ℝ) (ha : a ≤ b) (hb : b ≤ 1 / 2) :
    closureSecondBound a b ≤ closureBound a b := by
  have hpos : 0 ≤ (b - a) * ((1 / 2 - a) / 2 - 5 / 16 * (b - a)) := by
    apply mul_nonneg (by linarith)
    linarith
  unfold closureSecondBound closureBound
  nlinarith

/-- Quantitative information retained from the two cases of the large-alpha proof. -/
theorem closure_gap (a b beta : ℝ) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hbeta : 1 / 50 < beta)
    (hbound : beta ≤ closureBound a b ∨ beta ≤ closureSecondBound a b) :
    (b - a) ^ 2 + (4 * a - 3 / 2) * (b - a) <
      (2 / 5 - a) * (a - 1 / 10) := by
  have h : beta ≤ closureBound a b := hbound.elim id
    (fun h ↦ h.trans (closure_second_le_first a b hab hb))
  unfold closureBound at h
  nlinarith

theorem closure_near_two_fifths (a b beta : ℝ)
    (ha0 : 39 / 100 ≤ a) (_ha1 : a < 2 / 5) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hbeta : 1 / 50 < beta)
    (hbound : beta ≤ closureBound a b ∨ beta ≤ closureSecondBound a b) :
    b - a < 5 * (2 / 5 - a) := by
  have h := closure_gap a b beta hab hb hbeta hbound
  have h1 : 0 ≤ (a - 39 / 100) * (b - a) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (2 / 5 - a) ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg (b - a)]

/-- Arithmetic form of the exact cut inequality (the larger cut side has mass `p`). -/
theorem exact_cut_defect (p a b k c : ℝ) (hp : 0 < p)
    (hplus : c < a / (4 * p ^ 2))
    (hminus : c < b + ((p - 1 / 2) / p) * k + ((p - 1 / 2) ^ 2 / p ^ 2) * a) :
    2 * p * |(a - b) - (p - 1 / 2) * (2 * (a + b + k))| <
      (a + b) - 2 * (p - 1 / 2) * (a - b) +
      (2 * (a + b + k) - 8 * c) * (p - 1 / 2) +
      (4 * (a + b + k) - 8 * c) * (p - 1 / 2) ^ 2 - 2 * c := by
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  have h1 : c * (4 * p ^ 2) < a :=
    (lt_div_iff₀ (show 0 < 4 * p ^ 2 by positivity)).mp hplus
  have h2 : c * p ^ 2 < b * p ^ 2 + (p - 1 / 2) * p * k + (p - 1 / 2) ^ 2 * a := by
    have := mul_lt_mul_of_pos_right hminus hp2
    field_simp [ne_of_gt hp] at this
    nlinarith [this]
  by_cases h : 0 ≤ (a - b) - (p - 1 / 2) * (2 * (a + b + k))
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith

noncomputable def unit (i : V) (v : V) : ℝ := by
  classical
  exact if v = i then 1 else 0

omit [Fintype V] in
lemma coeff_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ coeff G i j := by
  classical
  unfold coeff
  split_ifs <;> norm_num

lemma bilin_unit (G : SimpleGraph V) (i j : V) :
    bilin G (unit i) (unit j) = coeff G i j := by
  classical
  simp [bilin, unit, mul_ite]

lemma energy_unit (G : SimpleGraph V) (i : V) : energy G (unit i) = 0 := by
  simp [energy, bilin_unit, coeff]

lemma exchange_energy (G : SimpleGraph V) (i j : V) :
    energy G (fun v ↦ unit i v - unit j v) = -coeff G i j := by
  rw [energy_sub, energy_unit, energy_unit, bilin_unit]
  ring

lemma line_energy (G : SimpleGraph V) (x z : V → ℝ) (t : ℝ) :
    energy G (fun v ↦ x v + t * z v) =
      energy G x + t * bilin G x z + t ^ 2 * energy G z := by
  rw [energy_add, energy_smul, bilin_smul_right]
  ring

lemma concave_endpoint (A B C l r : ℝ) (hC : C ≤ 0) (hl : l < 0) (hr : 0 < r) :
    A + l * B + l ^ 2 * C ≤ A ∨ A + r * B + r ^ 2 * C ≤ A := by
  by_contra! h
  have h1 := mul_pos hr (sub_pos.mpr h.1)
  have h2 := mul_pos (neg_pos.mpr hl) (sub_pos.mpr h.2)
  have h3 : l * r * (l - r) * C ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos _ hC
    have hneg : l * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl.le hr.le
    exact mul_nonneg_of_nonpos_of_nonpos hneg (by linarith)
  nlinarith

noncomputable def fractional (w x : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ 0 < x v ∧ x v < w v

/-- One pipage-rounding step, decreasing the number of fractional coordinates.
Unlike global concavity, this pairwise concavity holds for every simple graph. -/
theorem round_pair_quadratic (f : (V → ℝ) → ℝ) (w x : V → ℝ) (i j : V)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ w v)
    (hi : 0 < x i ∧ x i < w i) (hj : 0 < x j ∧ x j < w j) (hij : i ≠ j)
    (hquad : ∃ B C : ℝ, C ≤ 0 ∧ ∀ t : ℝ,
      f (fun v ↦ x v + t * (unit i v - unit j v)) = f x + t * B + t ^ 2 * C) :
    ∃ y : V → ℝ,
      (∀ v, 0 ≤ y v ∧ y v ≤ w v) ∧
      (∑ v, y v) = (∑ v, x v) ∧ f y ≤ f x ∧
      (fractional w y).card < (fractional w x).card := by
  classical
  let l := max (-x i) (x j - w j)
  let r := min (w i - x i) (x j)
  let z : V → ℝ := fun v ↦ unit i v - unit j v
  let y : ℝ → V → ℝ := fun t v ↦ x v + t * z v
  have hl : l < 0 := max_lt (by linarith [hi.1]) (by linarith [hj.2])
  have hr : 0 < r := lt_min (by linarith [hi.2]) hj.1
  obtain ⟨B, C, hC, hformula⟩ := hquad
  have hformula' (t : ℝ) : f (y t) = f x + t * B + t ^ 2 * C := hformula t
  obtain he | he := concave_endpoint (f x) B C l r hC hl hr
  all_goals
    have hendpoint : ∃ t : ℝ, (t = l ∨ t = r) ∧ f (y t) ≤ f x := by
      first
      | exact ⟨l, Or.inl rfl, by rwa [hformula']⟩
      | exact ⟨r, Or.inr rfl, by rwa [hformula']⟩
    obtain ⟨t, ht, henergy⟩ := hendpoint
    have hlt : l ≤ t := by rcases ht with rfl | rfl <;> linarith
    have htr : t ≤ r := by rcases ht with rfl | rfl <;> linarith
    have hli : -x i ≤ t := (le_max_left _ _).trans hlt
    have hlj : x j - w j ≤ t := (le_max_right _ _).trans hlt
    have hri : t ≤ w i - x i := htr.trans (min_le_left _ _)
    have hrj : t ≤ x j := htr.trans (min_le_right _ _)
    have hyi : y t i = x i + t := by simp [y, z, unit, hij]
    have hyj : y t j = x j - t := by simp [y, z, unit, Ne.symm hij]; ring
    have hyother (v : V) (hvi : v ≠ i) (hvj : v ≠ j) : y t v = x v := by
      simp [y, z, unit, hvi, hvj]
    refine ⟨y t, ?_, ?_, henergy, ?_⟩
    · intro v
      by_cases hvi : v = i
      · subst v
        rw [hyi]
        constructor <;> linarith
      by_cases hvj : v = j
      · subst v
        rw [hyj]
        constructor <;> linarith
      rw [hyother v hvi hvj]
      exact hbox v
    · simp [y, z, unit, mul_sub, mul_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    · have hsub : fractional w (y t) ⊆ fractional w x := by
        intro v hv
        simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        by_cases hvi : v = i
        · simpa [hvi] using hi
        by_cases hvj : v = j
        · simpa [hvj] using hj
        simpa [hyother v hvi hvj] using hv
      have hmiss : ∃ v ∈ fractional w x, v ∉ fractional w (y t) := by
        have him : i ∈ fractional w x := by simp [fractional, hi]
        have hjm : j ∈ fractional w x := by simp [fractional, hj]
        rcases ht with rfl | rfl
        · rcases max_cases (-x i) (x j - w j) with h | h
          · refine ⟨i, him, ?_⟩
            intro hv
            simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rw [hyi, show l = -x i from h.1] at hv
            linarith
          · refine ⟨j, hjm, ?_⟩
            intro hv
            simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rw [hyj, show l = x j - w j from h.1] at hv
            linarith
          
        · rcases min_cases (w i - x i) (x j) with h | h
          · refine ⟨i, him, ?_⟩
            intro hv
            simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rw [hyi, show r = w i - x i from h.1] at hv
            linarith
          · refine ⟨j, hjm, ?_⟩
            intro hv
            simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rw [hyj, show r = x j from h.1] at hv
            linarith
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
        intro heq
        obtain ⟨v, hv, hv'⟩ := hmiss
        exact hv' (heq.symm ▸ hv)⟩)

/-- Full fractional-half rounding, with arbitrary nonnegative capacities.
Uniform capacities give a half-set (or a half-set and one half-vertex). -/
theorem round_all_quadratic (f : (V → ℝ) → ℝ)
    (hquad : ∀ (x : V → ℝ) (i j : V), ∃ B C : ℝ, C ≤ 0 ∧ ∀ t : ℝ,
      f (fun v ↦ x v + t * (unit i v - unit j v)) = f x + t * B + t ^ 2 * C)
    (w x : V → ℝ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ w v) :
    ∃ y : V → ℝ,
      (∀ v, 0 ≤ y v ∧ y v ≤ w v) ∧
      (∑ v, y v) = (∑ v, x v) ∧ f y ≤ f x ∧
      (fractional w y).card ≤ 1 := by
  classical
  generalize hn : (fractional w x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hsmall : (fractional w x).card ≤ 1
    · exact ⟨x, hbox, rfl, le_rfl, hsmall⟩
    have hbig : 1 < (fractional w x).card := Nat.lt_of_not_ge hsmall
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hbig
    simp only [fractional, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨y, hybox, hymass, hyenergy, hycard⟩ := round_pair_quadratic f w x i j hbox hi hj hij (hquad x i j)
    obtain ⟨z, hzbox, hzmass, hzenergy, hzcard⟩ := ih (fractional w y).card
      (by simpa [hn] using hycard) y hybox rfl
    exact ⟨z, hzbox, hzmass.trans hymass, hzenergy.trans hyenergy, hzcard⟩

theorem round_all (G : SimpleGraph V) (w x : V → ℝ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ w v) :
    ∃ y : V → ℝ,
      (∀ v, 0 ≤ y v ∧ y v ≤ w v) ∧
      (∑ v, y v) = (∑ v, x v) ∧ energy G y ≤ energy G x ∧
      (fractional w y).card ≤ 1 := by
  apply round_all_quadratic (energy G) _ w x hbox
  intro x i j
  let z : V → ℝ := fun v ↦ unit i v - unit j v
  refine ⟨bilin G x z, energy G z, ?_, ?_⟩
  · dsimp [z]
    rw [exchange_energy]
    linarith [coeff_nonneg G i j]
  · intro t
    exact line_energy G x z t

/-- The same rounding theorem for the sum of the two complementary energies.
This justifies exhaustive full-set/pivot certificates for weighted bisections. -/
theorem round_bisection (G : SimpleGraph V) (w x : V → ℝ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ w v) :
    ∃ y : V → ℝ,
      (∀ v, 0 ≤ y v ∧ y v ≤ w v) ∧
      (∑ v, y v) = (∑ v, x v) ∧
      energy G y + energy G (fun v ↦ w v - y v) ≤
        energy G x + energy G (fun v ↦ w v - x v) ∧
      (fractional w y).card ≤ 1 := by
  apply round_all_quadratic (fun x ↦ energy G x + energy G (fun v ↦ w v - x v)) _ w x hbox
  intro x i j
  let z : V → ℝ := fun v ↦ unit i v - unit j v
  refine ⟨bilin G x z - bilin G (fun v ↦ w v - x v) z, 2 * energy G z, ?_, ?_⟩
  · dsimp [z]
    rw [exchange_energy]
    linarith [coeff_nonneg G i j]
  · intro t
    change energy G (fun v ↦ x v + t * z v) +
      energy G (fun v ↦ w v - (x v + t * z v)) = _
    have h : (fun v ↦ w v - (x v + t * z v)) =
        (fun v ↦ (w v - x v) - t * z v) := by ext v; ring
    rw [line_energy, h, energy_sub G (fun v ↦ w v - x v) (fun v ↦ t * z v),
      energy_smul, bilin_smul_right]
    ring

/-- Exact scalar certificate used for the parametric Petersen-extension audit. -/
theorem bernstein_quadratic_nonneg (A B C r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 8)
    (h0 : 0 ≤ A) (h1 : 0 ≤ A + B / 16) (h2 : 0 ≤ A + B / 8 + C / 64) :
    0 ≤ A + B * r + C * r ^ 2 := by
  have hleft : 0 ≤ 1 - 8 * r := by linarith
  have hright : 0 ≤ 8 * r := by positivity
  have hp := mul_nonneg h0 (sq_nonneg (1 - 8 * r))
  have hq := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1)
    hright) hleft
  have hs := mul_nonneg h2 (sq_nonneg (8 * r))
  have hid : A * (1 - 8 * r) ^ 2 + 2 * (A + B / 16) * (8 * r) * (1 - 8 * r) +
      (A + B / 8 + C / 64) * (8 * r) ^ 2 = A + B * r + C * r ^ 2 := by ring
  linarith

/-- The certified bisection polynomial is strictly above the proposed 1/25 bound. -/
theorem petersen_extension_gap (a b : ℝ) (hb : 0 < b) (hab : 8 * b < a) :
    (10 * a + 5 * b) ^ 2 / 25 < 4 * a ^ 2 + (9 / 2) * a * b - 3 * b ^ 2 := by
  have h : 0 < b * (a - 8 * b) := mul_pos hb (by linarith)
  nlinarith


end SparseHalfLocal
