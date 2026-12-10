import FormalConjecturesUtil

/-!
# Sparse off-center rows: the end sum

* `eventually_recipMass_sqrt_le`: any selection of at most `C * √H` primes has
  reciprocal mass `o(1)` above (and including) `√H`, uniformly in the selection.
* `EndRows.card_le_total`: finite accounting for holes, medium off rows and far rows.
* `eventually_sparse_off_endgame`: for `#X ≥ cZ`, the survivor count is at least
  `(c/2)Z` once the low-off reciprocal mass is small. The scale `Z` can be `M*V`:
  only its lower bound by `c₁ H/(log H)^D` is used, for any fixed real `D`.
* `eventually_exists_modEq_avoiding_sparse_off`: integer-interval application with
  concrete row error `H^(3/20)` and no far-row estimate required from the caller.

Here `H : ℕ`, `Q = H^(3/4)`, and cutoffs on primes are real comparisons without rounding.
The off-row sieve estimates and the candidate lower bound are inputs, not conclusions.
-/

namespace W9
open Finset Filter

/-- Reciprocal mass, in `ℝ`. -/
noncomputable def recipMass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

theorem recipMass_mono {S P : Finset ℕ} (h : S ⊆ P) : recipMass S ≤ recipMass P :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

/-- Chebyshev's theta bound on the whole multiple-width window `[r, B*r]`. -/
theorem recipMass_window_le {S : Finset ℕ} {r B : ℝ} (hr : 1 < r) (hB : 0 ≤ B)
    (hs : ∀ p ∈ S, p.Prime ∧ r ≤ (p : ℝ) ∧ (p : ℝ) ≤ B * r) :
    recipMass S ≤ Real.log 4 * B / Real.log r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlog := Real.log_pos hr
  have hsub : S ⊆ Nat.primesLE ⌊B * r⌋₊ := fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p hp).2.2, (hs p hp).1⟩
  have h : recipMass S * (r * Real.log r) ≤ Real.log 4 * (B * r) := calc
    _ = ∑ p ∈ S, 1 / (p : ℝ) * (r * Real.log r) := sum_mul ..
    _ ≤ ∑ p ∈ S, Real.log p := by
      apply sum_le_sum
      intro p hp
      have hpr := (hs p hp).2.1
      calc
        _ = (r / p) * Real.log r := by ring
        _ ≤ 1 * Real.log r := mul_le_mul_of_nonneg_right ((div_le_one (hr0.trans_le hpr)).mpr hpr) hlog.le
        _ ≤ Real.log p := by simpa only [one_mul] using Real.log_le_log hr0 hpr
    _ ≤ ∑ p ∈ Nat.primesLE ⌊B * r⌋₊, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
    _ = Chebyshev.theta (B * r) := (Chebyshev.theta_eq_sum_primesLE _).symm
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x (mul_nonneg hB hr0.le)
  apply (le_div_iff₀ hlog).mpr
  apply (mul_le_mul_iff_left₀ hr0).mp
  linear_combination h

/-- Split at `B*r`. No upper cutoff on the primes, other than finiteness, is needed. -/
theorem recipMass_sparse_le {P : Finset ℕ} {C r B : ℝ} (hr : 1 < r) (hB : 0 < B)
    (hP : ∀ p ∈ P, p.Prime ∧ r ≤ (p : ℝ)) (hk : (P.card : ℝ) ≤ C * r) :
    recipMass P ≤ Real.log 4 * B / Real.log r + C / B := by
  let w (p : ℕ) := (p : ℝ) ≤ B * r
  have hnear := recipMass_window_le (S := P.filter w) hr hB.le fun p hp =>
    ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hbr := mul_pos hB (zero_lt_one.trans hr)
  let F := P.filter fun p => ¬ w p
  have hfc : (F.card : ℝ) ≤ C * r :=
    (Nat.cast_le.mpr (card_filter_le ..)).trans hk
  have hfar : recipMass F ≤ C / B := calc
    _ ≤ ∑ _p ∈ F, 1 / (B * r) := sum_le_sum fun p hp =>
      one_div_le_one_div_of_le hbr (not_le.mp (mem_filter.mp hp).2).le
    _ = F.card / (B * r) := by simp [div_eq_mul_inv]
    _ ≤ (C * r) / (B * r) := div_le_div_of_nonneg_right hfc hbr.le
    _ = C / B := by field_simp [(zero_lt_one.trans hr).ne']
  calc
    recipMass P = recipMass (P.filter w) + recipMass F :=
      (sum_filter_add_sum_filter_not P w (fun p => 1 / (p : ℝ))).symm
    _ ≤ _ := add_le_add hnear hfar

/-- Uniform little-`o(1)` tail: the threshold in `H` is independent of `P`, and primes
arbitrarily far above `√H` are allowed. In particular this bounds every subwindow of the tail. -/
theorem eventually_recipMass_sqrt_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (P.card : ℝ) ≤ C * Real.sqrt H →
      recipMass (P.filter fun p => Real.sqrt H ≤ (p : ℝ)) ≤ ε := by
  let B := C / (ε / 2)
  have he : 0 < ε / 2 := by positivity
  have hB : 0 < B := div_pos hC he
  have ht : Tendsto (fun H : ℕ => Real.sqrt H) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (Real.log 4 * B / (ε / 2))] with H hH hlog
  intro P hP hk
  let T : Finset ℕ := P.filter fun p => Real.sqrt H ≤ (p : ℝ)
  have hbound := recipMass_sparse_le (P := T) hH hB
    (fun p hp => ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
    ((Nat.cast_le.mpr (card_filter_le ..)).trans hk)
  have hn : Real.log 4 * B / Real.log (Real.sqrt H) ≤ ε / 2 :=
    (div_le_iff₀ (Real.log_pos hH)).2 (by simpa only [Function.comp_apply, mul_comm] using (div_le_iff₀ he).1 hlog)
  have hf : C / B = ε / 2 := by dsimp [B]; field_simp
  exact hbound.trans (by rw [hf]; linarith)

/- ## Finite accounting -/

/-- `X` is the candidate set. `holes` are exceptional *points*, `P` is the full set of
selected prime indices, and `off` lists the off-selected indices. `hit p n` means that row
`p` covers point `n`. There is no restriction on data outside `X`. -/
structure EndRows (α : Type*) where
  X : Finset α
  holes : Finset α
  P : Finset ℕ
  off : Finset ℕ
  hit : ℕ → α → Prop

namespace EndRows
variable {α : Type*} (d : EndRows α)

/-- The cost of row `p` is the cardinality of this set, not of the whole interval. -/
noncomputable def row (p : ℕ) : Finset α := by classical exact d.X.filter (d.hit p)

@[simp] theorem mem_row {p : ℕ} {n : α} : n ∈ d.row p ↔ n ∈ d.X ∧ d.hit p n := by
  classical exact mem_filter

/-- The actual candidates surviving every selected row and not counted among the holes. -/
noncomputable def survivors : Finset α := by
  classical exact d.X.filter fun n => n ∉ d.holes ∧ ∀ p ∈ d.P, ¬ d.hit p n

@[simp] theorem mem_survivors {n : α} : n ∈ d.survivors ↔
    n ∈ d.X ∧ n ∉ d.holes ∧ ∀ p ∈ d.P, ¬ d.hit p n := by
  classical exact mem_filter

/-- Closed medium band. In particular a prime equal to `Q` uses the off-row bound. -/
noncomputable def medium (y Q : ℝ) := d.off.filter fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q

/-- The reciprocal-mass hypothesis concerns only `[y,r)`, strictly below `r`. -/
noncomputable def lowOff (y r : ℝ) := d.off.filter fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) < r

/-- All selected rows strictly beyond `Q` can be charged at their trivial cost. -/
noncomputable def far (Q : ℝ) := d.P.filter fun p : ℕ => Q < (p : ℝ)

/-- Outside the exceptional points a hit is either from an off prime at least `y`, or is
above `Q` (in which case it need not be off). -/
def Accounted (y Q : ℝ) : Prop := ∀ n ∈ d.X, n ∉ d.holes →
  ∀ p ∈ d.P, d.hit p n → (p ∈ d.off ∧ y ≤ (p : ℝ)) ∨ Q < (p : ℝ)

/-- Deterministic union bound. No primality, disjointness of rows, or asymptotics enter.
`W` is the numerator of the main term in a single medium row, `E` its additive error.
Every far row is allowed `1 + H/p` hits. -/
theorem card_le_total {y Q H W E : ℝ} (hQ : 0 < Q) (hH : 0 ≤ H) (hc : d.Accounted y Q)
    (hm : ∀ p ∈ d.medium y Q, ((d.row p).card : ℝ) ≤ W / p + E)
    (hf : ∀ p ∈ d.far Q, ((d.row p).card : ℝ) ≤ 1 + H / p) :
    (d.X.card : ℝ) ≤ (d.survivors.card : ℝ) + d.holes.card + W * recipMass (d.medium y Q) +
      (d.medium y Q).card * E + (d.far Q).card * (1 + H / Q) := by
  classical
  let S := d.medium y Q
  let L := d.far Q
  have hsub : d.X ⊆ ((d.survivors ∪ d.holes) ∪ S.biUnion d.row) ∪ L.biUnion d.row := by
    intro n hn
    simp only [mem_union, mem_biUnion]
    by_cases he : n ∈ d.holes
    · exact Or.inl (Or.inl (Or.inr he))
    by_cases hh : ∃ p ∈ d.P, d.hit p n
    · obtain ⟨p, hp, hh⟩ := hh
      have hmem := (d.mem_row).2 ⟨hn, hh⟩
      by_cases hbig : Q < (p : ℝ)
      · exact Or.inr ⟨p, mem_filter.mpr ⟨hp, hbig⟩, hmem⟩
      · obtain ⟨ho, hy⟩ := (hc n hn he p hp hh).resolve_right hbig
        exact Or.inl (Or.inr ⟨p, mem_filter.mpr ⟨ho, hy, le_of_not_gt hbig⟩, hmem⟩)
    · exact Or.inl (Or.inl (Or.inl (d.mem_survivors.mpr ⟨hn, he, fun p hp hh' => hh ⟨p, hp, hh'⟩⟩)))
  have hn : d.X.card ≤ d.survivors.card + d.holes.card + (∑ p ∈ S, (d.row p).card) +
      ∑ p ∈ L, (d.row p).card :=
    (card_le_card hsub).trans <| (card_union_le ..).trans <| add_le_add
      ((card_union_le ..).trans (add_le_add (card_union_le ..) card_biUnion_le)) card_biUnion_le
  have hcast : (d.X.card : ℝ) ≤ (d.survivors.card : ℝ) + d.holes.card +
      (∑ p ∈ S, ((d.row p).card : ℝ)) + ∑ p ∈ L, ((d.row p).card : ℝ) := by exact_mod_cast hn
  have hmid : ∑ p ∈ S, ((d.row p).card : ℝ) ≤ W * recipMass S + S.card * E := calc
    _ ≤ ∑ p ∈ S, (W / p + E) := sum_le_sum hm
    _ = _ := by simp [sum_add_distrib, recipMass, mul_sum, div_eq_mul_inv]
  have hfar : ∑ p ∈ L, ((d.row p).card : ℝ) ≤ L.card * (1 + H / Q) := calc
    _ ≤ ∑ _p ∈ L, (1 + H / Q) := sum_le_sum fun p hp => (hf p hp).trans
      (add_le_add_right (div_le_div_of_nonneg_left hH hQ (mem_filter.mp hp).2.le) 1)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]
  linarith only [hcast, hmid, hfar]

/-- Partition the medium reciprocal bill at `r` without requiring `y ≤ r ≤ Q`. -/
theorem recipMass_medium_le {y Q r : ℝ} (hsub : d.off ⊆ d.P) :
    recipMass (d.medium y Q) ≤ recipMass (d.lowOff y r) +
      recipMass (d.P.filter fun p => r ≤ (p : ℝ)) := by
  classical
  let S := d.medium y Q
  let w (p : ℕ) := (p : ℝ) < r
  calc
    _ = recipMass (S.filter w) + recipMass (S.filter fun p => ¬w p) :=
      (sum_filter_add_sum_filter_not S w (fun p => 1 / (p : ℝ))).symm
    _ ≤ _ := add_le_add (recipMass_mono ?_) (recipMass_mono ?_)
  · intro p hp
    obtain ⟨hm, hl⟩ := mem_filter.mp hp
    obtain ⟨ho, hy, _⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨ho, hy, hl⟩
  · intro p hp
    obtain ⟨hm, hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hsub (mem_filter.mp hm).1, le_of_not_gt hl⟩

end EndRows

/- ## Comparing the far and error bills with the candidate scale -/

/-- A fixed power below one is negligible relative to `H/(log H)^D`. The multiplier
`η` can be arbitrarily small; the estimate is uniform in all data at a given `H`. -/
theorem eventually_rpow_le_log_scale (D : ℝ) {s η : ℝ} (hs : s < 1) (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, (H : ℝ) ^ s ≤ η * ((H : ℝ) / (Real.log H) ^ D) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop D (sub_pos.mpr hs)).bound hη)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht,
    eventually_gt_atTop (1 : ℕ)] with H h hH
  have hx1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hx : (0 : ℝ) < H := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have hpoly : (Real.log H) ^ D ≤ η * (H : ℝ) ^ (1 - s) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] using h
  rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
  calc
    _ ≤ (H : ℝ)^s * (η * (H : ℝ)^(1 - s)) :=
      mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hx]; norm_num

/-- The medium/far cutoff is a real number, with no integer-rounding convention. -/
noncomputable def endCut (H : ℕ) : ℝ := (H : ℝ) ^ (3 / 4 : ℝ)

/-- At `x ≥ 1`, `√x` rows at trivial far capacity `1+x/x^(3/4)`, together with `√x`
exceptional points, cost at most `3*x^(3/4)`, up to the common multiplier. -/
theorem end_far_holes_le {C x : ℝ} (hC : 0 ≤ C) (hx : 1 ≤ x) :
    C * Real.sqrt x + C * Real.sqrt x * (1 + x / x ^ (3 / 4 : ℝ)) ≤ 3 * C * x ^ (3 / 4 : ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  have he : x / x ^ (3 / 4 : ℝ) = x ^ (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num, Real.rpow_sub hx0, Real.rpow_one]
  have hs : Real.sqrt x ≤ x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hm : Real.sqrt x * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
  rw [he, mul_add, mul_one, mul_assoc, hm]
  linear_combination 2 * (mul_le_mul_of_nonneg_left hs hC)

/-- Explicit uniform subwindow form, e.g. `Q = endCut H`. -/
theorem eventually_recipMass_sqrt_window_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (P : Finset ℕ) (Q : ℝ), (∀ p ∈ P, p.Prime) →
      (P.card : ℝ) ≤ C * Real.sqrt H →
      recipMass (P.filter fun p => Real.sqrt H ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q) ≤ ε := by
  filter_upwards [eventually_recipMass_sqrt_le hC hε] with H h P Q hP hk
  apply (recipMass_mono ?_).trans (h P hP hk)
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩

/-- The finite exceptional bill plus the sum of the *individual* trivial far capacities
is at most `3 C H^(3/4)`. Primality is not needed here. -/
theorem sum_far_cost_add_holes_le {H j : ℕ} {C : ℝ} {P : Finset ℕ} (hH : 1 ≤ H) (hC : 0 ≤ C)
    (hk : (P.card : ℝ) ≤ C * Real.sqrt H) (hj : (j : ℝ) ≤ C * Real.sqrt H) :
    (j : ℝ) + (∑ p ∈ P.filter (fun p : ℕ => endCut H < (p : ℝ)), (1 + (H : ℝ) / p)) ≤ 3 * C * endCut H := by
  let L : Finset ℕ := P.filter fun p => endCut H < (p : ℝ)
  have hx : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hQ : 0 < endCut H := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  have hL : (L.card : ℝ) ≤ C * Real.sqrt H := (Nat.cast_le.mpr (card_filter_le ..)).trans hk
  apply le_trans _ (end_far_holes_le hC hx)
  apply add_le_add hj
  calc
    _ ≤ ∑ _p ∈ L, (1 + (H : ℝ) / endCut H) := sum_le_sum fun p hp =>
      add_le_add_right (div_le_div_of_nonneg_left (by positivity) hQ (mem_filter.mp hp).2.le) 1
    _ = L.card * (1 + (H : ℝ) / endCut H) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (by positivity)

/-- Uniformly in a varying candidate scale `Z`, any fixed power saving absorbs logarithms. -/
theorem eventually_mul_rpow_le_of_scale (D : ℝ) {s K η c₁ : ℝ} (hs : s < 1) (hK : 0 < K)
    (hη : 0 < η) (hc₁ : 0 < c₁) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, c₁ * ((H : ℝ) / (Real.log H)^D) ≤ Z → K * (H : ℝ)^s ≤ η * Z := by
  have hδ : 0 < η * c₁ / K := div_pos (mul_pos hη hc₁) hK
  have he : K * (η * c₁ / K) = η * c₁ := by field_simp
  filter_upwards [eventually_rpow_le_log_scale D hs hδ] with H h Z hZ
  calc
    _ ≤ K * (η * c₁ / K * ((H : ℝ) / (Real.log H)^D)) := mul_le_mul_of_nonneg_left h hK.le
    _ = η * (c₁ * ((H : ℝ) / (Real.log H)^D)) := by rw [← mul_assoc, he, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ hη.le

/-- Inputs supplied by the row estimates at one `H`. `C` bounds the number of selected
primes and the exceptional count, `K` is the off-row constant, and `Z` already includes
any Euler-product density. No density is applied a second time in the end sum. -/
structure EndRows.Bounds {α : Type*} (d : EndRows α) (H : ℕ) (y Z E C K : ℝ) : Prop where
  prime_mem : ∀ p ∈ d.P, p.Prime
  card_P : (d.P.card : ℝ) ≤ C * Real.sqrt H
  off_sub : d.off ⊆ d.P
  holes_le : (d.holes.card : ℝ) ≤ C * Real.sqrt H
  accounted : d.Accounted y (endCut H)
  row_le : ∀ p ∈ d.medium y (endCut H), ((d.row p).card : ℝ) ≤ K * Z / p + E
  far_le : ∀ p ∈ d.far (endCut H), ((d.row p).card : ℝ) ≤ 1 + (H : ℝ) / p

/-- Eventual endgame with an abstract *total* additive-error budget. In particular if
`#medium * E = o(Z)`, the last inequality is available eventually. Both `ν` and the
threshold in `H` are uniform in all the row data, `y`, `Z` and `E`. -/
theorem eventually_sparse_off_endgame_of_budget {α : Type*} (D : ℝ) {C K c c₁ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hc : 0 < c) (hc₁ : 0 < c₁) :
    ∃ ν > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ (d : EndRows α) (y Z E : ℝ),
      c₁ * ((H : ℝ) / (Real.log H)^D) ≤ Z → c * Z ≤ (d.X.card : ℝ) → d.Bounds H y Z E C K →
      recipMass (d.lowOff y (Real.sqrt H)) ≤ ν → ((d.medium y (endCut H)).card : ℝ) * E ≤ c / 8 * Z →
      c / 2 * Z ≤ (d.survivors.card : ℝ) ∧ ∃ n ∈ d.X, n ∉ d.holes ∧ ∀ p ∈ d.P, ¬ d.hit p n := by
  let ν := c / (8 * K)
  have hν : 0 < ν := by dsimp [ν]; positivity
  refine ⟨ν, hν, ?_⟩
  filter_upwards [eventually_recipMass_sqrt_le hC hν,
    eventually_mul_rpow_le_of_scale D (s := 3 / 4) (K := 3 * C) (η := c / 8) (by norm_num)
      (by positivity) (by positivity) hc₁, eventually_gt_atTop (1 : ℕ)] with H htail hnegl hH
  intro d y Z E hZ hX b hsmall hE
  have hx1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hx := zero_lt_one.trans hx1
  have hZ0 : 0 < Z := (mul_pos hc₁ (div_pos hx (Real.rpow_pos_of_pos (Real.log_pos hx1) D))).trans_le hZ
  have hQ : 0 < endCut H := Real.rpow_pos_of_pos hx _
  have hmass : recipMass (d.medium y (endCut H)) ≤ ν + ν :=
    (d.recipMass_medium_le b.off_sub).trans (add_le_add hsmall (htail d.P b.prime_mem b.card_P))
  have hmain : K * Z * recipMass (d.medium y (endCut H)) ≤ c / 4 * Z := calc
    _ ≤ K * Z * (ν + ν) := mul_le_mul_of_nonneg_left hmass (mul_pos hK hZ0).le
    _ = _ := by dsimp [ν]; field_simp; ring
  have hL : ((d.far (endCut H)).card : ℝ) ≤ C * Real.sqrt H :=
    (Nat.cast_le.mpr (card_filter_le ..)).trans b.card_P
  have hfh : (d.holes.card : ℝ) + (d.far (endCut H)).card * (1 + (H : ℝ) / endCut H) ≤
      c / 8 * Z := calc
    _ ≤ C * Real.sqrt H + C * Real.sqrt H * (1 + (H : ℝ) / endCut H) :=
      add_le_add b.holes_le (mul_le_mul_of_nonneg_right hL (by positivity))
    _ ≤ 3 * C * (H : ℝ) ^ (3 / 4 : ℝ) := end_far_holes_le hC.le hx1.le
    _ ≤ _ := hnegl Z hZ
  have htot := d.card_le_total hQ hx.le b.accounted b.row_le b.far_le
  have hs : c / 2 * Z ≤ (d.survivors.card : ℝ) := by linarith only [hX, htot, hmain, hfh, hE]
  have hp : (0 : ℝ) < d.survivors.card := (mul_pos (half_pos hc) hZ0).trans_le hs
  obtain ⟨n, hn⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨hs, n, d.mem_survivors.mp hn⟩

/-- Drop the error-budget hypothesis for any row error at most `H^(1/4)` (in particular
`H^(3/20)`). There are at most `C√H` such errors, so their bill is `O(H^(3/4))`. -/
theorem eventually_sparse_off_endgame {α : Type*} (D : ℝ) {C K c c₁ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hc : 0 < c) (hc₁ : 0 < c₁) :
    ∃ ν > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ (d : EndRows α) (y Z E : ℝ),
      c₁ * ((H : ℝ) / (Real.log H)^D) ≤ Z → c * Z ≤ (d.X.card : ℝ) → d.Bounds H y Z E C K →
      recipMass (d.lowOff y (Real.sqrt H)) ≤ ν → E ≤ (H : ℝ) ^ (1 / 4 : ℝ) →
      c / 2 * Z ≤ (d.survivors.card : ℝ) ∧ ∃ n ∈ d.X, n ∉ d.holes ∧ ∀ p ∈ d.P, ¬ d.hit p n := by
  obtain ⟨ν, hν, hb⟩ := eventually_sparse_off_endgame_of_budget (α := α) D hC hK hc hc₁
  refine ⟨ν, hν, ?_⟩
  filter_upwards [hb, eventually_mul_rpow_le_of_scale D (s := 3 / 4) (η := c / 8) (by norm_num)
    hC (by positivity) hc₁, eventually_gt_atTop (0 : ℕ)] with H h hnegl hH
  intro d y Z E hZ hX b hsmall hE
  apply h d y Z E hZ hX b hsmall
  have hS : ((d.medium y (endCut H)).card : ℝ) ≤ C * Real.sqrt H :=
    (Nat.cast_le.mpr ((card_filter_le ..).trans (card_le_card b.off_sub))).trans b.card_P
  have hx : (0 : ℝ) < H := by exact_mod_cast hH
  calc
    _ ≤ ((d.medium y (endCut H)).card : ℝ) * (H : ℝ)^(1 / 4 : ℝ) := by gcongr
    _ ≤ C * Real.sqrt H * (H : ℝ)^(1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = C * (H : ℝ)^(3 / 4 : ℝ) := by rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
    _ ≤ _ := hnegl Z hZ

/-- A single residue row in an arbitrary translated integer interval. This real version
of the trivial incidence bound works for composite positive moduli as well. -/
theorem card_filter_modEq_real_le {A : ℤ} {H p : ℕ} {X : Finset ℤ}
    (hI : X ⊆ Ioc A (A + H)) (hp : 0 < p) (a : ℤ) :
    ((X.filter fun n => n ≡ a [ZMOD (p : ℤ)]).card : ℝ) ≤ 1 + (H : ℝ) / p := by
  let V := (Ioc A (A + H)).filter fun n => n ≡ a [ZMOD (p : ℤ)]
  have hsub := card_le_card (filter_subset_filter (fun n => n ≡ a [ZMOD (p : ℤ)]) hI)
  suffices h : (V.card : ℚ) ≤ 1 + (H : ℚ) / p by
    apply (Nat.cast_le.mpr hsub).trans
    simpa only [Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Rat.cast_div] using (Rat.cast_le (K := ℝ)).2 h
  let U : ℚ := ((A : ℚ) + H - a) / p
  let L : ℚ := ((A : ℚ) - a) / p
  have he : (V.card : ℤ) = max (⌊U⌋ - ⌊L⌋) 0 := by
    simpa [V, U, L] using Int.Ioc_filter_modEq_card A (A + H) (r := (p : ℤ)) (by exact_mod_cast hp) a
  have he' : (V.card : ℚ) = max ((⌊U⌋ : ℚ) - (⌊L⌋ : ℚ)) 0 := by exact_mod_cast he
  rw [he', max_le_iff]
  have hid : U - L = (H : ℚ) / p := by dsimp [U, L]; ring
  exact ⟨by linarith only [Int.floor_le U, Int.lt_floor_add_one L, hid], by positivity⟩

/-- Unbundled integer-interval endgame with the concrete error `E = H^(3/20)`. `A` is an
arbitrary **integer** (possibly negative), `H` is a **natural** length, and residues `a p`
are integers. Choose `y = (H:ℝ)^b` for the desired lower cutoff. The far-row hypothesis of
`EndRows.Bounds` is proved from `hI`, not asked of the caller. -/
theorem eventually_exists_modEq_avoiding_sparse_off (D : ℝ) {C K c c₁ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hc : 0 < c) (hc₁ : 0 < c₁) :
    ∃ ν > (0 : ℝ), ∀ᶠ H : ℕ in atTop,
      ∀ (A : ℤ) (X holes : Finset ℤ) (P off : Finset ℕ) (a : ℕ → ℤ) (y Z : ℝ),
      X ⊆ Ioc A (A + H) → c₁ * ((H : ℝ) / (Real.log H)^D) ≤ Z → c * Z ≤ (X.card : ℝ) →
      (∀ p ∈ P, p.Prime) → (P.card : ℝ) ≤ C * Real.sqrt H → off ⊆ P →
      (holes.card : ℝ) ≤ C * Real.sqrt H →
      (∀ n ∈ X, n ∉ holes → ∀ p ∈ P, n ≡ a p [ZMOD (p : ℤ)] →
        (p ∈ off ∧ y ≤ (p : ℝ)) ∨ endCut H < (p : ℝ)) →
      (∀ p ∈ off, y ≤ (p : ℝ) → (p : ℝ) ≤ endCut H →
        ((X.filter fun n => n ≡ a p [ZMOD (p : ℤ)]).card : ℝ) ≤ K * Z / p + (H : ℝ) ^ (3 / 20 : ℝ)) →
      recipMass (off.filter fun p => y ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt H) ≤ ν →
      ∃ n ∈ X, n ∈ Ioc A (A + H) ∧ n ∉ holes ∧ ∀ p ∈ P, ¬ (n ≡ a p [ZMOD (p : ℤ)]) := by
  obtain ⟨ν, hν, h⟩ := eventually_sparse_off_endgame (α := ℤ) D hC hK hc hc₁
  refine ⟨ν, hν, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with H hH h1
  intro A X holes P off a y Z hI hZ hX hP hk ho he hcl hrow hsmall
  let d : EndRows ℤ := ⟨X, holes, P, off, fun p n => n ≡ a p [ZMOD (p : ℤ)]⟩
  have hr (p : ℕ) : d.row p = X.filter fun n => n ≡ a p [ZMOD (p : ℤ)] := by
    ext n; simp only [EndRows.mem_row, mem_filter]; rfl
  have b : d.Bounds H y Z ((H : ℝ) ^ (3 / 20 : ℝ)) C K := by
    refine ⟨hP, hk, ho, he, hcl, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp, hy, hq⟩ := mem_filter.mp hp
      rw [hr]; exact hrow p hp hy hq
    · intro p hp
      rw [hr]; exact card_filter_modEq_real_le hI (hP p (mem_filter.mp hp).1).pos (a p)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : (1 : ℝ) ≤ H)
    (by norm_num : (3 / 20 : ℝ) ≤ 1 / 4)
  obtain ⟨_, n, hn, he', hfree⟩ := hH d y Z _ hZ hX b hsmall hpow
  exact ⟨n, hn, hI hn, he', hfree⟩

end W9
