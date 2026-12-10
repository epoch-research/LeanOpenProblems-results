import Submission.ClusterDefs

/-!
# Ordered wedges, degree moments, and codegree deficits

An ordered wedge has center `u` and **distinct** endpoints `x,y`. All pair sums run
through `V × V`: `pair G x x = ∅`, so the diagonal has zero wedge mass. For a cap
`t` the diagonal is included in both the capacity `t * n²` and its unused part.

`dev_add_pairDeficit_eq` is the accounting identity behind the estimates:
when `d² = t n`, deviation plus unused capacity is exactly
`2 n d² + excess - (2d - 1) volume`. Thus a *lower* bound on volume suffices
for `near_cap_moment_bounds`; no division by the size of the graph is needed.
-/

open Finset SimpleGraph

namespace E713.Cluster

variable {V : Type*} [Fintype V]

section Counting

variable (G : SimpleGraph V)

@[simp] theorem pair_self (x : V) : pair G x x = ∅ := by simp [pair]

theorem mem_pair_iff {u x y : V} :
    u ∈ pair G x y ↔ x ≠ y ∧ G.Adj x u ∧ G.Adj y u := by
  by_cases h : x = y <;> simp [pair, h]

/-- Reverse an oriented edge in a sum, leaving its weight arbitrary. -/
theorem sum_neighbor_swap [∀ u, Fintype (G.neighborSet u)]
    {M : Type*} [AddCommMonoid M] (w : V → V → M) :
    (∑ u : V, ∑ x ∈ G.neighborFinset u, w u x) =
      ∑ x : V, ∑ u ∈ G.neighborFinset x, w u x :=
  sum_comm' fun u x => by simp [adj_comm]

/-- Exchange the center and the ordered endpoint pair of a wedge. The weight may
depend on *all three* vertices, so it can also impose local restrictions. -/
theorem sum_erase_wedges_eq_sum_pair [∀ u, Fintype (G.neighborSet u)] [DecidableEq V]
    {M : Type*} [AddCommMonoid M] (w : V → V → V → M) :
    (∑ u : V, ∑ x ∈ G.neighborFinset u, ∑ y ∈ (G.neighborFinset u).erase x, w u x y) =
      ∑ x : V, ∑ y : V, ∑ u ∈ pair G x y, w u x y := by
  rw [sum_neighbor_swap G]
  refine sum_congr rfl fun x _ => sum_comm' fun u y => ?_
  simp only [mem_univ, and_true, mem_neighborFinset, mem_erase, mem_pair_iff]
  exact ⟨fun ⟨hxu, hyx, huy⟩ => ⟨hyx.symm, hxu, huy.symm⟩,
    fun ⟨hxy, hxu, hyu⟩ => ⟨hxu, hxy.symm, hyu.symm⟩⟩

/-- Indicator version of the wedge swap. -/
theorem sum_wedges_eq_sum_pair [∀ u, Fintype (G.neighborSet u)] [DecidableEq V]
    {M : Type*} [AddCommMonoid M] (w : V → V → V → M) :
    (∑ u : V, ∑ x ∈ G.neighborFinset u, ∑ y ∈ G.neighborFinset u,
      if x ≠ y then w u x y else 0) = ∑ x : V, ∑ y : V, ∑ u ∈ pair G x y, w u x y := by
  rw [← sum_erase_wedges_eq_sum_pair]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  rw [← sum_filter, filter_ne]

open Classical in
/-- Local real mass of wedges whose endpoint codeighborhood satisfies `bad`. -/
noncomputable def localFail (bad : Finset V → Prop) (u : V) : ℝ :=
  ∑ x ∈ G.neighborFinset u, ∑ y ∈ G.neighborFinset u,
    if x ≠ y ∧ bad (pair G x y) then 1 else 0

theorem localFail_nonneg (bad : Finset V → Prop) (u : V) : 0 ≤ localFail G bad u := by
  unfold localFail
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

/-- Filtered-pair formulation with the caller's decidability for the predicate.
`failMass` itself deliberately does not take a decidability argument. -/
theorem failMass_eq_sum_filter (bad : Finset V → Prop) [DecidablePred bad] :
    failMass G bad = ∑ x : V, ∑ y : V with bad (pair G x y), ((pair G x y).card : ℝ) := by
  unfold failMass
  simp only [sum_filter]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : bad (pair G x y) <;> simp [h]

/-- Literal indicator sum, also with constructive neighborhood enumerations
and decision procedures supplied by a caller. -/
theorem sum_bad_wedges_eq_failMass [∀ u, Fintype (G.neighborSet u)] [DecidableEq V]
    (bad : Finset V → Prop) [DecidablePred bad] :
    (∑ u : V, ∑ x ∈ G.neighborFinset u, ∑ y ∈ G.neighborFinset u,
      if x ≠ y ∧ bad (pair G x y) then (1 : ℝ) else 0) = failMass G bad := by
  simp_rw [ite_and]
  rw [sum_wedges_eq_sum_pair, failMass_eq_sum_filter G bad]
  simp only [sum_filter]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : bad (pair G x y) <;> simp [h]

/-- In particular, no hypothesis `¬ bad ∅` is needed in the swap. -/
theorem sum_localFail_eq_failMass (bad : Finset V → Prop) :
    (∑ u : V, localFail G bad u) = failMass G bad := by
  classical
  exact sum_bad_wedges_eq_failMass G bad

/-- The failure mass is monotone in the failure predicate. -/
theorem failMass_mono {p q : Finset V → Prop} (h : ∀ S, p S → q S) :
    failMass G p ≤ failMass G q := by
  unfold failMass
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hp : p (pair G x y)
  · simp [hp, h _ hp]
  · rw [if_neg hp]; split <;> positivity

/-- A union of failure tests costs at most the sum of their failure masses. -/
theorem failMass_or_le (p q : Finset V → Prop) :
    failMass G (fun S => p S ∨ q S) ≤ failMass G p + failMass G q := by
  unfold failMass
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hp : p (pair G x y) <;> by_cases hq : q (pair G x y) <;> simp [hp, hq]

theorem failMass_nonneg (bad : Finset V → Prop) : 0 ≤ failMass G bad := by
  rw [← sum_localFail_eq_failMass]
  exact sum_nonneg fun u _ => localFail_nonneg G bad u

/-- No bad off-diagonal pairs implies exactly zero failure mass. -/
theorem failMass_eq_zero_of_no_bad {bad : Finset V → Prop}
    (h : ∀ x y : V, x ≠ y → ¬ bad (pair G x y)) : failMass G bad = 0 := by
  unfold failMass
  apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
  by_cases hxy : x = y
  · subst y; simp
  · simp [h x y hxy]

/-- The natural second moment: distinct wedges plus the omitted diagonal choices. -/
theorem sum_card_pair_add_sum_degree [∀ u, Fintype (G.neighborSet u)] :
    (∑ x : V, ∑ y : V, (pair G x y).card) + (∑ u : V, G.degree u) = ∑ u : V, (G.degree u)^2 := by
  classical
  have hw := sum_erase_wedges_eq_sum_pair G (fun _ _ _ => (1 : ℕ))
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] at hw
  rw [← hw, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  calc
    _ = ∑ x ∈ G.neighborFinset u, (((G.neighborFinset u).erase x).card + 1) := by
      simp [sum_add_distrib]
    _ = ∑ _x ∈ G.neighborFinset u, (G.neighborFinset u).card :=
      sum_congr rfl fun x hx => card_erase_add_one hx
    _ = _ := by simp [pow_two]

open Classical in
/-- Real (unnormalized) second degree moment. -/
noncomputable abbrev degreeSqSum : ℝ := ∑ u : V, (G.degree u : ℝ)^2

omit [Fintype V] in
private theorem degree_congr_fintype (u : V) (i j : Fintype (G.neighborSet u)) :
    @SimpleGraph.degree V G u i = @SimpleGraph.degree V G u j :=
  congrArg (@SimpleGraph.degree V G u) (Subsingleton.elim i j)

/-- Real moments in `ClusterDefs` use classical enumerations internally. These
expansions also work when the caller has computable adjacency/neighbor instances. -/
theorem degreeSqSum_eq_sum [∀ u, Fintype (G.neighborSet u)] :
    degreeSqSum G = ∑ u, (G.degree u : ℝ)^2 :=
  sum_congr rfl fun u _ => congrArg (fun k : ℕ => (k : ℝ)^2) (degree_congr_fintype G u _ _)

theorem volume_eq_sum_degree [∀ u, Fintype (G.neighborSet u)] :
    volume G = ∑ u, (G.degree u : ℝ) :=
  sum_congr rfl fun u _ => congrArg (fun k : ℕ => (k : ℝ)) (degree_congr_fintype G u _ _)

theorem dev_eq_sum_degree [∀ u, Fintype (G.neighborSet u)] (d : ℝ) :
    dev G d = ∑ u, ((G.degree u : ℝ) - d)^2 :=
  sum_congr rfl fun u _ => congrArg (fun k : ℕ => ((k : ℝ) - d)^2) (degree_congr_fintype G u _ _)

theorem sum_card_pair_add_volume :
    (∑ x : V, ∑ y : V, ((pair G x y).card : ℝ)) + volume G = degreeSqSum G := by
  classical
  unfold volume degreeSqSum
  exact_mod_cast sum_card_pair_add_sum_degree G

/-- Cauchy–Schwarz, without division or a nonempty-type assumption. -/
theorem volume_sq_le : (volume G)^2 ≤ nV V * degreeSqSum G := by
  classical
  simpa [volume, degreeSqSum, nV] using
    (sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℝ)) (fun u => (G.degree u : ℝ)))

theorem dev_nonneg (d : ℝ) : 0 ≤ dev G d := sum_nonneg fun _ _ => sq_nonneg _

/-- The exact expansion is useful even when the reference scale is not the mean. -/
theorem dev_eq_degreeSqSum (d : ℝ) :
    dev G d = degreeSqSum G - 2 * d * volume G + nV V * d^2 := by
  unfold dev degreeSqSum volume nV
  simp_rw [show ∀ a : ℝ, (a - d)^2 = a^2 - 2 * d * a + d^2 by intro a; ring]
  simp [sum_add_distrib, sum_sub_distrib, mul_sum]

end Counting

section Capacity

variable (G : SimpleGraph V)

/-- Unused ordered-pair capacity below `t`, including the diagonal. Subtraction
inside the cast is natural truncated subtraction. -/
noncomputable def pairDeficit (t : ℕ) : ℝ :=
  ∑ x : V, ∑ y : V, ((t - (pair G x y).card : ℕ) : ℝ)

/-- Excess above `t`: a pair of size `c > t` contributes only `c - t`, not `c`. -/
noncomputable def pairExcess (t : ℕ) : ℝ :=
  ∑ x : V, ∑ y : V, (((pair G x y).card - t : ℕ) : ℝ)

theorem pairDeficit_nonneg (t : ℕ) : 0 ≤ pairDeficit G t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem pairExcess_nonneg (t : ℕ) : 0 ≤ pairExcess G t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Exact accounting before any graph or near-extremality inequality. -/
theorem sum_card_pair_add_deficit (t : ℕ) :
    (∑ x : V, ∑ y : V, ((pair G x y).card : ℝ)) + pairDeficit G t =
      (t : ℝ) * (nV V)^2 + pairExcess G t := by
  have h (c : ℕ) : (c : ℝ) + ((t - c : ℕ) : ℝ) = t + ((c - t : ℕ) : ℝ) := by
    exact_mod_cast (show c + (t - c) = t + (c - t) by omega)
  unfold pairDeficit pairExcess
  calc
    _ = ∑ x : V, ∑ y : V, (((pair G x y).card : ℝ) + ((t - (pair G x y).card : ℕ) : ℝ)) := by
      simp only [sum_add_distrib]
    _ = ∑ x : V, ∑ y : V, ((t : ℝ) + (((pair G x y).card - t : ℕ) : ℝ)) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _
    _ = _ := by simp [sum_add_distrib, nV]; ring

theorem pairExcess_le_failMass (t : ℕ) :
    pairExcess G t ≤ failMass G (fun S => t < S.card) := by
  unfold pairExcess failMass
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : t < (pair G x y).card
  · rw [if_pos h]; exact_mod_cast Nat.sub_le (pair G x y).card t
  · simp [h, Nat.sub_eq_zero_of_le (le_of_not_gt h)]

/-- Rectangular (in particular, prefix) sums have their own capacity; one may
charge their entire excess to the global excess, or further to `failMass`. -/
theorem sum_card_pair_on_le_cap (A B : Finset V) (t : ℕ) :
    (∑ x ∈ A, ∑ y ∈ B, ((pair G x y).card : ℝ)) ≤
      (t : ℝ) * A.card * B.card + pairExcess G t := by
  let e (x y : V) : ℝ := (((pair G x y).card - t : ℕ) : ℝ)
  have he (x y : V) : 0 ≤ e x y := Nat.cast_nonneg _
  have h (c : ℕ) : (c : ℝ) ≤ t + ((c - t : ℕ) : ℝ) := by
    exact_mod_cast (show c ≤ t + (c - t) by omega)
  have hsub : (∑ x ∈ A, ∑ y ∈ B, e x y) ≤ pairExcess G t := calc
    _ ≤ ∑ x ∈ A, ∑ y : V, e x y := sum_le_sum fun x _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ B) fun y _ _ => he x y
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => sum_nonneg fun y _ => he x y
  calc
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, ((t : ℝ) + e x y) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _
    _ = (t : ℝ) * A.card * B.card + ∑ x ∈ A, ∑ y ∈ B, e x y := by simp [sum_add_distrib]; ring
    _ ≤ _ := add_le_add le_rfl hsub

theorem pairExcess_eq_zero_of_failMass_eq_zero {t : ℕ}
    (h : failMass G (fun S => t < S.card) = 0) : pairExcess G t = 0 :=
  le_antisymm ((pairExcess_le_failMass G t).trans_eq h) (pairExcess_nonneg G t)

theorem failMass_above_eq_zero_of_cap {t : ℕ}
    (h : ∀ x y : V, x ≠ y → (pair G x y).card ≤ t) :
    failMass G (fun S => t < S.card) = 0 :=
  failMass_eq_zero_of_no_bad G fun x y hxy => not_lt_of_ge (h x y hxy)

theorem pairExcess_eq_zero_of_cap {t : ℕ} (h : ∀ x y : V, x ≠ y → (pair G x y).card ≤ t) :
    pairExcess G t = 0 := pairExcess_eq_zero_of_failMass_eq_zero G (failMass_above_eq_zero_of_cap G h)

/-- Integrality is essential: every undersized pair uses at least one unit of
deficit, and has wedge mass at most `t-1`. This gives zero for `t = 1`. -/
theorem failMass_below_le_pairDeficit (t : ℕ) :
    failMass G (fun S => S.card < t) ≤ ((t - 1 : ℕ) : ℝ) * pairDeficit G t := by
  unfold failMass pairDeficit
  simp_rw [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  let c := (pair G x y).card
  by_cases h : c < t
  · rw [if_pos h]
    exact_mod_cast (calc
      c ≤ t - 1 := by omega
      _ ≤ (t - 1) * (t - c) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt h))
  · rw [if_neg h]; positivity

theorem degreeSqSum_add_pairDeficit_eq (t : ℕ) :
    degreeSqSum G + pairDeficit G t = (t : ℝ) * (nV V)^2 + pairExcess G t + volume G := by
  linarith only [sum_card_pair_add_volume G, sum_card_pair_add_deficit G t]

/-- The standard upper second-moment bound, with no density hypotheses. -/
theorem degreeSqSum_le_cap (t : ℕ) :
    degreeSqSum G ≤ (t : ℝ) * (nV V)^2 + failMass G (fun S => t < S.card) + volume G := by
  linarith only [degreeSqSum_add_pairDeficit_eq G t, pairDeficit_nonneg G t,
    pairExcess_le_failMass G t]

/-- The deviation and the deficit spend the *same* error budget. The coefficient
`2 * d - 1` retains the lower-order diagonal contribution to the degree moment. -/
theorem dev_add_pairDeficit_eq (t : ℕ) (d : ℝ) :
    dev G d + pairDeficit G t = (t : ℝ) * (nV V)^2 + nV V * d^2 + pairExcess G t -
      (2 * d - 1) * volume G := by
  linarith only [degreeSqSum_add_pairDeficit_eq G t, dev_eq_degreeSqSum G d]

/-- A first-moment upper bound with arbitrary reference scale, requiring no division. -/
theorem mul_volume_le_cap (t : ℕ) (d : ℝ) :
    (2 * d - 1) * volume G ≤ (t : ℝ) * (nV V)^2 + nV V * d^2 + pairExcess G t := by
  linarith only [dev_add_pairDeficit_eq G t d, dev_nonneg G d, pairDeficit_nonneg G t]

end Capacity

section Stability

variable (G : SimpleGraph V) {t : ℕ} {d τ : ℝ}

private theorem capacity_le_scale (hscale : (t : ℝ) * nV V ≤ d^2) :
    (t : ℝ) * (nV V)^2 ≤ nV V * d^2 := by
  simpa only [pow_two, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α := ℝ) (Fintype.card V))

/-- First substitute a volume *lower* bound into the exact budget. This estimate
keeps the linear term and does not assume the failure mass is small. -/
theorem dev_add_pairDeficit_le_density (hscale : (t : ℝ) * nV V ≤ d^2) (hd : 1 ≤ 2 * d)
    (hvol : (1 - τ) * nV V * d ≤ volume G) :
    dev G d + pairDeficit G t ≤ pairExcess G t + 2 * τ * nV V * d^2 + (1 - τ) * nV V * d := by
  have hv := mul_le_mul_of_nonneg_left hvol (sub_nonneg.mpr hd)
  linarith only [dev_add_pairDeficit_eq G t d, capacity_le_scale hscale, hv]

/-- At large scale, the linear term costs only one more unit of error. The
excess stays *exact*; in particular it vanishes under a pointwise codegree cap. -/
theorem dev_add_pairDeficit_le_excess_add (hscale : (t : ℝ) * nV V ≤ d^2)
    (hd : 1 ≤ 2 * d) (hτ : 0 ≤ τ) (hlarge : 1 ≤ τ * d)
    (hvol : (1 - τ) * nV V * d ≤ volume G) :
    dev G d + pairDeficit G t ≤ pairExcess G t + 3 * τ * nV V * d^2 := by
  have hnd := mul_nonneg (show 0 ≤ nV V from Nat.cast_nonneg _) (show 0 ≤ d by linarith only [hd])
  linarith only [dev_add_pairDeficit_le_density G hscale hd hvol,
    mul_le_mul_of_nonneg_right hlarge hnd, mul_nonneg hτ hnd]

/-- Joint stability theorem. No nonemptiness or lower bound on `t` is needed;
the numerical hypotheses also allow any `τ ≤ 1`, not just `τ ≤ 0.01`. -/
theorem dev_add_pairDeficit_le_near_cap (hscale : (t : ℝ) * nV V ≤ d^2)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hlarge : 1 / τ ≤ d)
    (hvol : (1 - τ) * nV V * d ≤ volume G)
    (hbad : failMass G (fun S => t < S.card) ≤ τ * nV V * d^2) :
    dev G d + pairDeficit G t ≤ 4 * τ * nV V * d^2 := by
  have hd : 1 ≤ d := ((one_le_div hτ).mpr hτ₁).trans hlarge
  have hprod : 1 ≤ τ * d := by simpa only [mul_comm] using (div_le_iff₀ hτ).mp hlarge
  linarith only [dev_add_pairDeficit_le_excess_add G hscale (by linarith only [hd]) hτ.le hprod hvol,
    pairExcess_le_failMass G t, hbad]

/-- Volume upper bound from the cap and its failure budget alone. -/
theorem volume_le_near_cap (hscale : (t : ℝ) * nV V ≤ d^2)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hlarge : 1 / τ ≤ d)
    (hbad : failMass G (fun S => t < S.card) ≤ τ * nV V * d^2) :
    volume G ≤ (1 + 2 * τ) * nV V * d := by
  have hd : 1 ≤ d := ((one_le_div hτ).mpr hτ₁).trans hlarge
  have hprod := (div_le_iff₀ hτ).mp hlarge
  have hx : 1 + 2 * τ ≤ 3 * (d * τ) := by linarith only [hprod, hτ₁]
  have hnd := mul_nonneg (show 0 ≤ nV V from Nat.cast_nonneg _) (show 0 ≤ d by linarith only [hd])
  apply le_of_mul_le_mul_left (a := 2 * d - 1) _ (by linarith only [hd])
  linarith only [mul_volume_le_cap G t d, capacity_le_scale hscale, pairExcess_le_failMass G t,
    hbad, mul_le_mul_of_nonneg_right hx hnd]

/-- Separate the joint budget into the two conclusions used in cleaning. -/
theorem dev_and_failMass_below_le_of_budget {K : ℝ} (h : dev G d + pairDeficit G t ≤ K) :
    dev G d ≤ K ∧ failMass G (fun S => S.card < t) ≤ ((t - 1 : ℕ) : ℝ) * K := by
  constructor
  · linarith only [h, pairDeficit_nonneg G t]
  · exact (failMass_below_le_pairDeficit G t).trans (mul_le_mul_of_nonneg_left
      (by linarith only [h, dev_nonneg G d]) (Nat.cast_nonneg _))

/-- Ready-to-use square-root scale version. The bound on low codegrees is on
*wedge mass*, not just the number of exceptional endpoint pairs. -/
theorem near_cap_moment_bounds (hd : d = Real.sqrt ((t : ℝ) * nV V))
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hlarge : 1 / τ ≤ d)
    (hvol : (1 - τ) * nV V * d ≤ volume G)
    (hbad : failMass G (fun S => t < S.card) ≤ τ * nV V * d^2) :
    dev G d ≤ 4 * τ * nV V * d^2 ∧
      failMass G (fun S => S.card < t) ≤ 4 * ((t - 1 : ℕ) : ℝ) * τ * nV V * d^2 := by
  have hscale : (t : ℝ) * nV V ≤ d^2 := by
    rw [hd, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  obtain ⟨hdev, hlo⟩ := dev_and_failMass_below_le_of_budget G
    (dev_add_pairDeficit_le_near_cap G hscale hτ hτ₁ hlarge hvol hbad)
  exact ⟨hdev, by linarith only [hlo]⟩

end Stability

section SmallSets

variable (G : SimpleGraph V)

/-- Any subset, without a priori regularity assumptions. The pointwise bound
is `a² ≤ 2d² + 2(a-d)²`, leaving all the error inside `dev`. -/
theorem sum_degree_sq_on_le [∀ u, Fintype (G.neighborSet u)] (Z : Finset V) (d : ℝ) :
    (∑ u ∈ Z, (G.degree u : ℝ)^2) ≤ 2 * (Z.card : ℝ) * d^2 + 2 * dev G d := by
  have hsub : (∑ u ∈ Z, ((G.degree u : ℝ) - d)^2) ≤ dev G d := by
    rw [dev_eq_sum_degree G]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ u ∈ Z, (2 * d^2 + 2 * ((G.degree u : ℝ) - d)^2) := by
      refine sum_le_sum fun u _ => ?_
      linarith only [sq_nonneg ((G.degree u : ℝ) - 2 * d)]
    _ = 2 * (Z.card : ℝ) * d^2 + 2 * ∑ u ∈ Z, ((G.degree u : ℝ) - d)^2 := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
    _ ≤ _ := by linarith only [hsub]

/-- A set of relative size `δ` carries at most `2δ+2ε` of the reference second
moment if the normalized squared deviation is at most `ε`. -/
theorem sum_degree_sq_on_le_of_small [∀ u, Fintype (G.neighborSet u)] (Z : Finset V) {δ ε d : ℝ}
    (hZ : (Z.card : ℝ) ≤ δ * nV V) (hdev : dev G d ≤ ε * nV V * d^2) :
    (∑ u ∈ Z, (G.degree u : ℝ)^2) ≤ (2 * δ + 2 * ε) * nV V * d^2 := by
  linarith only [sum_degree_sq_on_le G Z d, hdev, mul_le_mul_of_nonneg_right hZ (sq_nonneg d)]

/-- Division-free finite Markov bound. `Z` can be a threshold filter or any
other set on which the lower bound is known. -/
theorem card_mul_le_weight_sum (Z : Finset V) {w : V → ℝ} {a : ℝ}
    (hw : ∀ u, 0 ≤ w u) (hZ : ∀ u ∈ Z, a ≤ w u) : (Z.card : ℝ) * a ≤ ∑ u : V, w u := calc
  _ = ∑ _u ∈ Z, a := by simp
  _ ≤ ∑ u ∈ Z, w u := sum_le_sum hZ
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun u _ _ => hw u

/-- Squared-deviation Markov bound; the normalization may also be zero. -/
theorem card_mul_sq_le_dev [∀ u, Fintype (G.neighborSet u)] (Z : Finset V) {a d : ℝ} (ha : 0 ≤ a)
    (hZ : ∀ u ∈ Z, a ≤ |(G.degree u : ℝ) - d|) : (Z.card : ℝ) * a^2 ≤ dev G d := by
  rw [dev_eq_sum_degree G]
  apply card_mul_le_weight_sum Z (w := fun u => ((G.degree u : ℝ) - d)^2) (fun _ => sq_nonneg _)
  intro u hu
  simpa only [sq_abs] using pow_le_pow_left₀ ha (hZ u hu) 2

/-- Relative degree outliers occupy at most an `ε / ζ²` fraction of the graph. -/
theorem card_degree_outliers_le [∀ u, Fintype (G.neighborSet u)] (Z : Finset V) {d ζ ε : ℝ} (hd : 0 < d) (hζ : 0 < ζ)
    (hdev : dev G d ≤ ε * nV V * d^2) (hZ : ∀ u ∈ Z, ζ * d ≤ |(G.degree u : ℝ) - d|) :
    (Z.card : ℝ) ≤ (ε / ζ^2) * nV V := by
  have h := (card_mul_sq_le_dev G Z (mul_nonneg hζ.le hd.le) hZ).trans hdev
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hζ)]
  apply le_of_mul_le_mul_right (a := d^2) _ (sq_pos_of_pos hd)
  linarith only [h]

/-- Division-free Markov bound at wedge centers, for an arbitrary failure test. -/
theorem card_mul_le_failMass (bad : Finset V → Prop) (Z : Finset V) {a : ℝ}
    (hZ : ∀ u ∈ Z, a ≤ localFail G bad u) : (Z.card : ℝ) * a ≤ failMass G bad := by
  rw [← sum_localFail_eq_failMass]
  exact card_mul_le_weight_sum Z (localFail_nonneg G bad) hZ

/-- In particular this applies with `bad S := t < S.card`. -/
theorem card_localFail_outliers_le (bad : Finset V → Prop) (Z : Finset V) {d ζ ε : ℝ}
    (hd : 0 < d) (hζ : 0 < ζ) (hmass : failMass G bad ≤ ε * nV V * d^2)
    (hZ : ∀ u ∈ Z, ζ * d^2 ≤ localFail G bad u) : (Z.card : ℝ) ≤ (ε / ζ) * nV V := by
  have h := (card_mul_le_failMass G bad Z hZ).trans hmass
  rw [div_mul_eq_mul_div, le_div_iff₀ hζ]
  apply le_of_mul_le_mul_right (a := d^2) _ (sq_pos_of_pos hd)
  linarith only [h]

end SmallSets

end E713.Cluster
