import FormalConjecturesUtil

/-!
# Finite saturation of ordered two-paths

`satCodeg G b c` always counts common neighbors, including when `b = c`.
For path statistics we count **distinct** endpoints. `satPairCodeg` is thus the
real codegree extended by zero on the diagonal. Its deficit and absolute error
are summed over all `n²` ordered pairs; these bounds in particular dominate the
corresponding sums over distinct pairs.

`sat_saturation` turns a degree-sum lower bound and a *path mass* upper-tail
bound into simultaneous degree and codegree concentration. All estimates are
unnormalized finite sums. No regularity or maximum degree bound is assumed.
-/

namespace Erdos713.Compress

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "nR" => (Fintype.card V : ℝ)

/-- Natural codegree, with the genuine common neighborhood on the diagonal. -/
def satCodeg (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card

@[simp] theorem satCodeg_self (u : V) : satCodeg G u u = G.degree u := by simp [satCodeg]

theorem satCodeg_comm (u v : V) : satCodeg G u v = satCodeg G v u := by
  simp only [satCodeg, Finset.inter_comm (G.neighborFinset u)]

/-- Off-diagonal path weight, extended by zero to *all* ordered pairs. -/
def satPairCodeg (u v : V) : ℝ := if u ≠ v then (satCodeg G u v : ℝ) else 0

@[simp] theorem satPairCodeg_self (u : V) : satPairCodeg G u u = 0 := by simp [satPairCodeg]

theorem satPairCodeg_nonneg (u v : V) : 0 ≤ satPairCodeg G u v := by
  unfold satPairCodeg
  split <;> positivity

/-- Two-path mass with arbitrary distinct endpoints. -/
def satPathMass : ℝ := ∑ u, ∑ v, satPairCodeg G u v

/-- Path mass selected by a predicate on its two endpoints. -/
def satSelectedMass (P : V → V → Prop) [DecidableRel P] : ℝ :=
  ∑ u, ∑ v, if u ≠ v ∧ P u v then (satCodeg G u v : ℝ) else 0

/-- The same selection of paths, counted at the middle vertex `x`. -/
def satLocalMass (P : V → V → Prop) [DecidableRel P] (x : V) : ℝ :=
  ∑ u ∈ G.neighborFinset x, ∑ v ∈ G.neighborFinset x, if u ≠ v ∧ P u v then 1 else 0

/-- Upper tail, with a strict cutoff and weight equal to the codegree, not one. -/
noncomputable def satTailMass (T : ℝ) : ℝ :=
  satSelectedMass G fun u v => T < (satCodeg G u v : ℝ)

/-- Lower tail, with a strict cutoff and weight equal to the codegree, not one. -/
noncomputable def satLowMass (T : ℝ) : ℝ :=
  satSelectedMass G fun u v => (satCodeg G u v : ℝ) < T

/-- Total positive excess above `s`. -/
noncomputable def satExcess (s : ℝ) : ℝ := ∑ u, ∑ v, max (satPairCodeg G u v - s) 0

/-- Total positive deficit below `s` (including `s` on the diagonal when `s ≥ 0`). -/
noncomputable def satDeficit (s : ℝ) : ℝ := ∑ u, ∑ v, max (s - satPairCodeg G u v) 0

/-- Unnormalized absolute error of the zero-extended codegree. -/
noncomputable def satCodegL1 (s : ℝ) : ℝ := ∑ u, ∑ v, |satPairCodeg G u v - s|

/-- Unnormalized squared degree error about the target `d₀`, not necessarily the mean. -/
noncomputable def satDegreeVariance (d₀ : ℝ) : ℝ := ∑ x, ((G.degree x : ℝ) - d₀) ^ 2

/- Count by endpoints or by middle vertex. -/

/-- Weighted common-neighbor double count, **including** the diagonal.
Weights may be chosen to vanish on the diagonal to count only actual two-paths. -/
theorem sat_sum_codeg_mul {R : Type*} [Semiring R] (w : V → V → R) :
    (∑ u, ∑ v, (satCodeg G u v : R) * w u v) =
      ∑ x, ∑ u ∈ G.neighborFinset x, ∑ v ∈ G.neighborFinset x, w u v := by
  have hset (u v : V) : G.neighborFinset u ∩ G.neighborFinset v =
      Finset.univ.filter fun x => G.Adj x u ∧ G.Adj x v := by
    ext x
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [G.adj_comm u x, G.adj_comm v x]
  have hmul (u v : V) : (satCodeg G u v : R) * w u v =
      ∑ x, if G.Adj x u ∧ G.Adj x v then w u v else 0 := by
    rw [satCodeg, hset, ← Finset.sum_filter]
    simp
  simp_rw [hmul]
  calc
    _ = ∑ u, ∑ x, ∑ v, if G.Adj x u ∧ G.Adj x v then w u v else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ u, ∑ v, if G.Adj x u ∧ G.Adj x v then w u v else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : G.Adj x u <;> simp [hu]

/-- Clean natural double count: ordered pairs of *different* neighbors of a middle vertex. -/
theorem sat_sum_codeg_ne :
    (∑ u, ∑ v, if u ≠ v then satCodeg G u v else 0) =
      ∑ x, G.degree x * (G.degree x - 1) := by
  have hmul (u v : V) : (if u ≠ v then satCodeg G u v else 0) =
      satCodeg G u v * (if u ≠ v then 1 else 0) := by by_cases h : u ≠ v <;> simp [h]
  simp_rw [hmul]
  have hw := sat_sum_codeg_mul (R := ℕ) G (fun u v => if u ≠ v then 1 else 0)
  simp only [Nat.cast_id] at hw
  rw [hw]
  apply Finset.sum_congr rfl
  intro x _
  have hrow (u : V) (hu : u ∈ G.neighborFinset x) :
      (∑ v ∈ G.neighborFinset x, if u ≠ v then (1 : ℕ) else 0) = G.degree x - 1 := by
    rw [Finset.sum_boole, Finset.filter_ne, Finset.card_erase_of_mem hu,
      SimpleGraph.card_neighborFinset_eq_degree, Nat.cast_id]
  rw [Finset.sum_congr rfl hrow]
  simp

/-- Total number of ordered two-paths as a real factorial moment of the degrees. -/
theorem sat_pathMass_eq : satPathMass G = ∑ x, (G.degree x : ℝ) * ((G.degree x : ℝ) - 1) := by
  have hcast (d : ℕ) : ((d * (d - 1) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    cases d with
    | zero => simp
    | succ d => simp
  calc
    _ = ((∑ u, ∑ v, if u ≠ v then satCodeg G u v else 0 : ℕ) : ℝ) := by
      simp only [satPathMass, satPairCodeg, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    _ = _ := by rw [sat_sum_codeg_ne, Nat.cast_sum]; simp only [hcast]

/-- Localization of an endpoint event has no loss: its global path mass is the sum
of the numbers of exceptional neighbor pairs at all middle vertices. -/
theorem sat_sum_localMass (P : V → V → Prop) [DecidableRel P] :
    (∑ x, satLocalMass G P x) = satSelectedMass G P := by
  unfold satLocalMass satSelectedMass
  rw [← sat_sum_codeg_mul (R := ℝ) G (fun u v => if u ≠ v ∧ P u v then 1 else 0)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  split <;> simp

/- The two bookkeeping identities behind saturation. -/

/-- Completing the square: the coefficient of the degree sum is nonpositive for `d₀ ≥ 1/2`. -/
theorem sat_variance_identity (d₀ : ℝ) :
    satDegreeVariance G d₀ = satPathMass G - (2 * d₀ - 1) * (∑ x, (G.degree x : ℝ)) +
      nR * d₀ ^ 2 := by
  have h (d : ℝ) : (d - d₀) ^ 2 = d * (d - 1) - (2 * d₀ - 1) * d + d₀ ^ 2 := by ring
  simp only [satDegreeVariance, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sat_pathMass_eq]

/-- The signed error is the excess minus the deficit, summed over exactly `n²` terms. -/
theorem sat_mass_balance (s : ℝ) :
    satPathMass G = s * nR ^ 2 + satExcess G s - satDeficit G s := by
  have h (c : ℝ) : c = s + max (c - s) 0 - max (s - c) 0 := by
    rcases le_total c s with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  calc
    _ = ∑ u, ∑ v, (s + max (satPairCodeg G u v - s) 0 - max (s - satPairCodeg G u v) 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h _
    _ = _ := by simp [satExcess, satDeficit, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- The absolute error is the sum of the excess and deficit. -/
theorem sat_codegL1_eq (s : ℝ) : satCodegL1 G s = satExcess G s + satDeficit G s := by
  have h (c : ℝ) : |c - s| = max (c - s) 0 + max (s - c) 0 := by
    rcases le_total c s with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h), add_zero]
  simp only [satCodegL1, satExcess, satDeficit, h, Finset.sum_add_distrib]

/- Saturation. -/

omit [DecidableEq V] in
theorem satDegreeVariance_nonneg (d₀ : ℝ) : 0 ≤ satDegreeVariance G d₀ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem satDeficit_nonneg (s : ℝ) : 0 ≤ satDeficit G s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Below the ceiling the positive excess costs at most `eps*s` per pair;
above it, charge the entire codegree to the path-weighted upper tail. -/
theorem sat_excess_le_tail {s eps : ℝ} (hs : 0 ≤ s) (he : 0 ≤ eps) :
    satExcess G s ≤ eps * s * nR ^ 2 + satTailMass G ((1 + eps) * s) := by
  have hes := mul_nonneg he hs
  have h (u v : V) : max (satPairCodeg G u v - s) 0 ≤ eps * s +
      (if u ≠ v ∧ (1 + eps) * s < (satCodeg G u v : ℝ) then (satCodeg G u v : ℝ) else 0) := by
    by_cases huv : u ≠ v
    · simp only [satPairCodeg, if_pos huv]
      split <;> rename_i ht
      · exact max_le (by linarith) (add_nonneg hes (Nat.cast_nonneg _))
      · rw [add_zero]
        have hle := le_of_not_gt (fun h => ht ⟨huv, h⟩)
        exact max_le (by nlinarith only [hle]) hes
    · simp [satPairCodeg, huv, max_eq_right (neg_nonpos.mpr hs), hes]
  calc
    _ ≤ ∑ u, ∑ v, (eps * s + (if u ≠ v ∧ (1 + eps) * s < (satCodeg G u v : ℝ) then
          (satCodeg G u v : ℝ) else 0)) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h u v
    _ = _ := by simp [Finset.sum_add_distrib, satTailMass, satSelectedMass]; ring

/-- The degree-sum lower bound controls *both* variance and deficit, up to the excess.
`n*d₀` is the finite correction coming from `d(d-1)` rather than `d²`. -/
theorem sat_variance_add_deficit_le {s d₀ eps : ℝ} (hd : 1 ≤ 2 * d₀) (he : 0 ≤ eps)
    (hscale : d₀ ^ 2 = s * nR) (hmean : (1 - eps) * nR * d₀ ≤ ∑ x, (G.degree x : ℝ)) :
    satDegreeVariance G d₀ + satDeficit G s ≤ satExcess G s + 2 * eps * s * nR ^ 2 + nR * d₀ := by
  have hn : 0 ≤ nR := Nat.cast_nonneg _
  have hscale' : nR * d₀ ^ 2 = s * nR ^ 2 := by rw [hscale]; ring
  have hm := mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr hd)
  calc
    _ = satExcess G s + 2 * (nR * d₀ ^ 2) - (2 * d₀ - 1) * (∑ x, (G.degree x : ℝ)) := by
      rw [sat_variance_identity, sat_mass_balance G s, ← hscale']; ring
    _ ≤ satExcess G s + 2 * (nR * d₀ ^ 2) - (2 * d₀ - 1) * ((1 - eps) * nR * d₀) := by
      linarith only [hm]
    _ = satExcess G s + 2 * eps * (nR * d₀ ^ 2) + nR * d₀ - eps * nR * d₀ := by ring
    _ ≤ _ := by
      rw [hscale']
      nlinarith only [mul_nonneg (mul_nonneg he hn) (show 0 ≤ d₀ by linarith only [hd])]

/-- Without any absorption assumption the additive error is explicit: `n*d₀`, i.e.
`1/d₀` of the reference mass `s*n²`. In particular no estimate involving an
unspecified asymptotic constant is needed. -/
theorem sat_saturation_finite {s d₀ eps : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ 2 * d₀) (he : 0 ≤ eps)
    (hscale : d₀ ^ 2 = s * nR) (hmean : (1 - eps) * nR * d₀ ≤ ∑ x, (G.degree x : ℝ))
    (htail : satTailMass G ((1 + eps) * s) ≤ eps * s * nR ^ 2) :
    satDegreeVariance G d₀ + satDeficit G s ≤ 4 * eps * s * nR ^ 2 + nR * d₀ ∧
    satCodegL1 G s ≤ 6 * eps * s * nR ^ 2 + nR * d₀ := by
  have hE := sat_excess_le_tail G hs he
  have hJ := sat_variance_add_deficit_le G hd he hscale hmean
  constructor
  · linarith only [hJ, hE, htail]
  · rw [sat_codegL1_eq]
    linarith only [hJ, hE, htail, satDegreeVariance_nonneg G d₀]

/-- When `s ≥ 1`, `1/d₀ ≤ 1/√n` and no absorption hypothesis is needed.
This gives the explicit `O(eps + 1/√n)` form. -/
theorem sat_saturation_sqrt {s d₀ eps : ℝ} (hs : 1 ≤ s) (hd : 0 < d₀) (he : 0 ≤ eps)
    (hscale : d₀ ^ 2 = s * nR) (hmean : (1 - eps) * nR * d₀ ≤ ∑ x, (G.degree x : ℝ))
    (htail : satTailMass G ((1 + eps) * s) ≤ eps * s * nR ^ 2) :
    satDegreeVariance G d₀ ≤ (4 * eps + 1 / Real.sqrt nR) * s * nR ^ 2 ∧
    satCodegL1 G s ≤ (6 * eps + 1 / Real.sqrt nR) * s * nR ^ 2 := by
  have hn : 0 < nR := by
    by_contra! hn
    have hzero := le_antisymm hn (Nat.cast_nonneg _)
    rw [hzero, mul_zero] at hscale
    exact (sq_pos_of_pos hd).ne' hscale
  have hn1 : 1 ≤ nR := by exact_mod_cast (Nat.cast_pos.mp hn : 0 < Fintype.card V)
  have hnd : nR ≤ d₀ ^ 2 := by rw [hscale]; simpa using mul_le_mul_of_nonneg_right hs hn.le
  have hd1 : 1 ≤ d₀ := (sq_le_sq₀ zero_le_one hd.le).mp (by simpa using hn1.trans hnd)
  have hroot : Real.sqrt nR ≤ d₀ := Real.sqrt_le_iff.mpr ⟨hd.le, hnd⟩
  have hlin : nR * d₀ ≤ (1 / Real.sqrt nR) * s * nR ^ 2 := calc
    _ ≤ (nR * d₀) * (d₀ / Real.sqrt nR) := le_mul_of_one_le_right (mul_nonneg hn.le hd.le)
      ((one_le_div (Real.sqrt_pos.mpr hn)).mpr hroot)
    _ = (1 / Real.sqrt nR) * nR * d₀ ^ 2 := by ring
    _ = _ := by rw [hscale]; ring
  obtain ⟨hJ, hL⟩ := sat_saturation_finite G (zero_le_one.trans hs) (by linarith only [hd1])
    he hscale hmean htail
  constructor <;> linarith only [hlin, hJ, hL, satDeficit_nonneg G s]

/-- Finite saturation certificate, in units of the reference mass `s*n²`. -/
structure SatBounds (s d₀ eps : ℝ) : Prop where
  paths_lower : (1 - 3 * eps) * s * nR ^ 2 ≤ satPathMass G
  paths_upper : satPathMass G ≤ (1 + 2 * eps) * s * nR ^ 2
  variance_le : satDegreeVariance G d₀ ≤ 5 * eps * s * nR ^ 2
  excess_le : satExcess G s ≤ 2 * eps * s * nR ^ 2
  deficit_le : satDeficit G s ≤ 5 * eps * s * nR ^ 2
  codeg_l1_le : satCodegL1 G s ≤ 7 * eps * s * nR ^ 2
  tail_le : satTailMass G ((1 + eps) * s) ≤ eps * s * nR ^ 2

/-- Saturation from near-critical edge density and a small upper tail of *path mass*.
The finite linear correction is absorbed using `1 ≤ eps*d₀`. -/
theorem sat_saturation {s d₀ eps : ℝ} (hs : 0 < s) (hd : 0 < d₀) (he : 0 ≤ eps)
    (he1 : eps ≤ 1 / 10) (hscale : d₀ ^ 2 = s * nR) (habsorb : 1 ≤ eps * d₀)
    (hmean : (1 - eps) * nR * d₀ ≤ ∑ x, (G.degree x : ℝ))
    (htail : satTailMass G ((1 + eps) * s) ≤ eps * s * nR ^ 2) : SatBounds G s d₀ eps := by
  have hn : 0 ≤ nR := Nat.cast_nonneg _
  have hhalf : 1 ≤ 2 * d₀ := by
    linarith only [hd, habsorb, mul_le_mul_of_nonneg_right (show eps ≤ 1 by linarith) hd.le]
  have hlin : nR * d₀ ≤ eps * s * nR ^ 2 := calc
    _ ≤ (nR * d₀) * (eps * d₀) := le_mul_of_one_le_right (mul_nonneg hn hd.le) habsorb
    _ = eps * nR * d₀ ^ 2 := by ring
    _ = _ := by rw [hscale]; ring
  have hJ := sat_variance_add_deficit_le G hhalf he hscale hmean
  have hB := sat_mass_balance G s
  have hV := satDegreeVariance_nonneg G d₀
  have hF := satDeficit_nonneg G s
  have hE : satExcess G s ≤ 2 * eps * s * nR ^ 2 := by
    linarith only [sat_excess_le_tail G hs.le he, htail]
  refine ⟨?_, ?_, ?_, hE, ?_, ?_, htail⟩
  · nlinarith only [hJ, hB, hV, hlin]
  · nlinarith only [hB, hE, hF]
  · linarith only [hJ, hE, hF, hlin]
  · linarith only [hJ, hE, hV, hlin]
  · rw [sat_codegL1_eq]
    linarith only [hJ, hE, hV, hlin]

omit [DecidableEq V] in
/-- Handshaking in real units, for supplying the degree-sum hypothesis from an edge bound. -/
theorem sat_sum_degrees_eq : (∑ x, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/- Path-weighted tail bounds. -/

/-- Markov on the lower tail. A low pair costs at least `η*s` in deficit but carries
at most `s` paths. This works also when the cutoff is nonpositive. -/
theorem sat_lowMass_mul_le_deficit {s η : ℝ} (hs : 0 ≤ s) (hη : 0 ≤ η) :
    η * satLowMass G ((1 - η) * s) ≤ satDeficit G s := by
  simp only [satLowMass, satSelectedMass, satDeficit, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  split <;> rename_i h
  · rw [satPairCodeg, if_pos h.1]
    have hc : (satCodeg G u v : ℝ) ≤ s := by nlinarith only [h.2, mul_nonneg hη hs]
    exact (mul_le_mul_of_nonneg_left hc hη).trans
      ((show η * s ≤ s - (satCodeg G u v : ℝ) by nlinarith only [h.2]).trans (le_max_left _ _))
  · rw [mul_zero]
    exact le_max_right _ _

/-- A normalized deficit budget `δ` bounds the low-endpoint path mass by `(δ/η)*s*n²`. -/
theorem sat_lowMass_le_of_deficit {s δ η : ℝ} (hs : 0 ≤ s) (hη : 0 < η)
    (hdef : satDeficit G s ≤ δ * s * nR ^ 2) :
    satLowMass G ((1 - η) * s) ≤ δ / η * s * nR ^ 2 := by
  calc
    _ ≤ (δ * s * nR ^ 2) / η := (le_div_iff₀ hη).mpr <| by
      rw [mul_comm]
      exact (sat_lowMass_mul_le_deficit G hs hη.le).trans hdef
    _ = _ := by ring

/-- Monotonicity of path mass under inclusion of endpoint events off the diagonal. -/
theorem sat_selectedMass_mono {P Q : V → V → Prop} [DecidableRel P] [DecidableRel Q]
    (h : ∀ u v, u ≠ v → P u v → Q u v) : satSelectedMass G P ≤ satSelectedMass G Q := by
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases hp : u ≠ v ∧ P u v
  · simp [hp, show u ≠ v ∧ Q u v from ⟨hp.1, h u v hp.1 hp.2⟩]
  · rw [if_neg hp]
    split <;> positivity

/-- Union bound for path-weighted endpoint events. -/
theorem sat_selectedMass_or_le (P Q : V → V → Prop) [DecidableRel P] [DecidableRel Q] :
    satSelectedMass G (fun u v => P u v ∨ Q u v) ≤ satSelectedMass G P + satSelectedMass G Q := by
  simp only [satSelectedMass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases huv : u ≠ v <;> by_cases hp : P u v <;> by_cases hq : Q u v <;> simp [*]

/-- An inclusive tail at a strictly higher threshold is paid for directly by the
original strict tail. Its left side is definitionally the raw inclusive double sum. -/
theorem sat_closedTail_le {T T' : ℝ} (hT : T < T') :
    satSelectedMass G (fun u v => T' ≤ (satCodeg G u v : ℝ)) ≤ satTailMass G T :=
  sat_selectedMass_mono G fun _ _ _ h => hT.trans_le h

namespace SatBounds

variable {G} {s d₀ eps : ℝ} (B : SatBounds G s d₀ eps)

include B

/-- The same squared-error estimate in units `n*d₀²` (e.g. for degree-volume estimates). -/
theorem variance_degree_scale (hscale : d₀ ^ 2 = s * nR) :
    (∑ x, ((G.degree x : ℝ) - d₀) ^ 2) ≤ 5 * eps * nR * d₀ ^ 2 := by
  calc
    _ ≤ 5 * eps * s * nR ^ 2 := B.variance_le
    _ = _ := by rw [hscale]; ring

/-- Explicit version for raw, strictly off-diagonal absolute codegree deviation. -/
theorem offdiag_l1_le :
    (∑ u, ∑ v, if u ≠ v then |(satCodeg G u v : ℝ) - s| else 0) ≤ 7 * eps * s * nR ^ 2 := by
  refine le_trans ?_ B.codeg_l1_le
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases h : u ≠ v
  · simp [h, satPairCodeg]
  · rw [if_neg h]; exact abs_nonneg _

theorem lowMass_le {η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    satLowMass G ((1 - η) * s) ≤ (5 * eps / η) * s * nR ^ 2 :=
  sat_lowMass_le_of_deficit G hs hη B.deficit_le

/-- The original upper-tail budget, unchanged at any higher closed cutoff. -/
theorem highMass_le {T : ℝ} (hT : (1 + eps) * s < T) :
    satSelectedMass G (fun u v => T ≤ (satCodeg G u v : ℝ)) ≤ eps * s * nR ^ 2 :=
  (sat_closedTail_le G hT).trans B.tail_le

/-- In particular, the inclusive `3s/2` path tail used for repeated-join transfer. -/
theorem tail_three_halves (hs : 0 < s) (he : eps ≤ 1 / 10) :
    satSelectedMass G (fun u v => 3 / 2 * s ≤ (satCodeg G u v : ℝ)) ≤ eps * s * nR ^ 2 :=
  B.highMass_le (mul_lt_mul_of_pos_right (by linarith) hs)

/-- Path mass outside the closed `(1 ± η)s` band when it contains the assumed ceiling. -/
theorem band_pathMass_le {η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (heη : eps ≤ η) :
    satSelectedMass G (fun u v => (satCodeg G u v : ℝ) < (1 - η) * s ∨
        (1 + η) * s < (satCodeg G u v : ℝ)) ≤ (5 * eps / η + eps) * s * nR ^ 2 := by
  have hh : satTailMass G ((1 + η) * s) ≤ satTailMass G ((1 + eps) * s) :=
    sat_selectedMass_mono G fun _ _ _ h => lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (add_le_add_right heη 1) hs) h
  calc
    _ ≤ satLowMass G ((1 - η) * s) + satTailMass G ((1 + η) * s) := sat_selectedMass_or_le G _ _
    _ ≤ (5 * eps / η) * s * nR ^ 2 + eps * s * nR ^ 2 :=
      add_le_add (B.lowMass_le hs hη) (hh.trans B.tail_le)
    _ = _ := by ring

end SatBounds

/- Finite Markov and Chebyshev: global bounds give outlier sets and local path laws. -/

omit [DecidableEq V] in
/-- Unnormalized finite Markov, in a form that also bounds any subset of the bad set. -/
theorem sat_markov_on (w : V → ℝ) (A : Finset V) {t : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hA : ∀ x ∈ A, t ≤ w x) : (A.card : ℝ) * t ≤ ∑ x, w x := by
  calc
    _ = ∑ _ ∈ A, t := by simp
    _ ≤ ∑ x ∈ A, w x := Finset.sum_le_sum hA
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => hw x

/-- Middle vertices with many exceptional ordered neighbor pairs are few, charged
to the *path-weighted* endpoint budget rather than the number of endpoint pairs. -/
theorem sat_localMarkov (P : V → V → Prop) [DecidableRel P] (t : ℝ) :
    ((Finset.univ.filter fun x => t ≤ satLocalMass G P x).card : ℝ) * t ≤ satSelectedMass G P := by
  rw [← sat_sum_localMass]
  apply sat_markov_on
  · intro x
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
  · exact fun _ h => (Finset.mem_filter.mp h).2

/-- Relative middle-vertex version: a global budget `δ*s*n²` gives at most `(δ/η)n`
vertices whose local exceptional count reaches `η*d₀²`. -/
theorem sat_local_outliers_le (P : V → V → Prop) [DecidableRel P] {s d₀ δ η : ℝ}
    (hd : 0 < d₀) (hη : 0 < η) (hscale : d₀ ^ 2 = s * nR)
    (hmass : satSelectedMass G P ≤ δ * s * nR ^ 2) :
    ((Finset.univ.filter fun x => η * d₀ ^ 2 ≤ satLocalMass G P x).card : ℝ) ≤ δ / η * nR := by
  apply le_of_mul_le_mul_right (a := η * d₀ ^ 2) _ (by positivity)
  calc
    _ ≤ satSelectedMass G P := sat_localMarkov G P _
    _ ≤ δ * s * nR ^ 2 := hmass
    _ = δ / η * nR * (η * d₀ ^ 2) := by rw [hscale]; field_simp

/-- Distinct ordered pairs deviating by at least the absolute threshold `t`, counted
without path weights. This is a sum of row cardinalities, not a codegree mass. -/
noncomputable def satPairOutlierCount (s t : ℝ) : ℝ :=
  ∑ u, ((Finset.univ.filter fun v => u ≠ v ∧ t ≤ |(satCodeg G u v : ℝ) - s|).card : ℝ)

theorem sat_pair_markov (s t : ℝ) : satPairOutlierCount G s t * t ≤ satCodegL1 G s := by
  rw [satPairOutlierCount, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  apply sat_markov_on (fun v => |satPairCodeg G u v - s|) _ (fun _ => abs_nonneg _)
  intro v hv
  have h := (Finset.mem_filter.mp hv).2
  simpa only [satPairCodeg, if_pos h.1] using h.2

/-- Vertices deviating in degree by at least the absolute threshold `t`. -/
noncomputable def satDegreeOutliers (d₀ t : ℝ) : Finset V :=
  Finset.univ.filter fun x => t ≤ |(G.degree x : ℝ) - d₀|

omit [DecidableEq V] in
/-- Finite Chebyshev for the squared-error sum about a reference degree. -/
theorem sat_degree_chebyshev (d₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((satDegreeOutliers G d₀ t).card : ℝ) * t ^ 2 ≤ satDegreeVariance G d₀ := by
  apply sat_markov_on (fun x => ((G.degree x : ℝ) - d₀) ^ 2) _ (fun _ => sq_nonneg _)
  intro x hx
  exact sq_le_sq.mpr (by simpa only [abs_of_nonneg ht] using (Finset.mem_filter.mp hx).2)

omit [DecidableEq V] in
/-- Degree *volume* of outliers, charged to the same variance without a maximum-degree bound. -/
theorem sat_degree_outlier_volume {d₀ t : ℝ} (hd : 0 ≤ d₀) (ht : 0 ≤ t) :
    t ^ 2 * (∑ x ∈ satDegreeOutliers G d₀ t, (G.degree x : ℝ)) ≤
      (d₀ + t) * satDegreeVariance G d₀ := by
  have h (x : V) (hx : x ∈ satDegreeOutliers G d₀ t) : t ^ 2 * (G.degree x : ℝ) ≤
      (d₀ + t) * ((G.degree x : ℝ) - d₀) ^ 2 := by
    let z := (G.degree x : ℝ) - d₀
    have hz : t ≤ |z| := (Finset.mem_filter.mp hx).2
    have hs : t ^ 2 ≤ z ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg ht] using hz)
    have ha : t * |z| ≤ z ^ 2 := calc
      _ ≤ |z| * |z| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      _ = z ^ 2 := by rw [← sq, sq_abs]
    calc
      _ ≤ t ^ 2 * (d₀ + |z|) := mul_le_mul_of_nonneg_left
        (by dsimp [z]; linarith only [le_abs_self ((G.degree x : ℝ) - d₀)]) (sq_nonneg _)
      _ = d₀ * t ^ 2 + t * (t * |z|) := by ring
      _ ≤ d₀ * z ^ 2 + t * z ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hs hd) (mul_le_mul_of_nonneg_left ha ht)
      _ = _ := by dsimp [z]; ring
  simp only [satDegreeVariance, Finset.mul_sum]
  exact (Finset.sum_le_sum h).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun x _ _ => mul_nonneg (add_nonneg hd ht) (sq_nonneg _))

omit [DecidableEq V] in
/-- Cauchy–Schwarz converts the variance into a degree absolute-deviation estimate. -/
theorem sat_degree_l1_sq_le (d₀ : ℝ) :
    (∑ x, |(G.degree x : ℝ) - d₀|) ^ 2 ≤ nR * satDegreeVariance G d₀ := by
  simpa only [Finset.card_univ, sq_abs, satDegreeVariance] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => |(G.degree x : ℝ) - d₀|))

namespace SatBounds

variable {G} {s d₀ eps : ℝ} (B : SatBounds G s d₀ eps)

include B

/-- At most `(7 eps/η)n²` distinct ordered pairs have codegree error at least `η*s`. -/
theorem pair_outliers_le {η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    satPairOutlierCount G s (η * s) ≤ (7 * eps / η) * nR ^ 2 := by
  apply le_of_mul_le_mul_right (a := η * s) _ (mul_pos hη hs)
  calc
    _ ≤ satCodegL1 G s := sat_pair_markov G _ _
    _ ≤ 7 * eps * s * nR ^ 2 := B.codeg_l1_le
    _ = _ := by field_simp

/-- At most `(5 eps/η²)n` vertices have degree error at least `η*d₀`. -/
theorem degree_outliers_le {η : ℝ} (hd : 0 < d₀) (hη : 0 < η) (hscale : d₀ ^ 2 = s * nR) :
    ((satDegreeOutliers G d₀ (η * d₀)).card : ℝ) ≤ (5 * eps / η ^ 2) * nR := by
  apply le_of_mul_le_mul_right (a := (η * d₀) ^ 2) _ (by positivity)
  calc
    _ ≤ satDegreeVariance G d₀ := sat_degree_chebyshev G d₀ (mul_nonneg hη.le hd.le)
    _ ≤ 5 * eps * nR * d₀ ^ 2 := B.variance_degree_scale hscale
    _ = _ := by field_simp

/-- Total degree on outliers is small as well as their number. -/
theorem degree_outlier_volume_le {η : ℝ} (hd : 0 < d₀) (hη : 0 < η) (hscale : d₀ ^ 2 = s * nR) :
    (∑ x ∈ satDegreeOutliers G d₀ (η * d₀), (G.degree x : ℝ)) ≤
      (5 * eps * (1 + η) / η ^ 2) * nR * d₀ := by
  apply le_of_mul_le_mul_left (a := (η * d₀) ^ 2) _ (by positivity)
  calc
    _ ≤ (d₀ + η * d₀) * satDegreeVariance G d₀ :=
      sat_degree_outlier_volume G hd.le (mul_nonneg hη.le hd.le)
    _ ≤ (d₀ + η * d₀) * (5 * eps * nR * d₀ ^ 2) :=
      mul_le_mul_of_nonneg_left (B.variance_degree_scale hscale) (by positivity)
    _ = _ := by field_simp

end SatBounds

end Erdos713.Compress
