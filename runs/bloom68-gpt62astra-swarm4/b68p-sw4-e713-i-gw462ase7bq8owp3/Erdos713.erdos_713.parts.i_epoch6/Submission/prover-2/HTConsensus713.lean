import Submission.HTStrict713

/-! # From local patch consensus to balls of near-twins

On a single typical center `y`, the two local errors control the size of the
balls of labels around `y` in open-neighborhood symmetric difference. Radii
are absolute (not divided by a degree or by the number of labels). The final
estimate is uniform in the graphs, vertex type, scale `D`, and parameter `s`.
-/

namespace HT713

open Finset SimpleGraph
open scoped Classical symmDiff
noncomputable section

variable {V : Type*} [Fintype V]

/-- The part of the closed `Γ`-patch about **`y`** seen by `x` in `G`. Center first. -/
def patch (G Γ : SimpleGraph V) (y x : V) : Finset V :=
  G.neighborFinset x ∩ insert y (Γ.neighborFinset y)

@[simp] theorem card_patch (G Γ : SimpleGraph V) (y x : V) :
    (patch G Γ y x).card = p G Γ x y := rfl

theorem patch_eq (G Γ : SimpleGraph V) [DecidableEq V] [∀ v, Fintype (G.neighborSet v)]
    [∀ v, Fintype (Γ.neighborSet v)] (y x : V) :
    patch G Γ y x = G.neighborFinset x ∩ insert y (Γ.neighborFinset y) := by
  unfold patch
  congr! 6

/-- Sum of absolute incoming patch-size errors at `y`. -/
def localL (G Γ : SimpleGraph V) (s : ℕ) (y : V) : ℝ :=
  ∑ x ∈ G.neighborFinset y, |(p G Γ x y : ℝ) - s|

/-- Ordered disagreement sum at `y` (including the zero diagonal terms). -/
def localR (G Γ : SimpleGraph V) (y : V) : ℝ :=
  ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y,
    ((patch G Γ y x ∆ patch G Γ y z).card : ℝ)

theorem localL_eq_sum (G Γ : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (s : ℕ) (y : V) :
    localL G Γ s y = ∑ x ∈ G.neighborFinset y, |(p G Γ x y : ℝ) - s| := by
  unfold localL
  congr! 5

theorem localR_eq_sum (G Γ : SimpleGraph V) [DecidableEq V] [∀ v, Fintype (G.neighborSet v)] (y : V) :
    localR G Γ y = ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y,
      ((patch G Γ y x ∆ patch G Γ y z).card : ℝ) := by
  unfold localR
  congr! 15

/-- Hamming distance of open neighborhoods, in units of individual labels. -/
def nbDist (G : SimpleGraph V) (y q : V) : ℝ :=
  ((G.neighborFinset y ∆ G.neighborFinset q).card : ℝ)

theorem nbDist_eq_card (G : SimpleGraph V) [DecidableEq V] [∀ v, Fintype (G.neighborSet v)] (y q : V) :
    nbDist G y q = ((G.neighborFinset y ∆ G.neighborFinset q).card : ℝ) := by
  unfold nbDist
  congr! 6

@[simp] theorem nbDist_self (G : SimpleGraph V) (y : V) : nbDist G y y = 0 := by
  simp [nbDist]

theorem nbDist_comm (G : SimpleGraph V) (y q : V) : nbDist G y q = nbDist G q y := by
  unfold nbDist; rw [symmDiff_comm]

theorem nbDist_triangle (G : SimpleGraph V) (y q z : V) :
    nbDist G y z ≤ nbDist G y q + nbDist G q z := by
  unfold nbDist
  exact_mod_cast (card_le_card (symmDiff_triangle (G.neighborFinset y) (G.neighborFinset q)
    (G.neighborFinset z))).trans (card_union_le _ _)

/-- Closed ball on all labels, at an absolute real radius. -/
def ball (G : SimpleGraph V) (ρ : ℝ) (y : V) : Finset V :=
  univ.filter fun q => nbDist G y q ≤ ρ

@[simp] theorem mem_ball (G : SimpleGraph V) {ρ : ℝ} {y q : V} :
    q ∈ ball G ρ y ↔ nbDist G y q ≤ ρ := by simp [ball]

/-- One-sided neighborhood difference, from `y` to `q`. -/
def nbMiss (G : SimpleGraph V) (y q : V) : ℝ :=
  ((G.neighborFinset y \ G.neighborFinset q).card : ℝ)

theorem nbMiss_add_common (G : SimpleGraph V) (y q : V) :
    nbMiss G y q + ((commonN G y q).card : ℝ) = G.degree y := by
  unfold nbMiss commonN
  exact_mod_cast (card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset q)).trans
    (G.card_neighborFinset_eq_degree y)

theorem nbMiss_le_nbDist (G : SimpleGraph V) (y q : V) : nbMiss G y q ≤ nbDist G y q := by
  unfold nbMiss nbDist
  exact_mod_cast card_le_card (symmDiff_subset_sdiff (s := G.neighborFinset y) (t := G.neighborFinset q))

theorem nbDist_eq_deg_sub_add (G : SimpleGraph V) (y q : V) :
    nbDist G y q = (G.degree q : ℝ) - G.degree y + 2 * nbMiss G y q := by
  have hd : nbDist G y q = nbMiss G y q + nbMiss G q y := by
    unfold nbDist nbMiss
    rw [Finset.symmDiff_def, card_union_of_disjoint (sdiff_disjoint.mono_right sdiff_subset), Nat.cast_add]
  have hq := nbMiss_add_common G q y
  rw [show commonN G q y = commonN G y q from inter_comm _ _] at hq
  linarith only [hd, hq, nbMiss_add_common G y q]

/-! ## Averaging and the two incidence counts -/

/-- One representative patch has both small size error and small disagreement row.
The degree lower bound needed for this averaging step is only `D / 2`. -/
theorem exists_consensus_patch (G Γ : SimpleGraph V) (s : ℕ) (y : V) {D τ : ℝ}
    (hD : 0 < D) (hτ : 0 ≤ τ) (hy : D / 2 ≤ (G.degree y : ℝ))
    (hL : localL G Γ s y ≤ τ * s * D) (hR : localR G Γ y ≤ τ * s * D^2) :
    ∃ x₀ ∈ G.neighborFinset y,
      |((patch G Γ y x₀).card : ℝ) - s| ≤ 4 * τ * s ∧
      (∑ x ∈ G.neighborFinset y, ((patch G Γ y x₀ ∆ patch G Γ y x).card : ℝ)) ≤ 4 * τ * s * D := by
  let row (x : V) := ∑ z ∈ G.neighborFinset y, ((patch G Γ y x ∆ patch G Γ y z).card : ℝ)
  let err (x : V) := |(p G Γ x y : ℝ) - s|
  have hne : (G.neighborFinset y).Nonempty := by
    apply card_pos.mp
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.cast_pos.mp (lt_of_lt_of_le (half_pos hD) hy)
  have hsum : (∑ x ∈ G.neighborFinset y, (row x + D * err x)) ≤
      ∑ _x ∈ G.neighborFinset y, 4 * τ * s * D := by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    calc
      _ ≤ τ * s * D^2 + D * (τ * s * D) := add_le_add hR (mul_le_mul_of_nonneg_left hL hD.le)
      _ = (D / 2) * (4 * τ * s * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (by positivity)
  obtain ⟨x₀, hx, hx₀⟩ := exists_le_of_sum_le hne hsum
  have hr : 0 ≤ row x₀ := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have he : 0 ≤ err x₀ := abs_nonneg _
  refine ⟨x₀, hx, ?_, ?_⟩
  · change err x₀ ≤ _
    apply le_of_mul_le_mul_right _ hD
    nlinarith only [hr, hx₀]
  · exact (le_add_of_nonneg_right (mul_nonneg hD.le he)).trans hx₀

omit [Fintype V] in
private theorem sum_card_filter_swap (A S : Finset V) (r : V → V → Prop)
    [∀ q x, Decidable (r q x)] :
    (∑ q ∈ A, ((S.filter fun x => r q x).card : ℝ)) =
      ∑ x ∈ S, ((A.filter fun q => r q x).card : ℝ) := by
  simp_rw [← sum_boole]
  exact sum_comm

/-- Every missed neighbor of a candidate `q ∈ A` is a missing patch entry.
Double-counting gives control with coefficient one, for any candidate set `A`. -/
theorem sum_nbMiss_le_disagreement (G Γ : SimpleGraph V) (y : V) (A : Finset V) :
    (∑ q ∈ A, nbMiss G y q) ≤
      ∑ x ∈ G.neighborFinset y, ((A ∆ patch G Γ y x).card : ℝ) := by
  have hf (q : V) : G.neighborFinset y \ G.neighborFinset q =
      (G.neighborFinset y).filter (fun x => ¬ G.Adj q x) := by ext; simp
  simp_rw [nbMiss, hf]
  rw [sum_card_filter_swap A (G.neighborFinset y) (fun q x => ¬ G.Adj q x)]
  refine sum_le_sum fun x _ => ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨ha, hqa⟩ := mem_filter.mp hq
  apply symmDiff_subset_sdiff
  exact mem_sdiff.mpr ⟨ha, fun hp => hqa ((G.mem_neighborFinset x q).mp (mem_inter.mp hp).1).symm⟩

/-- Total incoming patch size is exactly the codegree mass of the old closed patch. -/
theorem sum_commonN_closed_eq_sum_p (G Γ : SimpleGraph V) (y : V) :
    (∑ q ∈ insert y (Γ.neighborFinset y), ((commonN G y q).card : ℝ)) =
      ∑ x ∈ G.neighborFinset y, (p G Γ x y : ℝ) := by
  have hf (q : V) : commonN G y q = (G.neighborFinset y).filter (fun x => G.Adj q x) := by
    ext; simp
  simp_rw [hf]
  rw [sum_card_filter_swap (insert y (Γ.neighborFinset y)) (G.neighborFinset y) G.Adj]
  refine sum_congr rfl fun x _ => ?_
  have he : ((insert y (Γ.neighborFinset y)).filter fun q => G.Adj q x) = patch G Γ y x := by
    ext q; simp [patch, G.adj_comm q x, and_comm]
  rw [he, card_patch]

/-- An inclusion known in the original host remains valid after edge removal,
keeping the old `Γ` and possibly increasing the codegree threshold. -/
theorem commonN_threshold_mono {K G : SimpleGraph V} (hKG : K ≤ G) (Γ : SimpleGraph V) {a b : ℝ}
    (hab : a ≤ b) (hΓ : ∀ ⦃x q⦄, x ≠ q → a ≤ ((commonN G x q).card : ℝ) → Γ.Adj x q) :
    ∀ ⦃x q⦄, x ≠ q → b ≤ ((commonN K x q).card : ℝ) → Γ.Adj x q := by
  intro x q hne h
  exact hΓ hne ((hab.trans h).trans (Nat.cast_le.mpr (card_le_card (commonN_mono hKG x q))))

theorem degree_sub_radius_le_commonN (G : SimpleGraph V) {ρ : ℝ} {y q : V} (hq : q ∈ ball G ρ y) :
    (G.degree y : ℝ) - ρ ≤ (commonN G y q).card := by
  linarith only [nbMiss_add_common G y q, (nbMiss_le_nbDist G y q).trans ((mem_ball G).mp hq)]

/-- Any ball whose codegree floor is at least `D/2` lies in the old closed patch. -/
theorem ball_subset_closed_patch (G Γ : SimpleGraph V) (y : V) {D ρ : ℝ}
    (hΓ : ∀ ⦃x q⦄, x ≠ q → D / 2 ≤ ((commonN G x q).card : ℝ) → Γ.Adj x q)
    (hy : D / 2 ≤ (G.degree y : ℝ) - ρ) : ball G ρ y ⊆ insert y (Γ.neighborFinset y) := by
  intro q hq
  by_cases he : q = y
  · simp [he]
  · exact mem_insert_of_mem ((Γ.mem_neighborFinset y q).mpr (hΓ (Ne.symm he)
      (hy.trans (degree_sub_radius_le_commonN G hq))))

/-- Under the codegree floor, each member consumes at least `degree y - ρ` of the patch mass. -/
theorem card_ball_mul_le_sum_p (G Γ : SimpleGraph V) (y : V) {D ρ : ℝ}
    (hΓ : ∀ ⦃x q⦄, x ≠ q → D / 2 ≤ ((commonN G x q).card : ℝ) → Γ.Adj x q)
    (hy : D / 2 ≤ (G.degree y : ℝ) - ρ) :
    ((ball G ρ y).card : ℝ) * ((G.degree y : ℝ) - ρ) ≤
      ∑ x ∈ G.neighborFinset y, (p G Γ x y : ℝ) := by
  calc
    _ = ∑ _q ∈ ball G ρ y, ((G.degree y : ℝ) - ρ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ ball G ρ y, ((commonN G y q).card : ℝ) :=
      sum_le_sum fun _ hq => degree_sub_radius_le_commonN G hq
    _ ≤ ∑ q ∈ insert y (Γ.neighborFinset y), ((commonN G y q).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (ball_subset_closed_patch G Γ y hΓ hy) fun _ _ _ => Nat.cast_nonneg _
    _ = _ := sum_commonN_closed_eq_sum_p G Γ y

/-! ## Quantitative local-to-balls theorem -/

private theorem tau_le_linear {t τ : ℝ} (ht : 0 < t) (ht' : t < 1/10) (hτt : τ ≤ t^2/100) :
    τ ≤ t / 100 := by
  nlinarith only [hτt, mul_nonneg ht.le (show 0 ≤ 1 - t by linarith only [ht'])]

/-- Lower bound from patch agreement only: the old near-twin inclusion in `Γ` is not needed. -/
theorem card_ball_lower_of_local (G Γ : SimpleGraph V) (s : ℕ) (y : V) {t τ D : ℝ}
    (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/10) (hτ : 0 ≤ τ) (hτt : τ ≤ t^2/100)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ (1 + τ) * D) (hy : (1 - τ) * D ≤ (G.degree y : ℝ))
    (hL : localL G Γ s y ≤ τ * s * D) (hR : localR G Γ y ≤ τ * s * D^2) :
    (1 - t) * (s : ℝ) ≤ (ball G (t * D) y).card := by
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hτw := tau_le_linear ht ht' hτt
  have hd : D / 2 ≤ (G.degree y : ℝ) := by
    nlinarith only [hy, mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ 1 - τ by linarith) hD.le]
  obtain ⟨x₀, _, hsize, hrow⟩ := exists_consensus_patch G Γ s y hD hτ hd hL hR
  let A := patch G Γ y x₀
  let T := A \ ball G (t * D) y
  have hδ := mul_le_mul_of_nonneg_right (show 2 * τ ≤ t / 2 by linarith only [ht.le, hτw]) hD.le
  have hmass : (T.card : ℝ) * (t * D / 4) ≤ 4 * τ * s * D := calc
    _ = ∑ _q ∈ T, t * D / 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ T, nbMiss G y q := by
      refine sum_le_sum fun q hq => ?_
      have hout : t * D < nbDist G y q := lt_of_not_ge fun h =>
        (mem_sdiff.mp hq).2 ((mem_ball G).mpr h)
      nlinarith only [nbDist_eq_deg_sub_add G y q, hout, hdeg q, hy, hδ]
    _ ≤ ∑ q ∈ A, nbMiss G y q :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _
    _ ≤ _ := (sum_nbMiss_le_disagreement G Γ y A).trans hrow
  have hT : (T.card : ℝ) ≤ (t/2) * s := by
    apply le_of_mul_le_mul_right _ (show 0 < t * D / 4 by positivity)
    have hcoef : 4 * τ ≤ t^2 / 8 := by nlinarith only [hτt, sq_nonneg t]
    nlinarith only [hmass, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hs) hD.le]
  have hcard : (A.card : ℝ) ≤ (T.card : ℝ) + (ball G (t * D) y).card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := A) (t := ball G (t * D) y))
  have hA := (neg_le_abs ((A.card : ℝ) - s)).trans hsize
  nlinarith only [hT, hcard, hA, mul_le_mul_of_nonneg_right
    (show 4 * τ ≤ t / 2 by linarith only [ht.le, hτw]) hs]

/-- The sum of the incoming patch sizes is at most its target plus the local `L¹` error. -/
theorem sum_p_le_degree_add_localL (G Γ : SimpleGraph V) (s : ℕ) (y : V) :
    (∑ x ∈ G.neighborFinset y, (p G Γ x y : ℝ)) ≤ (G.degree y : ℝ) * s + localL G Γ s y := by
  calc
    _ ≤ ∑ x ∈ G.neighborFinset y, ((s : ℝ) + |(p G Γ x y : ℝ) - s|) :=
      sum_le_sum fun x _ => by linarith only [le_abs_self ((p G Γ x y : ℝ) - s)]
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]; rfl

/-- The upper bound needs only the center's degree, the old near-twin inclusion, and `localL`. -/
theorem card_doubled_ball_upper_of_local (G Γ : SimpleGraph V) (s : ℕ) (y : V) {t τ D : ℝ}
    (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/10) (hτ : 0 ≤ τ) (hτt : τ ≤ t^2/100)
    (hdeg : (G.degree y : ℝ) ≤ (1 + τ) * D)
    (hΓ : ∀ ⦃x q⦄, x ≠ q → D/2 ≤ ((commonN G x q).card : ℝ) → Γ.Adj x q)
    (hy : (1 - τ) * D ≤ (G.degree y : ℝ)) (hL : localL G Γ s y ≤ τ * s * D) :
    ((ball G (2 * t * D) y).card : ℝ) ≤ (1 + 4 * t) * s := by
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hτw := tau_le_linear ht ht' hτt
  have hfloor : (1/2 : ℝ) ≤ 1 - τ - 2*t := by linarith only [hτw, ht']
  have hl : (1 - τ - 2*t) * D ≤ (G.degree y : ℝ) - 2*t*D := by nlinarith only [hy]
  have hthr : D / 2 ≤ (G.degree y : ℝ) - 2*t*D := by
    nlinarith only [hl, mul_le_mul_of_nonneg_right hfloor hD.le]
  let b : ℝ := (ball G (2*t*D) y).card
  have hmass : b * ((1 - τ - 2*t) * D) ≤ (1 + 2*τ) * s * D := calc
    _ ≤ b * ((G.degree y : ℝ) - 2*t*D) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    _ ≤ _ := card_ball_mul_le_sum_p G Γ y hΓ hthr
    _ ≤ (G.degree y : ℝ) * s + τ * s * D :=
      (sum_p_le_degree_add_localL G Γ s y).trans (add_le_add le_rfl hL)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hdeg hs]
  have hcoef : 1 + 2*τ ≤ (1 + 4*t) * (1 - τ - 2*t) := by
    nlinarith only [mul_le_mul_of_nonneg_left ht'.le ht.le,
      mul_le_mul_of_nonneg_left ht'.le hτ, hτw, ht.le]
  change b ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos (show 0 < 1 - τ - 2*t by linarith only [hfloor]) hD)
  nlinarith only [hmass, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hs) hD.le]

/-- Local-to-balls: the small ball has at least `(1-t)s` labels, while even the
*doubled* ball has at most `(1+4t)s`. The same `τ` works at all centers and in
all finite graphs; one can take `τ = t²/100`. -/
theorem card_balls_of_local (G Γ : SimpleGraph V) (s : ℕ) (y : V) {t τ D : ℝ}
    (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/10) (hτ : 0 ≤ τ) (hτt : τ ≤ t^2/100)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ (1 + τ) * D)
    (hΓ : ∀ ⦃x q⦄, x ≠ q → D/2 ≤ ((commonN G x q).card : ℝ) → Γ.Adj x q)
    (hy : (1 - τ) * D ≤ (G.degree y : ℝ))
    (hL : localL G Γ s y ≤ τ * s * D) (hR : localR G Γ y ≤ τ * s * D^2) :
    (1 - t) * (s : ℝ) ≤ (ball G (t * D) y).card ∧
      ((ball G (2 * t * D) y).card : ℝ) ≤ (1 + 4 * t) * s :=
  ⟨card_ball_lower_of_local G Γ s y hD ht ht' hτ hτt hdeg hy hL hR,
   card_doubled_ball_upper_of_local G Γ s y hD ht ht' hτ hτt (hdeg y) hΓ hy hL⟩

/-- Size-tolerance version. Request `u`, use radius `(u/10)D` and local tolerance at most `u²/10000`. -/
theorem card_balls_for_size (G Γ : SimpleGraph V) (s : ℕ) (y : V) {u τ D : ℝ}
    (hD : 0 < D) (hu : 0 < u) (hu' : u < 1) (hτ : 0 ≤ τ) (hτu : τ ≤ u^2/10000)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ (1 + τ) * D)
    (hΓ : ∀ ⦃x q⦄, x ≠ q → D/2 ≤ ((commonN G x q).card : ℝ) → Γ.Adj x q)
    (hy : (1 - τ) * D ≤ (G.degree y : ℝ))
    (hL : localL G Γ s y ≤ τ * s * D) (hR : localR G Γ y ≤ τ * s * D^2) :
    (1 - u) * (s : ℝ) ≤ (ball G ((u/10) * D) y).card ∧
      ((ball G (2 * (u/10) * D) y).card : ℝ) ≤ (1 + u) * s := by
  obtain ⟨hl, hr⟩ := card_balls_of_local G Γ s y (t := u/10) hD (by positivity) (by linarith)
    hτ (by nlinarith only [hτu]) hdeg hΓ hy hL hR
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1 - u ≤ 1 - u/10) (Nat.cast_nonneg s)).trans hl,
    hr.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg s))⟩

universe u

/-- Uniform existence formulation: the same positive tolerance works on *every* finite label type. -/
theorem exists_ball_tolerance (t : ℝ) (ht : 0 < t) (ht' : t < 1/10) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {W : Type u} [Fintype W] (G Γ : SimpleGraph W) (s : ℕ) (y : W) {D : ℝ},
      0 < D → (∀ v, (G.degree v : ℝ) ≤ (1 + τ) * D) →
      (∀ ⦃x q⦄, x ≠ q → D/2 ≤ ((commonN G x q).card : ℝ) → Γ.Adj x q) →
      (1 - τ) * D ≤ (G.degree y : ℝ) → localL G Γ s y ≤ τ * s * D → localR G Γ y ≤ τ * s * D^2 →
      (1 - t) * (s : ℝ) ≤ (ball G (t * D) y).card ∧
        ((ball G (2 * t * D) y).card : ℝ) ≤ (1 + 4 * t) * s := by
  refine ⟨t^2/100, by positivity, ?_⟩
  intro W _ G Γ s y D hD hdeg hΓ hy hL hR
  exact card_balls_of_local G Γ s y hD ht ht' (by positivity) le_rfl hdeg hΓ hy hL hR

end
end HT713
