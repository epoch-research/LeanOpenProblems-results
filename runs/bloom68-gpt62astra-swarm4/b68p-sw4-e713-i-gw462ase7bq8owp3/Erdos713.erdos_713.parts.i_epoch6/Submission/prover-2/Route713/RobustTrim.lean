import Mathlib

/-!
# Trimming a graph with small ordered codegree excess

`cn` counts common neighbors by filtering the finite vertex type. All pair sums are
**ordered**. `excess` omits the diagonal, whereas `badMass` charges the entire diagonal,
including its codegrees. No restriction is imposed on 4-cycles or on individual codegrees.
-/

namespace Route713.Robust

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The number of common neighbors; in particular `cn G x x` is the degree. -/
noncomputable def cn (G : SimpleGraph V) (x y : V) : ℕ :=
  (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card

/-- Off-diagonal excess above codegree one, with truncated subtraction in `ℕ`. -/
noncomputable def excess (G : SimpleGraph V) : ℕ :=
  ∑ x, ∑ y, if x ≠ y then cn G x y - 1 else 0

/-- Charge `1 + codegree` on each diagonal or non-unit ordered pair. -/
noncomputable def badMass (G : SimpleGraph V) : ℕ :=
  ∑ x, ∑ y, if x = y ∨ cn G x y ≠ 1 then 1 + cn G x y else 0

/-- Both common conventions for finite codegree give the same natural number. -/
theorem cn_eq_ncard (G : SimpleGraph V) (x y : V) :
    cn G x y = (G.neighborSet x ∩ G.neighborSet y).ncard := by
  unfold cn
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp [mem_neighborSet]

@[simp] theorem cn_self (G : SimpleGraph V) (x : V) : cn G x x = G.degree x := by
  simp [cn, degree, neighborFinset_eq_filter]

theorem cn_mono {G H : SimpleGraph V} (h : G ≤ H) (x y : V) : cn G x y ≤ cn H x y := by
  apply card_le_card
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _, h hz₁, h hz₂⟩

theorem excess_mono {G H : SimpleGraph V} (h : G ≤ H) : excess G ≤ excess H := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hxy : x ≠ y
  · simpa only [if_pos hxy] using Nat.sub_le_sub_right (cn_mono h x y) 1
  · simp [hxy]

/-- Double count ordered length-two walks, allowing equal endpoints. -/
theorem sum_degree_sq_eq_sum_cn (G : SimpleGraph V) :
    (∑ v, G.degree v ^ 2) = ∑ x, ∑ y, cn G x y := by
  let R (v : V) (p : V × V) := G.Adj p.1 v ∧ G.Adj p.2 v
  have above (v : V) : (univ : Finset (V × V)).bipartiteAbove R v =
      G.neighborFinset v ×ˢ G.neighborFinset v := by
    ext p
    simp only [mem_bipartiteAbove, mem_univ, true_and, R, mem_product, mem_neighborFinset]
    exact and_congr (G.adj_comm _ _) (G.adj_comm _ _)
  calc
    _ = ∑ v : V, ((univ : Finset (V × V)).bipartiteAbove R v).card := by
      simp only [above, card_product, card_neighborFinset_eq_degree, sq]
    _ = ∑ p : V × V, ((univ : Finset V).bipartiteBelow R p).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = ∑ p : V × V, cn G p.1 p.2 := rfl
    _ = _ := Fintype.sum_prod_type' (cn G)

private theorem degree_sq_split (G : SimpleGraph V) :
    (∑ v, G.degree v ^ 2) = (∑ x, ∑ y, if x ≠ y then cn G x y else 0) + ∑ v, G.degree v := by
  rw [sum_degree_sq_eq_sum_cn]
  calc
    _ = ∑ x, ∑ y, ((if x ≠ y then cn G x y else 0) + (if x = y then G.degree x else 0)) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : x = y
      · subst y; simp
      · simp [h]
    _ = _ := by simp [sum_add_distrib]

/-- The off-diagonal first moment is the ordered wedge count. -/
theorem sum_degree_mul_pred_eq (G : SimpleGraph V) :
    (∑ v, G.degree v * (G.degree v - 1)) = ∑ x, ∑ y, if x ≠ y then cn G x y else 0 := by
  apply Nat.add_right_cancel (m := ∑ v, G.degree v)
  rw [← degree_sq_split, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  cases G.degree v <;> simp [sq, Nat.mul_succ]

/-- Scalar upper bound for the off-diagonal first moment from excess alone. -/
theorem first_moment_le (G : SimpleGraph V) :
    (∑ x, ∑ y, if x ≠ y then cn G x y else 0) ≤ (Fintype.card V)^2 + excess G := by
  calc
    _ ≤ ∑ x, ∑ y, (1 + (if x ≠ y then cn G x y - 1 else 0)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      split <;> omega
    _ = _ := by simp [excess, sum_add_distrib, sq]

/-- Scalar accounting for the *weighted* bad pairs. For an off-diagonal pair of
codegree `c ≥ 2`, its two charges add to `1 + 2*c ≤ 1 + 4*(c-1)`. -/
theorem badMass_add_degree_sq_le (G : SimpleGraph V) :
    badMass G + (∑ v, G.degree v ^ 2) ≤
      (Fintype.card V)^2 + 4 * excess G + 2 * ∑ v, G.degree v := by
  rw [sum_degree_sq_eq_sum_cn, badMass, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  calc
    _ ≤ ∑ x, ∑ y, (1 + 4 * (if x ≠ y then cn G x y - 1 else 0) +
          (if x = y then 2 * G.degree x else 0)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : x = y
      · subst y; simp; omega
      · by_cases hc : cn G x y = 1 <;> simp [h, hc]
        omega
    _ = _ := by simp [excess, sum_add_distrib, mul_sum, mul_ite, sq]

/-- Total degree, viewed in `ℝ` for moment estimates. -/
noncomputable def volume (G : SimpleGraph V) : ℝ := ∑ v, (G.degree v : ℝ)

theorem volume_eq_twice_edges (G : SimpleGraph V) : volume G = 2 * (G.edgeFinset.card : ℝ) := by
  unfold volume
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Unnormalized squared deviation of the degrees from a real scale. -/
noncomputable def variance (G : SimpleGraph V) (q : ℝ) : ℝ := ∑ v, ((G.degree v : ℝ) - q)^2

theorem variance_eq (G : SimpleGraph V) (q : ℝ) :
    variance G q = (∑ v, (G.degree v : ℝ)^2) - 2*q*volume G + (Fintype.card V : ℝ)*q^2 := by
  simp only [variance, volume, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  ring

theorem variance_nonneg (G : SimpleGraph V) (q : ℝ) : 0 ≤ variance G q :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Degree-square bound in the units used below; there is only a linear diagonal cost. -/
theorem degree_sq_le (G : SimpleGraph V) :
    (∑ v, (G.degree v : ℝ)^2) ≤ (Fintype.card V : ℝ)^2 + excess G + volume G := by
  unfold volume
  exact_mod_cast (degree_sq_split G).le.trans (Nat.add_le_add_right (first_moment_le G) _)

/-- Upper bound on the scalar edge density from excess alone, without a lower bound
on the density. Here `volume G = 2e`. -/
theorem volume_first_moment_le (G : SimpleGraph V) {q : ℝ}
    (hc : (Fintype.card V : ℝ) = q^2) :
    (2*q-1)*volume G ≤ 2*q^4 + excess G := by
  have h := degree_sq_le G
  have hv := variance_nonneg G q
  rw [variance_eq, hc] at hv
  rw [hc] at h
  nlinarith only [h, hv]

/-- With `|V| = q²`, the first moment controls the degree variance. -/
theorem variance_le_of_dense (G : SimpleGraph V) {q ε : ℝ}
    (hc : (Fintype.card V : ℝ) = q^2) (hq : 1 ≤ q) (hε : 0 ≤ ε)
    (hX : (excess G : ℝ) ≤ ε*q^4) (hd : (1-ε)*q^3 ≤ volume G) :
    variance G q ≤ 3*ε*q^4 + q^3 := by
  have h := degree_sq_le G
  rw [variance_eq, hc]
  rw [hc] at h
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*q-1 by linarith)
  nlinarith only [h, hX, hmul, mul_nonneg hε (show 0 ≤ q^3 by positivity)]

/-- Jensen in tangent-line form: after trimming, a density deficit `δ` and excess
fraction `ε` bound the whole bad mass, including missing pairs and the diagonal. -/
theorem badMass_le_of_dense (G : SimpleGraph V) {q ε δ : ℝ}
    (hc : (Fintype.card V : ℝ) = q^2) (hq : 1 ≤ q) (hδ : 0 ≤ δ)
    (hX : (excess G : ℝ) ≤ ε*q^4) (hd : (1-δ)*q^3 ≤ volume G) :
    (badMass G : ℝ) ≤ (4*ε + 2*δ)*q^4 + 2*q^3 := by
  have h : (badMass G : ℝ) + (∑ v, (G.degree v : ℝ)^2) ≤
      (Fintype.card V : ℝ)^2 + 4 * excess G + 2*volume G := by
    unfold volume
    exact_mod_cast badMass_add_degree_sq_le G
  have hv := variance_nonneg G q
  rw [variance_eq, hc] at hv
  rw [hc] at h
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*q-2 by linarith)
  nlinarith only [h, hv, hX, hmul, mul_nonneg hδ (show 0 ≤ q^3 by positivity)]

/-- Keep precisely the edges whose two endpoints have original degree at most `D`.
The vertex type is unchanged; the other vertices become isolated. -/
noncomputable def trim (G : SimpleGraph V) (D : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ G.degree x ≤ D ∧ G.degree y ≤ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

@[simp] theorem trim_adj (G : SimpleGraph V) (D : ℕ) (x y : V) :
    (trim G D).Adj x y ↔ G.Adj x y ∧ G.degree x ≤ D ∧ G.degree y ≤ D := Iff.rfl

theorem trim_le (G : SimpleGraph V) (D : ℕ) : trim G D ≤ G := fun _ _ h => h.1

theorem trim_degree_le (G : SimpleGraph V) (D : ℕ) (v : V) : (trim G D).degree v ≤ D := by
  by_cases h : G.degree v ≤ D
  · exact (degree_le_of_le (trim_le G D)).trans h
  · by_contra! hv
    obtain ⟨w, hw⟩ := ((trim G D).degree_pos_iff_exists_adj v).mp ((Nat.zero_le D).trans_lt hv)
    exact h hw.2.1

/-- Total degree at the isolated endpoints, measured in the original graph. -/
noncomputable def degreeTail (G : SimpleGraph V) (D : ℕ) : ℝ :=
  ∑ x, if G.degree x ≤ D then 0 else (G.degree x : ℝ)

private noncomputable def arc (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0

private theorem sum_arc (G : SimpleGraph V) (x : V) : (∑ y, arc G x y) = (G.degree x : ℝ) := by
  simp [arc, degree, neighborFinset_eq_filter]

/-- Each lost edge is charged to a high-degree endpoint. Volume counts both orientations. -/
theorem volume_le_trim_add_tail (G : SimpleGraph V) (D : ℕ) :
    volume G ≤ volume (trim G D) + 2 * degreeTail G D := by
  let b (x y : V) := if G.degree x ≤ D then 0 else arc G x y
  have hb : (∑ x, ∑ y, b x y) = degreeTail G D := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : G.degree x ≤ D <;> simp [b, h, sum_arc]
  have hb' : (∑ x, ∑ y, b y x) = degreeTail G D := sum_comm.trans hb
  have hp (x y : V) : arc G x y ≤ arc (trim G D) x y + b x y + b y x := by
    by_cases hxy : G.Adj x y
    · by_cases hx : G.degree x ≤ D <;> by_cases hy : G.degree y ≤ D <;>
        simp [arc, b, hxy, hxy.symm, hx, hy]
    · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      simp [arc, b, hxy, hyx]
  calc
    volume G = ∑ x, ∑ y, arc G x y := by simp only [volume, sum_arc]
    _ ≤ ∑ x, ∑ y, (arc (trim G D) x y + b x y + b y x) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => hp x y
    _ = _ := by rw [two_mul]; simp only [sum_add_distrib, sum_arc, volume, hb, hb']; ring

private theorem high_degree_charge {d q t : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (h : (1+t)*q ≤ d) : t^2*q*d ≤ 2*(d-q)^2 := by
  have h₁ : t*q ≤ d-q := by linarith
  have h₀ : 0 ≤ d-q := (mul_nonneg ht hq).trans h₁
  have h₂ : t*d ≤ 2*(d-q) := by nlinarith only [mul_le_mul_of_nonneg_right ht' h₀, h₁]
  nlinarith only [mul_le_mul h₁ h₂ (mul_nonneg ht hd) h₀]

/-- Tail first moment from variance at `q`. The natural cutoff is a floor, so no
additive rounding error is needed even at the threshold itself. -/
theorem degreeTail_le_variance (G : SimpleGraph V) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (ht' : t ≤ 1) : t^2*q * degreeTail G ⌊(1+t)*q⌋₊ ≤ 2 * variance G q := by
  simp only [degreeTail, variance, mul_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx
  · simpa only [mul_zero] using (show 0 ≤ 2 * ((G.degree x : ℝ)-q)^2 by positivity)
  · exact high_degree_charge (Nat.cast_nonneg _) hq ht ht'
      (Nat.lt_of_floor_lt (lt_of_not_ge hx)).le

/-- Quantitative loss in total degree, before any asymptotic parameter choices. -/
theorem trim_loss_le_variance (G : SimpleGraph V) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (ht' : t ≤ 1) : t^2*q * (volume G - volume (trim G ⌊(1+t)*q⌋₊)) ≤ 4 * variance G q := by
  have h := volume_le_trim_add_tail G ⌊(1+t)*q⌋₊
  have h' := degreeTail_le_variance G hq ht ht'
  have ha : volume G - volume (trim G ⌊(1+t)*q⌋₊) ≤ 2 * degreeTail G ⌊(1+t)*q⌋₊ := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ t^2*q by positivity), h']

/-- Finite quantitative trimming, also usable with a real `q = sqrt |V|` on an
arbitrary vertex type. The hypotheses `ε ≤ t³/64` and `1 ≤ ε*q` suffice. We retain
all but `(t/4)*q³` of **total degree** and bound the new weighted bad mass. -/
theorem trim_estimates (G : SimpleGraph V) {q t ε : ℝ}
    (hc : (Fintype.card V : ℝ) = q^2) (hq : 1 ≤ q) (ht : 0 < t) (ht' : t ≤ 1)
    (hε : 0 ≤ ε) (hsmall : ε ≤ t^3/64) (hlarge : 1 ≤ ε*q)
    (hX : (excess G : ℝ) ≤ ε*q^4) (hd : (1-ε)*q^3 ≤ volume G) :
    let H := trim G ⌊(1+t)*q⌋₊
    volume G - volume H ≤ t/4*q^3 ∧ (badMass H : ℝ) ≤ 5*t/8*q^4 := by
  let H := trim G ⌊(1+t)*q⌋₊
  have hq₀ : 0 < q := by linarith
  have hq4 : 0 ≤ q^4 := by positivity
  have hscale : q^3 ≤ ε*q^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ q^3 by positivity)]
  have hv := variance_le_of_dense G hc hq hε hX hd
  have hl := trim_loss_le_variance G hq₀.le ht.le ht'
  have hloss : volume G - volume H ≤ t/4*q^3 := by
    apply (mul_le_mul_iff_right₀ (show 0 < t^2*q by positivity)).mp
    dsimp only [H]
    nlinarith only [hl, hv, hscale, mul_le_mul_of_nonneg_right hsmall hq4]
  refine ⟨hloss, ?_⟩
  have hX' : (excess H : ℝ) ≤ ε*q^4 :=
    (Nat.cast_le.mpr (excess_mono (trim_le G _))).trans hX
  have hd' : (1-(ε+t/4))*q^3 ≤ volume H := by nlinarith only [hloss, hd]
  have hb := badMass_le_of_dense H hc hq (show 0 ≤ ε+t/4 by positivity) hX' hd'
  have ht3 : t^3 ≤ t := by
    nlinarith only [mul_le_mul_of_nonneg_right (show t^2 ≤ 1 from pow_le_one₀ ht.le ht') ht.le]
  have hε' : ε ≤ t/64 := by linarith only [hsmall, ht3]
  change (badMass H : ℝ) ≤ _
  nlinarith only [hb, hscale, mul_le_mul_of_nonneg_right hε' hq4]

/-- Explicit excess and density tolerance for a requested trimming error. -/
noncomputable def trimEps (τ : ℝ) : ℝ := (min (τ/2) 1)^3/64

theorem trimEps_pos {τ : ℝ} (hτ : 0 < τ) : 0 < trimEps τ := by
  have ht : 0 < min (τ/2) 1 := lt_min (by positivity) zero_lt_one
  unfold trimEps
  positivity

/-- At exact square order, take `t = min(τ/2,1)`, `ε = t³/64`, `N = ⌈1/ε⌉₊` and
`D = ⌊(1+t)*q⌋₊`. No initial degree bound or forbidden graph is needed. -/
theorem exists_trim_at {τ : ℝ} (hτ : 0 < τ) {q : ℕ} (hq : ⌈1 / trimEps τ⌉₊ ≤ q)
    (G : SimpleGraph (Fin (q^2))) (hX : (excess G : ℝ) ≤ trimEps τ*(q : ℝ)^4)
    (he : (1-trimEps τ)*(q : ℝ)^3 ≤ 2*(G.edgeFinset.card : ℝ)) :
    ∃ G' ≤ G, ∃ D : ℕ, q ≤ D ∧ (D : ℝ) ≤ (1+τ)*q ∧
      (∀ v, G'.degree v ≤ D) ∧ (badMass G' : ℝ) ≤ τ*(q : ℝ)^4 := by
  let t := min (τ/2) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  have ht' : t ≤ 1 := min_le_right ..
  have htτ : t ≤ τ := (min_le_left (τ/2) 1).trans (by linarith)
  have hε := trimEps_pos hτ
  have hq' : 1 / trimEps τ ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hq)
  have hq₀ : 0 < (q : ℝ) := (one_div_pos.mpr hε).trans_le hq'
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hq₀)
  have hlarge : 1 ≤ trimEps τ*(q : ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hq'
  have hc : (Fintype.card (Fin (q^2)) : ℝ) = (q : ℝ)^2 := by simp
  have hd : (1-trimEps τ)*(q : ℝ)^3 ≤ volume G := by rwa [volume_eq_twice_edges]
  have hh := trim_estimates G hc hq₁ ht ht' hε.le (le_refl (trimEps τ)) hlarge hX hd
  let D := ⌊(1+t)*(q : ℝ)⌋₊
  refine ⟨trim G D, trim_le G D, D, Nat.le_floor ?_, ?_, trim_degree_le G D, ?_⟩
  · nlinarith only [mul_nonneg ht.le hq₀.le]
  · exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) hq₀.le)
  · exact hh.2.trans (mul_le_mul_of_nonneg_right (by linarith only [ht, htτ]) (by positivity))

/-- Trimming with arbitrarily small prescribed error. Both input tolerances use the
same positive `ε`; the bound is uniform over all graphs at every order beyond `N`. -/
theorem exists_trim {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ G : SimpleGraph (Fin (q^2)),
      (excess G : ℝ) ≤ ε*(q : ℝ)^4 → (1-ε)*(q : ℝ)^3 ≤ 2*(G.edgeFinset.card : ℝ) →
      ∃ G' ≤ G, ∃ D : ℕ, q ≤ D ∧ (D : ℝ) ≤ (1+τ)*q ∧
        (∀ v, G'.degree v ≤ D) ∧ (badMass G' : ℝ) ≤ τ*(q : ℝ)^4 :=
  ⟨trimEps τ, trimEps_pos hτ, ⌈1 / trimEps τ⌉₊, fun _ => exists_trim_at hτ⟩

end Route713.Robust
