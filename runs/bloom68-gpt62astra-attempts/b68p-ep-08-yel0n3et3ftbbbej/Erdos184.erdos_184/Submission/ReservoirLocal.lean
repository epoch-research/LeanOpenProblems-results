import Submission.ReservoirColor

/-!
# The local obstruction for biclique-free edge sets

Double count incidences of a vertex with a `t`-subset of its neighborhood *inside*
`U`. Even without a looplessness hypothesis, a `t`-set in a `K_{t,t}`-free graph
has at most `2*t` common neighbors: otherwise we could choose `t` outside the set.
The resulting bound applies unchanged to every subgraph of the reservoir.
-/

namespace EG.Reservoir
open Finset Filter
universe u

/-- Natural-power incidence bound, with all neighbor counts taken inside `U`. -/
theorem incidence_bound {V : Type*} [DecidableEq V] {t d : ℕ} {F : ES V}
    (U X : Finset V) (hfree : KttFree t F) (hd : ∀ x ∈ X, d ≤ (nb U F x).card) :
    X.card * (d+1-t)^t ≤ 2*t * U.card^t := by
  classical
  have hcount : X.card * d.choose t ≤ (powersetCard t U).card * (2*t) := by
    apply card_mul_le_card_mul (fun x (B : Finset V) => B ⊆ nb U F x)
    · intro x hx
      calc
        d.choose t ≤ (nb U F x).card.choose t := Nat.choose_le_choose _ (hd x hx)
        _ = (powersetCard t (nb U F x)).card := (card_powersetCard ..).symm
        _ ≤ _ := card_le_card (fun B hB => mem_filter.mpr
          ⟨powersetCard_mono (filter_subset ..) hB, (mem_powersetCard.mp hB).1⟩)
    · intro B hB
      let Y := X.filter (fun x => B ⊆ nb U F x)
      change Y.card ≤ 2*t
      have hBt := (mem_powersetCard.mp hB).2
      by_contra! h
      have hsize : t ≤ (Y \ B).card := by
        have := card_le_card_sdiff_add_card (s := Y) (t := B)
        omega
      obtain ⟨A,hAY,hAt⟩ := exists_subset_card_eq hsize
      apply hfree A B hAt hBt (disjoint_left.mpr (fun {_} hx => (mem_sdiff.mp (hAY hx)).2))
      intro x hx y hy
      have hxY : x ∈ Y := (mem_sdiff.mp (hAY hx)).1
      exact (mem_filter.mp ((mem_filter.mp hxY).2 hy)).2
  rw [card_powersetCard] at hcount
  calc
    _ ≤ X.card * d.descFactorial t := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
    _ = (X.card * d.choose t) * t.factorial := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ (U.card.choose t * (2*t)) * t.factorial := Nat.mul_le_mul_right _ hcount
    _ = 2*t * U.card.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)

/-- The lower incidence estimate from `y ≥ u/4` and `d ≥ u^a` exceeds the upper
estimate once `1 + a*t > t`. The subtraction in `d+1-t` is natural subtraction. -/
private theorem count_growth (t : ℕ) (a : ℝ) (ha : 0 < a) (hgap : (t : ℝ) < 1 + a*t) :
    ∃ u₀ : ℕ, ∀ u ≥ u₀, ∀ y d : ℕ, u ≤ 4*y → (u : ℝ)^a ≤ d →
      2*t * u^t < y * (d+1-t)^t := by
  have grow (b M : ℝ) (hb : 0 < b) : ∀ᶠ u : ℕ in atTop, M < (u : ℝ)^b :=
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop M
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, grow a (2*t) ha,
    grow (1 + a*t - t) (4 * (2 : ℝ)^t * (2*t)) (sub_pos.mpr hgap)] with u hu ht hg
  intro y d hy hd
  have hup : 0 < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have htR : (t : ℝ) ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have htd : t ≤ d := by exact_mod_cast htR
  have hl : (u : ℝ)^a ≤ 2 * ((d+1-t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add_one]
    linarith
  have hyR : (u : ℝ) ≤ 4*(y : ℝ) := by exact_mod_cast hy
  have he : (u : ℝ)^t * (u : ℝ)^(1 + a*t - t : ℝ) = (u : ℝ) * ((u : ℝ)^a)^t := calc
    _ = (u : ℝ)^((t : ℝ) + (1 + a*t - t)) := by rw [Real.rpow_add hup, Real.rpow_natCast]
    _ = (u : ℝ)^(1 + a*t : ℝ) := by congr 1; ring
    _ = _ := by rw [Real.rpow_add hup, Real.rpow_one, Real.rpow_mul_natCast hup.le]
  have hh : (2*(t : ℝ)*(u : ℝ)^t) * (4*2^t) < ((y : ℝ)*((d+1-t : ℕ) : ℝ)^t) * (4*2^t) := calc
    _ = (u : ℝ)^t * (4*(2 : ℝ)^t*(2*t)) := by ring
    _ < (u : ℝ)^t * (u : ℝ)^(1 + a*t - t : ℝ) := mul_lt_mul_of_pos_left hg (pow_pos hup _)
    _ = (u : ℝ)*((u : ℝ)^a)^t := he
    _ ≤ (4*(y : ℝ)) * (2*((d+1-t : ℕ) : ℝ))^t := mul_le_mul hyR
      (pow_le_pow_left₀ (Real.rpow_nonneg hup.le _) hl _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring
  exact_mod_cast lt_of_mul_lt_mul_right hh (by positivity)

/-- In any subgraph `F` of `R`, the vertices with `u^a` neighbors *in* `U` cannot
make up a quarter of `U` for large `u = U.card`, provided `t < 1 + a*t`. In fact
`X ⊆ U` is not needed. The order threshold depends only on `t` and `a`. -/
theorem local_obstruction_of_exponent (t : ℕ) (a : ℝ) (ha : 0 < a) (hgap : (t : ℝ) < 1+a*t) :
    ∃ u₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (R F : ES V) (U X : Finset V),
      u₀ ≤ U.card → KttFree t R → F ⊆ R →
      (∀ x ∈ X, (U.card : ℝ)^a ≤ (nb U F x).card) → 4*X.card < U.card := by
  obtain ⟨u₀,hgrowth⟩ := count_growth t a ha hgap
  refine ⟨u₀, ?_⟩
  intro V _ R F U X hu hfree hF hd
  by_contra! hy
  let d := ⌈(U.card : ℝ)^a⌉₊
  have h := incidence_bound (d := d) U X (hfree.mono hF) (fun x hx => Nat.ceil_le.mpr (hd x hx))
  exact (not_lt_of_ge h) (hgrowth U.card hu X.card d hy (Nat.le_ceil _))

/-- The `1 - 1/(2*t)` local obstruction, uniform over all subgraphs. -/
theorem local_obstruction (t : ℕ) (ht : 0 < t) :
    ∃ u₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (R F : ES V) (U X : Finset V),
      u₀ ≤ U.card → KttFree t R → F ⊆ R →
      (∀ x ∈ X, (U.card : ℝ)^(1 - 1/(2*(t : ℝ))) ≤ (nb U F x).card) →
      4*X.card < U.card := by
  have ht₁ : 1 ≤ (t : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt ht)
  apply local_obstruction_of_exponent
  · exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  · have he : (1 - 1/(2*(t : ℝ))) * t = (t : ℝ) - 1/2 := by
      field_simp [ne_of_gt (zero_lt_one.trans_le ht₁)]
    linarith

/-- With the reservoir side `9800`, the cleanup also works at the original local
threshold `0.9999`, since `1 + 0.9999*9800 - 9800 = 0.02`. -/
theorem local_obstruction_9800 :
    ∃ u₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (R F : ES V) (U X : Finset V),
      u₀ ≤ U.card → KttFree 9800 R → F ⊆ R →
      (∀ x ∈ X, (U.card : ℝ)^(9999/10000 : ℝ) ≤ (nb U F x).card) → 4*X.card < U.card :=
  local_obstruction_of_exponent 9800 _ (by norm_num) (by norm_num)

end EG.Reservoir
