import Submission.HTStrict713

/-! # Codegree concentration and patch disagreement

All sums are unnormalized. Ordered pairs include the diagonal; wedges are ordered
and may backtrack. All graphs and finsets live on the original vertex labels.
-/

namespace HT713.Pair

open Finset SimpleGraph
open scoped Classical symmDiff
noncomputable section

variable {V : Type*} [Fintype V]

/-- The part of the closed patch about **`y`** seen by `x`. Center first. -/
def P (G Γ : SimpleGraph V) (y x : V) : Finset V :=
  G.neighborFinset x ∩ insert y (Γ.neighborFinset y)

/-- Expand a patch using a client's own finite enumerations (e.g. on `Fin n`). -/
theorem P_eq (G Γ : SimpleGraph V) [DecidableEq V] [∀ v, Fintype (G.neighborSet v)]
    [∀ v, Fintype (Γ.neighborSet v)] (y x : V) :
    P G Γ y x = G.neighborFinset x ∩ insert y (Γ.neighborFinset y) := by
  unfold P
  congr! 6

@[simp] theorem card_P (G Γ : SimpleGraph V) (y x : V) : (P G Γ y x).card = p G Γ x y := rfl

/-- Real codegree, including `codeg G x x = G.degree x`. -/
abbrev codeg (G : SimpleGraph V) (x z : V) : ℝ := (commonN G x z).card

abbrev arcErr (G Γ : SimpleGraph V) (s : ℕ) (x y : V) : ℝ := |(p G Γ x y : ℝ) - s|

/-- Sum of absolute parameter errors over both orientations of the edges. -/
def E (G Γ : SimpleGraph V) (s : ℕ) : ℝ := ∑ a ∈ arcs G, arcErr G Γ s a.1 a.2

/-- Sum of absolute codegree errors over **all** ordered pairs. -/
def L1 (G : SimpleGraph V) (s : ℕ) : ℝ := ∑ x, ∑ z, |codeg G x z - s|

/-- Exceptional wedge mass, including the `2e` backtracks. -/
def B (G Γ : SimpleGraph V) : ℝ := (badW G Γ : ℝ) + 2 * G.edgeFinset.card

/-- Total symmetric difference of the two patches seen along ordered wedges. -/
def R (G Γ : SimpleGraph V) : ℝ :=
  ∑ y, ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y,
    ((P G Γ y x ∆ P G Γ y z).card : ℝ)

/-- Expand the wedge total using the client's neighbor and equality instances. -/
theorem R_eq_sum (G Γ : SimpleGraph V) [DecidableEq V] [∀ v, Fintype (G.neighborSet v)] :
    R G Γ = ∑ y, ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y,
      ((P G Γ y x ∆ P G Γ y z).card : ℝ) := by
  unfold R
  congr! 15

/-- The corresponding patch-size error grouped by centers, with the same orientation as `R`. -/
theorem E_eq_sum_incoming (G Γ : SimpleGraph V) (s : ℕ) [∀ v, Fintype (G.neighborSet v)] :
    E G Γ s = ∑ y, ∑ x ∈ G.neighborFinset y, |((P G Γ y x).card : ℝ) - s| := by
  calc
    _ = ∑ a ∈ arcs G, arcErr G Γ s a.2 a.1 := (sum_arcs_swap G (arcErr G Γ s)).symm
    _ = _ := by convert! sum_arcs_eq_sum_neighbors G (fun y x => arcErr G Γ s x y) using 7

/-- Surplus above the target codegree, before converting to absolute error. -/
def surplus (G : SimpleGraph V) (s : ℕ) : ℝ := ∑ x, ∑ z, max (codeg G x z - s) 0

/-- Arbitrarily weighted ordered wedges can be counted by their ends or their middle. -/
theorem sum_wedges {A : Type*} [AddCommMonoid A] (G : SimpleGraph V) (f : V → V → V → A) :
    ∑ y, ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, f x y z =
      ∑ x, ∑ z, ∑ y ∈ commonN G x z, f x y z := by
  let w (x y z : V) := if G.Adj y x ∧ G.Adj y z then f x y z else 0
  have hl (y : V) : ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, f x y z =
      ∑ x, ∑ z, w x y z := by
    simp_rw [G.neighborFinset_eq_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : G.Adj y x <;> simp [w, hx]
  have hf (x z : V) : commonN G x z = univ.filter fun y => G.Adj y x ∧ G.Adj y z := by
    ext y; simp [G.adj_comm x y, G.adj_comm z y]
  simp_rw [hl, hf, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

theorem sum_codeg (G : SimpleGraph V) : ∑ x, ∑ z, codeg G x z = ∑ y, (G.degree y : ℝ)^2 := by
  simpa [sq, codeg] using (sum_wedges G (fun _ _ _ => (1 : ℝ))).symm

private theorem sum_deg (G : SimpleGraph V) : ∑ y, (G.degree y : ℝ) = 2 * G.edgeFinset.card := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Real Cauchy–Schwarz lower bound, also valid with total division when `V` is empty. -/
theorem twice_edges_sq_div_le_sum_codeg (G : SimpleGraph V) :
    (2 * (G.edgeFinset.card : ℝ))^2 / Fintype.card V ≤ ∑ x, ∑ z, codeg G x z := by
  rw [sum_codeg, ← sum_deg G]
  by_cases hn : Fintype.card V = 0
  · simp only [hn, Nat.cast_zero, div_zero]; exact sum_nonneg fun _ _ => sq_nonneg _
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
  rw [mul_comm]
  simpa only [card_univ] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => (G.degree v : ℝ))

private def exc (G Γ : SimpleGraph V) (x z : V) : ℕ :=
  (if Bad G Γ x z then (commonN G x z).card else 0) + (if z = x then G.degree x else 0)

private theorem exc_eq (G Γ : SimpleGraph V) (x z : V) :
    (exc G Γ x z : ℝ) = if x = z ∨ Bad G Γ x z then codeg G x z else 0 := by
  by_cases h : x = z
  · subst z; simp [exc, Bad, codeg, commonN]
  · by_cases hb : Bad G Γ x z <;> simp [exc, h, Ne.symm h, hb]

private theorem sum_exc (G Γ : SimpleGraph V) : ∑ x, ∑ z, (exc G Γ x z : ℝ) = B G Γ := by
  unfold B
  exact_mod_cast (by simp [exc, badW, sum_add_distrib, G.sum_degrees_eq_twice_card_edges] :
    ∑ x, ∑ z, exc G Γ x z = badW G Γ + 2 * G.edgeFinset.card)

/-- The first-arc errors along all wedges cost at most the degree cap times the arc L1 error. -/
theorem firstArc_le (G Γ : SimpleGraph V) (s : ℕ) {Δ : ℝ} (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    (∑ x, ∑ z, ∑ y ∈ commonN G x z, arcErr G Γ s x y) ≤ Δ * E G Γ s := by
  calc
    _ = ∑ a ∈ arcs G, (G.degree a.2 : ℝ) * arcErr G Γ s a.1 a.2 := by
      simpa only [nsmul_eq_mul] using (sum_arcs_degree_smul G (arcErr G Γ s)).symm
    _ ≤ ∑ a ∈ arcs G, Δ * arcErr G Γ s a.1 a.2 :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hdeg a.2) (abs_nonneg _)
    _ = _ := (mul_sum ..).symm

private theorem pair_surplus (G Γ : SimpleGraph V) (s : ℕ) (x z : V) :
    (s : ℝ) * max (codeg G x z - s) 0 ≤
      (∑ y ∈ commonN G x z, arcErr G Γ s x y) + s * (exc G Γ x z : ℝ) := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  rw [exc_eq]; split_ifs with h
  · have hm : max (codeg G x z - s) 0 ≤ codeg G x z :=
      max_le (sub_le_self _ hs) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left hm hs).trans (le_add_of_nonneg_left
      (sum_nonneg fun _ _ => abs_nonneg _))
  · simp only [mul_zero, add_zero]
    by_cases hc : (s : ℝ) ≤ codeg G x z
    · rw [max_eq_left (sub_nonneg.mpr hc)]
      calc
        _ ≤ codeg G x z * (codeg G x z - s) := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hc)
        _ = ∑ _y ∈ commonN G x z, (codeg G x z - s) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun y hy => by
          have hp : codeg G x z ≤ p G Γ x y := by
            exact_mod_cast commonN_card_le_p G Γ (fun he => h (Or.inl he)) (fun hb => h (Or.inr hb)) hy
          exact (sub_le_sub_right hp _).trans (le_abs_self _)
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hc)), mul_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _

/-- A high good pair charges its surplus to the first arc of every joining wedge.
Each exceptional pair pays its full join size, not just an indicator. -/
theorem surplus_le (G Γ : SimpleGraph V) {s : ℕ} {Δ : ℝ} (hs : 0 < s)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) : surplus G s ≤ (Δ / s) * E G Γ s + B G Γ := by
  have H := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun z _ => pair_surplus G Γ s x z
  simp only [sum_add_distrib, ← mul_sum, sum_exc] at H
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  calc
    _ ≤ (Δ * E G Γ s + s * B G Γ) / s := (le_div_iff₀ hs').mpr (by
      rw [mul_comm]; exact H.trans (add_le_add_left (firstArc_le G Γ s hdeg) _))
    _ = _ := by field_simp

/-- Exact absolute-error identity: the missing mass is supplied by the degree second moment. -/
theorem l1_eq (G : SimpleGraph V) (s : ℕ) :
    L1 G s = 2 * surplus G s + s * (Fintype.card V : ℝ)^2 - ∑ v, (G.degree v : ℝ)^2 := by
  have h (r : ℝ) : |r| = 2 * max r 0 - r := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr, max_eq_left hr]; ring
    · rw [abs_of_nonpos hr, max_eq_right hr]; ring
  simp only [L1, h, sum_sub_distrib, ← mul_sum, surplus, sum_const, nsmul_eq_mul, card_univ, sum_codeg]
  ring

/-- Raw version using only a degree cap and the edge count; no density or scale hypothesis. -/
theorem l1_le (G Γ : SimpleGraph V) {s : ℕ} {Δ : ℝ} (hs : 0 < s)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    L1 G s ≤ 2 * ((Δ / s) * E G Γ s + B G Γ) + s * (Fintype.card V : ℝ)^2 -
      (2 * (G.edgeFinset.card : ℝ))^2 / Fintype.card V := by
  have hm := twice_edges_sq_div_le_sum_codeg G
  rw [sum_codeg] at hm
  rw [l1_eq]
  linarith only [surplus_le G Γ hs hdeg, hm]

/-- Linearized lower bound at the degree scale. Summing `(d-D)² ≥ 0` avoids
any division by `n` and any need to assume `δ ≤ 1` when squaring the density estimate. -/
theorem degree_sq_lower_of_dense (G : SimpleGraph V) {s : ℕ} {D δ : ℝ} (hD : 0 < D)
    (hscale : D^2 = (s : ℝ) * Fintype.card V)
    (hdense : (1 - δ) * (Fintype.card V : ℝ) * D ≤ 2 * G.edgeFinset.card) :
    (1 - 2*δ) * (s : ℝ) * (Fintype.card V : ℝ)^2 ≤ ∑ y, (G.degree y : ℝ)^2 := by
  have h (y : V) : 2 * D * (G.degree y : ℝ) - D^2 ≤ (G.degree y : ℝ)^2 := by
    nlinarith only [sq_nonneg ((G.degree y : ℝ) - D)]
  have H := sum_le_sum (s := univ) fun y _ => h y
  simp only [sum_sub_distrib, ← mul_sum, sum_deg, sum_const, card_univ, nsmul_eq_mul] at H
  refine le_trans ?_ H
  calc
    _ = (1 - 2*δ) * (Fintype.card V : ℝ) * D^2 := by rw [hscale]; ring
    _ = 2*D * ((1-δ) * (Fintype.card V : ℝ) * D) - (Fintype.card V : ℝ) * D^2 := by ring
    _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left hdense (by positivity)) _

/-- Global codegree L1 with an arbitrary real upper degree bound and raw arc error. -/
theorem l1_le_of_dense (G Γ : SimpleGraph V) {s : ℕ} {D δ Δ : ℝ} (hs : 0 < s) (hD : 0 < D)
    (hscale : D^2 = (s : ℝ) * Fintype.card V) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ)
    (hdense : (1 - δ) * (Fintype.card V : ℝ) * D ≤ 2 * G.edgeFinset.card) :
    L1 G s ≤ 2 * ((Δ / s) * E G Γ s + B G Γ) + 2 * δ * s * (Fintype.card V : ℝ)^2 := by
  rw [l1_eq]
  linarith only [surplus_le G Γ hs hdeg, degree_sq_lower_of_dense G hD hscale hdense]

/-- With `Δ ≤ 2D`, both the density and normalized arc errors can use the same tolerance. -/
theorem l1_le_scaled (G Γ : SimpleGraph V) {s : ℕ} {D δ : ℝ} (hs : 0 < s) (hD : 0 < D)
    (hscale : D^2 = (s : ℝ) * Fintype.card V) (hdeg : ∀ v, (G.degree v : ℝ) ≤ 2 * D)
    (hdense : (1 - δ) * (Fintype.card V : ℝ) * D ≤ 2 * G.edgeFinset.card)
    (hE : E G Γ s ≤ δ * s * Fintype.card V * D) :
    L1 G s ≤ 6 * δ * s * (Fintype.card V : ℝ)^2 + 2 * B G Γ := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h : (2 * D / s) * E G Γ s ≤ 2 * δ * s * (Fintype.card V : ℝ)^2 := calc
    _ ≤ (2 * D / s) * (δ * s * Fintype.card V * D) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 2 * δ * Fintype.card V * D^2 := by field_simp
    _ = _ := by rw [hscale]; ring
  linarith only [h, l1_le_of_dense G Γ hs hD hscale hdeg hdense]

/-! ## Symmetric difference along wedges -/

/-- On a good wedge, the intersection of the two local patch sets is *exactly* the join. -/
theorem inter_P_eq_commonN (G Γ : SimpleGraph V) {x y z : V}
    (hxz : x ≠ z) (hg : ¬ Bad G Γ x z) (hy : y ∈ commonN G x z) :
    P G Γ y x ∩ P G Γ y z = commonN G x z := by
  ext w
  constructor
  · intro hw
    obtain ⟨hx, hz⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp hz).1⟩
  · intro hw
    have hx := commonN_subset_patch G Γ hxz hg hy hw
    exact mem_inter.mpr ⟨hx, mem_inter.mpr ⟨(mem_inter.mp hw).2, (mem_inter.mp hx).2⟩⟩

omit [Fintype V] in
/-- Cardinal identity without truncated subtraction. -/
theorem card_symmDiff_add_twice_inter (S T : Finset V) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h : Disjoint (S \ T) (T \ S) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [Finset.symmDiff_def, card_union_of_disjoint h]
  have hS := card_sdiff_add_card_inter S T
  have hT := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at hT
  omega

private theorem pair_wedge (G Γ : SimpleGraph V) (s : ℕ) (x z : V) :
    (∑ y ∈ commonN G x z, ((P G Γ y x ∆ P G Γ y z).card : ℝ)) ≤
      (∑ y ∈ commonN G x z, arcErr G Γ s x y) + (∑ y ∈ commonN G x z, arcErr G Γ s z y) +
        2 * s * (|codeg G x z - s| + exc G Γ x z) := by
  let i : ℝ := if x = z ∨ Bad G Γ x z then 0 else codeg G x z
  have hp (y : V) (hy : y ∈ commonN G x z) : ((P G Γ y x ∆ P G Γ y z).card : ℝ) ≤
      arcErr G Γ s x y + arcErr G Γ s z y + 2 * (s - i) := by
    have hi : i ≤ ((P G Γ y x ∩ P G Γ y z).card : ℝ) := by
      dsimp only [i]; split_ifs with hb
      · exact Nat.cast_nonneg _
      · rw [inter_P_eq_commonN G Γ (fun he => hb (Or.inl he)) (fun he => hb (Or.inr he)) hy]
    have hid : ((P G Γ y x ∆ P G Γ y z).card : ℝ) + 2 * (P G Γ y x ∩ P G Γ y z).card =
        (p G Γ x y : ℝ) + p G Γ z y := by
      exact_mod_cast card_symmDiff_add_twice_inter (P G Γ y x) (P G Γ y z)
    dsimp only [arcErr]
    linarith only [hid, hi, le_abs_self ((p G Γ x y : ℝ) - s), le_abs_self ((p G Γ z y : ℝ) - s)]
  refine (sum_le_sum hp).trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  apply add_le_add_right
  change codeg G x z * (2 * (s - i)) ≤ _
  rw [exc_eq]
  by_cases he : x = z ∨ Bad G Γ x z
  · simp only [i, if_pos he, sub_zero]
    linarith only [mul_nonneg (Nat.cast_nonneg s) (abs_nonneg (codeg G x z - s))]
  · simp only [i, if_neg he, add_zero]
    -- λ(s−λ) ≤ s(s−λ) ≤ s|λ−s|; high codegrees need no capacity bound.
    nlinarith only [sq_nonneg (codeg G x z - s),
      mul_le_mul_of_nonneg_left (neg_le_abs (codeg G x z - s)) (Nat.cast_nonneg s)]

private theorem lastArc_le (G Γ : SimpleGraph V) (s : ℕ) {Δ : ℝ} (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    (∑ x, ∑ z, ∑ y ∈ commonN G x z, arcErr G Γ s z y) ≤ Δ * E G Γ s := by
  rw [sum_comm]
  calc
    _ = ∑ z, ∑ x, ∑ y ∈ commonN G z x, arcErr G Γ s z y := by
      refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
      rw [show commonN G x z = commonN G z x from inter_comm ..]
    _ ≤ _ := firstArc_le G Γ s hdeg

/-- Wedge consensus with an arbitrary degree cap. Good wedges pay only for the signed
*deficit*, so no upper bound on an individual patch or codegree is needed. -/
theorem wedge_le (G Γ : SimpleGraph V) (s : ℕ) {Δ : ℝ} (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    R G Γ ≤ 2 * Δ * E G Γ s + 2 * (s : ℝ) * (L1 G s + B G Γ) := by
  rw [R, sum_wedges G (fun x y z => ((P G Γ y x ∆ P G Γ y z).card : ℝ))]
  have H := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun z _ => pair_wedge G Γ s x z
  simp only [sum_add_distrib, ← mul_sum, sum_exc] at H
  refine H.trans (add_le_add_left ?_ _)
  linarith only [firstArc_le G Γ s hdeg, lastArc_le G Γ s hdeg]

/-- Combined estimate at the `s² n²` scale, with the same tolerance as `l1_le_scaled`. -/
theorem wedge_le_scaled (G Γ : SimpleGraph V) {s : ℕ} {D δ : ℝ} (hs : 0 < s) (hD : 0 < D)
    (hscale : D^2 = (s : ℝ) * Fintype.card V) (hdeg : ∀ v, (G.degree v : ℝ) ≤ 2 * D)
    (hdense : (1 - δ) * (Fintype.card V : ℝ) * D ≤ 2 * G.edgeFinset.card)
    (hE : E G Γ s ≤ δ * s * Fintype.card V * D) :
    R G Γ ≤ 16 * δ * (s : ℝ)^2 * (Fintype.card V : ℝ)^2 + 6 * s * B G Γ := by
  have h : 2 * (2 * D) * E G Γ s ≤ 4 * δ * (s : ℝ)^2 * (Fintype.card V : ℝ)^2 := calc
    _ ≤ 2 * (2 * D) * (δ * s * Fintype.card V * D) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 4 * δ * s * Fintype.card V * D^2 := by ring
    _ = _ := by rw [hscale]; ring
  linarith only [wedge_le G Γ s hdeg, h,
    mul_le_mul_of_nonneg_left (l1_le_scaled G Γ hs hD hscale hdeg hdense hE) (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

end
end HT713.Pair
