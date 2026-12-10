import Submission.Wire713.BallBudget
import Submission.Wire713.Rounding

/-!
# Local metric-ball estimates from a heavy-partner seed

The lower estimate counts missing incidences from the seed in both orders. The
upper estimate counts common-neighbor mass: every point of the larger ball is a
heavy partner at each shared neighbor. Both estimates concern full balls in `V`.
-/

open Finset Erdos713.ClusterRounding
open SimpleGraph (mem_neighborFinset adj_comm card_neighborFinset_eq_degree)
open scoped Classical symmDiff

namespace Wire713.BallLocal
noncomputable section
open BallBudget

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem common_in_seed {M : ℕ} {A : ℝ} {y x z : V} (hz : GoodWedge G M A y x z) :
    A ≤ ((partners G M y x ∩ G.neighborFinset z).card : ℝ) := by
  apply hz.1.trans (Nat.cast_le.mpr (card_le_card ?_))
  exact fun w hw ↦ mem_inter.mpr ⟨hz.2 hw, (mem_inter.mp hw).2⟩

/-- Any quality wedge gives a lower bound on the seed size. -/
private theorem seed_card {M : ℕ} {A : ℝ} {y x : V}
    (hm : missRow G M A y x < G.degree y) : A ≤ ((partners G M y x).card : ℝ) := by
  have hex : ∃ z ∈ G.neighborFinset y, GoodWedge G M A y x z := by
    by_contra! hn
    simp only [missRow, filter_true_of_mem hn, card_neighborFinset_eq_degree, lt_self_iff_false] at hm
  obtain ⟨z, _, hz⟩ := hex
  exact (common_in_seed G hz).trans (Nat.cast_le.mpr (card_le_card inter_subset_left))

/-- Double-count all the missing incidences, using `t - A` as the baseline
cost in each column and charging an additional `A` only for missed wedges. -/
private theorem seed_defects (M : ℕ) (A t : ℝ) (y x : V)
    (hc : ((partners G M y x).card : ℝ) ≤ t) :
    (∑ w ∈ partners G M y x, ((G.neighborFinset y \ G.neighborFinset w).card : ℝ)) ≤
      (t - A) * (G.degree y : ℝ) + A * missRow G M A y x := by
  let C := partners G M y x
  have transpose : (∑ w ∈ C, (G.neighborFinset y \ G.neighborFinset w).card) =
      ∑ z ∈ G.neighborFinset y, (C \ G.neighborFinset z).card := by
    simp_rw [card_eq_sum_ones]
    exact sum_comm' (by simp [adj_comm, and_comm, and_left_comm])
  have point (z : V) : ((C \ G.neighborFinset z).card : ℝ) ≤
      (t - A) + (if ¬ GoodWedge G M A y x z then A else 0) := by
    by_cases hz : GoodWedge G M A y x z
    · rw [if_neg (not_not.mpr hz), add_zero]
      have hi := common_in_seed G hz
      have ht : ((C \ G.neighborFinset z).card : ℝ) + (C ∩ G.neighborFinset z).card = C.card := by
        exact_mod_cast card_sdiff_add_card_inter C (G.neighborFinset z)
      change A ≤ ((C ∩ G.neighborFinset z).card : ℝ) at hi
      change (C.card : ℝ) ≤ t at hc
      linarith only [hi, ht, hc]
    · rw [if_pos hz, sub_add_cancel]
      exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hc
  calc
    _ = ∑ z ∈ G.neighborFinset y, ((C \ G.neighborFinset z).card : ℝ) := by
      change (∑ w ∈ C, _) = _
      exact_mod_cast transpose
    _ ≤ ∑ z ∈ G.neighborFinset y, ((t - A) + (if ¬ GoodWedge G M A y x z then A else 0)) :=
      sum_le_sum fun z _ ↦ point z
    _ = _ := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
        card_neighborFinset_eq_degree, missRow]
      ring

/-- Integral balance: twice the one-sided deficit differs from the symmetric
difference by precisely the difference in the two row sizes. -/
private theorem row_balance (y w : V) : nDist G y w + G.degree y =
    2 * (G.neighborFinset y \ G.neighborFinset w).card + G.degree w := by
  rw [nDist, Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h₁ := card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset w)
  have h₂ := card_sdiff_add_card_inter (G.neighborFinset w) (G.neighborFinset y)
  rw [inter_comm] at h₂
  simp only [card_neighborFinset_eq_degree] at h₁ h₂
  omega

private theorem coarse_bounds {d δ : ℝ} {y : V} (hd : 0 < d) (hδ : 0 < δ)
    (hδmax : δ ≤ 1 / 100) (hy : y ∉ badDegree G d δ) :
    d / 2 ≤ (G.degree y : ℝ) ∧ (G.degree y : ℝ) ≤ (3 / 2) * d := by
  have hδ1 : δ ≤ 1 := by linarith only [hδmax]
  have hδ2 : δ ^ 2 ≤ δ := by simpa using pow_le_pow_of_le_one hδ.le hδ1 (by decide : 1 ≤ 2)
  obtain ⟨hl, hu⟩ := degree_bounds G hy
  have hh : δ ^ 2 ≤ 1 / 2 := by linarith only [hδ2, hδmax]
  constructor <;> linarith only [hl, hu, mul_le_mul_of_nonneg_right hh hd.le]

private theorem row_near {d δ : ℝ} {y w : V} (hd : 0 < d) (hδ : 0 < δ)
    (hδmax : δ ≤ 1 / 100) (hy : y ∉ badDegree G d δ) (hw : w ∉ badDegree G d δ)
    (hm : ((G.neighborFinset y \ G.neighborFinset w).card : ℝ) ≤ δ * G.degree y) :
    (nDist G y w : ℝ) ≤ 4 * δ * d := by
  have hbal : (nDist G y w : ℝ) + G.degree y =
      2 * ((G.neighborFinset y \ G.neighborFinset w).card : ℝ) + G.degree w := by
    exact_mod_cast row_balance G y w
  have hsq : 2 * δ ^ 2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left hδmax hδ.le, hδ.le]
  have hg := mul_le_mul_of_nonneg_left (coarse_bounds G hd hδ hδmax hy).2 hδ.le
  linarith only [hbal, hm, hg, (degree_bounds G hw).2, (degree_bounds G hy).1,
    mul_le_mul_of_nonneg_right hsq hd.le]

/-- Every typical center with a usable seed has almost `s` vertices in its
radius-`4δd` ball. The radius may be rounded up. -/
theorem small_ball (M : ℕ) {d s δ : ℝ} {y x : V} {h : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100) (hy : y ∉ badDegree G d δ)
    (hseed : Seed G M d s δ y x) (hr : 4 * δ * d ≤ (h : ℝ))
    (hcap : ((partners G M y x).card : ℝ) ≤ (1 + δ ^ 10) * s) :
    (1 - 6 * δ) * s ≤ ((ball G y h).card : ℝ) := by
  let C := partners G M y x
  let A := (1 - δ ^ 2) * s
  let t := (1 + δ ^ 10) * s
  let g : ℝ := G.degree y
  let b := missRow G M A y x
  let m (w : V) : ℝ := (G.neighborFinset y \ G.neighborFinset w).card
  let B := badDegree G d δ
  let R := C.filter fun w ↦ δ * g < m w
  have hδ1 : δ ≤ 1 := by linarith only [hδmax]
  have hδ2 : δ ^ 2 ≤ δ := by simpa using pow_le_pow_of_le_one hδ.le hδ1 (by decide : 1 ≤ 2)
  have he2 : δ ^ 10 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by decide : 2 ≤ 10)
  have hg : 0 < g := (half_pos hd).trans_le (coarse_bounds G hd hδ hδmax hy).1
  obtain ⟨_, hm, hCB⟩ := hseed
  change (b : ℝ) ≤ δ ^ 2 * g at hm
  change ((C ∩ B).card : ℝ) ≤ δ ^ 2 * s at hCB
  have hb : (b : ℝ) < g := hm.trans_lt (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (by linarith only [hδ2, hδmax] : δ ^ 2 < 1) hg)
  have hC : A ≤ (C.card : ℝ) := seed_card G (Nat.cast_lt.mp hb)
  have hA : A ≤ s := by dsimp only [A]; nlinarith only [mul_nonneg (sq_nonneg δ) hs.le]
  have hdiff : t - A ≤ 2 * δ ^ 2 * s := by
    dsimp only [t, A]; linarith only [mul_le_mul_of_nonneg_right he2 hs.le]
  have htotal : (∑ w ∈ C, m w) ≤ 3 * δ ^ 2 * s * g := calc
    _ ≤ (t - A) * g + A * b := seed_defects G M A t y x hcap
    _ ≤ (2 * δ ^ 2 * s) * g + s * (δ ^ 2 * g) := add_le_add
      (mul_le_mul_of_nonneg_right hdiff hg.le) (mul_le_mul hA hm (Nat.cast_nonneg _) hs.le)
    _ = _ := by ring
  have hR : (R.card : ℝ) ≤ 3 * δ * s := by
    apply le_of_mul_le_mul_right (a := δ * g) _ (mul_pos hδ hg)
    calc
      _ = ∑ _w ∈ R, δ * g := by simp
      _ ≤ ∑ w ∈ R, m w := sum_le_sum fun w hw ↦ (mem_filter.mp hw).2.le
      _ ≤ ∑ w ∈ C, m w := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ _ := htotal.trans_eq (by ring)
  have hsub : C ⊆ ball G y h ∪ ((C ∩ B) ∪ R) := by
    intro w hw
    by_cases hwB : w ∈ B
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hw, hwB⟩))
    by_cases hwR : δ * g < m w
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hw, hwR⟩))
    have hnear := row_near G hd hδ hδmax hy hwB (le_of_not_gt hwR)
    exact mem_union_left _ (mem_ball.mpr (Nat.cast_le.mp (hnear.trans hr)))
  have hcount : (C.card : ℝ) ≤ (ball G y h).card + ((C ∩ B).card : ℝ) + R.card := by
    have hc₁ := (card_le_card hsub).trans (card_union_le _ _)
    have hc₂ := card_union_le (C ∩ B) R
    exact_mod_cast (show C.card ≤ (ball G y h).card + (C ∩ B).card + R.card by omega)
  dsimp only [A] at hC
  linarith only [hC, hcount, hCB, hR, mul_le_mul_of_nonneg_right hδ2 hs.le, mul_nonneg hδ.le hs.le]

/-- The whole codegree mass from `y` to any set of heavy (or diagonal)
vertices is bounded by the sum of the caps on arcs out of `y`. -/
theorem overlap_cap (M : ℕ) (y : V) (K : Finset V) {t : ℝ}
    (hheavy : ∀ w ∈ K, w = y ∨ M < codeg G y w)
    (hcap : ∀ x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ t) :
    (∑ w ∈ K, (codeg G y w : ℝ)) ≤ (G.degree y : ℝ) * t := by
  have transpose : (∑ w ∈ K, codeg G y w) = ∑ x ∈ G.neighborFinset y, (K ∩ G.neighborFinset x).card := by
    simp_rw [codeg, card_eq_sum_ones]
    exact sum_comm' (by simp [adj_comm, and_comm, and_left_comm])
  calc
    _ = ∑ x ∈ G.neighborFinset y, ((K ∩ G.neighborFinset x).card : ℝ) := by exact_mod_cast transpose
    _ ≤ ∑ _x ∈ G.neighborFinset y, t := by
      refine sum_le_sum fun x hx ↦ ?_
      have hsub : K ∩ G.neighborFinset x ⊆ partners G M y x := fun w hw ↦
        (mem_partners G).mpr ⟨(G.mem_neighborFinset x w).mp (mem_inter.mp hw).2,
          hheavy w (mem_inter.mp hw).1⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hcap x ((G.mem_neighborFinset y x).mp hx))
    _ = _ := by simp

/-- Each vertex of the double ball shares almost all of the center's neighbors.
There is no goodness restriction on this vertex and no excluded diagonal. -/
theorem large_ball (M : ℕ) {d s δ : ℝ} {y : V} {h : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100) (hy : y ∉ badDegree G d δ)
    (hr : (h : ℝ) ≤ 5 * δ * d) (hM : (M : ℝ) < d / 4)
    (hcap : ∀ x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ (1 + δ ^ 10) * s) :
    ((ball G y (2 * h)).card : ℝ) ≤ (1 + 30 * δ) * s := by
  let K := ball G y (2 * h)
  let g : ℝ := G.degree y
  have hh : d / 2 ≤ g := (coarse_bounds G hd hδ hδmax hy).1
  have hg : 0 < g := (half_pos hd).trans_le hh
  have shared (w : V) (hw : w ∈ K) : g - 2 * (h : ℝ) ≤ (codeg G y w : ℝ) := by
    have hdist := mem_ball.mp hw
    have hsub : (G.neighborFinset y \ G.neighborFinset w).card ≤ nDist G y w := by
      rw [nDist, Finset.symmDiff_def]
      exact card_le_card subset_union_left
    have hi := card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset w)
    change _ + codeg G y w = G.degree y at hi
    have hc : G.degree y ≤ codeg G y w + 2 * h := by omega
    change (G.degree y : ℝ) - 2 * h ≤ (codeg G y w : ℝ)
    linarith only [show (G.degree y : ℝ) ≤ (codeg G y w : ℝ) + 2 * h by exact_mod_cast hc]
  have hthreshold : d / 4 < g - 2 * (h : ℝ) := by
    linarith only [hh, hr, mul_le_mul_of_nonneg_right hδmax hd.le, hd]
  have hmass := overlap_cap G M y K (fun w hw ↦ Or.inr (Nat.cast_lt.mp
    ((hM.trans hthreshold).trans_le (shared w hw)))) hcap
  have hfrac : (1 - 20 * δ) * g ≤ g - 2 * (h : ℝ) := by
    linarith only [hr, mul_le_mul_of_nonneg_left hh hδ.le]
  have hδ1 : δ ≤ 1 := by linarith only [hδmax]
  have he : δ ^ 10 ≤ δ := by simpa using pow_le_pow_of_le_one hδ.le hδ1 (by decide : 1 ≤ 10)
  have hnum : 1 + δ ^ 10 ≤ (1 + 30 * δ) * (1 - 20 * δ) := by
    nlinarith only [he, mul_le_mul_of_nonneg_left hδmax hδ.le, hδ.le]
  change (K.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right (a := (1 - 20 * δ) * g) _ (mul_pos (by linarith only [hδmax]) hg)
  calc
    _ = ∑ _w ∈ K, (1 - 20 * δ) * g := by simp
    _ ≤ ∑ w ∈ K, (codeg G y w : ℝ) := sum_le_sum fun w hw ↦ hfrac.trans (shared w hw)
    _ ≤ g * ((1 + δ ^ 10) * s) := hmass
    _ ≤ g * (((1 + 30 * δ) * (1 - 20 * δ)) * s) := by gcongr
    _ = _ := by ring

end
end Wire713.BallLocal
