import Submission.Ears
import Submission.LinkPlan
import Submission.Rings

/-! # Absorbing thin crossing attachments

Pair the crossing edges at vertices outside the core, schedule the resulting ears,
then route their connectors inside the core clusters. The bounds below use the
ambient scale `n`, not the order of the core or a lower bound on the order of `V`.
-/

open Finset SimpleGraph

noncomputable section
namespace EG184
namespace ThinProof

private abbrev η : ℝ := 6 * pruneExponent
private abbrev radius (n : ℝ) : ℕ := ⌊n ^ (1 - 7 * η)⌋₊
private abbrev loadCap (n : ℝ) : ℕ := ⌊n ^ (1 - 12 * η)⌋₊
private abbrev allowance (n : ℝ) : ℝ := n ^ (1 - 5 * η)
private abbrev lengthCap (n : ℝ) : ℝ := n ^ (3 * η)

private theorem large_scale : ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ (N : ℝ) ∧ 256 ≤ (N : ℝ) ^ η := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (mul_pos (by norm_num) pruneExponent_pos)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp ht 256
  refine ⟨max 1 M, fun N hN => ⟨?_, hM N ((le_max_right 1 M).trans hN)⟩⟩
  exact_mod_cast (le_max_left 1 M).trans hN

private lemma power_product {n a b e : ℝ} (hn : 0 < n) (h : a + b = e) :
    n ^ a * n ^ b = n ^ e := by rw [← Real.rpow_add hn, h]

private lemma power_le_self {n a : ℝ} (hn : 1 ≤ n) (ha : a ≤ 1) : n ^ a ≤ n :=
  (Real.rpow_le_rpow_of_exponent_le hn ha).trans_eq (Real.rpow_one n)

/-- Spend one power of `n ^ η` to absorb a constant. -/
private lemma absorb {n c p q : ℝ} (hn : 1 ≤ n) (hc : c ≤ n ^ η) (he : η + p ≤ q) :
    c * n ^ p ≤ n ^ q := by
  have hn₀ := zero_lt_one.trans_le hn
  calc
    _ ≤ n ^ η * n ^ p := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn₀.le _)
    _ = n ^ (η + p) := (Real.rpow_add hn₀ _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn he

private lemma radius_pos {n : ℝ} (hn : 1 ≤ n) : 0 < radius n :=
  Nat.floor_pos.mpr (Real.one_le_rpow hn (by norm_num [η, pruneExponent]))

private lemma degree_budget {n : ℝ} (hn : 1 ≤ n) :
    allowance n + 2 + (loadCap n : ℝ) ≤ 4 * allowance n := by
  have h₁ : 1 ≤ allowance n := Real.one_le_rpow hn (by norm_num [η, pruneExponent])
  have hw : (loadCap n : ℝ) ≤ n ^ (1 - 12 * η) :=
    Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn) _)
  have hwa : n ^ (1 - 12 * η) ≤ allowance n :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num [η, pruneExponent])
  linarith only [h₁, hw, hwa]

private lemma length_bound {n m : ℝ} (hn : 1 ≤ n) (hlarge : 256 ≤ n ^ η) (hm : m ≤ n) :
    6 * m / (n ^ (1 - 2 * η) / 4) + 2 ≤ lengthCap n := by
  have hn₀ := zero_lt_one.trans_le hn
  have hid : n ^ (2 * η) * n ^ (1 - 2 * η) = n :=
    (power_product hn₀ (show 2 * η + (1 - 2 * η) = 1 by ring)).trans (Real.rpow_one n)
  have hlen : 6 * m / (n ^ (1 - 2 * η) / 4) ≤ 24 * n ^ (2 * η) := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      6 * m ≤ 6 * n := by linarith only [hm]
      _ = _ := by linear_combination -6 * hid
  calc
    _ ≤ 26 * n ^ (2 * η) := by
      have h₁ : 1 ≤ n ^ (2 * η) := Real.one_le_rpow hn (by norm_num [η, pruneExponent])
      linarith only [hlen, h₁]
    _ ≤ _ := absorb hn (by linarith only [hlarge]) (by norm_num [η, pruneExponent])

/-- The traffic term and the vertices reserved by a block are both bounded at
exponent `1 - 4 * η`, strictly below the exclusion threshold. -/
private lemma safe {n : ℝ} (hn : 1 ≤ n) (hlarge : 256 ≤ n ^ η) {p : ℕ}
    (hp : (p : ℝ) ≤ n ^ (2 - 12 * η)) :
    2 * (p : ℝ) * lengthCap n / allowance n +
      ((↑(6 * radius n) : ℝ) + (↑(2 * radius n) : ℝ) * (lengthCap n + 1)) +
      (allowance n + 2 + (loadCap n : ℝ)) < n ^ (1 - 2 * η) / 8 := by
  let S := n ^ (1 - 4 * η)
  have hn₀ := zero_lt_one.trans_le hn
  have hA : 0 < allowance n := Real.rpow_pos_of_pos hn₀ _
  have hL : 0 ≤ lengthCap n := Real.rpow_nonneg hn₀.le _
  have hPL : 2 * (p : ℝ) * lengthCap n / allowance n ≤ 2 * S := by
    apply (div_le_iff₀ hA).mpr
    have he : n ^ (2 - 12 * η) * lengthCap n = S * allowance n := by
      dsimp only [lengthCap, S, allowance]
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; congr 1; ring
    calc
      _ ≤ 2 * n ^ (2 - 12 * η) * lengthCap n := by gcongr
      _ = _ := by rw [mul_assoc, he, mul_assoc]
  have hr : (radius n : ℝ) ≤ n ^ (1 - 7 * η) := Nat.floor_le (Real.rpow_nonneg hn₀.le _)
  have hrS : (radius n : ℝ) ≤ S := hr.trans
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num [η, pruneExponent]))
  have hrL : (radius n : ℝ) * lengthCap n ≤ S := calc
    _ ≤ n ^ (1 - 7 * η) * lengthCap n := mul_le_mul_of_nonneg_right hr hL
    _ = _ := power_product hn₀ (by ring)
  have hAS : allowance n ≤ S := Real.rpow_le_rpow_of_exponent_le hn (by norm_num [η, pruneExponent])
  have gap : 256 * S ≤ n ^ (1 - 2 * η) := absorb hn hlarge (by norm_num [η, pruneExponent])
  have hS : 0 < S := Real.rpow_pos_of_pos hn₀ _
  push_cast
  linarith only [hPL, hrS, hrL, degree_budget hn, hAS, gap, hS]

private lemma piece_bound {n : ℝ} (hn : 0 < n) {v D p : ℕ} (hv : (v : ℝ) ≤ n)
    (hD : (D : ℝ) ≤ n ^ (1 - 12 * η)) (hp : p ≤ v * D) : (p : ℝ) ≤ n ^ (2 - 12 * η) := calc
  _ ≤ (v : ℝ) * (D : ℝ) := by exact_mod_cast hp
  _ ≤ n * n ^ (1 - 12 * η) := by gcongr
  _ = n ^ (1 : ℝ) * n ^ (1 - 12 * η) := by rw [Real.rpow_one]
  _ = _ := power_product hn (by ring)

/-- The denominator `2 * R` in the scheduler pays for rounding the radius down. -/
private lemma batch_bound {n : ℝ} (hn : 1 ≤ n) {p : ℕ} (hp : (p : ℝ) ≤ n ^ (2 - 12 * η)) :
    ((p / (2 * radius n) : ℕ) : ℝ) ≤ allowance n := by
  have hn₀ := zero_lt_one.trans_le hn
  have hr : 1 ≤ (radius n : ℝ) := by exact_mod_cast (radius_pos hn : 1 ≤ radius n)
  have hd : n ^ (1 - 7 * η) ≤ ((2 * radius n : ℕ) : ℝ) := by
    push_cast
    linarith only [Nat.lt_floor_add_one (n ^ (1 - 7 * η)), hr]
  have hd₀ : 0 < ((2 * radius n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) (radius_pos hn)
  refine Nat.cast_div_le.trans <| (div_le_iff₀ hd₀).mpr ?_
  calc
    _ ≤ n ^ (2 - 12 * η) := hp
    _ = allowance n * n ^ (1 - 7 * η) := (power_product hn₀ (by ring)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hn₀.le _)

/-- There are `k ^ 2` ordered bins, each with at most `3 * D + 1` colors. -/
private lemma color_bound {n : ℝ} (hn : 1 ≤ n) {k D : ℕ} (hk : (k : ℝ) ≤ 2 * n ^ η)
    (hD : (D : ℝ) ≤ n ^ (1 - 12 * η)) :
    (k : ℝ) ^ 2 * (3 * (D : ℝ) + 1) ≤ 16 * n := by
  have hn₀ := zero_lt_one.trans_le hn
  have h₁ : 1 ≤ n ^ (1 - 12 * η) := Real.one_le_rpow hn (by norm_num [η, pruneExponent])
  have hc : 3 * (D : ℝ) + 1 ≤ 4 * n ^ (1 - 12 * η) := by linarith only [hD, h₁]
  calc
    _ ≤ (2 * n ^ η) ^ 2 * (4 * n ^ (1 - 12 * η)) := by gcongr
    _ = 16 * ((n ^ η * n ^ η) * n ^ (1 - 12 * η)) := by ring
    _ = 16 * n ^ (1 - 10 * η) := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power_le_self hn (by norm_num [η, pruneExponent])) (by norm_num)

end ThinProof

open ThinProof in
/-- A low-degree crossing graph can be absorbed using only edges internal to
`W`, at linear total cost and with bounded degree taken from the core. -/
theorem thin_statement.{u} : ThinStatement.{u} := by
  classical
  obtain ⟨N₀, hN₀⟩ := large_scale
  refine ⟨50, by norm_num, N₀, ?_⟩
  intro V _ N hN hv H F W hcore hcross hdeg
  let n : ℝ := N
  obtain ⟨hn, hlarge⟩ := hN₀ N hN
  change 1 ≤ n at hn
  change 256 ≤ n ^ η at hlarge
  have hn₀ := zero_lt_one.trans_le hn
  have hV : (Fintype.card V : ℝ) ≤ n := Nat.cast_le.mpr hv
  have hW : (W.card : ℝ) ≤ n := Nat.cast_le.mpr ((card_le_univ W).trans hv)
  obtain ⟨P, hP⟩ := exists_power_clusterPartition_on H W (η := η) hn₀ hW hcore

  have hw (x : V) : F.degree x ≤ loadCap n := by
    apply Nat.le_floor
    rw [show 1 - 12 * η = 1 - 72 * pruneExponent by dsimp only [η]; ring]
    exact hdeg x
  have hD : (F.maxDegree : ℝ) ≤ n ^ (1 - 12 * η) := calc
    _ ≤ (loadCap n : ℝ) := by exact_mod_cast F.maxDegree_le_of_forall_degree_le _ hw
    _ ≤ _ := Nat.floor_le (Real.rpow_nonneg hn₀.le _)
  let p := Fintype.card (Ears.Thin.Label F W)
  have hp : (p : ℝ) ≤ n ^ (2 - 12 * η) :=
    piece_bound hn₀ hV hD (Ears.Thin.card_le_card_mul_maxDegree F W)
  obtain ⟨T, hT⟩ := Ears.Thin.schedule F P (radius n) (radius_pos hn)

  -- A crossing edge cannot be internal to any cluster of the core.
  have hout : ∀ C ∈ P.parts, ∀ ⦃x y : V⦄, x ∈ C → y ∈ C → ¬ F.Adj x y := by
    intro C hC x y hx hy hxy
    exact (hcross hxy).elim (fun h => h.2 (P.subset hC hy)) (fun h => h.2 (P.subset hC hx))
  have hL (C : Finset V) (_ : C ∈ P.parts) :
      6 * (C.card : ℝ) / (n ^ (1 - 2 * η) / 4) + 2 ≤ lengthCap n :=
    length_bound hn hlarge (Nat.cast_le.mpr ((card_le_univ C).trans hv))
  have hload (z : V) : T.load z ≤ loadCap n :=
    (hT.load_le z).trans ((Ears.Thin.endpoint_le F W z).trans (hw z))
  have hδ : 0 < n ^ (1 - 2 * η) / 4 := by positivity
  have hA : 0 < allowance n := Real.rpow_pos_of_pos hn₀ _
  have hs := safe hn hlarge hp
  obtain ⟨J⟩ := T.exists_linkage hP hout hδ hL hA hT.labels_le hload hT.size_le hT.vertices_le
    hs (by linarith only [hs])

  refine ⟨J.K, J.le_core, J.support_subset, ?_,
    fits_mono (T.fits J.q J.isPath J.disjointF J.pairwise J.avoid J.separate) ?_⟩
  · intro x
    rw [← show 1 - 5 * η = 1 - 30 * pruneExponent by dsimp only [η]; ring]
    exact (J.degree_le x).trans ((degree_budget hn).trans (by linarith only [hA]))
  · have hsing : (Schedule.initialSingles (Ears.Thin.family F W).piece : ℝ) ≤ n :=
      Nat.cast_le.mpr ((Ears.Thin.initialSingles_le_card F W hcross).trans hv)
    have hcost : T.count + T.singles ≤ Schedule.initialSingles (Ears.Thin.family F W).piece +
        3 * (P.parts.card ^ 2 * (3 * F.maxDegree + 1)) + p / (2 * radius n) := by
      simpa only [sum_const, card_univ, Ears.card_bin, nsmul_eq_mul, Nat.cast_id] using hT.cost_le_uniform
    have hquot := (batch_bound hn hp).trans (power_le_self hn (by norm_num [η, pruneExponent]))
    calc
      (T.count : ℝ) + T.singles ≤ (Schedule.initialSingles (Ears.Thin.family F W).piece : ℝ) +
          3 * ((P.parts.card : ℝ) ^ 2 * (3 * (F.maxDegree : ℝ) + 1)) +
          ((p / (2 * radius n) : ℕ) : ℝ) := by exact_mod_cast hcost
      _ ≤ 50 * n := by linarith only [hsing, color_bound hn hP.card_le hD, hquot]

end EG184
