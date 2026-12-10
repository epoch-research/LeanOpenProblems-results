import Submission.Statements
import Submission.Clusters
import Submission.Recurrence
import Submission.Dense01
import Submission.Dense02

/-! # Linear partition cost at high minimum degree

Reserve edges inside a partition into large cut-dense clusters, then pack the graph
outside the reserve. In the residual graph the high-degree vertices and one portal
per cluster fit on a small enough support to apply the coarse cost bound.
-/

namespace EG
open Filter Finset

/-- The dense estimate from the bulk collapse and the four global estimates. -/
theorem dense_of_tools (bulk : BulkLemma) (approx : ApproxClaim) (reserve : ReserveClaim)
    (sparse : SparseClaim) (rough : RoughClaim) : DenseClaim := by
  classical
  obtain ⟨Ka, happrox⟩ := approx
  obtain ⟨Ks, hsparse⟩ := sparse
  obtain ⟨Kr, hrough⟩ := rough
  let R := max Kr 0
  let K := Ka + R * (4 : ℝ) ^ (1.005 : ℝ) + 10 + Ks
  have large : ∀ᶠ n : ℕ in atTop, ∀ (S : Vert) (E : Edges), S.card = n → On S E →
      CoreDegree E S ((n : ℝ) ^ (0.999 : ℝ)) → (cost E : ℝ) ≤ K * n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), reserve, happrox, DenseAux.eventually_budget]
      with n hn getReserve getApprox budget S E hs hOn hdeg
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 := zero_lt_one.trans_le hn1
    let c := (n : ℝ) ^ (-0.001 : ℝ)
    have cn : c * S.card = (n : ℝ) ^ (0.999 : ℝ) := calc
      _ = c * (n : ℝ) ^ (1 : ℝ) := by rw [hs, Real.rpow_one]
      _ = _ := by dsimp only [c]; rw [← Real.rpow_add hn0]; norm_num
    -- Reserve on the whole partition, before packing anything else.
    obtain ⟨P, hpair, hcover, hparts, hq⟩ := clusters_half (Real.rpow_pos_of_pos hn0 (-0.001))
      (fun v hv => cn.le.trans (hdeg v hv)) (card_pos.mp (by omega : 0 < S.card))
    have parts (A : Vert) (hA : A ∈ P) : (n : ℝ) ^ (0.999 : ℝ) / 2 ≤ A.card ∧ CutDense E A (c / 2) :=
      ⟨by simpa only [← cn] using (hparts A hA).1.le, (hparts A hA).2⟩
    have sub (A : Vert) (hA : A ∈ P) : A ⊆ S := by
      rw [← hcover]; exact subset_biUnion_of_mem id hA
    have mass : (∑ A ∈ P, A.card) = n := calc
      _ = (P.biUnion id).card := (card_biUnion hpair).symm
      _ = n := by rw [hcover, hs]
    obtain ⟨J, hJ, hsp, hden⟩ := getReserve S E P hs hOn hpair hcover parts
    have off : On S (E \ J) := fun e he => hOn e (mem_sdiff.mp he).1
    obtain ⟨F, hF, hm, hpacked⟩ := getApprox S (E \ J) hs off
    have onF : On S F := fun e he => off e (hF he)
    obtain ⟨H, hHS, hH, low⟩ := DenseAux.high_vertices hn onF hm
    let D := ⌊(n : ℝ) ^ (0.96 : ℝ)⌋₊
    let B := ⌊(n : ℝ) ^ (0.97 : ℝ)⌋₊
    let a := (n : ℝ) ^ (-0.005 : ℝ)
    have sep : Disjoint F J := (sdiff_disjoint : Disjoint (E \ J) J).mono_left hF
    obtain ⟨W, Q, U, onQ, _, hW, used, _, fee⟩ := bulk S H P F J D B a onF hpair (by
      intro A hA
      have hAS := sub A hA
      refine ⟨hAS, budget A H (parts A hA).1 ((card_le_card hAS).trans hs.le) hH,
        hden A hA, sep.mono_right (filter_subset ..), ?_⟩
      intro x hx
      exact low x (mem_sdiff.mpr ⟨hAS (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩))
    rw [mass] at fee
    have charged : (cost (F ∪ U) : ℝ) ≤ (cost Q : ℝ) + 10 * n := by exact_mod_cast fee
    -- The surviving support costs only linearly even at the rough exponent.
    have hq' : (P.card : ℝ) ≤ 2 * (n : ℝ) ^ (0.99 : ℝ) := calc
      _ ≤ 2 / c := hq
      _ = 2 * (n : ℝ) ^ (0.001 : ℝ) := by dsimp only [c]; rw [Real.rpow_neg hn0.le, div_inv_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
    have small : (W.card : ℝ) ≤ 4 * (n : ℝ) ^ (0.99 : ℝ) := by
      have h : (W.card : ℝ) ≤ H.card + (P.card : ℝ) := by
        exact_mod_cast DenseAux.quotient_order_le hHS hcover hW
      linarith only [h, hH, hq']
    have quotient : (cost Q : ℝ) ≤ R * ((4 : ℝ) ^ (1.005 : ℝ) * n) :=
      (hrough W Q onQ).trans (mul_le_mul (le_max_left ..) (DenseAux.rough_scale hn small)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right ..))
    -- The unused reserve inherits the hereditary edge bound.
    have hU : U ⊆ J := used.trans (biUnion_subset.mpr fun _ _ => filter_subset ..)
    have rest := hsparse S (J \ U) (fun e he => hOn e (hJ (mem_sdiff.mp he).1)) (by
      intro A hA
      have hsub : inside (J \ U) A ⊆ inside J A := filter_subset_filter _ sdiff_subset
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hsp A hA))
    rw [hs] at rest
    have total : (cost E : ℝ) ≤ cost ((E \ J) \ F) + (cost (F ∪ U) : ℝ) + cost (J \ U) := by
      exact_mod_cast DenseAux.cost_split hJ hF hU
    dsimp only [K]
    linarith only [total, hpacked, charged, quotient, rest]
  obtain ⟨N, hN⟩ := eventually_atTop.mp large
  refine ⟨max (N : ℝ) K, fun S E hOn hdeg => ?_⟩
  by_cases hn : N ≤ S.card
  · exact (hN _ hn S E rfl hOn hdeg).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))
  · have hsmall : (S.card : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hn))
    calc
      (cost E : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast cost_le_order_sq hOn
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (hsmall.trans (le_max_left ..)) (Nat.cast_nonneg _)

end EG
