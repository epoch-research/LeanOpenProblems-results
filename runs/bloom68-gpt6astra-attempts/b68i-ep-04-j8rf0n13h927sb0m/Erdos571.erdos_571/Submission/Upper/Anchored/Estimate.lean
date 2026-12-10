import Submission.Upper.Anchored.Auxiliary
import Submission.Upper.Regularization

/-! # Fixed constants and the almost-regular degree estimate -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Erdos571Proof.Anchored
open Paths

variable {V W : Type*} [Fintype V] [Fintype W] {J : SimpleGraph V}
    {c : J.Coloring (Fin 2)} {G : SimpleGraph W}

/-- All thresholds are fixed in terms of the pattern, length and degree ratio,
never in terms of the order or degree of the host. -/
noncomputable def seed (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m K : ℕ) : ℕ :=
  patternSize J c m + Fintype.card (OrientedEdge J c) * m +
    m * (treeSize (branching J c m) m + clusterSize J c m + 2) +
    2 ^ (m + 3) * badConstant m (m + 2) * K ^ (m + 2) + 2

noncomputable def pathThreshold (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m K : ℕ) : ℕ → ℕ :=
  threshold (seed J c m K) (thresholdExponent J c m)

noncomputable def degreeCutoff (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m K : ℕ) : ℕ :=
  localCutoff J c m (seed J c m K) + 2 * (m + 2)

theorem seed_spec (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m K : ℕ) :
    0 < seed J c m K ∧
    patternSize J c m + Fintype.card (OrientedEdge J c) * m < seed J c m K ∧
    m * (treeSize (branching J c m) m + clusterSize J c m + 2) < (seed J c m K) ^ 2 ∧
    2 ^ (m + 3) * badConstant m (m + 2) * K ^ (m + 2) ≤ seed J c m K := by
  have hpos : 0 < seed J c m K := by unfold seed; omega
  have htree : m * (treeSize (branching J c m) m + clusterSize J c m + 2) < seed J c m K := by
    unfold seed; omega
  refine ⟨hpos, by unfold seed; omega, ?_, by unfold seed; omega⟩
  apply htree.trans_le
  simpa only [pow_one] using Nat.pow_le_pow_right hpos (by decide : 1 ≤ 2)

theorem pathThreshold_pos (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m K k : ℕ) :
    1 ≤ pathThreshold J c m K k := threshold_pos (seed_spec J c m K).1

theorem packingLoss_pos {f : ℕ → ℕ} {m : ℕ} (hf : 1 ≤ f m) : 0 < packingLoss f m := by
  unfold packingLoss
  omega

noncomputable def countConstant (J : SimpleGraph V) (c : J.Coloring (Fin 2))
    (m K : ℕ) (x A : ℝ) : ℝ :=
  (8 : ℝ) ^ (m + 3) * packingLoss (pathThreshold J c m K) m * A *
    (2 * (K : ℝ)) ^ (1 + x)

theorem countConstant_pos {m K : ℕ} (hK : 1 ≤ K) {x A : ℝ} (hA : 0 < A) :
    0 < countConstant J c m K x A := by
  have hp : 0 < packingLoss (pathThreshold J c m K) m := packingLoss_pos (pathThreshold_pos J c m K m)
  unfold countConstant
  positivity

variable [DecidableRel G.Adj]

/-- Combining clean paths, the four-role partition and all anchor fibres gives
exactly the counting inequality with degree exponent `m+2` versus `1+x`. -/
theorem almost_regular_count {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) (hconn : J.Connected)
    (hd : degreeCutoff J c m K ≤ G.minDegree)
    (hreg : G.maxDegree ≤ K * G.minDegree) (hfree : (Bm J c m).Free G)
    {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A)
    (hupper : ∀ n : ℕ, (extremalNumber n J : ℝ) ≤ A * (n : ℝ) ^ (1 + x)) :
    (Fintype.card W : ℝ) * (G.minDegree : ℝ) ^ (m + 2) ≤
      countConstant J c m K x A * (Fintype.card W : ℝ) ^ 2 * (G.minDegree : ℝ) ^ (1 + x) := by
  obtain ⟨hL, hLlift, hLtree, hLclean⟩ := seed_spec J c m K
  have hdlocal : localCutoff J c m (seed J c m K) ≤ G.minDegree := by
    unfold degreeCutoff at hd; omega
  have hdlarge : 2 * (m + 2) ≤ G.minDegree := by unfold degreeCutoff at hd; omega
  have hclean := clean_count hK hL hLlift hLtree hLclean hdlocal hdlarge hreg hfree
  let f := pathThreshold J c m K
  let C := cleanPaths (G := G) f m (m + 2)
  obtain ⟨φ, hφ⟩ := paths_role_coloring C
  let P := C.filter (Retained φ m)
  have hcountNat : Fintype.card W * G.minDegree ^ (m + 2) ≤ 8 ^ (m + 3) * P.card := by
    have hh := hclean.trans (Nat.mul_le_mul_left (2 ^ (m + 3)) hφ)
    have heq : 2 ^ (m + 3) * (4 ^ (m + 3) * P.card) = 8 ^ (m + 3) * P.card := by
      rw [← Nat.mul_assoc, ← mul_pow]; norm_num
    exact hh.trans_eq heq
  have hf (k : ℕ) : 1 ≤ f k := pathThreshold_pos J c m K k
  have hmono : Monotone f := threshold_mono _ _
  have hPclean (p : Path G (m + 2)) (hp : p ∈ P) : Clean f m p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hProle (p : Path G (m + 2)) (hp : p ∈ P) : Retained φ m p := (Finset.mem_filter.mp hp).2
  have hretained := retained_count hm hconn f hf hmono φ P hPclean hProle
    G.degree_le_maxDegree hfree hx hA hupper
  have hmax : 2 * (G.maxDegree : ℝ) ≤ (2 * (K : ℝ)) * G.minDegree := by
    have hh : (G.maxDegree : ℝ) ≤ (K : ℝ) * G.minDegree := by exact_mod_cast hreg
    linarith
  have hrpow : (2 * (G.maxDegree : ℝ)) ^ (1 + x) ≤
      (2 * (K : ℝ)) ^ (1 + x) * (G.minDegree : ℝ) ^ (1 + x) := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * (K : ℝ)) (Nat.cast_nonneg G.minDegree)]
    exact Real.rpow_le_rpow (by positivity) hmax (by linarith)
  calc
    (Fintype.card W : ℝ) * (G.minDegree : ℝ) ^ (m + 2) ≤ (8 : ℝ) ^ (m + 3) * P.card := by
      exact_mod_cast hcountNat
    _ ≤ (8 : ℝ) ^ (m + 3) * ((Fintype.card W : ℝ) ^ 2 *
        ((packingLoss f m : ℝ) * A * (2 * (G.maxDegree : ℝ)) ^ (1 + x))) :=
      mul_le_mul_of_nonneg_left hretained (by positivity)
    _ ≤ (8 : ℝ) ^ (m + 3) * ((Fintype.card W : ℝ) ^ 2 *
        ((packingLoss f m : ℝ) * A * ((2 * (K : ℝ)) ^ (1 + x) * (G.minDegree : ℝ) ^ (1 + x)))) := by
      gcongr
    _ = _ := by dsimp [countConstant, f]; ring

/-- A deliberately coarse degree-sum bound, also valid for the empty host. -/
theorem edge_count_le_card_maxDegree : G.edgeFinset.card ≤ Fintype.card W * G.maxDegree := by
  have hh : 2 * G.edgeFinset.card ≤ Fintype.card W * G.maxDegree := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      ∑ v : W, G.degree v ≤ ∑ _v : W, G.maxDegree := Finset.sum_le_sum fun v _ => G.degree_le_maxDegree v
      _ = _ := by simp
  omega

end Erdos571Proof.Anchored
