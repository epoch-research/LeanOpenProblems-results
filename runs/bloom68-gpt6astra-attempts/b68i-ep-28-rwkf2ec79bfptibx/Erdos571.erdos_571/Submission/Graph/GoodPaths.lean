import Submission.Graph.GoodPathsCleaning
import Submission.Graph.GoodPathsThresholds

/-!
# Conditional rich-pair forcing implies clean-path forcing

The only graph-structural premise of the exported theorem is the stable
`RichForcing` contract. No assembly assertion for a particular target graph is
assumed elsewhere in this module.

We use generous constants to work entirely with integer-scaled counts. Put
`q = 2^(k+2)`, `c = (k+1)(k+3)K^(k+2)`, and `L = 4qc+2`. The greedy path lower
bound gives `n*d^(k+2) ≤ q * #allPaths`; the discarded family satisfies
`2q * #discarded ≤ n*d^(k+2)`. Hence the reservoir has density at least `1/(2q)`.
-/

namespace Erdos571Proof
namespace GoodPaths

open Finset
open scoped Classical

/-- Coarse union-bound coefficient, independent of the host graph. -/
def lossCoefficient (k K : ℕ) : ℕ := (k + 1) * (k + 3) * K ^ (k + 2)

/-- Initial path threshold; later thresholds depend on rich-forcing witnesses. -/
def initialThreshold (k K : ℕ) : ℕ := 4 * 2 ^ (k + 2) * lossCoefficient k K + 2

theorem initialThreshold_ge_two (k K : ℕ) : 2 ≤ initialThreshold k K := by
  unfold initialThreshold
  omega

/-- The final counting step, before passing from natural to real counts. -/
theorem reservoir_card_scaled {n k K d : ℕ} {f : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hK : 1 ≤ K) (hd : 2 * (k + 2) ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K * d)
    (hbad : ∀ j, 2 ≤ j → j ≤ k →
      initialThreshold k K * (badPaths (G := G) f j).card ≤ 2 * n * (K * d) ^ j) :
    n * d ^ (k + 2) ≤ (2 * 2 ^ (k + 2)) * (reservoir (G := G) f k).card := by
  classical
  let q := 2 ^ (k + 2)
  let c := lossCoefficient k K
  let D := discarded (G := G) f k
  let P := reservoir (G := G) f k
  let T := Fintype.card (Path G (k + 2))
  have hc : 0 < c := by dsimp [c, lossCoefficient]; positivity
  have hpart : P.card + D.card = T := by
    have hs : D ⊆ (univ : Finset (Path G (k + 2))) := subset_univ _
    have he : P.card = T - D.card := by
      change (univ \ D).card = T - D.card
      rw [card_sdiff_of_subset hs, card_univ]
    have hle : D.card ≤ T := card_le_card hs
    omega
  have hbase : d ≤ 2 * (d - (k + 2)) := by omega
  have hpow : d ^ (k + 2) ≤ q * (d - (k + 2)) ^ (k + 2) := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hbase (k + 2)
  have hlower : n * d ^ (k + 2) ≤ q * T := by
    calc
      _ ≤ n * (q * (d - (k + 2)) ^ (k + 2)) := Nat.mul_le_mul_left _ hpow
      _ = q * (n * (d - (k + 2)) ^ (k + 2)) := by ring
      _ ≤ q * T := Nat.mul_le_mul_left _ (by
        simpa only [Fintype.card_fin] using mul_pow_sub_le_card_paths G hmin (k + 2))
  have hloss : initialThreshold k K * D.card ≤ 2 * c * (n * d ^ (k + 2)) := by
    have hh := card_discarded_scaled_le (f := f) (k := k) hmax (by
      intro j hj hjk
      simpa only [Fintype.card_fin] using hbad j hj hjk)
    convert hh using 1
    dsimp [c, lossCoefficient]
    simp only [Fintype.card_fin, mul_pow]
    ring
  have hbudget : (2 * c) * (2 * q * D.card) ≤ (2 * c) * (n * d ^ (k + 2)) := by
    calc
      _ = (4 * q * c) * D.card := by ring
      _ ≤ initialThreshold k K * D.card := Nat.mul_le_mul_right _ (by
        change 4 * q * c ≤ 4 * q * c + 2
        omega)
      _ ≤ _ := hloss
  have hdiscard : 2 * q * D.card ≤ n * d ^ (k + 2) :=
    Nat.le_of_mul_le_mul_left hbudget (by positivity)
  rw [← hpart] at hlower
  change n * d ^ (k + 2) ≤ 2 * q * P.card
  nlinarith

/-- Constants for a single almost-regularity ratio. This is also useful when
the rich-forcing theorem is supplied one ratio at a time. -/
theorem clean_constants_of_richForcing {U : Type*} (H : SimpleGraph U) {k K : ℕ}
    (hk : 2 ≤ k) (hK : 1 ≤ K) (hRich : RichForcing H k K) :
    ∃ (M d₀ : ℕ) (ε : ℝ), 1 ≤ M ∧ 1 ≤ d₀ ∧ 0 < ε ∧
      ∀ n d : ℕ, d₀ ≤ d → ∀ G : SimpleGraph (Fin n), ∀ _ : DecidableRel G.Adj,
        (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K * d) →
        H.Free G → HasCleanPaths G k d ε M := by
  classical
  let L := initialThreshold k K
  let f := threshold H k K hRich L
  let d₀ := degreeThreshold H k K hRich L
  let ε : ℝ := 1 / (2 * (2 : ℝ) ^ (k + 2))
  have hL : 2 ≤ L := initialThreshold_ge_two k K
  have hmono : Monotone f := threshold_monotone H k K hRich L
  have hf1 : f 1 = L := threshold_one H k K hRich L
  have hfpos : ∀ j, 2 ≤ f j := fun j => hL.trans (le_threshold H k K hRich L j)
  refine ⟨f k, d₀, ε, ?_, degreeThreshold_pos H k K hRich L, ?_, ?_⟩
  · have hle := hmono (by omega : 1 ≤ k)
    rw [hf1] at hle
    omega
  · dsimp [ε]
    positivity
  intro n d hd G inst hmin hmax hfree
  letI := inst
  have hdpos : 1 ≤ d := (degreeThreshold_pos H k K hRich L).trans hd
  have hbad : ∀ j, 2 ≤ j → j ≤ k →
      L * (badPaths (G := G) f j).card ≤ 2 * n * (K * d) ^ j := by
    intro j hj hjk
    obtain ⟨hM, hforce⟩ := threshold_forces H k K hRich hL hj hjk
    have hproper : ∀ a, 1 ≤ a → a < j → f a ≤ f (j - 1) := by
      intro a ha haj
      exact hmono (by omega)
    have hthreshold : stageM H k K hRich L j * (j - 1) ^ 2 * f (j - 1) ^ 2 < f j :=
      threshold_gt_budget H k K hRich L hj
    have hA : f (j - 1) ^ 2 * stageA H k K hRich L j ≤ d :=
      (degreeThreshold_stage H k K hRich L hjk).trans hd
    have hsecond : ∀ v : Fin n,
        f (j - 1) * (badAt (G := G) f (by omega : 1 ≤ j) v).card ≤ 2 * (K * d) ^ j := by
      intro v
      apply card_badAt_scaled_le H G hj hK hdpos (hfpos (j - 1)) hproper hthreshold hA
        hmin hmax hfree
      exact hforce n d hdpos G inst hmax
    have hb := card_badPaths_scaled_le (G := G) (by omega : 1 ≤ j)
      (le_threshold H k K hRich L (j - 1)) hsecond
    simpa only [Fintype.card_fin, Nat.mul_left_comm, Nat.mul_assoc] using hb
  have hcount : n * d ^ (k + 2) ≤ (2 * 2 ^ (k + 2)) * (reservoir (G := G) f k).card :=
    reservoir_card_scaled G hK ((degreeThreshold_length H k K hRich L).trans hd)
      hmin hmax hbad
  refine ⟨reservoir f k, ?_, reservoir_shortBounded (by omega : 1 ≤ f 1) hmono k⟩
  have hreal : (n : ℝ) * (d : ℝ) ^ (k + 2) ≤
      (2 * (2 : ℝ) ^ (k + 2)) * ((reservoir (G := G) f k).card : ℝ) := by
    exact_mod_cast hcount
  simp only [Fintype.card_fin]
  change ε * (n : ℝ) * (d : ℝ) ^ (k + 2) ≤ ((reservoir (G := G) f k).card : ℝ)
  calc
    _ = ((n : ℝ) * (d : ℝ) ^ (k + 2)) / (2 * (2 : ℝ) ^ (k + 2)) := by dsimp [ε]; ring
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (k + 2))).mpr (by
      simpa only [mul_comm] using hreal)

end GoodPaths

/-- **Conditional cleaning theorem.** Rich-pair forcing at every degree ratio
implies the self-contained clean-reservoir contract. There are no additional
combinatorial premises. -/
theorem cleanForcing_of_richForcing {U : Type*} (H : SimpleGraph U) {k : ℕ}
    (hk : 2 ≤ k) (hRich : ∀ K : ℕ, 1 ≤ K → RichForcing H k K) :
    CleanForcing H k := by
  intro K hK
  exact GoodPaths.clean_constants_of_richForcing H hk hK (hRich K hK)

end Erdos571Proof
