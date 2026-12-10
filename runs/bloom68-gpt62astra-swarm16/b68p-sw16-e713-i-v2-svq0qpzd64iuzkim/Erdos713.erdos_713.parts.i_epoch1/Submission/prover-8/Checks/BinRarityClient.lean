import Submission.StarWire.BinRarity

/-! Independent calls, using the same filtered univ that is passed to the
seven-matching selector. These tests do not inspect or choose any degree bin. -/
noncomputable section
open Finset Filter Erdos713.BinUse Erdos713.BinRarity Erdos713.WireConflict
open scoped Classical
namespace BinRarityClient

variable {M X Y L : Type*} [Fintype M] [Fintype X] [Fintype Y]

/-- Even with caller-supplied equality decisions, a strict ambient finset count
follows directly from the two original load estimates. -/
theorem filtered_lt [DecidableEq X] [DecidableEq Y] [DecidableEq L]
    {p k u K n : ℕ} {δ r : ℝ} (w : Window p (k+1) (u+K) n δ r) (B : Bip X Y M)
    (vx : X → Finset L) (vy : Y → Finset L) (foot : M → Finset L)
    (hk : 0 < k) (hM : 0 < Fintype.card M) (hpoly : Fintype.card M ≤ n^p)
    (hstates : Fintype.card X + Fintype.card Y ≤ n^6)
    (hu : ∀ m, (B.own vx vy foot m).card ≤ u)
    (hfL : ∀ m, Disjoint (foot m) (vx (B.left m))) (hfR : ∀ m, Disjoint (foot m) (vy (B.right m)))
    (hX : SmallLoads univ B.left (fun m a => a ∈ vy (B.right m) ∪ foot m) δ r)
    (hY : SmallLoads univ B.right (fun m a => a ∈ vx (B.left m) ∪ foot m) δ r) :
    ((univ.filter fun m => ¬B.Robust vx vy foot (Net.period k - 1) K m).card : ℝ) <
      δ * Fintype.card M := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
    bad_card_lt w B vx vy foot hk hpoly hstates hu hfL hfR hX hY hM

/-- Optional client for `StarAtom.exists_seven_good`: `4 * ∑ #Bad_i ≤ #M`
at density `1/64` on each of the actual families, also for an empty `M`. -/
theorem seven {p u n : ℕ} {r : ℝ} (k K : Fin 7 → ℕ)
    (w : ∀ i, Window p (k i+1) (u+K i) n (1/64) r) (B : Bip X Y M)
    (vx : X → Finset L) (vy : Y → Finset L) (foot : M → Finset L)
    (hk : ∀ i, 0 < k i) (hpoly : Fintype.card M ≤ n^p)
    (hstates : Fintype.card X + Fintype.card Y ≤ n^6)
    (hu : ∀ m, (B.own vx vy foot m).card ≤ u)
    (hfL : ∀ m, Disjoint (foot m) (vx (B.left m))) (hfR : ∀ m, Disjoint (foot m) (vy (B.right m)))
    (hX : SmallLoads univ B.left (fun m a => a ∈ vy (B.right m) ∪ foot m) (1/64) r)
    (hY : SmallLoads univ B.right (fun m a => a ∈ vx (B.left m) ∪ foot m) (1/64) r) :
    4 * ∑ i, (univ.filter fun m => ¬B.Robust vx vy foot (Net.period (k i) - 1) (K i) m).card ≤
      Fintype.card M := by
  let bad i := univ.filter fun m => ¬B.Robust vx vy foot (Net.period (k i) - 1) (K i) m
  change 4 * ∑ i, (bad i).card ≤ _
  have hi (i : Fin 7) : ((bad i).card : ℝ) ≤ 1/64 * Fintype.card M := by
    simpa only [bad, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      bad_card_le (w i) B vx vy foot (hk i) hpoly hstates hu hfL hfR hX hY
  have h := sum_le_sum (s := univ) fun i _ => hi i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have : 4 * (∑ i, ((bad i).card : ℝ)) ≤ Fintype.card M := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card M)]
  exact_mod_cast this

/-- The same rate supplies a window for every one of seven fixed lengths. -/
theorem windows (p u : ℕ) (k K : Fin 7 → ℕ) (hk : ∀ i, 1000 ≤ k i+1) :
    ∀ᶠ n : ℕ in atTop, ∀ i, Window p (k i+1) (u+K i) n (1/64) ((n : ℝ)^(-(0.01 : ℝ))) :=
  (Filter.eventually_all).2 fun i => eventually_window_one p (u+K i) (hk i) (by norm_num) le_rfl

#print axioms Erdos713.BinRarity.exists_robust_mem
#print axioms Erdos713.BinRarity.bad_card_lt
#print axioms Erdos713.BinRarity.bad_card_le
#print axioms filtered_lt
#print axioms seven
#print axioms windows
end BinRarityClient
