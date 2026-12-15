import Submission.FlagMoments

/-!
# Quantitative `C₅`-Blowup Stability for Erdős Problem 23

This module establishes the explicit perturbative cut bound `minMonoWeight G w ≤ 1 / 25`
for all triangle-free weighted graphs `(G, w)` near balanced `C₅`-blowups:

1. **1-vertex optimal `C₅`-partitions (`c5LocalOpt`)**:
   - Any `5`-coloring `f : V → ZMod 5` satisfying 1-vertex optimality for `c5BadWeight G w f`
     in a triangle-free graph satisfies uniform bad-degree bounds `d_r(x)^2 ≤ c5MissWeight G w f`
     for all non-good colors `r ∈ {f x, f x + 2, f x + 3}` whenever `0 < w x`.
   - When every part weight satisfies `|a_i - 1 / 5| ≤ 1 / 80` and `c5MissWeight G w f ≤ 1 / 200000`,
     the superlinear bad-vs-missing bound `c5BadWeight ≤ (200 / 3) * c5MissWeight ^ (3 / 2)`
     combined with the 5 unsplit `C₅` cuts `c5Cut f k` proves `minMonoWeight G w ≤ 1 / 25`.
2. **From 5-cycle defect to `c5LocalOpt`**:
   - Any 5-cycle `u : ZMod 5 → V` whose 7-vertex quadratic `C₅`-defect `c5CycleDefect G w u`
     is at most `1 / 20000000` induces a constrained `c5BadWeight`-minimizer that is globally
     `c5LocalOpt` and satisfies the part-weight and missing-edge hypotheses above.
3. **8-vertex uncolored moment trigger (`minMonoWeight_le_of_c5Trigger_pos`)**:
   - Whenever the exact `N = 8` i.i.d. tuple expectation `c5TriggerExpect G w` is strictly positive,
     pigeonhole produces such a 5-cycle `u`, yielding `minMonoWeight G w ≤ 1 / 25` unconditionally
     (even on blowups!).
-/

open SimpleGraph BigOperators

namespace Erdos23

section NearC5Coloring

/-- Two colors in `ZMod 5` form a good `C₅`-edge when they differ by `±1`. -/
def c5IsGood (a b : ZMod 5) : Prop :=
  a + 1 = b ∨ b + 1 = a

instance instDecidableRelC5IsGood : DecidableRel c5IsGood :=
  fun a b => inferInstanceAs (Decidable (a + 1 = b ∨ b + 1 = a))

lemma c5IsGood_symm {a b : ZMod 5} (h : c5IsGood a b) : c5IsGood b a :=
  h.symm

/-- Weight of color class `i : ZMod 5` under `f : V → ZMod 5`. -/
def c5PartWeight {V : Type*} [Fintype V] (w : V → ℝ) (f : V → ZMod 5) (i : ZMod 5) : ℝ :=
  ∑ v : V, if f v = i then w v else 0

open Classical in
/-- Weighted degree of `x` into color class `i : ZMod 5`. -/
noncomputable def c5DirDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (f : V → ZMod 5) (i : ZMod 5) (x : V) : ℝ :=
  ∑ y : V, if G.Adj x y ∧ f y = i then w y else 0

open Classical in
/-- Total weight of bad edges (`¬ c5IsGood (f u) (f v)`). -/
noncomputable def c5BadWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (f : V → ZMod 5) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then w u * w v else 0

open Classical in
/-- Multiplicity-weighted bad-edge sum across the 5 cuts `c5Cut f k` (`5` on internal, `3` on chords). -/
noncomputable def c5BadWeight52 {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (f : V → ZMod 5) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
      (if f u = f v then (5 : ℝ) else 3) * (w u * w v)
    else 0

open Classical in
/-- Missing edge weight between consecutive classes `i` and `i + 1`. -/
noncomputable def c5MissPair {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (f : V → ZMod 5) (i : ZMod 5) : ℝ :=
  ∑ u : V, ∑ v : V, if f u = i ∧ f v = i + 1 ∧ ¬ G.Adj u v then w u * w v else 0

open Classical in
/-- Total missing consecutive edge weight across all `i : ZMod 5`. -/
noncomputable def c5MissWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (f : V → ZMod 5) : ℝ :=
  ∑ i : ZMod 5, c5MissPair G w f i

/-- 1-vertex local optimality for `c5BadWeight`. -/
def c5LocalOpt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (f : V → ZMod 5) : Prop :=
  ∀ (x : V) (r : ZMod 5), c5BadWeight G w f ≤ c5BadWeight G w (Function.update f x r)

/-- Unsplit `C₅` boolean cut making `{k, k + 1}` the unique monochromatic good pair. -/
def c5Cut {V : Type*} (f : V → ZMod 5) (k : ZMod 5) (v : V) : Bool :=
  decide (f v = k + 2 ∨ f v = k + 4)

private lemma sum_zmod5_eq (g : ZMod 5 → ℝ) :
    (∑ i : ZMod 5, g i) = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma c5PartWeight_nonneg {V : Type*} [Fintype V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (f : V → ZMod 5) (i : ZMod 5) : 0 ≤ c5PartWeight w f i :=
  Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hw v; exact le_rfl]

lemma sum_c5PartWeight {V : Type*} [Fintype V] (w : V → ℝ) (f : V → ZMod 5) :
    (∑ i : ZMod 5, c5PartWeight w f i) = ∑ v : V, w v := by
  unfold c5PartWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

lemma c5DirDeg_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (f : V → ZMod 5) (i : ZMod 5) (x : V) :
    0 ≤ c5DirDeg G w f i x := by
  classical
  exact Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hw y; exact le_rfl]

lemma sum_c5DirDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (f : V → ZMod 5) (x : V) :
    (∑ i : ZMod 5, c5DirDeg G w f i x) = weightedDeg G w x := by
  classical
  unfold c5DirDeg weightedDeg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp [h]
  · simp [h]

lemma c5MissPair_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (f : V → ZMod 5) (i : ZMod 5) :
    0 ≤ c5MissPair G w f i := by
  classical
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs <;> [exact mul_nonneg (hw u) (hw v); exact le_rfl]

lemma c5MissWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (f : V → ZMod 5) :
    0 ≤ c5MissWeight G w f :=
  Finset.sum_nonneg fun i _ => c5MissPair_nonneg G hw f i

lemma c5BadWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (f : V → ZMod 5) :
    0 ≤ c5BadWeight G w f := by
  classical
  unfold c5BadWeight
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs <;> [exact mul_nonneg (hw u) (hw v); exact le_rfl]

private lemma zmod5_good_iff (r c : ZMod 5) :
    c5IsGood r c ↔ (c = r - 1 ∨ c = r + 1) := by
  revert r c; decide

private lemma zmod5_sub_one_ne_add_one (r : ZMod 5) : r - 1 ≠ r + 1 := by
  revert r; decide

private lemma zmod5_only_mono (k a b : ZMod 5) :
    c5IsGood a b →
    (decide (a = k + 2 ∨ a = k + 4) = decide (b = k + 2 ∨ b = k + 4)) →
    (a = k ∧ b = k + 1) ∨ (a = k + 1 ∧ b = k) := by
  revert k a b; decide

private lemma zmod5_ne_add_one (k : ZMod 5) : k ≠ k + 1 := by
  revert k; decide

/-- Upper bound on `monoWeight G w (c5Cut f k)` in terms of part weights, missing edges, and bad edges. -/
lemma monoWeight_c5Cut_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (f : V → ZMod 5) (k : ZMod 5) :
    monoWeight G w (c5Cut f k) ≤
      c5PartWeight w f k * c5PartWeight w f (k + 1) - c5MissPair G w f k + c5BadWeight G w f := by
  classical
  unfold monoWeight c5BadWeight c5Cut
  have hpoint : ∀ u v : V,
      (if G.Adj u v ∧ decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
        then w u * w v else 0) ≤
      (if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) +
      (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then w u * w v else 0) := by
    intro u v
    have hnn : 0 ≤ w u * w v := mul_nonneg (hw u) (hw v)
    by_cases hadj : G.Adj u v
    · by_cases hgood : c5IsGood (f u) (f v)
      · by_cases hmono : decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
        · have hpair := zmod5_only_mono k (f u) (f v) hgood hmono
          rw [if_pos ⟨hadj, hmono⟩, if_pos ⟨hadj, hpair⟩, if_neg (fun h => h.2 hgood), add_zero]
        · rw [if_neg (fun h => hmono h.2)]
          exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
      · have h1_nn : 0 ≤ (if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) := by
          split_ifs <;> linarith
        have hl_le : (if G.Adj u v ∧ decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4) then w u * w v else 0) ≤ w u * w v := by
          split_ifs <;> linarith
        have h3_eq : (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then w u * w v else 0) = w u * w v :=
          if_pos ⟨hadj, hgood⟩
        linarith
    · simp [hadj]
  have hsum_le :
      (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          then w u * w v else 0) ≤
      (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) +
      (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then w u * w v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v
  have hgood_eq :
      (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) =
      2 * (c5PartWeight w f k * c5PartWeight w f (k + 1) - c5MissPair G w f k) := by
    have hsplit : ∀ u v : V,
        (if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) =
        (if G.Adj u v ∧ f u = k ∧ f v = k + 1 then w u * w v else 0) +
        (if G.Adj u v ∧ f u = k + 1 ∧ f v = k then w u * w v else 0) := by
      intro u v
      by_cases hadj : G.Adj u v
      · by_cases p1 : f u = k ∧ f v = k + 1
        · have np2 : ¬ (f u = k + 1 ∧ f v = k) := fun p2 => zmod5_ne_add_one k (p1.1.symm.trans p2.1)
          rw [if_pos ⟨hadj, Or.inl p1⟩, if_pos ⟨hadj, p1⟩, if_neg (fun h => np2 h.2), add_zero]
        · by_cases p2 : f u = k + 1 ∧ f v = k
          · rw [if_pos ⟨hadj, Or.inr p2⟩, if_neg (fun h => p1 h.2), if_pos ⟨hadj, p2⟩, zero_add]
          · have np12 : ¬ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) := by tauto
            rw [if_neg (fun h => np12 h.2), if_neg (fun h => p1 h.2), if_neg (fun h => p2 h.2), add_zero]
      · simp [hadj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsym :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ f u = k + 1 ∧ f v = k then w u * w v else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ f u = k ∧ f v = k + 1 then w u * w v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u v ∧ f u = k + 1 ∧ f v = k
      · have h' : G.Adj v u ∧ f v = k ∧ f u = k + 1 := ⟨h.1.symm, h.2.2, h.2.1⟩
        rw [if_pos h, if_pos h']; ring
      · have h' : ¬ (G.Adj v u ∧ f v = k ∧ f u = k + 1) := fun ⟨ha, h1, h2⟩ => h ⟨ha.symm, h2, h1⟩
        rw [if_neg h, if_neg h']
    rw [hsym]
    have hdir :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ f u = k ∧ f v = k + 1 then w u * w v else 0) +
        c5MissPair G w f k = c5PartWeight w f k * c5PartWeight w f (k + 1) := by
      unfold c5MissPair c5PartWeight
      rw [← Finset.sum_add_distrib]
      have h1 :
          (∑ u : V, ((∑ v : V, if G.Adj u v ∧ f u = k ∧ f v = k + 1 then w u * w v else 0) +
            (∑ v : V, if f u = k ∧ f v = k + 1 ∧ ¬ G.Adj u v then w u * w v else 0))) =
          ∑ u : V, ∑ v : V, if f u = k ∧ f v = k + 1 then w u * w v else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hp : f u = k ∧ f v = k + 1
        · by_cases ha : G.Adj u v <;> simp [hp, ha]
        · have np1 : ¬ (G.Adj u v ∧ f u = k ∧ f v = k + 1) := fun h => hp h.2
          have np2 : ¬ (f u = k ∧ f v = k + 1 ∧ ¬ G.Adj u v) := fun h => hp ⟨h.1, h.2.1⟩
          rw [if_neg np1, if_neg np2, if_neg hp, add_zero]
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : f u = k <;> by_cases hv : f v = k + 1 <;> simp [hu, hv]
    linarith
  linarith

private lemma zmod5_bad_mono_mult (a b : ZMod 5) (h : ¬ c5IsGood a b) :
    (if decide (a = (0 : ZMod 5) + 2 ∨ a = (0 : ZMod 5) + 4) =
        decide (b = (0 : ZMod 5) + 2 ∨ b = (0 : ZMod 5) + 4) then (1 : ℕ) else 0) +
    (if decide (a = (1 : ZMod 5) + 2 ∨ a = (1 : ZMod 5) + 4) =
        decide (b = (1 : ZMod 5) + 2 ∨ b = (1 : ZMod 5) + 4) then (1 : ℕ) else 0) +
    (if decide (a = (2 : ZMod 5) + 2 ∨ a = (2 : ZMod 5) + 4) =
        decide (b = (2 : ZMod 5) + 2 ∨ b = (2 : ZMod 5) + 4) then (1 : ℕ) else 0) +
    (if decide (a = (3 : ZMod 5) + 2 ∨ a = (3 : ZMod 5) + 4) =
        decide (b = (3 : ZMod 5) + 2 ∨ b = (3 : ZMod 5) + 4) then (1 : ℕ) else 0) +
    (if decide (a = (4 : ZMod 5) + 2 ∨ a = (4 : ZMod 5) + 4) =
        decide (b = (4 : ZMod 5) + 2 ∨ b = (4 : ZMod 5) + 4) then (1 : ℕ) else 0) =
    if a = b then 5 else 3 := by
  revert a b h; decide

/-- Summed upper bound across all 5 cuts `c5Cut f k` using exact bad-edge multiplicities `5` and `2`. -/
lemma sum_monoWeight_c5Cut_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (f : V → ZMod 5) :
    (∑ k : ZMod 5, monoWeight G w (c5Cut f k)) ≤
      (∑ k : ZMod 5, (c5PartWeight w f k * c5PartWeight w f (k + 1) - c5MissPair G w f k)) +
        c5BadWeight52 G w f := by
  classical
  have hk_le : ∀ k : ZMod 5,
      monoWeight G w (c5Cut f k) ≤
        (c5PartWeight w f k * c5PartWeight w f (k + 1) - c5MissPair G w f k) +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          then w u * w v else 0 := by
    intro k
    unfold monoWeight c5Cut
    have hpoint : ∀ u v : V,
        (if G.Adj u v ∧ decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          then w u * w v else 0) ≤
        (if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) +
        (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
          decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          then w u * w v else 0) := by
      intro u v
      have hnn : 0 ≤ w u * w v := mul_nonneg (hw u) (hw v)
      by_cases hadj : G.Adj u v
      · by_cases hgood : c5IsGood (f u) (f v)
        · by_cases hm : decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          · have hpair := zmod5_only_mono k (f u) (f v) hgood hm
            rw [if_pos ⟨hadj, hm⟩, if_pos ⟨hadj, hpair⟩, if_neg (fun h => h.2.1 hgood), add_zero]
          · rw [if_neg (fun h => hm h.2)]
            exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
        · by_cases hm : decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          · have h1_nn : 0 ≤ (if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) := by
              split_ifs <;> linarith
            have hl_eq : (if G.Adj u v ∧ decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4) then w u * w v else 0) = w u * w v :=
              if_pos ⟨hadj, hm⟩
            have h3_eq : (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧ decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4) then w u * w v else 0) = w u * w v :=
              if_pos ⟨hadj, hgood, hm⟩
            linarith
          · rw [if_neg (fun h => hm h.2)]
            exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
      · simp [hadj]
    have hsum_le :
        (∑ u : V, ∑ v : V,
          if G.Adj u v ∧ decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
            then w u * w v else 0) ≤
        (∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) +
        (∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
            then w u * w v else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v
    have hgood_eq :
        (∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) =
        2 * (c5PartWeight w f k * c5PartWeight w f (k + 1) - c5MissPair G w f k) := by
      have hsplit : ∀ u v : V,
          (if G.Adj u v ∧ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) then w u * w v else 0) =
          (if G.Adj u v ∧ f u = k ∧ f v = k + 1 then w u * w v else 0) +
          (if G.Adj u v ∧ f u = k + 1 ∧ f v = k then w u * w v else 0) := by
        intro u v
        by_cases hadj : G.Adj u v
        · by_cases p1 : f u = k ∧ f v = k + 1
          · have np2 : ¬ (f u = k + 1 ∧ f v = k) := fun p2 => zmod5_ne_add_one k (p1.1.symm.trans p2.1)
            rw [if_pos ⟨hadj, Or.inl p1⟩, if_pos ⟨hadj, p1⟩, if_neg (fun h => np2 h.2), add_zero]
          · by_cases p2 : f u = k + 1 ∧ f v = k
            · rw [if_pos ⟨hadj, Or.inr p2⟩, if_neg (fun h => p1 h.2), if_pos ⟨hadj, p2⟩, zero_add]
            · have np12 : ¬ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) := by tauto
              rw [if_neg (fun h => np12 h.2), if_neg (fun h => p1 h.2), if_neg (fun h => p2 h.2), add_zero]
        · simp [hadj]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsym :
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ f u = k + 1 ∧ f v = k then w u * w v else 0) =
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ f u = k ∧ f v = k + 1 then w u * w v else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        by_cases h : G.Adj u v ∧ f u = k + 1 ∧ f v = k
        · have h' : G.Adj v u ∧ f v = k ∧ f u = k + 1 := ⟨h.1.symm, h.2.2, h.2.1⟩
          rw [if_pos h, if_pos h']; ring
        · have h' : ¬ (G.Adj v u ∧ f v = k ∧ f u = k + 1) := fun ⟨ha, h1, h2⟩ => h ⟨ha.symm, h2, h1⟩
          rw [if_neg h, if_neg h']
      rw [hsym]
      have hdir :
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ f u = k ∧ f v = k + 1 then w u * w v else 0) +
          c5MissPair G w f k = c5PartWeight w f k * c5PartWeight w f (k + 1) := by
        unfold c5MissPair c5PartWeight
        rw [← Finset.sum_add_distrib]
        have h1 :
            (∑ u : V, ((∑ v : V, if G.Adj u v ∧ f u = k ∧ f v = k + 1 then w u * w v else 0) +
              (∑ v : V, if f u = k ∧ f v = k + 1 ∧ ¬ G.Adj u v then w u * w v else 0))) =
            ∑ u : V, ∑ v : V, if f u = k ∧ f v = k + 1 then w u * w v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hp : f u = k ∧ f v = k + 1
          · by_cases ha : G.Adj u v <;> simp [hp, ha]
          · have np1 : ¬ (G.Adj u v ∧ f u = k ∧ f v = k + 1) := fun h => hp h.2
            have np2 : ¬ (f u = k ∧ f v = k + 1 ∧ ¬ G.Adj u v) := fun h => hp ⟨h.1, h.2.1⟩
            rw [if_neg np1, if_neg np2, if_neg hp, add_zero]
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hu : f u = k <;> by_cases hv : f v = k + 1 <;> simp [hu, hv]
      linarith
    linarith
  have hsum_k := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk_le k
  rw [Finset.sum_add_distrib] at hsum_k
  have hbad52_eq :
      (∑ k : ZMod 5, (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
          decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
        then w u * w v else 0) = c5BadWeight52 G w f := by
    unfold c5BadWeight52
    rw [← Finset.mul_sum]
    congr 1
    have hc1 :
        (∑ k : ZMod 5, ∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          then w u * w v else 0) =
        ∑ u : V, ∑ v : V, ∑ k : ZMod 5,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          then w u * w v else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [hc1]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hb : G.Adj u v ∧ ¬ c5IsGood (f u) (f v)
    · rw [if_pos hb]
      have hterm : ∀ k : ZMod 5,
          (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
          then w u * w v else 0) =
          (((if decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
              then (1 : ℕ) else 0) : ℕ) : ℝ) * (w u * w v) := fun k => by
        by_cases hm : decide (f u = k + 2 ∨ f u = k + 4) = decide (f v = k + 2 ∨ f v = k + 4)
        · rw [if_pos ⟨hb.1, hb.2, hm⟩, if_pos hm]; simp
        · rw [if_neg (fun h => hm h.2.2), if_neg hm]; simp
      simp_rw [hterm, ← Finset.sum_mul, sum_zmod5_eq]
      congr 1
      have hnat := zmod5_bad_mono_mult (f u) (f v) hb.2
      have hcast : (((if decide (f u = (0 : ZMod 5) + 2 ∨ f u = (0 : ZMod 5) + 4) =
          decide (f v = (0 : ZMod 5) + 2 ∨ f v = (0 : ZMod 5) + 4) then (1 : ℕ) else 0) +
        (if decide (f u = (1 : ZMod 5) + 2 ∨ f u = (1 : ZMod 5) + 4) =
          decide (f v = (1 : ZMod 5) + 2 ∨ f v = (1 : ZMod 5) + 4) then (1 : ℕ) else 0) +
        (if decide (f u = (2 : ZMod 5) + 2 ∨ f u = (2 : ZMod 5) + 4) =
          decide (f v = (2 : ZMod 5) + 2 ∨ f v = (2 : ZMod 5) + 4) then (1 : ℕ) else 0) +
        (if decide (f u = (3 : ZMod 5) + 2 ∨ f u = (3 : ZMod 5) + 4) =
          decide (f v = (3 : ZMod 5) + 2 ∨ f v = (3 : ZMod 5) + 4) then (1 : ℕ) else 0) +
        (if decide (f u = (4 : ZMod 5) + 2 ∨ f u = (4 : ZMod 5) + 4) =
          decide (f v = (4 : ZMod 5) + 2 ∨ f v = (4 : ZMod 5) + 4) then (1 : ℕ) else 0) : ℕ) : ℝ) =
        ((if f u = f v then (5 : ℕ) else 3 : ℕ) : ℝ) := by rw [hnat]
      push_cast at hcast ⊢
      exact hcast
    · rw [if_neg hb]
      exact Finset.sum_eq_zero fun k _ => if_neg (fun h => hb ⟨h.1, h.2.1⟩)
  linarith [hsum_k, hbad52_eq]

/-- Exact change in `c5BadWeight` under a single-vertex color update. -/
lemma c5BadWeight_update_sub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) (f : V → ZMod 5) (x : V) (r : ZMod 5) :
    c5BadWeight G w (Function.update f x r) - c5BadWeight G w f =
      w x * ((c5DirDeg G w f (f x - 1) x + c5DirDeg G w f (f x + 1) x) -
             (c5DirDeg G w f (r - 1) x + c5DirDeg G w f (r + 1) x)) := by
  classical
  have hrow : ∀ g : V → ZMod 5, (∀ y, y ≠ x → g y = f y) →
      c5BadWeight G w g =
        (1 / 2 : ℝ) * (∑ u ∈ Finset.univ.erase x, ∑ v ∈ Finset.univ.erase x,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then w u * w v else 0) +
        w x * (weightedDeg G w x - (c5DirDeg G w f (g x - 1) x + c5DirDeg G w f (g x + 1) x)) := by
    intro g hg
    unfold c5BadWeight
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    have hdiag : ¬ (G.Adj x x ∧ ¬ c5IsGood (g x) (g x)) := fun h => G.loopless.irrefl x h.1
    have h_ux :
        (∑ v : V, if G.Adj x v ∧ ¬ c5IsGood (g x) (g v) then w x * w v else 0) =
        ∑ v ∈ Finset.univ.erase x, if G.Adj x v ∧ ¬ c5IsGood (g x) (f v) then w x * w v else 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), if_neg hdiag, add_zero]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hg v (Finset.ne_of_mem_erase hv)]
    have h_inner :
        (∑ u ∈ Finset.univ.erase x, ∑ v : V,
          if G.Adj u v ∧ ¬ c5IsGood (g u) (g v) then w u * w v else 0) =
        (∑ u ∈ Finset.univ.erase x, ∑ v ∈ Finset.univ.erase x,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then w u * w v else 0) +
        (∑ v ∈ Finset.univ.erase x, if G.Adj x v ∧ ¬ c5IsGood (g x) (f v) then w x * w v else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hux : u ≠ x := Finset.ne_of_mem_erase hu
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
      congr 1
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [hg u hux, hg v (Finset.ne_of_mem_erase hv)]
      · rw [hg u hux]
        by_cases ha : G.Adj u x
        · have ha' : G.Adj x u := ha.symm
          have hc_iff : c5IsGood (f u) (g x) ↔ c5IsGood (g x) (f u) :=
            ⟨c5IsGood_symm, c5IsGood_symm⟩
          simp only [ha, ha', hc_iff]
          split_ifs <;> ring
        · have ha' : ¬ G.Adj x u := fun h => ha h.symm
          simp [ha, ha']
    have h_deg :
        (∑ v ∈ Finset.univ.erase x, if G.Adj x v ∧ ¬ c5IsGood (g x) (f v) then w x * w v else 0) =
        w x * (weightedDeg G w x - (c5DirDeg G w f (g x - 1) x + c5DirDeg G w f (g x + 1) x)) := by
      unfold weightedDeg c5DirDeg
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), if_neg (G.loopless.irrefl x), add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
          if_neg (fun h : G.Adj x x ∧ _ => G.loopless.irrefl x h.1), add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
          if_neg (fun h : G.Adj x x ∧ _ => G.loopless.irrefl x h.1), add_zero]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [zmod5_good_iff]
      by_cases ha : G.Adj x v
      · by_cases h1 : f v = g x - 1
        · have h2 : f v ≠ g x + 1 := h1 ▸ zmod5_sub_one_ne_add_one (g x)
          rw [if_neg (fun h => h.2 (Or.inl h1)), if_pos ha, if_pos ⟨ha, h1⟩, if_neg (fun h => h2 h.2)]
          ring
        · by_cases h2 : f v = g x + 1
          · rw [if_neg (fun h => h.2 (Or.inr h2)), if_pos ha, if_neg (fun h => h1 h.2), if_pos ⟨ha, h2⟩]
            ring
          · have hnot : ¬ (f v = g x - 1 ∨ f v = g x + 1) := by tauto
            rw [if_pos ⟨ha, hnot⟩, if_pos ha, if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.2)]
            ring
      · simp [ha]
    rw [h_inner, h_ux, h_deg]
    ring
  rw [hrow (Function.update f x r) (fun y hy => Function.update_of_ne hy r f),
      hrow f (fun _ _ => rfl), Function.update_self]
  ring

lemma c5DirDeg_bad_le_of_localOpt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {f : V → ZMod 5}
    (hopt : c5LocalOpt G w f) {x : V} (hx : 0 < w x) :
    c5DirDeg G w f (f x) x ≤ c5DirDeg G w f (f x - 1) x + c5DirDeg G w f (f x + 1) x ∧
    c5DirDeg G w f (f x + 2) x ≤ c5DirDeg G w f (f x + 1) x ∧
    c5DirDeg G w f (f x + 3) x ≤ c5DirDeg G w f (f x - 1) x := by
  have hstep : ∀ r : ZMod 5,
      c5DirDeg G w f (r - 1) x + c5DirDeg G w f (r + 1) x ≤
        c5DirDeg G w f (f x - 1) x + c5DirDeg G w f (f x + 1) x := by
    intro r
    have h := hopt x r
    have hsub := c5BadWeight_update_sub G w f x r
    have hmul : 0 ≤ w x * ((c5DirDeg G w f (f x - 1) x + c5DirDeg G w f (f x + 1) x) -
        (c5DirDeg G w f (r - 1) x + c5DirDeg G w f (r + 1) x)) := by linarith
    have hdiff := nonneg_of_mul_nonneg_right hmul hx
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hstep (f x + 1)
    have heq1 : (f x + 1 : ZMod 5) - 1 = f x := by ring
    have heq2 : (f x + 1 : ZMod 5) + 1 = f x + 2 := by ring
    rw [heq1, heq2] at h1
    have hnn := c5DirDeg_nonneg G hw f (f x + 2) x
    linarith
  · have h3 := hstep (f x + 3)
    have heq1 : (f x + 3 : ZMod 5) - 1 = f x + 2 := by ring
    have heq2 : (f x + 3 : ZMod 5) + 1 = f x - 1 := by
      have : (4 : ZMod 5) = -1 := by decide
      calc (f x + 3 : ZMod 5) + 1 = f x + 4 := by ring
        _ = f x + (-1) := by rw [this]
        _ = f x - 1 := by ring
    rw [heq1, heq2] at h3
    linarith
  · have h2 := hstep (f x + 2)
    have heq1 : (f x + 2 : ZMod 5) - 1 = f x + 1 := by ring
    have heq2 : (f x + 2 : ZMod 5) + 1 = f x + 3 := by ring
    rw [heq1, heq2] at h2
    linarith

open Classical in
private lemma c5MissPair_symm_left {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (f : V → ZMod 5) (i : ZMod 5) :
    (∑ y : V, ∑ z : V, if f y = i + 1 ∧ f z = i ∧ ¬ G.Adj y z then w y * w z else 0) =
    c5MissPair G w f i := by
  unfold c5MissPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : f y = i + 1 ∧ f z = i ∧ ¬ G.Adj y z
  · have h' : f z = i ∧ f y = i + 1 ∧ ¬ G.Adj z y := ⟨h.2.1, h.1, fun ha => h.2.2 ha.symm⟩
    rw [if_pos h, if_pos h']; ring
  · have h' : ¬ (f z = i ∧ f y = i + 1 ∧ ¬ G.Adj z y) := fun ⟨h1, h2, h3⟩ =>
      h ⟨h2, h1, fun ha => h3 ha.symm⟩
    rw [if_neg h, if_neg h']

open Classical in
private lemma c5DirDeg_mul_le_miss {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (f : V → ZMod 5)
    (x : V) (cy cz : ZMod 5) :
    c5DirDeg G w f cy x * c5DirDeg G w f cz x ≤
      ∑ y : V, ∑ z : V, if f y = cy ∧ f z = cz ∧ ¬ G.Adj y z then w y * w z else 0 := by
  unfold c5DirDeg
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hy : G.Adj x y ∧ f y = cy
  · by_cases hz : G.Adj x z ∧ f z = cz
    · have hnyz : ¬ G.Adj y z := fun hyz => no_triangle_of_cliqueFree_three hG hy.1 hz.1 hyz
      rw [if_pos hy, if_pos hz, if_pos ⟨hy.2, hz.2, hnyz⟩]
    · rw [if_pos hy, if_neg hz, mul_zero]
      split_ifs <;> [exact mul_nonneg (hw y) (hw z); exact le_rfl]
  · rw [if_neg hy, zero_mul]
    split_ifs <;> [exact mul_nonneg (hw y) (hw z); exact le_rfl]

private lemma zmod5_sub_one_ne_self (j : ZMod 5) : j - 1 ≠ j := by
  revert j; decide

/-- Uniform triangle-free bad-degree squared bound at any locally optimal `C₅`-coloring. -/
lemma c5DirDeg_sq_le_miss {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {f : V → ZMod 5}
    (hopt : c5LocalOpt G w f) {x : V} (hx : 0 < w x) :
    c5DirDeg G w f (f x) x ^ 2 ≤ c5MissWeight G w f ∧
    c5DirDeg G w f (f x + 2) x ^ 2 ≤ c5MissWeight G w f ∧
    c5DirDeg G w f (f x + 3) x ^ 2 ≤ c5MissWeight G w f := by
  obtain ⟨hb0, hb2, hb3⟩ := c5DirDeg_bad_le_of_localOpt G hw hopt hx
  let j := f x
  have hsingle : ∀ i : ZMod 5, c5MissPair G w f i ≤ c5MissWeight G w f := fun i => by
    unfold c5MissWeight
    exact Finset.single_le_sum (fun k _ => c5MissPair_nonneg G hw f k) (Finset.mem_univ i)
  have hpair_two : c5MissPair G w f (j - 1) + c5MissPair G w f j ≤ c5MissWeight G w f := by
    unfold c5MissWeight
    have hsub : ({j - 1, j} : Finset (ZMod 5)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => c5MissPair_nonneg G hw f k)
    rw [Finset.sum_pair (zmod5_sub_one_ne_self j)] at hle
    exact hle
  refine ⟨?_, ?_, ?_⟩
  · have hnn0 := c5DirDeg_nonneg G hw f j x
    have hmul : c5DirDeg G w f j x ^ 2 ≤
        c5DirDeg G w f j x * c5DirDeg G w f (j - 1) x +
        c5DirDeg G w f j x * c5DirDeg G w f (j + 1) x := by nlinarith
    have hm1 : c5DirDeg G w f j x * c5DirDeg G w f (j - 1) x ≤ c5MissPair G w f (j - 1) := by
      have h := c5DirDeg_mul_le_miss hG hw f x j (j - 1)
      have hj : (j - 1 : ZMod 5) + 1 = j := by ring
      have hs := c5MissPair_symm_left G w f (j - 1)
      rw [hj] at hs
      linarith
    have hm2 : c5DirDeg G w f j x * c5DirDeg G w f (j + 1) x ≤ c5MissPair G w f j :=
      c5DirDeg_mul_le_miss hG hw f x j (j + 1)
    linarith
  · have hnn2 := c5DirDeg_nonneg G hw f (j + 2) x
    have hmul : c5DirDeg G w f (j + 2) x ^ 2 ≤
        c5DirDeg G w f (j + 2) x * c5DirDeg G w f (j + 1) x := by nlinarith
    have hm : c5DirDeg G w f (j + 2) x * c5DirDeg G w f (j + 1) x ≤ c5MissPair G w f (j + 1) := by
      have h := c5DirDeg_mul_le_miss hG hw f x (j + 2) (j + 1)
      have hj : (j + 1 : ZMod 5) + 1 = j + 2 := by ring
      have hs := c5MissPair_symm_left G w f (j + 1)
      rw [hj] at hs
      linarith
    exact (hmul.trans hm).trans (hsingle (j + 1))
  · have hnn3 := c5DirDeg_nonneg G hw f (j + 3) x
    have hmul : c5DirDeg G w f (j + 3) x ^ 2 ≤
        c5DirDeg G w f (j + 3) x * c5DirDeg G w f (j - 1) x := by nlinarith
    have hm : c5DirDeg G w f (j + 3) x * c5DirDeg G w f (j - 1) x ≤ c5MissPair G w f (j + 3) := by
      have h := c5DirDeg_mul_le_miss hG hw f x (j + 3) (j - 1)
      have hj : (j + 3 : ZMod 5) + 1 = j - 1 := by
        have : (4 : ZMod 5) = -1 := by decide
        calc (j + 3 : ZMod 5) + 1 = j + 4 := by ring
          _ = j + (-1) := by rw [this]
          _ = j - 1 := by ring
      unfold c5MissPair
      rw [hj]
      exact h
    exact (hmul.trans hm).trans (hsingle (j + 3))

private lemma zmod5_bad_mid (a b : ZMod 5) (h : ¬ c5IsGood a b) :
    ∃ c : ZMod 5, (c = a - 1 ∨ c = a + 1) ∧ (c = b - 1 ∨ c = b + 1) := by
  revert a b h; decide

private lemma zmod5_bad_cases (a b : ZMod 5) (h : ¬ c5IsGood a b) :
    b = a ∨ b = a + 2 ∨ b = a + 3 := by
  revert a b h; decide

private lemma zmod5_bad_distinct (j : ZMod 5) :
    j ≠ j + 2 ∧ j ≠ j + 3 ∧ j + 2 ≠ j + 3 := by
  revert j; decide

/-- Superlinear bound `c5BadWeight ≤ (200 / 3) * c5MissWeight * √c5MissWeight` for any locally
optimal `C₅`-coloring with part weights `≥ 9 / 50`. -/
private lemma c5BadWeight_le_of_localOpt_old {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {f : V → ZMod 5}
    (hopt : c5LocalOpt G w f) (hpart : ∀ i : ZMod 5, (9 / 50 : ℝ) ≤ c5PartWeight w f i) :
    c5BadWeight G w f ≤
      (200 / 3 : ℝ) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := by
  classical
  let μ := Real.sqrt (c5MissWeight G w f)
  have hM_nn : 0 ≤ c5MissWeight G w f := c5MissWeight_nonneg G hw f
  have hμ_nn : 0 ≤ μ := Real.sqrt_nonneg _
  -- Step 1: For any adjacent bad pair (u, v), some shared good class c has missing deg ≥ 9 / 100
  have h_edge_split : ∀ u v : V,
      (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then w u * w v else 0) ≤
      (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
        (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                         (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
        then w u * w v else 0) +
      (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
        (9 / 100 : ℝ) ≤ (c5PartWeight w f (f v - 1) - c5DirDeg G w f (f v - 1) v) +
                         (c5PartWeight w f (f v + 1) - c5DirDeg G w f (f v + 1) v)
        then w u * w v else 0) := by
    intro u v
    have hnn : 0 ≤ w u * w v := mul_nonneg (hw u) (hw v)
    by_cases hbad : G.Adj u v ∧ ¬ c5IsGood (f u) (f v)
    · obtain ⟨c, hcu, hcv⟩ := zmod5_bad_mid (f u) (f v) hbad.2
      have hdisj_c : c5DirDeg G w f c u + c5DirDeg G w f c v ≤ c5PartWeight w f c := by
        unfold c5DirDeg c5PartWeight
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hzc : f z = c
        · by_cases hau : G.Adj u z
          · have hav : ¬ G.Adj v z := fun hvz => no_triangle_of_cliqueFree_three hG hbad.1 hau hvz
            rw [if_pos ⟨hau, hzc⟩, if_neg (fun h => hav h.1), if_pos hzc, add_zero]
          · by_cases hav : G.Adj v z
            · rw [if_neg (fun h => hau h.1), if_pos ⟨hav, hzc⟩, if_pos hzc, zero_add]
            · rw [if_neg (fun h => hau h.1), if_neg (fun h => hav h.1), if_pos hzc, add_zero]
              exact hw z
        · rw [if_neg (fun h => hzc h.2), if_neg (fun h => hzc h.2), if_neg hzc, add_zero]
      have hbar_nn : ∀ (x : V) (r : ZMod 5), 0 ≤ c5PartWeight w f r - c5DirDeg G w f r x := by
        intro x r
        unfold c5PartWeight c5DirDeg
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun z _ => ?_
        by_cases hzr : f z = r
        · by_cases hax : G.Adj x z <;> simp [hzr, hax, hw z]
        · simp [hzr]
      have hsum_bar : (9 / 50 : ℝ) ≤
          ((c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
           (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)) +
          ((c5PartWeight w f (f v - 1) - c5DirDeg G w f (f v - 1) v) +
           (c5PartWeight w f (f v + 1) - c5DirDeg G w f (f v + 1) v)) := by
        have hpc := hpart c
        have hbu : c5PartWeight w f c - c5DirDeg G w f c u ≤
            (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
            (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u) := by
          rcases hcu with rfl | rfl
          · linarith [hbar_nn u (f u + 1)]
          · linarith [hbar_nn u (f u - 1)]
        have hbv : c5PartWeight w f c - c5DirDeg G w f c v ≤
            (c5PartWeight w f (f v - 1) - c5DirDeg G w f (f v - 1) v) +
            (c5PartWeight w f (f v + 1) - c5DirDeg G w f (f v + 1) v) := by
          rcases hcv with rfl | rfl
          · linarith [hbar_nn v (f v + 1)]
          · linarith [hbar_nn v (f v - 1)]
        linarith
      by_cases hu9 : (9 / 100 : ℝ) ≤
          (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
          (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
      · have h1 : (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                             (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
            then w u * w v else 0) = w u * w v := if_pos ⟨hbad.1, hbad.2, hu9⟩
        have h2 : 0 ≤ (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            (9 / 100 : ℝ) ≤ (c5PartWeight w f (f v - 1) - c5DirDeg G w f (f v - 1) v) +
                             (c5PartWeight w f (f v + 1) - c5DirDeg G w f (f v + 1) v)
            then w u * w v else 0) := by split_ifs <;> linarith
        rw [if_pos hbad, h1]; linarith
      · have hv9 : (9 / 100 : ℝ) ≤
            (c5PartWeight w f (f v - 1) - c5DirDeg G w f (f v - 1) v) +
            (c5PartWeight w f (f v + 1) - c5DirDeg G w f (f v + 1) v) := by linarith
        have h1 : 0 ≤ (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                             (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
            then w u * w v else 0) := by split_ifs <;> linarith
        have h2 : (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            (9 / 100 : ℝ) ≤ (c5PartWeight w f (f v - 1) - c5DirDeg G w f (f v - 1) v) +
                             (c5PartWeight w f (f v + 1) - c5DirDeg G w f (f v + 1) v)
            then w u * w v else 0) = w u * w v := if_pos ⟨hbad.1, hbad.2, hv9⟩
        rw [if_pos hbad, h2]; linarith
    · rw [if_neg hbad, if_neg (fun h => hbad ⟨h.1, h.2.1⟩), if_neg (fun h => hbad ⟨h.1, h.2.1⟩), add_zero]
  -- Step 2: By symmetry (u ↔ v), c5BadWeight ≤ ∑_u (one-sided heavy-missing sum)
  have h_bad_le_one : c5BadWeight G w f ≤
      ∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
          (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                           (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
        then w u * w v else 0 := by
    unfold c5BadWeight
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h_edge_split u v
    simp_rw [Finset.sum_add_distrib] at hsum
    have hsym :
        (∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            (9 / 100 : ℝ) ≤ (c5PartWeight w f (f v - 1) - c5DirDeg G w f (f v - 1) v) +
                             (c5PartWeight w f (f v + 1) - c5DirDeg G w f (f v + 1) v)
          then w u * w v else 0) =
        (∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
            (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                             (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
          then w u * w v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      have hc : (G.Adj u v ∧ ¬ c5IsGood (f u) (f v)) ↔ (G.Adj v u ∧ ¬ c5IsGood (f v) (f u)) :=
        ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun hg => h2 hg.symm⟩,
         fun ⟨h1, h2⟩ => ⟨h1.symm, fun hg => h2 hg.symm⟩⟩
      by_cases hp : (G.Adj v u ∧ ¬ c5IsGood (f v) (f u)) ∧
          (9 / 100 : ℝ) ≤ (c5PartWeight w f (f v - 1) - c5DirDeg G w f (f v - 1) v) +
                           (c5PartWeight w f (f v + 1) - c5DirDeg G w f (f v + 1) v)
      · rw [if_pos ⟨(hc.mpr hp.1).1, (hc.mpr hp.1).2, hp.2⟩, if_pos ⟨hp.1.1, hp.1.2, hp.2⟩]; ring
      · rw [if_neg (fun h => hp ⟨hc.mp ⟨h.1, h.2.1⟩, h.2.2⟩), if_neg (fun h => hp ⟨⟨h.1, h.2.1⟩, h.2.2⟩)]
    linarith
  -- Step 3: Bound inner sum over v for each u by w u * (3 * μ) * (100 / 9) * (bar_d_{u-1} + bar_d_{u+1})
  have h_vertex_le : ∀ u : V,
      (∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
          (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                           (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
        then w u * w v else 0) ≤
      ((100 / 9 : ℝ) * (3 * μ)) *
        (w u * ((c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u))) := by
    intro u
    have hbar_u_nn : 0 ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
        (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u) := by
      have hnn_r : ∀ r : ZMod 5, 0 ≤ c5PartWeight w f r - c5DirDeg G w f r u := fun r => by
        unfold c5PartWeight c5DirDeg; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun z _ => ?_
        by_cases hzr : f z = r
        · by_cases hax : G.Adj u z <;> simp [hzr, hax, hw z]
        · simp [hzr]
      exact add_nonneg (hnn_r _) (hnn_r _)
    by_cases hwu0 : w u = 0
    · simp [hwu0]
    · have hwu_pos : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hwu0)
      by_cases hu9 : (9 / 100 : ℝ) ≤
          (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
          (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
      · obtain ⟨hs0, hs2, hs3⟩ := c5DirDeg_sq_le_miss hG hw hopt hwu_pos
        have hd0 : c5DirDeg G w f (f u) u ≤ μ :=
          Real.le_sqrt_of_sq_le hs0
        have hd2 : c5DirDeg G w f (f u + 2) u ≤ μ :=
          Real.le_sqrt_of_sq_le hs2
        have hd3 : c5DirDeg G w f (f u + 3) u ≤ μ :=
          Real.le_sqrt_of_sq_le hs3
        have hbad_sum :
            (∑ v : V,
              if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
                (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                                 (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
              then w u * w v else 0) ≤
            w u * (c5DirDeg G w f (f u) u + c5DirDeg G w f (f u + 2) u + c5DirDeg G w f (f u + 3) u) := by
          unfold c5DirDeg
          simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hb : G.Adj u v ∧ ¬ c5IsGood (f u) (f v)
          · rw [if_pos ⟨hb.1, hb.2, hu9⟩]
            obtain ⟨hd02, hd03, hd23⟩ := zmod5_bad_distinct (f u)
            rcases zmod5_bad_cases (f u) (f v) hb.2 with hfv | hfv | hfv
            · have n2 : ¬ (G.Adj u v ∧ f v = f u + 2) := fun h => hd02 (hfv.symm.trans h.2)
              have n3 : ¬ (G.Adj u v ∧ f v = f u + 3) := fun h => hd03 (hfv.symm.trans h.2)
              rw [if_pos ⟨hb.1, hfv⟩, if_neg n2, if_neg n3]; linarith
            · have n0 : ¬ (G.Adj u v ∧ f v = f u) := fun h => hd02 (h.2.symm.trans hfv)
              have n3 : ¬ (G.Adj u v ∧ f v = f u + 3) := fun h => hd23 (hfv.symm.trans h.2)
              rw [if_neg n0, if_pos ⟨hb.1, hfv⟩, if_neg n3]; linarith
            · have n0 : ¬ (G.Adj u v ∧ f v = f u) := fun h => hd03 (h.2.symm.trans hfv)
              have n2 : ¬ (G.Adj u v ∧ f v = f u + 2) := fun h => hd23 (h.2.symm.trans hfv)
              rw [if_neg n0, if_neg n2, if_pos ⟨hb.1, hfv⟩]; linarith
          · rw [if_neg (fun h => hb ⟨h.1, h.2.1⟩)]
            exact mul_nonneg (hw u) (add_nonneg (add_nonneg (by split_ifs <;> [exact hw v; exact le_rfl])
              (by split_ifs <;> [exact hw v; exact le_rfl])) (by split_ifs <;> [exact hw v; exact le_rfl]))
        have h1 : (1 : ℝ) ≤ (100 / 9 : ℝ) *
            ((c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
             (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)) := by linarith
        have h3μ : c5DirDeg G w f (f u) u + c5DirDeg G w f (f u + 2) u + c5DirDeg G w f (f u + 3) u ≤ 3 * μ := by
          linarith
        have hmul1 : w u * (c5DirDeg G w f (f u) u + c5DirDeg G w f (f u + 2) u + c5DirDeg G w f (f u + 3) u) ≤
            w u * (3 * μ) := mul_le_mul_of_nonneg_left h3μ (hw u)
        have hmul2 : (w u * (3 * μ)) * 1 ≤ (w u * (3 * μ)) * ((100 / 9 : ℝ) *
            ((c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
             (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u))) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hw u) (by positivity))
        linarith
      · have hzero : (∑ v : V,
            if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
              (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                               (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
            then w u * w v else 0) = 0 :=
          Finset.sum_eq_zero fun v _ => if_neg (fun h => hu9 h.2.2)
        rw [hzero]
        exact mul_nonneg (by positivity) (mul_nonneg (hw u) hbar_u_nn)
  -- Step 4: Sum over u : V and identify ∑_u w u * (bar_d_{u-1} + bar_d_{u+1}) = 2 * c5MissWeight G w f
  have h_miss_id :
      (∑ u : V, w u * ((c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                       (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u))) =
      2 * c5MissWeight G w f := by
    have hpart_dir : ∀ s : ZMod 5,
        (∑ u : V, w u * (c5PartWeight w f (f u + s) - c5DirDeg G w f (f u + s) u)) =
        ∑ i : ZMod 5, ∑ u : V, ∑ v : V,
          if f u = i ∧ f v = i + s ∧ ¬ G.Adj u v then w u * w v else 0 := by
      intro s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (f u) (fun i _ hne => Finset.sum_eq_zero fun v _ =>
        if_neg (fun h => hne h.1.symm)) (fun h => (h (Finset.mem_univ _)).elim)]
      unfold c5PartWeight c5DirDeg
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : f v = f u + s
      · by_cases ha : G.Adj u v <;> simp [hv, ha]
      · simp [hv]
    have h_plus := hpart_dir 1
    have h_minus := hpart_dir (-1)
    have h_split :
        (∑ u : V, w u * ((c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                         (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u))) =
        (∑ u : V, w u * (c5PartWeight w f (f u + (-1)) - c5DirDeg G w f (f u + (-1)) u)) +
        (∑ u : V, w u * (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq : f u - 1 = f u + (-1) := sub_eq_add_neg _ _
      rw [heq]; ring
    have h_minus_eq :
        (∑ i : ZMod 5, ∑ u : V, ∑ v : V,
          if f u = i ∧ f v = i + (-1) ∧ ¬ G.Adj u v then w u * w v else 0) =
        c5MissWeight G w f := by
      unfold c5MissWeight
      let e : ZMod 5 ≃ ZMod 5 := Equiv.addRight 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← c5MissPair_symm_left G w f j]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hj : j + 1 + (-1) = j := by ring
      have hej : e j = j + 1 := rfl
      by_cases h : f u = j + 1 ∧ f v = j ∧ ¬ G.Adj u v
      · have h' : f u = e j ∧ f v = e j + (-1) ∧ ¬ G.Adj u v := by rw [hej, hj]; exact h
        rw [if_pos h', if_pos h]
      · have h' : ¬ (f u = e j ∧ f v = e j + (-1) ∧ ¬ G.Adj u v) := by rw [hej, hj]; exact h
        rw [if_neg h', if_neg h]
    rw [h_split, h_minus, h_plus, h_minus_eq]
    unfold c5MissWeight c5MissPair
    ring
  have h_sum_u :
      (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) ∧
          (9 / 100 : ℝ) ≤ (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
                           (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
        then w u * w v else 0) ≤
      ((100 / 9 : ℝ) * (3 * μ)) * (2 * c5MissWeight G w f) := by
    rw [← h_miss_id, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => h_vertex_le u
  calc c5BadWeight G w f
      ≤ ((100 / 9 : ℝ) * (3 * μ)) * (2 * c5MissWeight G w f) := h_bad_le_one.trans h_sum_u
    _ = (200 / 3 : ℝ) * c5MissWeight G w f * μ := by ring

private lemma zmod5_four_distinct (j : ZMod 5) :
    j - 1 ≠ j ∧ j - 1 ≠ j + 1 ∧ j - 1 ≠ j + 3 ∧
    j ≠ j + 1 ∧ j ≠ j + 3 ∧ j + 1 ≠ j + 3 := by
  revert j; decide

/-- Combined squared bad-degree bound `d_j^2 + d_{j+2}^2 + d_{j+3}^2 ≤ c5MissWeight` at a local optimum. -/
lemma c5DirDeg_sum_sq_le_miss {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {f : V → ZMod 5}
    (hopt : c5LocalOpt G w f) {x : V} (hx : 0 < w x) :
    c5DirDeg G w f (f x) x ^ 2 + c5DirDeg G w f (f x + 2) x ^ 2 +
      c5DirDeg G w f (f x + 3) x ^ 2 ≤ c5MissWeight G w f := by
  obtain ⟨hb0, hb2, hb3⟩ := c5DirDeg_bad_le_of_localOpt G hw hopt hx
  let j := f x
  have hnn0 := c5DirDeg_nonneg G hw f j x
  have hnn2 := c5DirDeg_nonneg G hw f (j + 2) x
  have hnn3 := c5DirDeg_nonneg G hw f (j + 3) x
  have h0 : c5DirDeg G w f j x ^ 2 ≤ c5MissPair G w f (j - 1) + c5MissPair G w f j := by
    have hmul : c5DirDeg G w f j x ^ 2 ≤
        c5DirDeg G w f j x * c5DirDeg G w f (j - 1) x +
        c5DirDeg G w f j x * c5DirDeg G w f (j + 1) x := by nlinarith
    have hm1 : c5DirDeg G w f j x * c5DirDeg G w f (j - 1) x ≤ c5MissPair G w f (j - 1) := by
      have h := c5DirDeg_mul_le_miss hG hw f x j (j - 1)
      have hj : (j - 1 : ZMod 5) + 1 = j := by ring
      have hs := c5MissPair_symm_left G w f (j - 1)
      rw [hj] at hs
      linarith
    have hm2 : c5DirDeg G w f j x * c5DirDeg G w f (j + 1) x ≤ c5MissPair G w f j :=
      c5DirDeg_mul_le_miss hG hw f x j (j + 1)
    linarith
  have h2 : c5DirDeg G w f (j + 2) x ^ 2 ≤ c5MissPair G w f (j + 1) := by
    have hmul : c5DirDeg G w f (j + 2) x ^ 2 ≤
        c5DirDeg G w f (j + 2) x * c5DirDeg G w f (j + 1) x := by nlinarith
    have hm : c5DirDeg G w f (j + 2) x * c5DirDeg G w f (j + 1) x ≤ c5MissPair G w f (j + 1) := by
      have h := c5DirDeg_mul_le_miss hG hw f x (j + 2) (j + 1)
      have hj : (j + 1 : ZMod 5) + 1 = j + 2 := by ring
      have hs := c5MissPair_symm_left G w f (j + 1)
      rw [hj] at hs
      linarith
    linarith
  have h3 : c5DirDeg G w f (j + 3) x ^ 2 ≤ c5MissPair G w f (j + 3) := by
    have hmul : c5DirDeg G w f (j + 3) x ^ 2 ≤
        c5DirDeg G w f (j + 3) x * c5DirDeg G w f (j - 1) x := by nlinarith
    have hm : c5DirDeg G w f (j + 3) x * c5DirDeg G w f (j - 1) x ≤ c5MissPair G w f (j + 3) := by
      have h := c5DirDeg_mul_le_miss hG hw f x (j + 3) (j - 1)
      have hj : (j + 3 : ZMod 5) + 1 = j - 1 := by
        have : (4 : ZMod 5) = -1 := by decide
        calc (j + 3 : ZMod 5) + 1 = j + 4 := by ring
          _ = j + (-1) := by rw [this]
          _ = j - 1 := by ring
      unfold c5MissPair
      rw [hj]
      exact h
    linarith
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := zmod5_four_distinct j
  have hfour : c5MissPair G w f (j - 1) + c5MissPair G w f j +
      c5MissPair G w f (j + 1) + c5MissPair G w f (j + 3) ≤ c5MissWeight G w f := by
    unfold c5MissWeight
    have hsub : ({j - 1, j, j + 1, j + 3} : Finset (ZMod 5)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => c5MissPair_nonneg G hw f k)
    have nm1 : j - 1 ∉ ({j, j + 1, j + 3} : Finset (ZMod 5)) := by simp [d1, d2, d3]
    have nm2 : j ∉ ({j + 1, j + 3} : Finset (ZMod 5)) := by simp [d4, d5]
    have nm3 : j + 1 ∉ ({j + 3} : Finset (ZMod 5)) := by simp [d6]
    rw [Finset.sum_insert nm1, Finset.sum_insert nm2, Finset.sum_insert nm3, Finset.sum_singleton] at hle
    linarith
  linarith

open Classical in
private lemma c5WeightedBad_le_of_localOpt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {f : V → ZMod 5}
    (hopt : c5LocalOpt G w f) (hpart : ∀ i : ZMod 5, (39 / 200 : ℝ) ≤ c5PartWeight w f i)
    (k_int k_ch γ : ℝ) (hk_int : 0 ≤ k_int) (hk_ch : 0 ≤ k_ch) (hγ : 0 ≤ γ)
    (hcs : (100 / 39 * k_int) ^ 2 + 2 * (200 / 39 * k_ch) ^ 2 ≤ γ ^ 2) :
    (1 / 2 : ℝ) * (∑ u : V, ∑ v : V,
      if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
        (if f u = f v then k_int else k_ch) * (w u * w v)
      else 0) ≤
    (2 * γ) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := by
  classical
  let μ := Real.sqrt (c5MissWeight G w f)
  have hM_nn : 0 ≤ c5MissWeight G w f := c5MissWeight_nonneg G hw f
  have hμ_nn : 0 ≤ μ := Real.sqrt_nonneg _
  let barD : V → ℝ := fun u =>
    (c5PartWeight w f (f u - 1) - c5DirDeg G w f (f u - 1) u) +
    (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)
  have hbar_nn_r : ∀ (x : V) (r : ZMod 5), 0 ≤ c5PartWeight w f r - c5DirDeg G w f r x := by
    intro x r
    unfold c5PartWeight c5DirDeg
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun z _ => ?_
    by_cases hzr : f z = r
    · by_cases hax : G.Adj x z <;> simp [hzr, hax, hw z]
    · simp [hzr]
  have hbarD_nn : ∀ u : V, 0 ≤ barD u := fun u =>
    add_nonneg (hbar_nn_r u _) (hbar_nn_r u _)
  have hdisj_c : ∀ {u v : V} (c : ZMod 5), G.Adj u v →
      c5DirDeg G w f c u + c5DirDeg G w f c v ≤ c5PartWeight w f c := by
    intro u v c hadj
    unfold c5DirDeg c5PartWeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hzc : f z = c
    · by_cases hau : G.Adj u z
      · have hav : ¬ G.Adj v z := fun hvz => no_triangle_of_cliqueFree_three hG hadj hau hvz
        rw [if_pos ⟨hau, hzc⟩, if_neg (fun h => hav h.1), if_pos hzc, add_zero]
      · by_cases hav : G.Adj v z
        · rw [if_neg (fun h => hau h.1), if_pos ⟨hav, hzc⟩, if_pos hzc, zero_add]
        · rw [if_neg (fun h => hau h.1), if_neg (fun h => hav h.1), if_pos hzc, add_zero]
          exact hw z
    · rw [if_neg (fun h => hzc h.2), if_neg (fun h => hzc h.2), if_neg hzc, add_zero]
  let α := (100 / 39 : ℝ) * k_int
  let β := (200 / 39 : ℝ) * k_ch
  have hα_nn : 0 ≤ α := by positivity
  have hβ_nn : 0 ≤ β := by positivity
  have h_edge_le : ∀ u v : V,
      (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
        (if f u = f v then k_int else k_ch) * (w u * w v)
      else 0) ≤
      (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
        (if f u = f v then α else β) * (barD u * (w u * w v))
      else 0) +
      (if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
        (if f u = f v then α else β) * (barD v * (w u * w v))
      else 0) := by
    intro u v
    have hnn : 0 ≤ w u * w v := mul_nonneg (hw u) (hw v)
    by_cases hb : G.Adj u v ∧ ¬ c5IsGood (f u) (f v)
    · by_cases hfeq : f u = f v
      · have hbv : ¬ c5IsGood (f v) (f v) := hfeq ▸ hb.2
        simp only [hb.1, hbv, hfeq, and_self, not_false_eq_true, ite_true]
        have hd1 := hdisj_c (f u - 1) hb.1
        have hd2 := hdisj_c (f u + 1) hb.1
        have hp1 := hpart (f u - 1)
        have hp2 := hpart (f u + 1)
        have hbar_sum : (39 / 100 : ℝ) ≤ barD u + barD v := by
          dsimp [barD]
          rw [← hfeq]
          linarith
        have h1 : k_int ≤ α * (barD u + barD v) := by
          dsimp [α]
          nlinarith [hbar_sum, hk_int]
        have hm := mul_le_mul_of_nonneg_right h1 hnn
        linarith
      · simp only [hb.1, hb.2, hfeq, and_self, not_false_eq_true, ite_true, ite_false]
        obtain ⟨c, hcu, hcv⟩ := zmod5_bad_mid (f u) (f v) hb.2
        have hdc := hdisj_c c hb.1
        have hpc := hpart c
        have hbu : c5PartWeight w f c - c5DirDeg G w f c u ≤ barD u := by
          dsimp [barD]
          rcases hcu with rfl | rfl
          · linarith [hbar_nn_r u (f u + 1)]
          · linarith [hbar_nn_r u (f u - 1)]
        have hbv : c5PartWeight w f c - c5DirDeg G w f c v ≤ barD v := by
          dsimp [barD]
          rcases hcv with rfl | rfl
          · linarith [hbar_nn_r v (f v + 1)]
          · linarith [hbar_nn_r v (f v - 1)]
        have hbar_sum : (39 / 200 : ℝ) ≤ barD u + barD v := by linarith
        have h1 : k_ch ≤ β * (barD u + barD v) := by
          dsimp [β]
          nlinarith [hbar_sum, hk_ch]
        have hm := mul_le_mul_of_nonneg_right h1 hnn
        linarith
    · rw [if_neg hb, if_neg hb, if_neg hb, add_zero]
  have h_one_sided :
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
          (if f u = f v then k_int else k_ch) * (w u * w v)
        else 0) ≤
      ∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
          (if f u = f v then α else β) * (barD u * (w u * w v))
        else 0 := by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h_edge_le u v
    simp_rw [Finset.sum_add_distrib] at hsum
    have hsym :
        (∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
            (if f u = f v then α else β) * (barD v * (w u * w v))
          else 0) =
        (∑ u : V, ∑ v : V,
          if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
            (if f u = f v then α else β) * (barD u * (w u * w v))
          else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      have hc : (G.Adj u v ∧ ¬ c5IsGood (f u) (f v)) ↔ (G.Adj v u ∧ ¬ c5IsGood (f v) (f u)) :=
        ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun hg => h2 hg.symm⟩,
         fun ⟨h1, h2⟩ => ⟨h1.symm, fun hg => h2 hg.symm⟩⟩
      by_cases hb : G.Adj v u ∧ ¬ c5IsGood (f v) (f u)
      · rw [if_pos (hc.mpr hb), if_pos hb]
        by_cases hfeq : f v = f u
        · rw [if_pos hfeq.symm, if_pos hfeq]; ring
        · rw [if_neg (fun h => hfeq h.symm), if_neg hfeq]; ring
      · rw [if_neg (fun h => hb (hc.mp h)), if_neg hb]
    linarith
  have h_vertex_le : ∀ u : V,
      (∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
          (if f u = f v then α else β) * (barD u * (w u * w v))
        else 0) ≤
      (γ * μ) * (w u * barD u) := by
    intro u
    by_cases hwu0 : w u = 0
    · simp [hwu0]
    · have hwu_pos : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hwu0)
      have hsq_sum := c5DirDeg_sum_sq_le_miss hG hw hopt hwu_pos
      have hbad_sum :
          (∑ v : V,
            if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
              (if f u = f v then α else β) * (barD u * (w u * w v))
            else 0) ≤
          (w u * barD u) *
            (α * c5DirDeg G w f (f u) u + β * c5DirDeg G w f (f u + 2) u +
             β * c5DirDeg G w f (f u + 3) u) := by
        unfold c5DirDeg
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hb : G.Adj u v ∧ ¬ c5IsGood (f u) (f v)
        · rw [if_pos hb]
          obtain ⟨hd02, hd03, hd23⟩ := zmod5_bad_distinct (f u)
          rcases zmod5_bad_cases (f u) (f v) hb.2 with hfv | hfv | hfv
          · have n2 : ¬ (G.Adj u v ∧ f v = f u + 2) := fun h => hd02 (hfv.symm.trans h.2)
            have n3 : ¬ (G.Adj u v ∧ f v = f u + 3) := fun h => hd03 (hfv.symm.trans h.2)
            rw [if_pos hfv.symm, if_pos ⟨hb.1, hfv⟩, if_neg n2, if_neg n3]; linarith
          · have n0 : ¬ (G.Adj u v ∧ f v = f u) := fun h => hd02 (h.2.symm.trans hfv)
            have n3 : ¬ (G.Adj u v ∧ f v = f u + 3) := fun h => hd23 (hfv.symm.trans h.2)
            rw [if_neg (fun h => hd02 (h.trans hfv)), if_neg n0, if_pos ⟨hb.1, hfv⟩, if_neg n3]; linarith
          · have n0 : ¬ (G.Adj u v ∧ f v = f u) := fun h => hd03 (h.2.symm.trans hfv)
            have n2 : ¬ (G.Adj u v ∧ f v = f u + 2) := fun h => hd23 (h.2.symm.trans hfv)
            rw [if_neg (fun h => hd03 (h.trans hfv)), if_neg n0, if_neg n2, if_pos ⟨hb.1, hfv⟩]; linarith
        · rw [if_neg hb]
          have hwub_nn : 0 ≤ w u * barD u := mul_nonneg (hw u) (hbarD_nn u)
          refine mul_nonneg hwub_nn (add_nonneg (add_nonneg ?_ ?_) ?_)
          · refine mul_nonneg hα_nn ?_
            split_ifs <;> [exact hw v; exact le_rfl]
          · refine mul_nonneg hβ_nn ?_
            split_ifs <;> [exact hw v; exact le_rfl]
          · refine mul_nonneg hβ_nn ?_
            split_ifs <;> [exact hw v; exact le_rfl]
      let d0 := c5DirDeg G w f (f u) u
      let d2 := c5DirDeg G w f (f u + 2) u
      let d3 := c5DirDeg G w f (f u + 3) u
      have hcs_d : (α * d0 + β * d2 + β * d3) ^ 2 ≤ (γ * μ) ^ 2 := by
        have hlag : (α * d0 + β * d2 + β * d3) ^ 2 ≤
            (α ^ 2 + 2 * β ^ 2) * (d0 ^ 2 + d2 ^ 2 + d3 ^ 2) := by
          have hid : (α ^ 2 + 2 * β ^ 2) * (d0 ^ 2 + d2 ^ 2 + d3 ^ 2) -
              (α * d0 + β * d2 + β * d3) ^ 2 =
            (α * d2 - β * d0) ^ 2 + (α * d3 - β * d0) ^ 2 + (β * d2 - β * d3) ^ 2 := by ring
          linarith [hid, sq_nonneg (α * d2 - β * d0), sq_nonneg (α * d3 - β * d0),
                    sq_nonneg (β * d2 - β * d3)]
        have hmul_cs : (α ^ 2 + 2 * β ^ 2) * (d0 ^ 2 + d2 ^ 2 + d3 ^ 2) ≤
            γ ^ 2 * c5MissWeight G w f := by
          have h1 : (α ^ 2 + 2 * β ^ 2) * (d0 ^ 2 + d2 ^ 2 + d3 ^ 2) ≤
              γ ^ 2 * (d0 ^ 2 + d2 ^ 2 + d3 ^ 2) :=
            mul_le_mul_of_nonneg_right hcs (by positivity)
          have h2 : γ ^ 2 * (d0 ^ 2 + d2 ^ 2 + d3 ^ 2) ≤ γ ^ 2 * c5MissWeight G w f :=
            mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg γ)
          linarith
        have hμ2 : (γ * μ) ^ 2 = γ ^ 2 * c5MissWeight G w f := by
          calc (γ * μ) ^ 2 = γ ^ 2 * μ ^ 2 := by ring
            _ = γ ^ 2 * c5MissWeight G w f := by rw [Real.sq_sqrt hM_nn]
        linarith
      have hlin_d : α * d0 + β * d2 + β * d3 ≤ γ * μ := by
        have hγμ_nn : 0 ≤ γ * μ := mul_nonneg hγ hμ_nn
        nlinarith [hcs_d, hγμ_nn]
      have hm := mul_le_mul_of_nonneg_left hlin_d (mul_nonneg (hw u) (hbarD_nn u))
      linarith
  have h_miss_id : (∑ u : V, w u * barD u) = 2 * c5MissWeight G w f := by
    have hpart_dir : ∀ s : ZMod 5,
        (∑ u : V, w u * (c5PartWeight w f (f u + s) - c5DirDeg G w f (f u + s) u)) =
        ∑ i : ZMod 5, ∑ u : V, ∑ v : V,
          if f u = i ∧ f v = i + s ∧ ¬ G.Adj u v then w u * w v else 0 := by
      intro s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (f u) (fun i _ hne => Finset.sum_eq_zero fun v _ =>
        if_neg (fun h => hne h.1.symm)) (fun h => (h (Finset.mem_univ _)).elim)]
      unfold c5PartWeight c5DirDeg
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : f v = f u + s
      · by_cases ha : G.Adj u v <;> simp [hv, ha]
      · simp [hv]
    have h_plus := hpart_dir 1
    have h_minus := hpart_dir (-1)
    have h_split :
        (∑ u : V, w u * barD u) =
        (∑ u : V, w u * (c5PartWeight w f (f u + (-1)) - c5DirDeg G w f (f u + (-1)) u)) +
        (∑ u : V, w u * (c5PartWeight w f (f u + 1) - c5DirDeg G w f (f u + 1) u)) := by
      dsimp [barD]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq : f u - 1 = f u + (-1) := sub_eq_add_neg _ _
      rw [heq]; ring
    have h_minus_eq :
        (∑ i : ZMod 5, ∑ u : V, ∑ v : V,
          if f u = i ∧ f v = i + (-1) ∧ ¬ G.Adj u v then w u * w v else 0) =
        c5MissWeight G w f := by
      unfold c5MissWeight
      let e : ZMod 5 ≃ ZMod 5 := Equiv.addRight 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← c5MissPair_symm_left G w f j]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hj : j + 1 + (-1) = j := by ring
      have hej : e j = j + 1 := rfl
      by_cases h : f u = j + 1 ∧ f v = j ∧ ¬ G.Adj u v
      · have h' : f u = e j ∧ f v = e j + (-1) ∧ ¬ G.Adj u v := by rw [hej, hj]; exact h
        rw [if_pos h', if_pos h]
      · have h' : ¬ (f u = e j ∧ f v = e j + (-1) ∧ ¬ G.Adj u v) := by rw [hej, hj]; exact h
        rw [if_neg h', if_neg h]
    rw [h_split, h_minus, h_plus, h_minus_eq]
    unfold c5MissWeight c5MissPair
    ring
  have h_sum_u :
      (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
          (if f u = f v then α else β) * (barD u * (w u * w v))
        else 0) ≤
      (γ * μ) * (2 * c5MissWeight G w f) := by
    rw [← h_miss_id, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => h_vertex_le u
  calc (1 / 2 : ℝ) * (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
          (if f u = f v then k_int else k_ch) * (w u * w v)
        else 0)
      ≤ (γ * μ) * (2 * c5MissWeight G w f) := h_one_sided.trans h_sum_u
    _ = (2 * γ) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := by dsimp [μ]; ring

/-- Superlinear bound `c5BadWeight ≤ (200 / 13) * c5MissWeight * √c5MissWeight` for any locally
optimal `C₅`-coloring with part weights `≥ 39 / 200`. -/
lemma c5BadWeight_le_of_localOpt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {f : V → ZMod 5}
    (hopt : c5LocalOpt G w f) (hpart : ∀ i : ZMod 5, (39 / 200 : ℝ) ≤ c5PartWeight w f i) :
    c5BadWeight G w f ≤
      (200 / 13 : ℝ) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := by
  classical
  have h := c5WeightedBad_le_of_localOpt hG hw hopt hpart 1 1 (100 / 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : c5BadWeight G w f = (1 / 2 : ℝ) * (∑ u : V, ∑ v : V,
      if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
        (if f u = f v then (1 : ℝ) else 1) * (w u * w v)
      else 0) := by
    unfold c5BadWeight
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hb : G.Adj u v ∧ ¬ c5IsGood (f u) (f v)
    · rw [if_pos hb, if_pos hb]; split_ifs <;> ring
    · rw [if_neg hb, if_neg hb]
  rw [heq]
  calc (1 / 2 : ℝ) * (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
          (if f u = f v then (1 : ℝ) else 1) * (w u * w v)
        else 0)
      ≤ (2 * (100 / 13 : ℝ)) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := h
    _ = (200 / 13 : ℝ) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := by ring

/-- Superlinear bound `c5BadWeight52 ≤ 52 * c5MissWeight * √c5MissWeight` for any locally
optimal `C₅`-coloring with part weights `≥ 39 / 200`. -/
lemma c5BadWeight52_le_of_localOpt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {f : V → ZMod 5}
    (hopt : c5LocalOpt G w f) (hpart : ∀ i : ZMod 5, (39 / 200 : ℝ) ≤ c5PartWeight w f i) :
    c5BadWeight52 G w f ≤
      (52 : ℝ) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := by
  classical
  have h := c5WeightedBad_le_of_localOpt hG hw hopt hpart 5 3 26
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold c5BadWeight52
  calc (1 / 2 : ℝ) * (∑ u : V, ∑ v : V,
        if G.Adj u v ∧ ¬ c5IsGood (f u) (f v) then
          (if f u = f v then (5 : ℝ) else 3) * (w u * w v)
        else 0)
      ≤ (2 * (26 : ℝ)) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := h
    _ = (52 : ℝ) * c5MissWeight G w f * Real.sqrt (c5MissWeight G w f) := by ring

private lemma c5_unsplit_algebra (a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 M B B52 : ℝ)
    (ha_sum : a0 + a1 + a2 + a3 + a4 = 1)
    (ha0 : |a0 - 1 / 5| ≤ 1 / 200) (ha1 : |a1 - 1 / 5| ≤ 1 / 200)
    (ha2 : |a2 - 1 / 5| ≤ 1 / 200) (ha3 : |a3 - 1 / 5| ≤ 1 / 200)
    (ha4 : |a4 - 1 / 5| ≤ 1 / 200)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (hm4 : 0 ≤ m4)
    (hM_eq : M = m0 + m1 + m2 + m3 + m4) (hM_le : M ≤ 1 / 8000)
    (hB_pos : 0 < B) (hB_super : B ≤ (200 / 13) * M * Real.sqrt M)
    (hB52_super : B52 ≤ 52 * M * Real.sqrt M)
    (hc0 : 1 / 25 < a0 * a1 - m0 + B) (hc1 : 1 / 25 < a1 * a2 - m1 + B)
    (hc2 : 1 / 25 < a2 * a3 - m2 + B) (hc3 : 1 / 25 < a3 * a4 - m3 + B)
    (hc4 : 1 / 25 < a4 * a0 - m4 + B)
    (hsum5 : 1 / 5 < (a0 * a1 - m0) + (a1 * a2 - m1) + (a2 * a3 - m2) +
                     (a3 * a4 - m3) + (a4 * a0 - m4) + B52) : False := by
  have hM_nn : 0 ≤ M := by linarith
  have hsqrt_le : Real.sqrt M ≤ (1 / 88 : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hB_small : B ≤ 1 / 5600 := by
    have hm_sqrt : (200 / 13 : ℝ) * M * Real.sqrt M ≤ (200 / 13 : ℝ) * M * (1 / 88) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    linarith
  obtain ⟨b0, hb0_def⟩ : ∃ b0 : ℝ, b0 = 5 * a0 - 1 := ⟨_, rfl⟩
  obtain ⟨b1, hb1_def⟩ : ∃ b1 : ℝ, b1 = 5 * a1 - 1 := ⟨_, rfl⟩
  obtain ⟨b2, hb2_def⟩ : ∃ b2 : ℝ, b2 = 5 * a2 - 1 := ⟨_, rfl⟩
  obtain ⟨b3, hb3_def⟩ : ∃ b3 : ℝ, b3 = 5 * a3 - 1 := ⟨_, rfl⟩
  obtain ⟨b4, hb4_def⟩ : ∃ b4 : ℝ, b4 = 5 * a4 - 1 := ⟨_, rfl⟩
  have hb_sum : b0 + b1 + b2 + b3 + b4 = 0 := by linarith
  have hb0_abs : -1 / 40 ≤ b0 ∧ b0 ≤ 1 / 40 := by
    have h := abs_le.mp ha0; constructor <;> linarith
  have hb1_abs : -1 / 40 ≤ b1 ∧ b1 ≤ 1 / 40 := by
    have h := abs_le.mp ha1; constructor <;> linarith
  have hb2_abs : -1 / 40 ≤ b2 ∧ b2 ≤ 1 / 40 := by
    have h := abs_le.mp ha2; constructor <;> linarith
  have hb3_abs : -1 / 40 ≤ b3 ∧ b3 ≤ 1 / 40 := by
    have h := abs_le.mp ha3; constructor <;> linarith
  have hb4_abs : -1 / 40 ≤ b4 ∧ b4 ≤ 1 / 40 := by
    have h := abs_le.mp ha4; constructor <;> linarith
  have hs_id : ∀ x y bx by_ : ℝ, bx = 5 * x - 1 → by_ = 5 * y - 1 →
      25 * (x * y) - 1 = bx + by_ + bx * by_ := fun x y bx by_ hx hy => by subst hx hy; ring
  have hs0 : 25 * (m0 - B) < b0 + b1 + b0 * b1 := by linarith [hs_id a0 a1 b0 b1 hb0_def hb1_def]
  have hs1 : 25 * (m1 - B) < b1 + b2 + b1 * b2 := by linarith [hs_id a1 a2 b1 b2 hb1_def hb2_def]
  have hs2 : 25 * (m2 - B) < b2 + b3 + b2 * b3 := by linarith [hs_id a2 a3 b2 b3 hb2_def hb3_def]
  have hs3 : 25 * (m3 - B) < b3 + b4 + b3 * b4 := by linarith [hs_id a3 a4 b3 b4 hb3_def hb4_def]
  have hs4 : 25 * (m4 - B) < b4 + b0 + b4 * b0 := by linarith [hs_id a4 a0 b4 b0 hb4_def hb0_def]
  obtain ⟨S2, hS2_def⟩ : ∃ S2 : ℝ, S2 = b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 := ⟨_, rfl⟩
  have hS2_nn : 0 ≤ S2 := by rw [hS2_def]; positivity
  have hS2_small : S2 ≤ 1 / 320 := by
    have sq_le : ∀ x : ℝ, -1 / 40 ≤ x ∧ x ≤ 1 / 40 → x ^ 2 ≤ 1 / 1600 := fun x hx => by
      nlinarith only [hx.1, hx.2]
    linarith only [hS2_def, sq_le _ hb0_abs, sq_le _ hb1_abs, sq_le _ hb2_abs, sq_le _ hb3_abs, sq_le _ hb4_abs]
  have hβ_step : ∀ (x0 x1 x2 x3 x4 u1 u3 : ℝ),
      x0 + x1 + x2 + x3 + x4 = 0 →
      25 * (u1 - B) < x1 + x2 + x1 * x2 →
      25 * (u3 - B) < x3 + x4 + x3 * x4 →
      0 ≤ u1 → 0 ≤ u3 →
      S2 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 →
      x0 < 50 * B + (1 / 2) * S2 := by
    intro x0 x1 x2 x3 x4 u1 u3 hsum h1 h3 hu1 hu3 hS
    have hq1 : 2 * (x1 * x2) ≤ x1 ^ 2 + x2 ^ 2 := by linarith only [sq_nonneg (x1 - x2)]
    have hq3 : 2 * (x3 * x4) ≤ x3 ^ 2 + x4 ^ 2 := by linarith only [sq_nonneg (x3 - x4)]
    linarith only [hsum, h1, h3, hu1, hu3, hS, hq1, hq3, sq_nonneg x0]
  have hb0 : b0 < 50 * B + (1 / 2) * S2 := hβ_step b0 b1 b2 b3 b4 m1 m3 hb_sum hs1 hs3 hm1 hm3 hS2_def
  have hb1 : b1 < 50 * B + (1 / 2) * S2 := hβ_step b1 b2 b3 b4 b0 m2 m4 (by linarith only [hb_sum]) hs2 hs4 hm2 hm4 (by linarith only [hS2_def])
  have hb2 : b2 < 50 * B + (1 / 2) * S2 := hβ_step b2 b3 b4 b0 b1 m3 m0 (by linarith only [hb_sum]) hs3 hs0 hm3 hm0 (by linarith only [hS2_def])
  have hb3 : b3 < 50 * B + (1 / 2) * S2 := hβ_step b3 b4 b0 b1 b2 m4 m1 (by linarith only [hb_sum]) hs4 hs1 hm4 hm1 (by linarith only [hS2_def])
  have hb4 : b4 < 50 * B + (1 / 2) * S2 := hβ_step b4 b0 b1 b2 b3 m0 m2 (by linarith only [hb_sum]) hs0 hs2 hm0 hm2 (by linarith only [hS2_def])
  have hβ_lo : ∀ (x0 x1 x2 x3 x4 u0 : ℝ),
      25 * (u0 - B) < x0 + x1 + x0 * x1 →
      0 ≤ u0 →
      x1 < 50 * B + (1 / 2) * S2 →
      S2 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 →
      -(75 * B + S2) < x0 := by
    intro x0 x1 x2 x3 x4 u0 h0 hu0 hx1 hS
    have hq : 2 * (x0 * x1) ≤ x0 ^ 2 + x1 ^ 2 := by linarith only [sq_nonneg (x0 - x1)]
    linarith only [h0, hu0, hx1, hS, hq, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4]
  have hlo0 := hβ_lo b0 b1 b2 b3 b4 m0 hs0 hm0 hb1 hS2_def
  have hlo1 := hβ_lo b1 b2 b3 b4 b0 m1 hs1 hm1 hb2 (by linarith only [hS2_def])
  have hlo2 := hβ_lo b2 b3 b4 b0 b1 m2 hs2 hm2 hb3 (by linarith only [hS2_def])
  have hlo3 := hβ_lo b3 b4 b0 b1 b2 m3 hs3 hm3 hb4 (by linarith only [hS2_def])
  have hlo4 := hβ_lo b4 b0 b1 b2 b3 m4 hs4 hm4 hb0 (by linarith only [hS2_def])
  have hβ_sq_lt : ∀ x : ℝ, -(75 * B + S2) < x → x < 75 * B + S2 →
      x ^ 2 < (75 * B + S2) ^ 2 := fun x hlo hhi => by nlinarith only [hlo, hhi]
  have hsq0 := hβ_sq_lt b0 hlo0 (by linarith only [hb0, hB_pos, hS2_nn])
  have hsq1 := hβ_sq_lt b1 hlo1 (by linarith only [hb1, hB_pos, hS2_nn])
  have hsq2 := hβ_sq_lt b2 hlo2 (by linarith only [hb2, hB_pos, hS2_nn])
  have hsq3 := hβ_sq_lt b3 hlo3 (by linarith only [hb3, hB_pos, hS2_nn])
  have hsq4 := hβ_sq_lt b4 hlo4 (by linarith only [hb4, hB_pos, hS2_nn])
  have hS2_quad : S2 < 28125 * B ^ 2 + 750 * B * S2 + 5 * S2 ^ 2 := by
    have hexp : 5 * (75 * B + S2) ^ 2 = 28125 * B ^ 2 + 750 * B * S2 + 5 * S2 ^ 2 := by ring
    linarith only [hS2_def, hsq0, hsq1, hsq2, hsq3, hsq4, hexp]
  have hS2_B2 : S2 < 34000 * B ^ 2 := by
    have hBS : 750 * B * S2 ≤ (15 / 112) * S2 := by nlinarith only [hB_small, hS2_nn]
    have hSS : 5 * S2 ^ 2 ≤ (1 / 64) * S2 := by nlinarith only [hS2_small, hS2_nn]
    linarith only [hS2_quad, hBS, hSS, sq_nonneg B]
  have hM_lt_comb : M < B52 + (1 / 4) * B := by
    have hsum_all : 25 * M - 25 * B52 < b0 * b1 + b1 * b2 + b2 * b3 + b3 * b4 + b4 * b0 := by
      linarith [hsum5, hM_eq, hb_sum,
        hs_id a0 a1 b0 b1 hb0_def hb1_def,
        hs_id a1 a2 b1 b2 hb1_def hb2_def,
        hs_id a2 a3 b2 b3 hb2_def hb3_def,
        hs_id a3 a4 b3 b4 hb3_def hb4_def,
        hs_id a4 a0 b4 b0 hb4_def hb0_def]
    have hcyc_le : b0 * b1 + b1 * b2 + b2 * b3 + b3 * b4 + b4 * b0 ≤ S2 := by
      linarith only [hS2_def, sq_nonneg (b0 - b1), sq_nonneg (b1 - b2), sq_nonneg (b2 - b3),
                     sq_nonneg (b3 - b4), sq_nonneg (b4 - b0)]
    have hS2_le_B : S2 ≤ (25 / 4) * B := by nlinarith only [hS2_B2, hB_small, hB_pos]
    linarith only [hsum_all, hcyc_le, hS2_le_B]
  have hM_pos : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := le_antisymm (le_of_not_gt hM0) hM_nn
    rw [hMeq] at hB_super
    simp at hB_super
    linarith only [hB_pos, hB_super]
  have h_sq_contra : M ^ 2 < 7744 * M ^ 3 := by
    have h88 : M < 88 * M * Real.sqrt M := by
      have hMsqrt_nn : 0 ≤ M * Real.sqrt M := mul_nonneg hM_nn (Real.sqrt_nonneg M)
      linarith only [hM_lt_comb, hB_super, hB52_super, hMsqrt_nn]
    have hsq_M : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_nn
    nlinarith only [h88, hsq_M, hM_pos, Real.sqrt_nonneg M]
  nlinarith only [h_sq_contra, sq_pos_of_pos hM_pos, hM_le]

/-- **Theorem 1 (Near-`C₅` Locally Optimal Coloring Bound)**:
Every triangle-free weighted graph admitting a locally optimal `C₅`-coloring with
`|a_i - 1 / 5| ≤ 1 / 200` and `c5MissWeight ≤ 1 / 8000` has a boolean cut of weight `≤ 1 / 25`. -/
theorem exists_bool_cut_le_of_c5LocalOpt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw_sum : ∑ v : V, w v = 1) {f : V → ZMod 5} (hopt : c5LocalOpt G w f)
    (hpart : ∀ i : ZMod 5, |c5PartWeight w f i - 1 / 5| ≤ 1 / 200)
    (hmiss : c5MissWeight G w f ≤ 1 / 8000) :
    ∃ c : V → Bool, monoWeight G w c ≤ 1 / 25 := by
  have ha_nn : ∀ i : ZMod 5, 0 ≤ c5PartWeight w f i := fun i => c5PartWeight_nonneg hw f i
  have ha_sum : c5PartWeight w f 0 + c5PartWeight w f 1 + c5PartWeight w f 2 +
      c5PartWeight w f 3 + c5PartWeight w f 4 = 1 := by
    have hs := sum_c5PartWeight w f
    rw [sum_zmod5_eq, hw_sum] at hs
    exact hs
  have ha_ge : ∀ i : ZMod 5, (39 / 200 : ℝ) ≤ c5PartWeight w f i := fun i => by
    have h := (abs_le.mp (hpart i)).1
    linarith
  have hm_nn : ∀ i : ZMod 5, 0 ≤ c5MissPair G w f i := fun i => c5MissPair_nonneg G hw f i
  have hB_nn : 0 ≤ c5BadWeight G w f := c5BadWeight_nonneg G hw f
  have h01 : (0 + 1 : ZMod 5) = 1 := by decide
  have h12 : (1 + 1 : ZMod 5) = 2 := by decide
  have h23 : (2 + 1 : ZMod 5) = 3 := by decide
  have h34 : (3 + 1 : ZMod 5) = 4 := by decide
  have h40 : (4 + 1 : ZMod 5) = 0 := by decide
  by_cases hB0 : c5BadWeight G w f = 0
  · rcases c5_cyclic_prod_le (c5PartWeight w f 0) (c5PartWeight w f 1) (c5PartWeight w f 2)
        (c5PartWeight w f 3) (c5PartWeight w f 4)
        (ha_nn 0) (ha_nn 1) (ha_nn 2) (ha_nn 3) (ha_nn 4) ha_sum with h0 | h1 | h2 | h3 | h4
    · refine ⟨c5Cut f 0, (monoWeight_c5Cut_le G w hw f 0).trans ?_⟩
      rw [h01]; linarith [hm_nn 0]
    · refine ⟨c5Cut f 1, (monoWeight_c5Cut_le G w hw f 1).trans ?_⟩
      rw [h12]; linarith [hm_nn 1]
    · refine ⟨c5Cut f 2, (monoWeight_c5Cut_le G w hw f 2).trans ?_⟩
      rw [h23]; linarith [hm_nn 2]
    · refine ⟨c5Cut f 3, (monoWeight_c5Cut_le G w hw f 3).trans ?_⟩
      rw [h34]; linarith [hm_nn 3]
    · refine ⟨c5Cut f 4, (monoWeight_c5Cut_le G w hw f 4).trans ?_⟩
      rw [h40]; linarith [hm_nn 4]
  · have hB_pos : 0 < c5BadWeight G w f := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    by_contra! hall
    have hcut : ∀ k : ZMod 5, 1 / 25 < c5PartWeight w f k * c5PartWeight w f (k + 1) -
        c5MissPair G w f k + c5BadWeight G w f := fun k =>
      (hall (c5Cut f k)).trans_le (monoWeight_c5Cut_le G w hw f k)
    have hc0 := hcut 0; rw [h01] at hc0
    have hc1 := hcut 1; rw [h12] at hc1
    have hc2 := hcut 2; rw [h23] at hc2
    have hc3 := hcut 3; rw [h34] at hc3
    have hc4 := hcut 4; rw [h40] at hc4
    have hsum_cuts : 1 / 5 <
        (c5PartWeight w f 0 * c5PartWeight w f 1 - c5MissPair G w f 0) +
        (c5PartWeight w f 1 * c5PartWeight w f 2 - c5MissPair G w f 1) +
        (c5PartWeight w f 2 * c5PartWeight w f 3 - c5MissPair G w f 2) +
        (c5PartWeight w f 3 * c5PartWeight w f 4 - c5MissPair G w f 3) +
        (c5PartWeight w f 4 * c5PartWeight w f 0 - c5MissPair G w f 4) +
        c5BadWeight52 G w f := by
      have hs5 := sum_monoWeight_c5Cut_le G w hw f
      rw [sum_zmod5_eq (fun k => monoWeight G w (c5Cut f k)),
          sum_zmod5_eq (fun k => c5PartWeight w f k * c5PartWeight w f (k + 1) - c5MissPair G w f k),
          h01, h12, h23, h34, h40] at hs5
      linarith [hall (c5Cut f 0), hall (c5Cut f 1), hall (c5Cut f 2), hall (c5Cut f 3), hall (c5Cut f 4), hs5]
    have hM_sum : c5MissWeight G w f = c5MissPair G w f 0 + c5MissPair G w f 1 +
        c5MissPair G w f 2 + c5MissPair G w f 3 + c5MissPair G w f 4 := by
      unfold c5MissWeight; exact sum_zmod5_eq _
    exact c5_unsplit_algebra
      (c5PartWeight w f 0) (c5PartWeight w f 1) (c5PartWeight w f 2)
      (c5PartWeight w f 3) (c5PartWeight w f 4)
      (c5MissPair G w f 0) (c5MissPair G w f 1) (c5MissPair G w f 2)
      (c5MissPair G w f 3) (c5MissPair G w f 4)
      (c5MissWeight G w f) (c5BadWeight G w f) (c5BadWeight52 G w f)
      ha_sum (hpart 0) (hpart 1) (hpart 2) (hpart 3) (hpart 4)
      (hm_nn 0) (hm_nn 1) (hm_nn 2) (hm_nn 3) (hm_nn 4)
      hM_sum hmiss hB_pos (c5BadWeight_le_of_localOpt hG hw hopt ha_ge)
      (c5BadWeight52_le_of_localOpt hG hw hopt ha_ge)
      hc0 hc1 hc2 hc3 hc4 hsum_cuts

end NearC5Coloring

section CycleDefectToColoring

/-- A 5-tuple `u : ZMod 5 → V` forms a cyclic 5-walk in `G`. -/
def isC5Walk {V : Type*} (G : SimpleGraph V) (u : ZMod 5 → V) : Prop :=
  ∀ i : ZMod 5, G.Adj (u i) (u (i + 1))

/-- Part `W_i(u)` induced by a 5-walk `u`: vertices adjacent to both `u (i - 1)` and `u (i + 1)`. -/
def inW {V : Type*} (G : SimpleGraph V) (u : ZMod 5 → V) (i : ZMod 5) (x : V) : Prop :=
  G.Adj x (u (i - 1)) ∧ G.Adj x (u (i + 1))

private lemma zmod5_pair_consec (i j : ZMod 5) (hne : i ≠ j) :
    ∃ k : ZMod 5, ((k = i - 1 ∨ k = i + 1) ∨ (k = j - 1 ∨ k = j + 1)) ∧
      ((k + 1 = i - 1 ∨ k + 1 = i + 1) ∨ (k + 1 = j - 1 ∨ k + 1 = j + 1)) := by
  revert i j; decide

private lemma zmod5_common_nbr (i k : ZMod 5) (h1 : k ≠ i - 1) (h2 : k ≠ i + 1) :
    ∃ m : ZMod 5, (m = i - 1 ∨ m = i + 1) ∧ (m = k - 1 ∨ m = k + 1) := by
  revert i k; decide

private lemma zmod5_ne_cases (i c : ZMod 5) (hne : c ≠ i) :
    c = i + 1 ∨ c = i + 2 ∨ c = i + 3 ∨ c = i + 4 := by
  revert i c; decide

/-- In a triangle-free graph, the five neighborhood parts `W_i(u)` of a 5-walk are pairwise disjoint. -/
lemma inW_disjoint {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {u : ZMod 5 → V} (hwalk : isC5Walk G u) {i j : ZMod 5} (hne : i ≠ j) {x : V}
    (hi : inW G u i x) (hj : inW G u j x) : False := by
  classical
  obtain ⟨k, hk0, hk1⟩ := zmod5_pair_consec i j hne
  have hxk : G.Adj x (u k) := by
    rcases hk0 with (h | h) | (h | h) <;> rw [h]
    · exact hi.1
    · exact hi.2
    · exact hj.1
    · exact hj.2
  have hxk1 : G.Adj x (u (k + 1)) := by
    rcases hk1 with (h | h) | (h | h) <;> rw [h]
    · exact hi.1
    · exact hi.2
    · exact hj.1
    · exact hj.2
  exact no_triangle_of_cliqueFree_three hG hxk hxk1 (hwalk k)

/-- In a triangle-free graph, no edges exist between `W_i(u)` and `W_k(u)` when `k ∉ {i - 1, i + 1}`. -/
lemma inW_not_adj {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {u : ZMod 5 → V} {i k : ZMod 5} (h1 : k ≠ i - 1) (h2 : k ≠ i + 1)
    {x y : V} (hx : inW G u i x) (hy : inW G u k y) : ¬ G.Adj x y := by
  classical
  intro hxy
  obtain ⟨m, hm_i, hm_k⟩ := zmod5_common_nbr i k h1 h2
  have hxm : G.Adj x (u m) := by rcases hm_i with rfl | rfl; exact hx.1; exact hx.2
  have hym : G.Adj y (u m) := by rcases hm_k with rfl | rfl; exact hy.1; exact hy.2
  exact no_triangle_of_cliqueFree_three hG hxy hxm hym

open Classical in
/-- Weight of `W_i(u)`. -/
noncomputable def wW {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) (i : ZMod 5) : ℝ :=
  ∑ x : V, if inW G u i x then w x else 0

/-- Uncovered vertex weight `1 - ∑ i, w(W_i(u))`. -/
noncomputable def tauDefect {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) : ℝ :=
  1 - ∑ i : ZMod 5, wW G w u i

open Classical in
/-- Missing consecutive edge weight between `W_i(u)` and `W_{i+1}(u)`. -/
noncomputable def etaDefect {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) : ℝ :=
  ∑ i : ZMod 5, ∑ x : V, ∑ y : V,
    if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then w x * w y else 0

/-- Part-balance squared defect `∑ i, (w(W_i(u)) - 1 / 5) ^ 2`. -/
noncomputable def balDefect {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) : ℝ :=
  ∑ i : ZMod 5, (wW G w u i - 1 / 5) ^ 2

/-- Combined 7-vertex quadratic `C₅`-defect of a 5-tuple `u`. -/
noncomputable def c5CycleDefect {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) : ℝ :=
  tauDefect G w u + etaDefect G w u + balDefect G w u

open Classical in
/-- Missing neighbor weight of `x` inside `W_j(u)`. -/
noncomputable def missDegW {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) (j : ZMod 5) (x : V) : ℝ :=
  ∑ y : V, if inW G u j y ∧ ¬ G.Adj x y then w y else 0

/-- Good core `W_i^good(u)` of vertices in `W_i(u)` missing `≤ 9 / 50` weight in `W_{i-1} ∪ W_{i+1}`. -/
def inWGood {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) (i : ZMod 5) (x : V) : Prop :=
  inW G u i x ∧ missDegW G w u (i - 1) x + missDegW G w u (i + 1) x ≤ 9 / 50

lemma missDegW_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (u : ZMod 5 → V) (j : ZMod 5) (x : V) :
    0 ≤ missDegW G w u j x := by
  classical
  unfold missDegW
  exact Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hw y; exact le_rfl]

lemma etaDefect_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (u : ZMod 5 → V) :
    0 ≤ etaDefect G w u := by
  classical
  unfold etaDefect
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs <;> [exact mul_nonneg (hw x) (hw y); exact le_rfl]

lemma balDefect_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) :
    0 ≤ balDefect G w u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

open Classical in
private lemma vertex_wW_partition {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (w : V → ℝ) {u : ZMod 5 → V} (hwalk : isC5Walk G u) (x : V) :
    (∑ i : ZMod 5, if inW G u i x then w x else 0) +
      (if ∃ i : ZMod 5, inW G u i x then 0 else w x) = w x := by
  by_cases hex : ∃ i : ZMod 5, inW G u i x
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [if_pos ⟨i₀, hi₀⟩, add_zero]
    rw [Finset.sum_eq_single i₀ (fun j _ hj => if_neg (fun hjx =>
      inW_disjoint hG hwalk hj.symm hi₀ hjx)) (fun h => (h (Finset.mem_univ _)).elim)]
    exact if_pos hi₀
  · rw [if_neg hex]
    have hzero : (∑ i : ZMod 5, if inW G u i x then w x else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (fun hjx => hex ⟨j, hjx⟩)
    rw [hzero, zero_add]

open Classical in
lemma tauDefect_eq_uncovered {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw_sum : ∑ v : V, w v = 1)
    {u : ZMod 5 → V} (hwalk : isC5Walk G u) :
    tauDefect G w u = ∑ x : V, if ∃ i : ZMod 5, inW G u i x then 0 else w x := by
  unfold tauDefect wW
  rw [Finset.sum_comm]
  have hsum : (∑ x : V, ((∑ i : ZMod 5, if inW G u i x then w x else 0) +
      (if ∃ i : ZMod 5, inW G u i x then 0 else w x))) = 1 := by
    simp_rw [vertex_wW_partition hG w hwalk]
    exact hw_sum
  rw [Finset.sum_add_distrib] at hsum
  linarith

lemma tauDefect_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : V, w v = 1)
    {u : ZMod 5 → V} (hwalk : isC5Walk G u) :
    0 ≤ tauDefect G w u := by
  classical
  rw [tauDefect_eq_uncovered hG hw_sum hwalk]
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact le_rfl; exact hw x]

open Classical in
private lemma sum_missDegW_eq_two_eta {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) :
    (∑ i : ZMod 5, ∑ x : V,
      if inW G u i x then w x * (missDegW G w u (i - 1) x + missDegW G w u (i + 1) x) else 0) =
    2 * etaDefect G w u := by
  have hsplit :
      (∑ i : ZMod 5, ∑ x : V,
        if inW G u i x then w x * (missDegW G w u (i - 1) x + missDegW G w u (i + 1) x) else 0) =
      (∑ i : ZMod 5, ∑ x : V, if inW G u i x then w x * missDegW G w u (i - 1) x else 0) +
      (∑ i : ZMod 5, ∑ x : V, if inW G u i x then w x * missDegW G w u (i + 1) x else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : inW G u i x
    · rw [if_pos hx, if_pos hx, if_pos hx]; ring
    · rw [if_neg hx, if_neg hx, if_neg hx, add_zero]
  have h_plus :
      (∑ i : ZMod 5, ∑ x : V, if inW G u i x then w x * missDegW G w u (i + 1) x else 0) =
      etaDefect G w u := by
    unfold etaDefect missDegW
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : inW G u i x
    · rw [if_pos hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : inW G u (i + 1) y ∧ ¬ G.Adj x y
      · rw [if_pos hy, if_pos ⟨hx, hy.1, hy.2⟩]
      · rw [if_neg hy, if_neg (fun h => hy ⟨h.2.1, h.2.2⟩), mul_zero]
    · rw [if_neg hx]
      symm
      exact Finset.sum_eq_zero fun y _ => if_neg (fun h => hx h.1)
  have h_minus :
      (∑ i : ZMod 5, ∑ x : V, if inW G u i x then w x * missDegW G w u (i - 1) x else 0) =
      etaDefect G w u := by
    unfold etaDefect missDegW
    let e : ZMod 5 ≃ ZMod 5 := Equiv.addRight 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hej : e j = j + 1 := rfl
    have hj1 : j + 1 - 1 = j := by ring
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : inW G u (e j) y
    · rw [if_pos hy, Finset.mul_sum]
      have hy' : inW G u (j + 1) y := by rwa [hej] at hy
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : inW G u j x ∧ ¬ G.Adj x y
      · have hx' : inW G u (e j - 1) x ∧ ¬ G.Adj y x := by
          rw [hej, hj1]; exact ⟨hx.1, fun ha => hx.2 ha.symm⟩
        rw [if_pos hx', if_pos ⟨hx.1, hy', hx.2⟩]; ring
      · have hx' : ¬ (inW G u (e j - 1) x ∧ ¬ G.Adj y x) := by
          rw [hej, hj1]; exact fun ⟨h1, h2⟩ => hx ⟨h1, fun ha => h2 ha.symm⟩
        rw [if_neg hx', mul_zero, if_neg (fun h => hx ⟨h.1, h.2.2⟩)]
    · rw [if_neg hy]
      have hy' : ¬ inW G u (j + 1) y := by rwa [hej] at hy
      symm
      exact Finset.sum_eq_zero fun x _ => if_neg (fun h => hy' h.2.1)
  linarith [hsplit, h_plus, h_minus]

/-- A vertex is pinned when it belongs to `W_i^good(u)` for some `i : ZMod 5`. -/
def isPinned {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) (x : V) : Prop :=
  ∃ i : ZMod 5, inWGood G w u i x

open Classical in
/-- Total weight of unpinned vertices `V \ ⋃ i, W_i^good(u)`. -/
noncomputable def wUnpinned {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (u : ZMod 5 → V) : ℝ :=
  ∑ x : V, if isPinned G w u x then 0 else w x

lemma inWGood_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {w : V → ℝ} {u : ZMod 5 → V} (hwalk : isC5Walk G u) {i j : ZMod 5} (hne : i ≠ j) {x : V}
    (hi : inWGood G w u i x) (hj : inWGood G w u j x) : False :=
  inW_disjoint hG hwalk hne hi.1 hj.1

lemma wUnpinned_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (u : ZMod 5 → V) :
    0 ≤ wUnpinned G w u := by
  classical
  unfold wUnpinned
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact le_rfl; exact hw x]

open Classical in
private lemma wUnpinned_le_tau_add_eta {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : V, w v = 1)
    {u : ZMod 5 → V} (hwalk : isC5Walk G u) :
    wUnpinned G w u ≤ tauDefect G w u + (100 / 9 : ℝ) * etaDefect G w u := by
  have hv_good : ∀ x : V,
      (∑ i : ZMod 5, if inWGood G w u i x then w x else 0) +
        (if isPinned G w u x then 0 else w x) = w x := fun x => by
    by_cases hp : isPinned G w u x
    · obtain ⟨i₀, hi₀⟩ := hp
      rw [if_pos ⟨i₀, hi₀⟩, add_zero]
      rw [Finset.sum_eq_single i₀ (fun j _ hj => if_neg (fun hjx =>
        inWGood_disjoint hG hwalk hj.symm hi₀ hjx)) (fun h => (h (Finset.mem_univ _)).elim)]
      exact if_pos hi₀
    · rw [if_neg hp]
      have hz : (∑ i : ZMod 5, if inWGood G w u i x then w x else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (fun hjx => hp ⟨j, hjx⟩)
      rw [hz, zero_add]
  have hsum_good :
      (∑ i : ZMod 5, ∑ x : V, if inWGood G w u i x then w x else 0) + wUnpinned G w u = 1 := by
    unfold wUnpinned
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp_rw [hv_good]
    exact hw_sum
  have hsplit_W : ∀ i : ZMod 5,
      wW G w u i = (∑ x : V, if inWGood G w u i x then w x else 0) +
        (∑ x : V, if inW G u i x ∧ ¬ (missDegW G w u (i - 1) x + missDegW G w u (i + 1) x ≤ 9 / 50)
                 then w x else 0) := fun i => by
    unfold wW inWGood
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : inW G u i x
    · by_cases hm : missDegW G w u (i - 1) x + missDegW G w u (i + 1) x ≤ 9 / 50
      · rw [if_pos hx, if_pos ⟨hx, hm⟩, if_neg (fun h => h.2 hm), add_zero]
      · rw [if_pos hx, if_neg (fun h => hm h.2), if_pos ⟨hx, hm⟩, zero_add]
    · rw [if_neg hx, if_neg (fun h => hx h.1), if_neg (fun h => hx h.1), add_zero]
  have hwUnp_eq :
      wUnpinned G w u = tauDefect G w u +
        ∑ i : ZMod 5, ∑ x : V,
          if inW G u i x ∧ ¬ (missDegW G w u (i - 1) x + missDegW G w u (i + 1) x ≤ 9 / 50)
          then w x else 0 := by
    unfold tauDefect
    have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hsplit_W i)
    rw [Finset.sum_add_distrib] at hs
    linarith [hsum_good, hs]
  have hmarkov :
      (∑ i : ZMod 5, ∑ x : V,
        if inW G u i x ∧ ¬ (missDegW G w u (i - 1) x + missDegW G w u (i + 1) x ≤ 9 / 50)
        then w x else 0) ≤
      (50 / 9 : ℝ) * (∑ i : ZMod 5, ∑ x : V,
        if inW G u i x then w x * (missDegW G w u (i - 1) x + missDegW G w u (i + 1) x) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : inW G u i x ∧ ¬ (missDegW G w u (i - 1) x + missDegW G w u (i + 1) x ≤ 9 / 50)
    · rw [if_pos h, if_pos h.1]
      have hgt : (9 / 50 : ℝ) < missDegW G w u (i - 1) x + missDegW G w u (i + 1) x := not_le.mp h.2
      have h1 : (1 : ℝ) ≤ (50 / 9 : ℝ) * (missDegW G w u (i - 1) x + missDegW G w u (i + 1) x) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (hw x)
      linarith
    · rw [if_neg h]
      by_cases hx : inW G u i x
      · rw [if_pos hx]
        exact mul_nonneg (by norm_num) (mul_nonneg (hw x)
          (add_nonneg (missDegW_nonneg G hw u _ x) (missDegW_nonneg G hw u _ x)))
      · rw [if_neg hx, mul_zero]
  rw [sum_missDegW_eq_two_eta] at hmarkov
  linarith [hwUnp_eq, hmarkov]

private lemma zmod5_bad_not_good_nbr (i : ZMod 5) :
    (i ≠ i - 1 ∧ i ≠ i + 1) ∧
    (i + 2 ≠ i - 1 ∧ i + 2 ≠ i + 1) ∧
    (i + 3 ≠ i - 1 ∧ i + 3 ≠ i + 1) := by
  revert i; decide

private lemma zmod5_cases_five (i : ZMod 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i; decide

private lemma zmod5_ne_table :
    (0 : ZMod 5) ≠ 1 ∧ (0 : ZMod 5) ≠ 2 ∧ (0 : ZMod 5) ≠ 3 ∧ (0 : ZMod 5) ≠ 4 ∧
    (1 : ZMod 5) ≠ 2 ∧ (1 : ZMod 5) ≠ 3 ∧ (1 : ZMod 5) ≠ 4 ∧
    (2 : ZMod 5) ≠ 3 ∧ (2 : ZMod 5) ≠ 4 ∧ (3 : ZMod 5) ≠ 4 := by
  decide

/-- **Theorem 2 (Cycle Defect to Cut Bound)**:
Every triangle-free weighted graph admitting a 5-walk `u : ZMod 5 → V` with
`c5CycleDefect G w u ≤ 1 / 50000` has a boolean cut of weight `≤ 1 / 25`. -/
theorem exists_bool_cut_le_of_c5CycleDefect {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw_sum : ∑ v : V, w v = 1) {u : ZMod 5 → V} (hwalk : isC5Walk G u)
    (hdef : c5CycleDefect G w u ≤ 1 / 50000) :
    ∃ c : V → Bool, monoWeight G w c ≤ 1 / 25 := by
  have h4_eq : (4 : ZMod 5) = -1 := by decide
  have h5_eq : (5 : ZMod 5) = 0 := by decide
  obtain ⟨hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ := zmod5_ne_table
  classical
  have htau_nn := tauDefect_nonneg hG hw hw_sum hwalk
  have heta_nn := etaDefect_nonneg G hw u
  have hbal_nn := balDefect_nonneg G w u
  unfold c5CycleDefect at hdef
  have htau_le : tauDefect G w u ≤ 1 / 50000 := by linarith only [hdef, heta_nn, hbal_nn]
  have heta_le : etaDefect G w u ≤ 1 / 50000 := by linarith only [hdef, htau_nn, hbal_nn]
  have hbal_le : balDefect G w u ≤ 1 / 50000 := by linarith only [hdef, htau_nn, heta_nn]
  have hwW_abs : ∀ i : ZMod 5, |wW G w u i - 1 / 5| ≤ 1 / 220 := fun i => by
    have hsq : (wW G w u i - 1 / 5) ^ 2 ≤ balDefect G w u := by
      unfold balDefect
      exact Finset.single_le_sum (fun k _ => sq_nonneg (wW G w u k - 1 / 5)) (Finset.mem_univ i)
    have hsq_lt : (wW G w u i - 1 / 5) ^ 2 ≤ (1 / 220 : ℝ) ^ 2 := by linarith only [hsq, hbal_le]
    rw [abs_le]
    exact ⟨by nlinarith only [hsq_lt], by nlinarith only [hsq_lt]⟩
  have hwUnp_le : wUnpinned G w u ≤ 109 / 450000 := by
    have h := wUnpinned_le_tau_add_eta hG hw hw_sum hwalk
    linarith only [h, htau_le, heta_le]
  have hwUnp_nn := wUnpinned_nonneg G hw u
  -- Construct a pinned minimizer of `c5BadWeight G w`
  let Pinned : (V → ZMod 5) → Prop := fun g => ∀ i : ZMod 5, ∀ x : V, inWGood G w u i x → g x = i
  let f₀ : V → ZMod 5 := fun x =>
    if inWGood G w u 0 x then 0
    else if inWGood G w u 1 x then 1
    else if inWGood G w u 2 x then 2
    else if inWGood G w u 3 x then 3
    else 4
  have hf₀_pin : Pinned f₀ := by
    intro i x hix
    rcases zmod5_cases_five i with rfl | rfl | rfl | rfl | rfl
    · dsimp only [f₀]; rw [if_pos hix]
    · have n0 : ¬ inWGood G w u 0 x := fun h => inWGood_disjoint hG hwalk hne01 h hix
      dsimp only [f₀]; rw [if_neg n0, if_pos hix]
    · have n0 : ¬ inWGood G w u 0 x := fun h => inWGood_disjoint hG hwalk hne02 h hix
      have n1 : ¬ inWGood G w u 1 x := fun h => inWGood_disjoint hG hwalk hne12 h hix
      dsimp only [f₀]; rw [if_neg n0, if_neg n1, if_pos hix]
    · have n0 : ¬ inWGood G w u 0 x := fun h => inWGood_disjoint hG hwalk hne03 h hix
      have n1 : ¬ inWGood G w u 1 x := fun h => inWGood_disjoint hG hwalk hne13 h hix
      have n2 : ¬ inWGood G w u 2 x := fun h => inWGood_disjoint hG hwalk hne23 h hix
      dsimp only [f₀]; rw [if_neg n0, if_neg n1, if_neg n2, if_pos hix]
    · have n0 : ¬ inWGood G w u 0 x := fun h => inWGood_disjoint hG hwalk hne04 h hix
      have n1 : ¬ inWGood G w u 1 x := fun h => inWGood_disjoint hG hwalk hne14 h hix
      have n2 : ¬ inWGood G w u 2 x := fun h => inWGood_disjoint hG hwalk hne24 h hix
      have n3 : ¬ inWGood G w u 3 x := fun h => inWGood_disjoint hG hwalk hne34 h hix
      dsimp only [f₀]; rw [if_neg n0, if_neg n1, if_neg n2, if_neg n3]
  let S_pin : Finset (V → ZMod 5) := Finset.univ.filter Pinned
  have hS_ne : S_pin.Nonempty := ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀_pin⟩⟩
  obtain ⟨f, hf_mem, hf_min⟩ := Finset.exists_min_image S_pin (c5BadWeight G w) hS_ne
  have hf_pin : Pinned f := (Finset.mem_filter.mp hf_mem).2
  -- Key degree bounds for any pinned coloring `f`
  have hdeg_ge : ∀ (j : ZMod 5) (x : V),
      wW G w u j - missDegW G w u j x - wUnpinned G w u ≤ c5DirDeg G w f j x := by
    intro j x
    have hw_sub : wW G w u j - missDegW G w u j x =
        ∑ y : V, if inW G u j y ∧ G.Adj x y then w y else 0 := by
      unfold wW missDegW
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hj : inW G u j y
      · by_cases ha : G.Adj x y <;> simp [hj, ha]
      · simp [hj]
    have hsum_le : (∑ y : V, if inW G u j y ∧ G.Adj x y then w y else 0) ≤
        c5DirDeg G w f j x + wUnpinned G w u := by
      unfold c5DirDeg wUnpinned
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : inW G u j y ∧ G.Adj x y
      · rw [if_pos hy]
        by_cases hpin : isPinned G w u y
        · obtain ⟨k, hk⟩ := hpin
          have hkj : k = j := by
            by_contra hne; exact inW_disjoint hG hwalk hne hk.1 hy.1
          subst hkj
          rw [if_pos ⟨hy.2, hf_pin k y hk⟩, if_pos ⟨k, hk⟩, add_zero]
        · rw [if_neg hpin]
          have hnn : 0 ≤ (if G.Adj x y ∧ f y = j then w y else 0) := by
            split_ifs <;> [exact hw y; exact le_rfl]
          linarith only [hnn]
      · rw [if_neg hy]
        exact add_nonneg (by split_ifs <;> [exact hw y; exact le_rfl])
          (by split_ifs <;> [exact le_rfl; exact hw y])
    linarith only [hw_sub, hsum_le]
  have hdeg_bad_le : ∀ (i k : ZMod 5) (x : V),
      inW G u i x → k ≠ i - 1 → k ≠ i + 1 → c5DirDeg G w f k x ≤ wUnpinned G w u := by
    intro i k x hix hk1 hk2
    unfold c5DirDeg wUnpinned
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : G.Adj x y ∧ f y = k
    · rw [if_pos hy]
      have hnpin : ¬ isPinned G w u y := by
        rintro ⟨m, hm⟩
        have hmk : m = k := (hf_pin m y hm).symm.trans hy.2
        subst hmk
        exact inW_not_adj hG hk1 hk2 hix hm.1 hy.1
      rw [if_neg hnpin]
    · rw [if_neg hy]
      split_ifs <;> [exact le_rfl; exact hw y]
  -- 1. Global 1-vertex local optimality `c5LocalOpt G w f`
  have hopt : c5LocalOpt G w f := by
    intro x c
    by_cases hpin : isPinned G w u x
    · obtain ⟨i, hix⟩ := hpin
      have hfx : f x = i := hf_pin i x hix
      by_cases hci : c = i
      · subst hci; rw [ ← hfx, Function.update_eq_self]
      · have hupd := c5BadWeight_update_sub G w f x c
        rw [hfx] at hupd
        have hm_m1_nn := missDegW_nonneg G hw u (i - 1) x
        have hm_p1_nn := missDegW_nonneg G hw u (i + 1) x
        have hm_sum : missDegW G w u (i - 1) x + missDegW G w u (i + 1) x ≤ 9 / 50 := hix.2
        have hw_m1 : 43 / 220 ≤ wW G w u (i - 1) := by
          have h := (abs_le.mp (hwW_abs (i - 1))).1; linarith only [h]
        have hw_p1 : 43 / 220 ≤ wW G w u (i + 1) := by
          have h := (abs_le.mp (hwW_abs (i + 1))).1; linarith only [h]
        have hd_m1 : 15 / 1000 ≤ c5DirDeg G w f (i - 1) x := by
          have h := hdeg_ge (i - 1) x
          linarith only [h, hw_m1, hm_sum, hm_p1_nn, hwUnp_le]
        have hd_p1 : 15 / 1000 ≤ c5DirDeg G w f (i + 1) x := by
          have h := hdeg_ge (i + 1) x
          linarith only [h, hw_p1, hm_sum, hm_m1_nn, hwUnp_le]
        obtain ⟨⟨hn0a, hn0b⟩, ⟨hn2a, hn2b⟩, ⟨hn3a, hn3b⟩⟩ := zmod5_bad_not_good_nbr i
        have hd_0 : c5DirDeg G w f i x ≤ 1 / 4000 := by
          have h := hdeg_bad_le i i x hix.1 hn0a hn0b; linarith only [h, hwUnp_le]
        have hd_2 : c5DirDeg G w f (i + 2) x ≤ 1 / 4000 := by
          have h := hdeg_bad_le i (i + 2) x hix.1 hn2a hn2b; linarith only [h, hwUnp_le]
        have hd_3 : c5DirDeg G w f (i + 3) x ≤ 1 / 4000 := by
          have h := hdeg_bad_le i (i + 3) x hix.1 hn3a hn3b; linarith only [h, hwUnp_le]
        have hdiff_nn : c5DirDeg G w f (c - 1) x + c5DirDeg G w f (c + 1) x ≤
            c5DirDeg G w f (i - 1) x + c5DirDeg G w f (i + 1) x := by
          rcases zmod5_ne_cases i c hci with rfl | rfl | rfl | rfl
          · have e1 : (i + 1 : ZMod 5) - 1 = i := by ring
            have e2 : (i + 1 : ZMod 5) + 1 = i + 2 := by ring
            rw [e1, e2]; linarith only [hd_0, hd_2, hd_m1, hd_p1]
          · have e1 : (i + 2 : ZMod 5) - 1 = i + 1 := by ring
            have e2 : (i + 2 : ZMod 5) + 1 = i + 3 := by ring
            rw [e1, e2]; linarith only [hd_3, hd_m1]
          · have e1 : (i + 3 : ZMod 5) - 1 = i + 2 := by ring
            have e2 : (i + 3 : ZMod 5) + 1 = i - 1 := by
              calc (i + 3 : ZMod 5) + 1 = i + 4 := by ring
                _ = i + (-1) := by rw [h4_eq]
                _ = i - 1 := by ring
            rw [e1, e2]; linarith only [hd_2, hd_p1]
          · have e1 : (i + 4 : ZMod 5) - 1 = i + 3 := by ring
            have e2 : (i + 4 : ZMod 5) + 1 = i := by
              calc (i + 4 : ZMod 5) + 1 = i + 5 := by ring
                _ = i + 0 := by rw [h5_eq]
                _ = i := by ring
            rw [e1, e2]; linarith only [hd_3, hd_0, hd_m1, hd_p1]
        have hmul : 0 ≤ 2 * w x *
            ((c5DirDeg G w f (i - 1) x + c5DirDeg G w f (i + 1) x) -
             (c5DirDeg G w f (c - 1) x + c5DirDeg G w f (c + 1) x)) :=
          mul_nonneg (mul_nonneg (by norm_num) (hw x)) (by linarith only [hdiff_nn])
        linarith only [hupd, hmul]
    · have hupd_pin : Pinned (Function.update f x c) := by
        intro i y hiy
        have hyx : y ≠ x := fun h => hpin ⟨i, h ▸ hiy⟩
        rw [Function.update_of_ne hyx]
        exact hf_pin i y hiy
      exact hf_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupd_pin⟩)
  -- 2. Part-weight balance `|c5PartWeight w f i - 1 / 5| ≤ 1 / 200`
  have hpart : ∀ i : ZMod 5, |c5PartWeight w f i - 1 / 5| ≤ 1 / 200 := by
    intro i
    have h_up : c5PartWeight w f i ≤ wW G w u i + wUnpinned G w u := by
      unfold c5PartWeight wW wUnpinned
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hfx : f x = i
      · rw [if_pos hfx]
        by_cases hpin : isPinned G w u x
        · obtain ⟨k, hk⟩ := hpin
          have hki : k = i := (hf_pin k x hk).symm.trans hfx
          subst hki
          rw [if_pos hk.1, if_pos ⟨k, hk⟩, add_zero]
        · rw [if_neg hpin]
          have hnn : 0 ≤ (if inW G u i x then w x else 0) := by
            split_ifs <;> [exact hw x; exact le_rfl]
          linarith only [hnn]
      · rw [if_neg hfx]
        exact add_nonneg (by split_ifs <;> [exact hw x; exact le_rfl])
          (by split_ifs <;> [exact le_rfl; exact hw x])
    have h_lo : wW G w u i - wUnpinned G w u ≤ c5PartWeight w f i := by
      have h_sub : wW G w u i ≤ c5PartWeight w f i + wUnpinned G w u := by
        unfold wW c5PartWeight wUnpinned
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : inW G u i x
        · rw [if_pos hx]
          by_cases hpin : isPinned G w u x
          · obtain ⟨k, hk⟩ := hpin
            have hki : k = i := by
              by_contra hne; exact inW_disjoint hG hwalk hne hk.1 hx
            subst hki
            rw [if_pos (hf_pin k x hk), if_pos ⟨k, hk⟩, add_zero]
          · rw [if_neg hpin]
            have hnn : 0 ≤ (if f x = i then w x else 0) := by
              split_ifs <;> [exact hw x; exact le_rfl]
            linarith only [hnn]
        · rw [if_neg hx]
          exact add_nonneg (by split_ifs <;> [exact hw x; exact le_rfl])
            (by split_ifs <;> [exact le_rfl; exact hw x])
      linarith only [h_sub]
    obtain ⟨hw_l, hw_u⟩ := abs_le.mp (hwW_abs i)
    rw [abs_le]
    exact ⟨by linarith only [h_lo, hw_l, hwUnp_le], by linarith only [h_up, hw_u, hwUnp_le]⟩
  -- 3. Missing consecutive pair weight `c5MissWeight G w f ≤ 1 / 8000`
  have hmiss : c5MissWeight G w f ≤ 1 / 8000 := by
    have hpart_hi : ∀ j : ZMod 5, c5PartWeight w f j ≤ 41 / 200 := fun j => by
      have h := (abs_le.mp (hpart j)).2
      linarith only [h]
    have h_decomp : c5MissWeight G w f ≤ etaDefect G w u + (41 / 100 : ℝ) * wUnpinned G w u := by
      have h_pair : ∀ (i : ZMod 5) (x y : V),
          (if f x = i ∧ f y = i + 1 ∧ ¬ G.Adj x y then w x * w y else 0) ≤
          (if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then w x * w y else 0) +
          (if ¬ isPinned G w u x ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) +
          (if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) := by
        intro i x y
        by_cases hm : f x = i ∧ f y = i + 1 ∧ ¬ G.Adj x y
        · rw [if_pos hm]
          have hnn1 : 0 ≤ (if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then w x * w y else 0) := by
            split_ifs <;> [exact mul_nonneg (hw x) (hw y); exact le_rfl]
          have hnn2 : 0 ≤ (if ¬ isPinned G w u x ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) := by
            split_ifs <;> [exact mul_nonneg (hw x) (hw y); exact le_rfl]
          have hnn3 : 0 ≤ (if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) := by
            split_ifs <;> [exact mul_nonneg (hw x) (hw y); exact le_rfl]
          by_cases hpx : isPinned G w u x
          · by_cases hpy : isPinned G w u y
            · obtain ⟨kx, hkx⟩ := hpx
              obtain ⟨ky, hky⟩ := hpy
              have hkx_eq : kx = i := (hf_pin kx x hkx).symm.trans hm.1
              have hky_eq : ky = i + 1 := (hf_pin ky y hky).symm.trans hm.2.1
              subst hkx_eq
              have hiy : inW G u (kx + 1) y := hky_eq ▸ hky.1
              have h1 : (if inW G u kx x ∧ inW G u (kx + 1) y ∧ ¬ G.Adj x y then w x * w y else 0) =
                  w x * w y := if_pos ⟨hkx.1, hiy, hm.2.2⟩
              linarith only [h1, hnn2, hnn3]
            · have h3 : (if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) = w x * w y :=
                if_pos ⟨hpy, hm.1, hm.2.1⟩
              linarith only [hnn1, hnn2, h3]
          · have h2 : (if ¬ isPinned G w u x ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) = w x * w y :=
              if_pos ⟨hpx, hm.1, hm.2.1⟩
            linarith only [hnn1, h2, hnn3]
        · rw [if_neg hm]
          have hnn1 : 0 ≤ (if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then w x * w y else 0) := by
            split_ifs <;> [exact mul_nonneg (hw x) (hw y); exact le_rfl]
          have hnn2 : 0 ≤ (if ¬ isPinned G w u x ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) := by
            split_ifs <;> [exact mul_nonneg (hw x) (hw y); exact le_rfl]
          have hnn3 : 0 ≤ (if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) := by
            split_ifs <;> [exact mul_nonneg (hw x) (hw y); exact le_rfl]
          linarith only [hnn1, hnn2, hnn3]
      have h_sum_all : c5MissWeight G w f ≤ etaDefect G w u +
          (∑ i : ZMod 5, ∑ x : V, ∑ y : V, if ¬ isPinned G w u x ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) +
          (∑ i : ZMod 5, ∑ x : V, ∑ y : V, if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) := by
        unfold c5MissWeight c5MissPair etaDefect
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h_pair i x y
      have h_unp_x :
          (∑ i : ZMod 5, ∑ x : V, ∑ y : V, if ¬ isPinned G w u x ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) ≤
          (41 / 200 : ℝ) * wUnpinned G w u := by
        unfold wUnpinned
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.sum_eq_single (f x) (fun i _ hne => Finset.sum_eq_zero fun y _ =>
          if_neg (fun h => hne h.2.1.symm)) (fun h => (h (Finset.mem_univ _)).elim)]
        by_cases hpx : isPinned G w u x
        · rw [if_pos hpx, mul_zero]
          exact le_of_eq (Finset.sum_eq_zero fun y _ => if_neg (fun h => h.1 hpx))
        · rw [if_neg hpx]
          have hs : (∑ y : V, if ¬ isPinned G w u x ∧ f x = f x ∧ f y = f x + 1 then w x * w y else 0) =
              w x * c5PartWeight w f (f x + 1) := by
            unfold c5PartWeight
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hfy : f y = f x + 1
            · rw [if_pos ⟨hpx, rfl, hfy⟩, if_pos hfy]
            · rw [if_neg (fun h => hfy h.2.2), if_neg hfy, mul_zero]
          rw [hs]
          have hm := mul_le_mul_of_nonneg_left (hpart_hi (f x + 1)) (hw x)
          linarith only [hm]
      have h_unp_y :
          (∑ i : ZMod 5, ∑ x : V, ∑ y : V, if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) ≤
          (41 / 200 : ℝ) * wUnpinned G w u := by
        unfold wUnpinned
        have hcomm :
            (∑ i : ZMod 5, ∑ x : V, ∑ y : V, if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) =
            ∑ y : V, ∑ i : ZMod 5, ∑ x : V, if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0 := by
          have hc1 : ∀ i : ZMod 5,
              (∑ x : V, ∑ y : V, if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0) =
              ∑ y : V, ∑ x : V, if ¬ isPinned G w u y ∧ f x = i ∧ f y = i + 1 then w x * w y else 0 :=
            fun _ => Finset.sum_comm
          simp_rw [hc1]
          exact Finset.sum_comm
        rw [hcomm, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.sum_eq_single (f y - 1) (fun i _ hne => Finset.sum_eq_zero fun x _ =>
          if_neg (fun h => hne (by rw [h.2.2]; ring))) (fun h => (h (Finset.mem_univ _)).elim)]
        have heq_fy : f y - 1 + 1 = f y := by ring
        by_cases hpy : isPinned G w u y
        · rw [if_pos hpy, mul_zero]
          exact le_of_eq (Finset.sum_eq_zero fun x _ => if_neg (fun h => h.1 hpy))
        · rw [if_neg hpy]
          have hs : (∑ x : V, if ¬ isPinned G w u y ∧ f x = f y - 1 ∧ f y = f y - 1 + 1 then w x * w y else 0) =
              c5PartWeight w f (f y - 1) * w y := by
            unfold c5PartWeight
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hfx : f x = f y - 1
            · rw [if_pos ⟨hpy, hfx, heq_fy.symm⟩, if_pos hfx]
            · rw [if_neg (fun h => hfx h.2.1), if_neg hfx, zero_mul]
          rw [hs]
          have hm := mul_le_mul_of_nonneg_right (hpart_hi (f y - 1)) (hw y)
          linarith only [hm]
      linarith only [h_sum_all, h_unp_x, h_unp_y]
    linarith only [h_decomp, heta_le, hwUnp_le]
  exact exists_bool_cut_le_of_c5LocalOpt hG hw hw_sum hopt hpart hmiss

end CycleDefectToColoring

section MomentTrigger

/-- First 5 coordinates of `t : Fin 8 → V` indexed by `ZMod 5`. -/
def tupleCycle {V : Type*} (t : Fin 8 → V) (i : ZMod 5) : V :=
  t ⟨i.val, by have := ZMod.val_lt i; omega⟩

open Classical in
/-- Exact 8-vertex uncolored observable measuring `(1 / 50000) - c5CycleDefect G w u` on 5-walks. -/
noncomputable def c5TriggerKernel {V : Type*} (G : SimpleGraph V) (t : Fin 8 → V) : ℝ :=
  let u := tupleCycle t
  let x := t 5
  let y := t 6
  if isC5Walk G u then
    (1 / 50000 : ℝ) -
      ((1 - ∑ i : ZMod 5, if inW G u i x then (1 : ℝ) else 0) +
       (∑ i : ZMod 5, if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then (1 : ℝ) else 0) +
       (∑ i : ZMod 5,
          ((if inW G u i x then (1 : ℝ) else 0) * (if inW G u i y then (1 : ℝ) else 0) -
           (2 / 5 : ℝ) * (if inW G u i x then (1 : ℝ) else 0) + (1 / 25 : ℝ))))
  else 0

private lemma prod_zmod5_eq (g : ZMod 5 → ℝ) :
    (∏ i : ZMod 5, g i) = g 0 * g 1 * g 2 * g 3 * g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton,
    show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
  ring

open Classical in
/-- Exact identity expressing `tupleExpect w (c5TriggerKernel G)` as the `w^⊗5`-weighted sum of
`(1 / 50000) - c5CycleDefect G w u` over all 5-walks `u : ZMod 5 → V`. -/
lemma tupleExpect_c5TriggerKernel_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → ℝ} (hw_sum : ∑ v : V, w v = 1) :
    tupleExpect w (c5TriggerKernel G) =
      ∑ u : ZMod 5 → V, (∏ i : ZMod 5, w (u i)) *
        (if isC5Walk G u then (1 / 50000 : ℝ) - c5CycleDefect G w u else 0) := by
  let e8 : ((ZMod 5 → V) × V × V × V) ≃ (Fin 8 → V) :=
    { toFun := fun p k =>
        if k.val < 5 then p.1 (k.val : ZMod 5)
        else if k.val = 5 then p.2.1
        else if k.val = 6 then p.2.2.1
        else p.2.2.2
      invFun := fun t => (tupleCycle t, t 5, t 6, t 7)
      left_inv := fun ⟨u, x, y, z⟩ => by
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))
        funext i
        dsimp [tupleCycle]
        rw [if_pos (ZMod.val_lt i)]
        simp
      right_inv := fun t => by
        funext k
        fin_cases k <;> rfl }
  unfold tupleExpect
  rw [← Equiv.sum_comp e8]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcyc : ∀ x y z : V, tupleCycle (e8 (u, x, y, z)) = u := fun x y z =>
    congrArg Prod.fst (e8.left_inv (u, x, y, z))
  have hwt : ∀ x y z : V, tupleWeight w (e8 (u, x, y, z)) =
      (∏ i : ZMod 5, w (u i)) * w x * w y * w z := fun x y z => by
    unfold tupleWeight
    rw [Fin.prod_univ_eight, prod_zmod5_eq]
    have h0 : e8 (u, x, y, z) 0 = u 0 := rfl
    have h1 : e8 (u, x, y, z) 1 = u 1 := rfl
    have h2 : e8 (u, x, y, z) 2 = u 2 := rfl
    have h3 : e8 (u, x, y, z) 3 = u 3 := rfl
    have h4 : e8 (u, x, y, z) 4 = u 4 := rfl
    have h5 : e8 (u, x, y, z) 5 = x := rfl
    have h6 : e8 (u, x, y, z) 6 = y := rfl
    have h7 : e8 (u, x, y, z) 7 = z := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  by_cases hwalk : isC5Walk G u
  · rw [if_pos hwalk]
    have hker : ∀ x y z : V, c5TriggerKernel G (e8 (u, x, y, z)) =
        (1 / 50000 : ℝ) -
          ((1 - ∑ i : ZMod 5, if inW G u i x then (1 : ℝ) else 0) +
           (∑ i : ZMod 5, if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then (1 : ℝ) else 0) +
           (∑ i : ZMod 5,
              ((if inW G u i x then (1 : ℝ) else 0) * (if inW G u i y then (1 : ℝ) else 0) -
               (2 / 5 : ℝ) * (if inW G u i x then (1 : ℝ) else 0) + (1 / 25 : ℝ)))) := by
      intro x y z
      unfold c5TriggerKernel
      have hx5 : e8 (u, x, y, z) 5 = x := rfl
      have hy6 : e8 (u, x, y, z) 6 = y := rfl
      rw [hcyc, hx5, hy6, if_pos hwalk]
    simp_rw [hwt, hker]
    -- Eliminate dummy 8th coordinate `z` using `∑ z, w z = 1`
    have hsum_z : ∀ (x y : V) (K : ℝ),
        (∑ z : V, ((∏ i : ZMod 5, w (u i)) * w x * w y * w z) * K) =
        (∏ i : ZMod 5, w (u i)) * (w x * w y * K) := by
      intro x y K
      have hpull : (∑ z : V, ((∏ i : ZMod 5, w (u i)) * w x * w y * w z) * K) =
          ((∏ i : ZMod 5, w (u i)) * w x * w y * K) * ∑ z : V, w z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hw_sum, mul_one]; ring
    simp_rw [hsum_z, ← Finset.mul_sum]
    congr 1
    -- Identify the double sum over `(x, y)` with `(1 / 20000000) - c5CycleDefect G w u`
    have hswap_i : ∀ (F : ZMod 5 → V → V → ℝ),
        (∑ x : V, ∑ y : V, ∑ i : ZMod 5, F i x y) = ∑ i : ZMod 5, ∑ x : V, ∑ y : V, F i x y := by
      intro F
      have h1 : ∀ x : V, (∑ y : V, ∑ i : ZMod 5, F i x y) = ∑ i : ZMod 5, ∑ y : V, F i x y :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    have hxy_one : (∑ x : V, ∑ y : V, w x * w y) = 1 := by
      simp_rw [← Finset.mul_sum, hw_sum, mul_one]
      exact hw_sum
    have h_ind_single : ∀ i : ZMod 5,
        (∑ x : V, w x * (if inW G u i x then (1 : ℝ) else 0)) = wW G w u i := by
      intro i
      unfold wW
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : inW G u i x <;> simp [hx]
    have h_ind_x : ∀ i : ZMod 5,
        (∑ x : V, ∑ y : V, w x * w y * (if inW G u i x then (1 : ℝ) else 0)) = wW G w u i := by
      intro i
      rw [← h_ind_single i]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hs : (∑ y : V, w x * w y * (if inW G u i x then (1 : ℝ) else 0)) =
          (w x * (if inW G u i x then (1 : ℝ) else 0)) * ∑ y : V, w y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hs, hw_sum, mul_one]
    have h_tau_xy :
        (∑ x : V, ∑ y : V, w x * w y * (1 - ∑ i : ZMod 5, if inW G u i x then (1 : ℝ) else 0)) =
        tauDefect G w u := by
      unfold tauDefect
      have hlin : ∀ x y : V,
          w x * w y * (1 - ∑ i : ZMod 5, if inW G u i x then (1 : ℝ) else 0) =
          w x * w y - ∑ i : ZMod 5, w x * w y * (if inW G u i x then (1 : ℝ) else 0) := fun x y => by
        rw [mul_sub, mul_one, Finset.mul_sum]
      simp_rw [hlin, Finset.sum_sub_distrib]
      rw [hxy_one, hswap_i]
      congr 1
      exact Finset.sum_congr rfl fun i _ => h_ind_x i
    have h_eta_xy :
        (∑ x : V, ∑ y : V, w x * w y *
          (∑ i : ZMod 5, if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then (1 : ℝ) else 0)) =
        etaDefect G w u := by
      unfold etaDefect
      simp_rw [Finset.mul_sum]
      rw [hswap_i]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => ?_
      by_cases h : inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y <;> simp [h]
    have h_bal_xy :
        (∑ x : V, ∑ y : V, w x * w y *
          (∑ i : ZMod 5,
            ((if inW G u i x then (1 : ℝ) else 0) * (if inW G u i y then (1 : ℝ) else 0) -
             (2 / 5 : ℝ) * (if inW G u i x then (1 : ℝ) else 0) + (1 / 25 : ℝ)))) =
        balDefect G w u := by
      unfold balDefect
      simp_rw [Finset.mul_sum]
      rw [hswap_i]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ x y : V,
          w x * w y *
            ((if inW G u i x then (1 : ℝ) else 0) * (if inW G u i y then (1 : ℝ) else 0) -
             (2 / 5 : ℝ) * (if inW G u i x then (1 : ℝ) else 0) + (1 / 25 : ℝ)) =
          (w x * (if inW G u i x then (1 : ℝ) else 0)) * (w y * (if inW G u i y then (1 : ℝ) else 0)) -
            (2 / 5 : ℝ) * (w x * w y * (if inW G u i x then (1 : ℝ) else 0)) +
            (1 / 25 : ℝ) * (w x * w y) := fun x y => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hprod_xy :
          (∑ x : V, ∑ y : V,
            (w x * (if inW G u i x then (1 : ℝ) else 0)) * (w y * (if inW G u i y then (1 : ℝ) else 0))) =
          wW G w u i * wW G w u i := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h_ind_single i]
      have hlin_x :
          (∑ x : V, ∑ y : V, (2 / 5 : ℝ) * (w x * w y * (if inW G u i x then (1 : ℝ) else 0))) =
          (2 / 5 : ℝ) * wW G w u i := by
        simp_rw [← Finset.mul_sum, h_ind_x i]
      have hconst_xy :
          (∑ x : V, ∑ y : V, (1 / 25 : ℝ) * (w x * w y)) = (1 / 25 : ℝ) := by
        have hpull : (∑ x : V, ∑ y : V, (1 / 25 : ℝ) * (w x * w y)) =
            (1 / 25 : ℝ) * (∑ x : V, ∑ y : V, w x * w y) := by
          simp_rw [← Finset.mul_sum]
        rw [hpull, hxy_one, mul_one]
      rw [hprod_xy, hlin_x, hconst_xy]
      ring
    have hlin2 : ∀ (A B C D : V → V → ℝ),
        (∑ x : V, ∑ y : V, (A x y - (B x y + C x y + D x y))) =
        (∑ x : V, ∑ y : V, A x y) -
          ((∑ x : V, ∑ y : V, B x y) + (∑ x : V, ∑ y : V, C x y) + (∑ x : V, ∑ y : V, D x y)) := by
      intro A B C D
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hfull_split : ∀ x y : V,
        w x * w y * ((1 / 50000 : ℝ) -
          ((1 - ∑ i : ZMod 5, if inW G u i x then (1 : ℝ) else 0) +
           (∑ i : ZMod 5, if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then (1 : ℝ) else 0) +
           (∑ i : ZMod 5,
              ((if inW G u i x then (1 : ℝ) else 0) * (if inW G u i y then (1 : ℝ) else 0) -
               (2 / 5 : ℝ) * (if inW G u i x then (1 : ℝ) else 0) + (1 / 25 : ℝ))))) =
        (1 / 50000 : ℝ) * (w x * w y) -
          (w x * w y * (1 - ∑ i : ZMod 5, if inW G u i x then (1 : ℝ) else 0) +
           w x * w y * (∑ i : ZMod 5, if inW G u i x ∧ inW G u (i + 1) y ∧ ¬ G.Adj x y then (1 : ℝ) else 0) +
           w x * w y * (∑ i : ZMod 5,
              ((if inW G u i x then (1 : ℝ) else 0) * (if inW G u i y then (1 : ℝ) else 0) -
               (2 / 5 : ℝ) * (if inW G u i x then (1 : ℝ) else 0) + (1 / 25 : ℝ)))) :=
      fun x y => by ring
    simp_rw [hfull_split]
    rw [hlin2]
    have hc20 : (∑ x : V, ∑ y : V, (1 / 50000 : ℝ) * (w x * w y)) = 1 / 50000 := by
      have hpull : (∑ x : V, ∑ y : V, (1 / 50000 : ℝ) * (w x * w y)) =
          (1 / 50000 : ℝ) * (∑ x : V, ∑ y : V, w x * w y) := by
        simp_rw [← Finset.mul_sum]
      rw [hpull, hxy_one, mul_one]
    rw [hc20, h_tau_xy, h_eta_xy, h_bal_xy]
    unfold c5CycleDefect
    ring
  · rw [if_neg hwalk, mul_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    unfold c5TriggerKernel
    rw [hcyc, if_neg hwalk, mul_zero]

/-- **Theorem 3 (8-Vertex Uncolored Moment Trigger)**:
Whenever `tupleExpect w (c5TriggerKernel G) > 0` on a normalized triangle-free weighted graph
`(G, w)`, there exists a boolean cut of weight `≤ 1 / 25`. -/
theorem exists_bool_cut_le_of_c5Trigger_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw_sum : ∑ v : V, w v = 1) (htrig : 0 < tupleExpect w (c5TriggerKernel G)) :
    ∃ c : V → Bool, monoWeight G w c ≤ 1 / 25 := by
  classical
  rw [tupleExpect_c5TriggerKernel_eq G hw_sum] at htrig
  have hex : ∃ u : ZMod 5 → V, isC5Walk G u ∧ c5CycleDefect G w u ≤ 1 / 50000 := by
    by_contra! hall
    have hnonpos : (∑ u : ZMod 5 → V, (∏ i : ZMod 5, w (u i)) *
        (if isC5Walk G u then (1 / 50000 : ℝ) - c5CycleDefect G w u else 0)) ≤ 0 := by
      refine Finset.sum_nonpos fun u _ => ?_
      have hprod_nn : 0 ≤ ∏ i : ZMod 5, w (u i) := Finset.prod_nonneg fun i _ => hw (u i)
      by_cases hw_u : isC5Walk G u
      · rw [if_pos hw_u]
        have hlt := hall u hw_u
        exact mul_nonpos_of_nonneg_of_nonpos hprod_nn (by linarith only [hlt])
      · rw [if_neg hw_u, mul_zero]
    linarith only [htrig, hnonpos]
  obtain ⟨u, hwalk, hdef⟩ := hex
  exact exists_bool_cut_le_of_c5CycleDefect hG hw hw_sum hwalk hdef

/-- Corollary in terms of `minMonoWeight`: `0 < tupleExpect w (c5TriggerKernel G)` implies
`minMonoWeight G w ≤ 1 / 25`. -/
theorem minMonoWeight_le_of_c5Trigger_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw_sum : ∑ v : V, w v = 1) (htrig : 0 < tupleExpect w (c5TriggerKernel G)) :
    minMonoWeight G w ≤ 1 / 25 := by
  obtain ⟨c, hc⟩ := exists_bool_cut_le_of_c5Trigger_pos hG hw hw_sum htrig
  exact (minMonoWeight_le_monoWeight G w c).trans hc

end MomentTrigger

end Erdos23
