import Submission.SplitApexForcingThresholds

/-!
# The unconditional same-envelope bad-admissible path library

The thresholds are fixed recursively before the finite host is quantified.
At stage `a+1` only the earlier thresholds enter the new forcing budget.
Later stages change neither original-host goodness nor badness at an earlier
length. This file proves the frozen `EnvelopeBadPathLibrary` contract.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex
open Finset SimpleGraph OrientedTheta Rich Forcing

/-- Explicit finite threshold recursion. Stages zero and one leave the
constant-one list unchanged; stage `a+1 ≥ 2` updates just that index. -/
noncomputable def thresholdStage (n m K T : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 1
  | a+1 => if 1 ≤ a then Function.update (thresholdStage n m K T a) (a+1)
      (currentThreshold n m K T a (thresholdStage n m K T a))
    else thresholdStage n m K T a

/-- The maximum of the forcing cutoffs accumulated so far. -/
noncomputable def degreeStage (n m K T : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => if 1 ≤ a then max (degreeStage n m K T a)
      (budget n m K T a (thresholdStage n m K T a a)).D
    else degreeStage n m K T a

theorem thresholdStage_pos (n m K T s i : ℕ) : 0 < thresholdStage n m K T s i := by
  induction s with
  | zero => simp [thresholdStage]
  | succ s ih =>
    rw [thresholdStage]
    split_ifs with hs
    · by_cases hi : i = s+1
      · subst i
        rw [Function.update_self]
        exact currentThreshold_pos n m K T s _
      · rw [Function.update_of_ne hi]
        exact ih
    · exact ih

theorem thresholdStage_one (n m K T s : ℕ) : thresholdStage n m K T s 1 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [thresholdStage]
    split_ifs with hs
    · rw [Function.update_of_ne (by omega : 1 ≠ s+1)]
      exact ih
    · exact ih

/-- Every stage agrees with its predecessor on all already fixed indices. -/
theorem thresholdStage_succ_agree (n m K T s i : ℕ) (hi : i ≤ s) :
    thresholdStage n m K T (s+1) i = thresholdStage n m K T s i := by
  rw [thresholdStage]
  split_ifs
  · rw [Function.update_of_ne (by omega : i ≠ s+1)]
  · rfl

/-- Full stability through arbitrarily many later threshold stages. -/
theorem thresholdStage_stable (n m K T s t i : ℕ) (hst : s ≤ t) (hi : i ≤ s) :
    thresholdStage n m K T t i = thresholdStage n m K T s i := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [thresholdStage_succ_agree n m K T t i (hi.trans hst),ih]

theorem degreeStage_pos (n m K T s : ℕ) : 1 ≤ degreeStage n m K T s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [degreeStage]
    split_ifs
    · exact ih.trans (le_max_left _ _)
    · exact ih

theorem degreeStage_succ_le (n m K T s : ℕ) :
    degreeStage n m K T s ≤ degreeStage n m K T (s+1) := by
  rw [degreeStage]
  split_ifs
  · exact le_max_left _ _
  · rfl

theorem thresholdStage_current (n m K T a : ℕ) (ha : 1 ≤ a) :
    currentThreshold n m K T a (thresholdStage n m K T (a+1)) =
      thresholdStage n m K T (a+1) (a+1) := by
  have hcongr := currentThreshold_congr n m K T a
    (thresholdStage n m K T (a+1)) (thresholdStage n m K T a)
    (fun i hi => thresholdStage_succ_agree n m K T a i (by omega))
  rw [hcongr,thresholdStage,if_pos ha,Function.update_self]

theorem degreeStage_current (n m K T a : ℕ) (ha : 1 ≤ a) :
    (budget n m K T a (thresholdStage n m K T (a+1) a)).D ≤ degreeStage n m K T (a+1) := by
  rw [thresholdStage_succ_agree n m K T a a le_rfl,degreeStage,if_pos ha]
  exact le_max_right _ _

/-- Reconcile the frozen contract's classical finset with any explicit host
adjacency decision procedure. No mathematical predicate is changed. -/
theorem badAdmissiblePaths_eq_filter {W : Type*} [Fintype W] (G : SimpleGraph W)
    [iG : DecidableRel G.Adj] (F : ℕ → ℕ) (j : ℕ) :
    badAdmissiblePaths G F j = univ.filter (Bad G F j) := by
  ext p
  simp only [badAdmissiblePaths,mem_filter,mem_univ,true_and]
  have he : (fun x y => Classical.propDecidable (G.Adj x y)) = iG := Subsingleton.elim _ _
  exact iff_of_eq (congrArg (fun inst : DecidableRel G.Adj => @Bad W _ G inst F j p) he)

/-- The per-length contrapositive of the universal finite forcing theorem. -/
theorem bad_count_of_free
    {V : Type*} [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool)
    (hm : 0 < Fintype.card V) (n K T a : ℕ) (hK : 0 < K) (hT : 0 < T)
    (ha : 0 < a) (han : a ≤ n) (F : ℕ → ℕ) (hF : F 1 = 1) (hFa : 0 < F a)
    (hthreshold : currentThreshold n (Fintype.card V) K T a F ≤ F (a+1))
    {W : Type*} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (d : ℕ) (hd : (budget n (Fintype.card V) K T a (F a)).D ≤ d)
    (hmax : ∀ v, G.degree v ≤ K*d) (hfree : (envelope σ n).Free G) :
    T*(badAdmissiblePaths G F (a+1)).card < Fintype.card W*d^(a+1) := by
  by_contra hn
  have hlarge : Fintype.card W*d^(a+1) ≤ T*(univ.filter (Bad G F (a+1))).card := by
    rw [←badAdmissiblePaths_eq_filter G F (a+1)]
    omega
  exact hfree (pure_bad_admissible_forcing B σ hm n K T a hK hT ha han F hF hFa
    hthreshold G d hd hmax hlarge)

/-- All-index bound through the finite recursion, always forbidding the same
whole envelope. No witnesses at different lengths need be synchronized. -/
theorem thresholdStage_bad_counts
    {V : Type} [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool)
    (hm : 0 < Fintype.card V) (n K T : ℕ) (hK : 0 < K) (hT : 0 < T) :
    ∀ s : ℕ, s ≤ n+1 →
      ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj]
        (d : ℕ), degreeStage n (Fintype.card V) K T s ≤ d →
        (∀ v, G.degree v ≤ K*d) → (envelope σ n).Free G →
        ∀ j : ℕ, 2 ≤ j → j ≤ s →
          T*(badAdmissiblePaths G (thresholdStage n (Fintype.card V) K T s) j).card <
            Fintype.card W*d^j := by
  intro s
  induction s with
  | zero =>
    intro hs W _ _ G _ d hd hmax hfree j hj hjs
    omega
  | succ s ih =>
    intro hs W _ _ G _ d hd hmax hfree j hj hjs
    by_cases hprev : j ≤ s
    · rw [badAdmissiblePaths_threshold_congr G
        (thresholdStage n (Fintype.card V) K T (s+1))
        (thresholdStage n (Fintype.card V) K T s) j
        (fun i hi => thresholdStage_succ_agree n (Fintype.card V) K T s i (hi.trans hprev))]
      exact ih (by omega) W G d ((degreeStage_succ_le n (Fintype.card V) K T s).trans hd)
        hmax hfree j hj hprev
    · have hj' : j = s+1 := by omega
      subst j
      have hspos : 1 ≤ s := by omega
      exact bad_count_of_free B σ hm n K T s hK hT (by omega) (by omega)
        (thresholdStage n (Fintype.card V) K T (s+1))
        (thresholdStage_one n (Fintype.card V) K T (s+1))
        (thresholdStage_pos n (Fintype.card V) K T (s+1) s)
        (thresholdStage_current n (Fintype.card V) K T s hspos).le G d
        ((degreeStage_current n (Fintype.card V) K T s hspos).trans hd) hmax hfree

/-- The frozen split-apex path contract, with explicit recursive thresholds
and a single host-independent degree cutoff. No connectedness is assumed. -/
theorem envelope_bad_path_library : EnvelopeBadPathLibrary := by
  intro V _ B σ hedge n K T hK hT
  have hm : 0 < Fintype.card V := by
    obtain ⟨x,y,hxy⟩ := hedge
    letI : Nonempty V := ⟨x⟩
    exact Fintype.card_pos
  refine ⟨thresholdStage n (Fintype.card V) K T (n+1),
    degreeStage n (Fintype.card V) K T (n+1),
    degreeStage_pos n (Fintype.card V) K T (n+1),
    thresholdStage_one n (Fintype.card V) K T (n+1),
    thresholdStage_pos n (Fintype.card V) K T (n+1),?_⟩
  intro W _ _ G _ d hd _hmin hmax _hbip hfree j hj hjn
  exact thresholdStage_bad_counts B σ hm n K T (by omega) (by omega) (n+1) le_rfl
    W G d hd hmax hfree j hj hjn

end Erdos571.SplitApex
