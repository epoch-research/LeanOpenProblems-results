import Submission.FlowCore

/-!
# A local flow tree of prescribed height

The tree is a symmetric walk killed on hitting the boundary or exhausting its fuel.
The quadratic potential controls its failure probability. On the same tree, an
integer flow that is strictly short and has positive root must carry one unit all
the way to a successful leaf.
-/

namespace Erdos1.TreeFlow

/-- Decide success before testing for a timeout, so a last-step hit counts. -/
private def stopped (b : ℤ) : ℕ → ℤ → Tree
  | 0, h => if |h| = b then .leaf true else .leaf false
  | n + 1, h => if |h| = b then .leaf true else
      .fork (stopped b n (h + 1)) (stopped b n (h - 1))

private theorem prob_bounds (t : Tree) : 0 ≤ t.prob ∧ t.prob ≤ 1 := by
  induction t with
  | leaf ok => cases ok <;> norm_num [Tree.prob]
  | fork l r il ir =>
    change 0 ≤ (l.prob + r.prob) / 2 ∧ (l.prob + r.prob) / 2 ≤ 1
    constructor <;> linarith [il.1, il.2, ir.1, ir.2]

private theorem potential_nonneg {h b : ℤ} (hh : |h| ≤ b) :
    0 ≤ (b : ℚ)^2 - (h : ℚ)^2 := by
  apply sub_nonneg.mpr
  exact_mod_cast sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2

/-- The surviving probability times elapsed fuel is at most the initial potential. -/
private theorem failure_estimate (b : ℤ) (n : ℕ) (h : ℤ) (hh : |h| ≤ b) :
    (n : ℚ) * (1 - (stopped b n h).prob) ≤ (b : ℚ)^2 - (h : ℚ)^2 := by
  induction n generalizing h with
  | zero => simpa only [Nat.cast_zero, zero_mul] using potential_nonneg hh
  | succ n ih =>
    by_cases hit : |h| = b
    · simpa [stopped, hit, Tree.prob] using potential_nonneg hh
    · obtain ⟨hm, hp⟩ := abs_lt.mp (lt_of_le_of_ne hh hit)
      have boundL : |h + 1| ≤ b := abs_le.mpr ⟨by omega, by omega⟩
      have boundR : |h - 1| ≤ b := abs_le.mpr ⟨by omega, by omega⟩
      have il := ih (h + 1) boundL
      have ir := ih (h - 1) boundR
      simp only [Int.cast_add, Int.cast_sub, Int.cast_one] at il ir
      simp only [stopped, hit, if_false, Tree.prob, Nat.cast_succ]
      linarith only [il, ir, (prob_bounds (stopped b n (h + 1))).1,
        (prob_bounds (stopped b n (h - 1))).1]

private theorem start_probability (r : ℕ) (hr : 0 < r) :
    (1 / 2 : ℚ) ≤ (stopped (2 * r) (8 * r^2) 0).prob := by
  have he := failure_estimate (2 * r) (8 * r^2) 0 (by simp)
  push_cast at he
  by_contra! hp
  have hr2 : (0 : ℚ) < (r : ℚ)^2 := by positivity
  linarith only [he, mul_pos hr2 (sub_pos.mpr hp)]

/- Integer-input versions of the three quantities that we track under a split. -/
private abbrev devZ (t : Tree) (k : ℤ) (z : t.I → ℤ) :=
  t.dev k (fun i => (z i : ℚ))

private abbrev mass (t : Tree) (k : ℤ) (z : t.I → ℤ) :=
  t.success k (fun i => (z i : ℚ))

private def total (t : Tree) (k : ℤ) (z : t.I → ℤ) : ℚ := ∑ i, devZ t k z i

private def Short (t : Tree) (k : ℤ) (z : t.I → ℤ) : Prop := ∀ i, |devZ t k z i| < 1

private abbrev splitZ {l r : Tree} (z : (l.fork r).I → ℤ) := z (.inl ())
private abbrev leftZ {l r : Tree} (z : (l.fork r).I → ℤ) (i : l.I) := z (.inr (.inl i))
private abbrev rightZ {l r : Tree} (z : (l.fork r).I → ℤ) (i : r.I) := z (.inr (.inr i))

private theorem mass_fork {l r : Tree} (k : ℤ) (z : (l.fork r).I → ℤ) :
    mass (l.fork r) k z = mass l (splitZ z) (leftZ z) + mass r (k - splitZ z) (rightZ z) := by
  simp only [mass, splitZ, leftZ, rightZ, Tree.success, Int.cast_sub]

private theorem total_leaf (ok : Bool) (k : ℤ) (z : (Tree.leaf ok).I → ℤ) :
    total (.leaf ok) k z = 0 := by
  unfold total
  change (∑ i : Empty, _) = _
  exact Fintype.sum_empty _

private theorem total_fork {l r : Tree} (k : ℤ) (z : (l.fork r).I → ℤ) :
    total (l.fork r) k z = (splitZ z : ℚ) - (k : ℚ) / 2 +
      (total l (splitZ z) (leftZ z) + total r (k - splitZ z) (rightZ z)) := by
  unfold total
  change (∑ i : Unit ⊕ (l.I ⊕ r.I), _) = _
  erw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [devZ, splitZ, leftZ, rightZ, Tree.dev, Int.cast_sub]

private theorem short_fork {l r : Tree} {k : ℤ} {z : (l.fork r).I → ℤ}
    (hs : Short (l.fork r) k z) : |(splitZ z : ℚ) - (k : ℚ) / 2| < 1 ∧
      Short l (splitZ z) (leftZ z) ∧ Short r (k - splitZ z) (rightZ z) := by
  refine ⟨hs (.inl ()), fun i => hs (.inr (.inl i)), ?_⟩
  intro i
  simpa only [devZ, Tree.dev, Int.cast_sub, splitZ, rightZ] using hs (.inr (.inr i))

/-- Strict shortness and integrality prevent either child of a nonnegative mass
from being negative. -/
private theorem split_bounds {s k : ℤ} (hk : 0 ≤ k) (hd : |(s : ℚ) - (k : ℚ) / 2| < 1) :
    0 ≤ s ∧ s ≤ k := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hd
  have hk' : 0 ≤ (k : ℚ) := by exact_mod_cast hk
  have h₁ : (-1 : ℤ) < s := by exact_mod_cast (show (-1 : ℚ) < (s : ℚ) by linarith)
  have h₂ : s < k + 1 := by exact_mod_cast (show (s : ℚ) < (k : ℚ) + 1 by linarith)
  omega

private theorem mass_bounds (t : Tree) (k : ℤ) (z : t.I → ℤ) (hk : 0 ≤ k) (hs : Short t k z) :
    0 ≤ mass t k z ∧ mass t k z ≤ (k : ℚ) := by
  induction t generalizing k with
  | leaf ok => cases ok <;> simp [mass, Tree.success, hk]
  | fork l r il ir =>
    obtain ⟨hd, hl, hr⟩ := short_fork hs
    obtain ⟨h₀, h₁⟩ := split_bounds hk hd
    obtain ⟨al, bl⟩ := il _ _ h₀ hl
    obtain ⟨ar, br⟩ := ir _ _ (sub_nonneg.mpr h₁) hr
    rw [mass_fork]
    rw [Int.cast_sub] at br
    exact ⟨add_nonneg al ar, by linarith⟩

/-- An unoccupied short subtree has no split variables, success mass, or height
contribution that can be nonzero. -/
private theorem zero_flow (t : Tree) (z : t.I → ℤ) (hs : Short t 0 z) :
    z = 0 ∧ mass t 0 z = 0 ∧ total t 0 z = 0 := by
  induction t with
  | leaf ok =>
    refine ⟨(funext fun i => nomatch i), ?_, total_leaf ..⟩
    cases ok <;> simp [mass, Tree.success]
  | fork l r il ir =>
    obtain ⟨hd, hl, hr⟩ := short_fork hs
    have hs0 : splitZ z = 0 := le_antisymm (split_bounds (le_refl 0) hd).2
      (split_bounds (le_refl 0) hd).1
    simp only [hs0, sub_self] at hl hr
    obtain ⟨zl, ml, tl⟩ := il _ hl
    obtain ⟨zr, mr, tr⟩ := ir _ hr
    refine ⟨?_, ?_, ?_⟩
    · funext i
      rcases i with u | (j | j)
      · cases u; exact hs0
      · exact congrFun zl j
      · exact congrFun zr j
    · simp only [mass_fork, hs0, sub_self, ml, mr, add_zero]
    · simp only [total_fork, hs0, sub_self, tl, tr, Int.cast_zero, zero_div, add_zero]

/-- With one unit of input and positive success mass, the final walk position
is the starting position plus twice the sum of deviations. It is a boundary
position. This formulation propagates the position without storing words. -/
private def Reaching (b h : ℤ) (t : Tree) : Prop :=
  ∀ z : t.I → ℤ, Short t 1 z → 0 < mass t 1 z → |(h : ℚ) + 2 * total t 1 z| = (b : ℚ)

private theorem reaching_hit {b h : ℤ} (hh : |h| = b) : Reaching b h (.leaf true) := by
  intro z _ _
  rw [total_leaf, mul_zero, add_zero]
  exact_mod_cast hh

private theorem reaching_timeout (b h : ℤ) : Reaching b h (.leaf false) := by
  intro z _ hm
  simp [mass, Tree.success] at hm

private theorem reaching_fork {b h : ℤ} {l r : Tree}
    (il : Reaching b (h + 1) l) (ir : Reaching b (h - 1) r) :
    Reaching b h (l.fork r) := by
  intro z hs hm
  obtain ⟨hd, hl, hr⟩ := short_fork hs
  obtain ⟨h₀, h₁⟩ := split_bounds (show (0 : ℤ) ≤ 1 by decide) hd
  have hchoice : splitZ z = 0 ∨ splitZ z = 1 := by omega
  rw [mass_fork] at hm
  rw [total_fork]
  rcases hchoice with hzero | hone
  · simp only [hzero, sub_zero] at hl hr hm ⊢
    obtain ⟨_, ml, tl⟩ := zero_flow l _ hl
    rw [ml, zero_add] at hm
    rw [tl, zero_add, ← ir _ hr hm]
    congr 1
    push_cast
    ring
  · simp only [hone, sub_self] at hl hr hm ⊢
    obtain ⟨_, mr, tr⟩ := zero_flow r _ hr
    rw [mr, add_zero] at hm
    rw [tr, add_zero, ← il _ hl hm]
    congr 1
    push_cast
    ring

private theorem reaching_stopped (b : ℤ) (n : ℕ) (h : ℤ) : Reaching b h (stopped b n h) := by
  induction n generalizing h with
  | zero =>
    by_cases hh : |h| = b
    · simpa [stopped, hh] using reaching_hit hh
    · simpa [stopped, hh] using reaching_timeout b h
  | succ n ih =>
    by_cases hh : |h| = b
    · simpa [stopped, hh] using reaching_hit hh
    · simpa [stopped, hh] using reaching_fork (ih (h + 1)) (ih (h - 1))

/-- Simultaneously negating all inputs negates each of the linear outputs. -/
private theorem neg_chart (t : Tree) (k : ℚ) (z : t.I → ℚ) :
    t.success (-k) (-z) = -t.success k z ∧ ∀ i, t.dev (-k) (-z) i = -t.dev k z i := by
  induction t generalizing k with
  | leaf ok =>
    refine ⟨?_, fun i => nomatch i⟩
    cases ok <;> simp [Tree.success]
  | fork l r il ir =>
    let s := z (.inl ())
    let zl := fun i : l.I => z (.inr (.inl i))
    let zr := fun i : r.I => z (.inr (.inr i))
    obtain ⟨ml, dl⟩ := il s zl
    obtain ⟨mr, dr⟩ := ir (k - s) zr
    have hsub : -k - -s = -(k - s) := by ring
    constructor
    · change l.success (-s) (-zl) + r.success (-k - -s) (-zr) =
        -(l.success s zl + r.success (k - s) zr)
      rw [hsub, ml, mr]
      ring
    · rintro (u | (i | i))
      · cases u
        change -s - (-k) / 2 = -(s - k / 2)
        ring
      · exact dl i
      · change r.dev (-k - -s) (-zr) i = -r.dev (k - s) zr i
        rw [hsub, dr]

private theorem mass_neg (t : Tree) (k : ℤ) (z : t.I → ℤ) :
    mass t (-k) (-z) = -mass t k z := by
  simpa only [mass, Pi.neg_def, Int.cast_neg] using (neg_chart t k (fun i => (z i : ℚ))).1

private theorem devZ_neg (t : Tree) (k : ℤ) (z : t.I → ℤ) (i : t.I) :
    devZ t (-k) (-z) i = -devZ t k z i := by
  simpa only [devZ, Pi.neg_def, Int.cast_neg] using (neg_chart t k (fun i => (z i : ℚ))).2 i

private theorem total_neg (t : Tree) (k : ℤ) (z : t.I → ℤ) : total t (-k) (-z) = -total t k z := by
  simp only [total, devZ_neg, Finset.sum_neg_distrib]

private theorem nonnegative_height {r : ℕ} {t : Tree} (ht : Reaching (2 * r) 0 t)
    (k : ℤ) (z : t.I → ℤ) (hk : 0 ≤ k) (hn : k ≠ 0 ∨ z ≠ 0)
    (hstar : |(k : ℚ) - mass t k z / 2| < 1) (hs : Short t k z) :
    |total t k z| = (r : ℚ) := by
  have hmass := (mass_bounds t k z hk hs).2
  have hupper := (abs_lt.mp hstar).2
  have hsmall : k < 2 := by exact_mod_cast (show (k : ℚ) < 2 by linarith)
  have hnroot : k ≠ 0 := by
    rintro rfl
    exact hn.elim (fun h => h rfl) (fun h => h (zero_flow t z hs).1)
  have hone : k = 1 := by omega
  subst k
  have hm : 0 < mass t 1 z := by
    rw [Int.cast_one] at hupper
    linarith only [hupper]
  have he := ht z hs hm
  simpa [abs_mul] using he

private theorem local_of_reaching {r : ℕ} {t : Tree} (ht : Reaching (2 * r) 0 t) :
    LocalHeight t r := by
  intro k z hn hstar hs
  change |total t k z| = _
  by_cases hk : 0 ≤ k
  · exact nonnegative_height ht k z hk hn hstar hs
  · have hs' : Short t (-k) (-z) := by
      intro i
      simpa only [devZ_neg, abs_neg] using hs i
    have hstar' : |((-k : ℤ) : ℚ) - mass t (-k) (-z) / 2| < 1 := by
      rw [Int.cast_neg, mass_neg, neg_div, neg_sub_neg, abs_sub_comm]
      exact hstar
    have height := nonnegative_height ht (-k) (-z) (by omega) (Or.inl (by omega)) hstar' hs'
    simpa only [total_neg, abs_neg] using height

/-- A successful walk to either boundary gives a tree of the prescribed absolute
height, with at least half the fair mass on successful leaves. -/
theorem exists_height_tree (r : ℕ) (hr : 0 < r) :
    ∃ t : Tree, (1/2 : ℚ) ≤ t.prob ∧ t.prob ≤ 1 ∧ LocalHeight t r := by
  let t := stopped (2 * r) (8 * r^2) 0
  exact ⟨t, start_probability r hr, (prob_bounds t).2,
    local_of_reaching (reaching_stopped (2 * r) (8 * r^2) 0)⟩

end Erdos1.TreeFlow
