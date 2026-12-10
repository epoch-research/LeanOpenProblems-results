import Submission.Tree.Basic

/-!
# Bounded integer averaging lifts

Integer correction intervals give exact bounded lifts of an averaging tree.
The compatibility predicate below checks **every** subtree, not just the root.
A bound on the roots at a cut controls the upper corrections above the cut
without any further loss; the height bound controls all nodes below the cut.
-/

namespace ErdosTree

/-- Every subtree of height `r`, at depth `d` in a tree of height `r + d`,
has root at most `B`. No bound on the other entries is asserted. -/
def CutRootBound (r : ℕ) : (d : ℕ) → ℤ → Tree (r + d) ℤ → Prop
  | 0, B, w => w.root ≤ B
  | d + 1, B, w => CutRootBound r d B w.2.1 ∧ CutRootBound r d B w.2.2

@[simp] theorem cutRootBound_zero (r : ℕ) (B : ℤ) (w : Tree r ℤ) :
    CutRootBound r 0 B w ↔ w.root ≤ B := Iff.rfl

@[simp] theorem cutRootBound_succ (r d : ℕ) (B : ℤ)
    (w : Tree (r + (d + 1)) ℤ) :
    CutRootBound r (d + 1) B w ↔
      CutRootBound r d B w.2.1 ∧ CutRootBound r d B w.2.2 := Iff.rfl

namespace Lift

/-- The least correction giving a positive lift of a subtree. -/
def lower (q : ℤ) : {h : ℕ} → Tree h ℤ → ℤ
  | 0, b => -((b - 1) / q)
  | _ + 1, w => (lower q w.2.1 + lower q w.2.2 + 1) / 2

/-- The least correction giving a positive lift of the negative subtree.
The upper endpoint for a lift strictly below `C * q` is `C - gap q w`. -/
def gap (q : ℤ) : {h : ℕ} → Tree h ℤ → ℤ
  | 0, b => b / q + 1
  | _ + 1, w => (gap q w.2.1 + gap q w.2.2 + 1) / 2

/-- Nonemptiness of the correction interval at every node. -/
def Compatible (q C : ℤ) : {h : ℕ} → Tree h ℤ → Prop
  | 0, w => lower q w + gap q w ≤ C
  | _ + 1, w => lower q w + gap q w ≤ C ∧
      Compatible q C w.2.1 ∧ Compatible q C w.2.2

theorem Compatible.root {h : ℕ} {q C : ℤ} {w : Tree h ℤ}
    (hw : Compatible q C w) : lower q w + gap q w ≤ C := by
  cases h with
  | zero => exact hw
  | succ h => exact hw.1

/-- Exact splitting of an integer in the sum of two nonempty integer intervals. -/
lemma interval_split (a b c d t : ℤ)
    (hab : a ≤ b) (hcd : c ≤ d) (hlo : a + c ≤ t) (hhi : t ≤ b + d) :
    ∃ x y : ℤ, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧ x + y = t := by
  by_cases h : a ≤ t - d
  · refine ⟨t - d, d, ?_, ?_, hcd, le_rfl, ?_⟩ <;> omega
  · refine ⟨a, t - a, le_rfl, hab, ?_, ?_, ?_⟩ <;> omega

/-- A ceiling average preserves an integer upper bound without loss. -/
lemma ceiling_average_le (a b K : ℤ) (ha : a ≤ K) (hb : b ≤ K) :
    (a + b + 1) / 2 ≤ K := by
  omega

/-- Minimal positive representatives at a leaf, for both signs. -/
lemma leaf_bounds {q : ℤ} (hq : 0 < q) (b : ℤ) :
    (0 < b + q * (-((b - 1) / q)) ∧ b + q * (-((b - 1) / q)) ≤ q) ∧
    (0 < -b + q * (b / q + 1) ∧ -b + q * (b / q + 1) ≤ q) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hp0 := Int.emod_nonneg (b - 1) hq0
  have hpq := Int.emod_lt_of_pos (b - 1) hq
  have hp := Int.emod_add_mul_ediv (b - 1) q
  have hk0 := Int.emod_nonneg b hq0
  have hkq := Int.emod_lt_of_pos b hq
  have hk := Int.emod_add_mul_ediv b q
  constructor <;> constructor <;> nlinarith

/-- One upward step in the height bound for a positive minimal lift. -/
lemma minimum_step {q a b c u v H : ℤ} (hq : 0 < q)
    (havg : b + c = 2 * a)
    (hl : 0 < b + q * u ∧ b + q * u ≤ H * q)
    (hr : 0 < c + q * v ∧ c + q * v ≤ H * q) :
    0 < a + q * ((u + v + 1) / 2) ∧
      a + q * ((u + v + 1) / 2) ≤ (H + 1) * q := by
  have hlo : u + v ≤ 2 * ((u + v + 1) / 2) := by omega
  have hhi : 2 * ((u + v + 1) / 2) ≤ u + v + 1 := by omega
  have hloq := mul_le_mul_of_nonneg_left hlo hq.le
  have hhiq := mul_le_mul_of_nonneg_left hhi hq.le
  constructor <;> nlinarith

/-- At height `h`, both minimal positive lifted roots are at most `(h+1)q`.
The original tree need not be positive for this bound. -/
theorem minimum_bounds {h : ℕ} {q : ℤ} {w : Tree h ℤ}
    (hq : 0 < q) (hw : w.Averaging) :
    (0 < w.root + q * lower q w ∧
      w.root + q * lower q w ≤ ((h : ℤ) + 1) * q) ∧
    (0 < -w.root + q * gap q w ∧
      -w.root + q * gap q w ≤ ((h : ℤ) + 1) * q) := by
  induction h with
  | zero => simpa [Tree.root, lower, gap] using leaf_bounds hq w
  | succ h ih =>
    have hl := ih hw.2.1
    have hr := ih hw.2.2
    have hp := minimum_step hq hw.1 hl.1 hr.1
    have hn : -w.2.1.root + -w.2.2.root = 2 * -w.1 := by
      linear_combination -hw.1
    have hk := minimum_step hq hn hl.2 hr.2
    constructor
    · simpa [Tree.root, lower, Nat.cast_add, Nat.cast_one, add_assoc] using hp
    · simpa [Tree.root, gap, Nat.cast_add, Nat.cast_one, add_assoc] using hk

/-- Positivity of the original tree makes zero an admissible lower correction. -/
theorem lower_nonpos {h : ℕ} {q : ℤ} {w : Tree h ℤ}
    (hq : 0 < q) (hw : Tree.All (fun x => 0 < x) w) : lower q w ≤ 0 := by
  induction h with
  | zero =>
    change -((w - 1) / q) ≤ 0
    change 0 < w at hw
    apply neg_nonpos.mpr
    exact Int.ediv_nonneg (sub_nonneg.mpr (Int.add_one_le_iff.mpr hw)) hq.le
  | succ h ih =>
    exact ceiling_average_le _ _ 0 (ih hw.2.1) (ih hw.2.2)

/-- In particular the prescribed root `q` needs exactly zero lower correction. -/
theorem lower_eq_zero {h : ℕ} {q : ℤ} {w : Tree h ℤ}
    (hq : 0 < q) (hw : w.Averaging) (hpos : Tree.All (fun x => 0 < x) w)
    (hroot : w.root = q) : lower q w = 0 := by
  have hlo := lower_nonpos hq hpos
  have hmin := (minimum_bounds hq hw).1.1
  rw [hroot] at hmin
  have : 0 ≤ lower q w := by
    by_contra hn
    have : lower q w ≤ -1 := by omega
    nlinarith
  omega

/-- The correction interval at a root is wide enough when `C ≥ 2(h+1)`. -/
theorem correction_sum_le {h : ℕ} {q : ℤ} {w : Tree h ℤ}
    (hq : 0 < q) (hw : w.Averaging) :
    lower q w + gap q w ≤ 2 * ((h : ℤ) + 1) := by
  have hb := minimum_bounds hq hw
  nlinarith [hb.1.2, hb.2.2]

/-- The height bound gives compatibility at every descendant, not just the root. -/
theorem compatible_of_height {h : ℕ} {q C : ℤ} {w : Tree h ℤ}
    (hq : 0 < q) (hw : w.Averaging) (hC : 2 * ((h : ℤ) + 1) ≤ C) :
    Compatible q C w := by
  induction h with
  | zero => exact (correction_sum_le hq hw).trans hC
  | succ h ih =>
    have hCh : 2 * ((h : ℤ) + 1) ≤ C := by
      push_cast at hC
      omega
    exact ⟨(correction_sum_le hq hw).trans hC, ih hw.2.1 hCh, ih hw.2.2 hCh⟩

/-- A root bound at the cut controls the upper correction at every ancestor.
Unlike the height bound, this incurs no loss above the cut. -/
theorem gap_le_of_cut {r d : ℕ} {q D : ℤ} {w : Tree (r + d) ℤ}
    (hq : 0 < q) (hw : w.Averaging) (hcut : CutRootBound r d (D * q) w) :
    gap q w ≤ (r : ℤ) + 1 + D := by
  induction d with
  | zero =>
    have hb := (minimum_bounds hq hw).2.2
    change w.root ≤ D * q at hcut
    simp only [Nat.add_zero] at hb
    nlinarith
  | succ d ih =>
    exact ceiling_average_le _ _ _ (ih hw.2.1 hcut.1) (ih hw.2.2 hcut.2)

/-- Below the cut use the height bound; above it use positivity and the
lossless upper-correction bound. Thus every node has a nonempty interval. -/
theorem compatible_of_cut {r d : ℕ} {q D C : ℤ} {w : Tree (r + d) ℤ}
    (hq : 0 < q) (hw : w.Averaging) (hpos : Tree.All (fun x => 0 < x) w)
    (hcut : CutRootBound r d (D * q) w)
    (hCheight : 2 * ((r : ℤ) + 1) ≤ C) (hCcut : (r : ℤ) + 1 + D ≤ C) :
    Compatible q C w := by
  induction d with
  | zero => exact compatible_of_height hq hw hCheight
  | succ d ih =>
    have hp := lower_nonpos hq hpos
    have hk := gap_le_of_cut hq hw hcut
    refine ⟨?_, ih hw.2.1 hpos.2.1 hcut.1, ih hw.2.2 hpos.2.2 hcut.2⟩
    omega

/-- A feasible correction gives the required strict bounds at the root. -/
lemma root_value_bounds {h : ℕ} {q C z : ℤ} {w : Tree h ℤ}
    (hq : 0 < q) (hw : w.Averaging)
    (hlo : lower q w ≤ z) (hhi : z ≤ C - gap q w) :
    0 < w.root + q * z ∧ w.root + q * z < C * q := by
  have hb := minimum_bounds hq hw
  have hlq := mul_le_mul_of_nonneg_left hlo hq.le
  have hhq := mul_le_mul_of_nonneg_left hhi hq.le
  constructor <;> nlinarith [hb.1.1, hb.2.1]

/-- The full correction interval is attainable whenever all subtree intervals
are nonempty. This is an exact integer lift, including all parity constraints. -/
theorem realize {h : ℕ} {q C : ℤ} {w : Tree h ℤ}
    (hq : 0 < q) (hw : w.Averaging) (hc : Compatible q C w)
    (z : ℤ) (hlo : lower q w ≤ z) (hhi : z ≤ C - gap q w) :
    ∃ β : Tree h ℤ, β.Averaging ∧ β.root = w.root + q * z ∧
      Tree.All (fun x => 0 < x ∧ x < C * q) β ∧
      Tree.Rel (fun x b => q ∣ x - b) β w := by
  induction h generalizing z with
  | zero =>
    refine ⟨w + q * z, trivial, rfl, root_value_bounds hq hw hlo hhi, ?_⟩
    change q ∣ (w + q * z) - w
    exact ⟨z, by ring⟩
  | succ h ih =>
    have hlc := hc.2.1.root
    have hrc := hc.2.2.root
    have hlow : lower q w.2.1 + lower q w.2.2 ≤ 2 * z := by
      change (lower q w.2.1 + lower q w.2.2 + 1) / 2 ≤ z at hlo
      omega
    have hhigh : 2 * z ≤ (C - gap q w.2.1) + (C - gap q w.2.2) := by
      change z ≤ C - (gap q w.2.1 + gap q w.2.2 + 1) / 2 at hhi
      omega
    obtain ⟨x, y, hxlo, hxhi, hylo, hyhi, hsum⟩ :=
      interval_split (lower q w.2.1) (C - gap q w.2.1)
        (lower q w.2.2) (C - gap q w.2.2) (2 * z)
        (by omega) (by omega) hlow hhigh
    obtain ⟨l, hlavg, hlroot, hlbound, hlrel⟩ := ih hw.2.1 hc.2.1 x hxlo hxhi
    obtain ⟨r, hravg, hrroot, hrbound, hrrel⟩ := ih hw.2.2 hc.2.2 y hylo hyhi
    refine ⟨(w.1 + q * z, l, r), ⟨?_, hlavg, hravg⟩, rfl,
      ⟨root_value_bounds hq hw hlo hhi, hlbound, hrbound⟩, ?_⟩
    · change l.root + r.root = 2 * (w.1 + q * z)
      rw [hlroot, hrroot]
      nlinarith [hw.1]
    · exact ⟨⟨z, by ring⟩, hlrel, hrrel⟩

end Lift

/-- Generic bounded integer averaging lift from a bound on the cut roots.

`D` and `C` are integers. The only bounds imposed on the original entries are
positivity and the root bound at the cut; no separate bound is needed below it.
Both conditions on `C` are used at **all** relevant nodes. -/
theorem bounded_integer_averaging_lift {r d : ℕ} {q D C : ℤ}
    (w : Tree (r + d) ℤ) (hq : 0 < q) (hw : w.Averaging)
    (hpos : Tree.All (fun x => 0 < x) w) (hroot : w.root = q)
    (_hD : 0 ≤ D) (hcut : CutRootBound r d (D * q) w)
    (hCheight : 2 * ((r : ℤ) + 1) ≤ C) (hCcut : (r : ℤ) + 1 + D ≤ C) :
    ∃ β : Tree (r + d) ℤ, β.Averaging ∧ β.root = q ∧
      Tree.All (fun x => 0 < x ∧ x < C * q) β ∧
      Tree.Rel (fun x b => q ∣ x - b) β w := by
  have hc := Lift.compatible_of_cut hq hw hpos hcut hCheight hCcut
  have hp := Lift.lower_nonpos hq hpos
  have hk := (Lift.gap_le_of_cut hq hw hcut).trans hCcut
  obtain ⟨β, hβavg, hβroot, hβbound, hβrel⟩ :=
    Lift.realize hq hw hc 0 hp (by omega)
  refine ⟨β, hβavg, ?_, hβbound, hβrel⟩
  simpa [hroot] using hβroot

end ErdosTree
