import Mathlib.Tactic

/-!
Independent, integer-only formalization of the recursive flow zero detector.
No imports from Submission or from another agent's proof are used.

`exit2` is twice the bypass flow. `Open` expresses *all* noninput
row inequalities of the half-integral module after multiplication by two.
`Closed` adds the input feedback inequality and the sink inequality.

This file verifies the recursive integer core, NOT the determinant,
Smith-normal-form approximation, or the whole Erdős disproof.
-/
namespace ErdosFlow.IntegerCore

inductive Assignment : ℕ → Type where
  | leaf : ℤ → Assignment 0
  | branch {k : ℕ} : Assignment k → Assignment k → ℤ → Assignment (k + 1)

open Assignment

def input : {k : ℕ} → Assignment k → ℤ
  | _, .leaf a => a
  | _, .branch l _ _ => input l

def monitor : {k : ℕ} → Assignment k → ℤ
  | _, .leaf a => a
  | _, .branch _ _ b => b

def exit2 : {k : ℕ} → Assignment k → ℤ
  | _, .leaf _ => 0
  | _, .branch _ r _ => exit2 r + monitor r

def Open : {k : ℕ} → Assignment k → Prop
  | _, .leaf _ => True
  | _, .branch l r b =>
      Open l ∧ Open r ∧
      (-2 < 2 * input r - exit2 l - monitor l ∧
        2 * input r - exit2 l - monitor l < 2) ∧
      (-2 < 2 * b - monitor l - monitor r ∧
        2 * b - monitor l - monitor r < 2)

def Nonneg : {k : ℕ} → Assignment k → Prop
  | _, .leaf a => 0 ≤ a
  | _, .branch l r b => Nonneg l ∧ Nonneg r ∧ 0 ≤ b

def Zero : {k : ℕ} → Assignment k → Prop
  | _, .leaf a => a = 0
  | _, .branch l r b => Zero l ∧ Zero r ∧ b = 0

def neg : {k : ℕ} → Assignment k → Assignment k
  | _, .leaf a => .leaf (-a)
  | _, .branch l r b => .branch (neg l) (neg r) (-b)

@[simp] theorem input_neg {k : ℕ} (z : Assignment k) : input (neg z) = -input z := by
  induction z with
  | leaf a => rfl
  | branch l r b ihl ihr => simpa [neg, input] using ihl

@[simp] theorem monitor_neg {k : ℕ} (z : Assignment k) :
    monitor (neg z) = -monitor z := by
  cases z <;> rfl

@[simp] theorem exit2_neg {k : ℕ} (z : Assignment k) : exit2 (neg z) = -exit2 z := by
  induction z with
  | leaf a => simp [neg, exit2]
  | branch l r b ihl ihr => simp [neg, exit2, ihr]; ring

theorem open_neg {k : ℕ} (z : Assignment k) (hz : Open z) : Open (neg z) := by
  induction z with
  | leaf a => trivial
  | branch l r b ihl ihr =>
      rcases hz with ⟨hl, hr, hi, hb⟩
      refine ⟨ihl hl, ihr hr, ?_, ?_⟩
      · simp only [input_neg, exit2_neg, monitor_neg]
        omega
      · simp only [monitor_neg]
        omega

theorem nonneg_ports {k : ℕ} (z : Assignment k) (hz : Nonneg z) :
    0 ≤ input z ∧ 0 ≤ monitor z ∧ 0 ≤ exit2 z := by
  induction z with
  | leaf a => exact ⟨hz, hz, le_rfl⟩
  | branch l r b ihl ihr =>
      rcases hz with ⟨hl, hr, hb⟩
      have hL := ihl hl
      have hR := ihr hr
      exact ⟨hL.1, hb, add_nonneg hR.2.2 hR.2.1⟩

theorem zero_ports {k : ℕ} (z : Assignment k) (hz : Zero z) :
    input z = 0 ∧ monitor z = 0 ∧ exit2 z = 0 := by
  induction z with
  | leaf a => exact ⟨hz, hz, rfl⟩
  | branch l r b ihl ihr =>
      rcases hz with ⟨hl, hr, hb⟩
      have hL := ihl hl
      have hR := ihr hr
      exact ⟨hL.1, hb, by change exit2 r + monitor r = 0; omega⟩

theorem nonneg_propagation {k : ℕ} (z : Assignment k) (hz : Open z)
    (ha : 0 ≤ input z) : Nonneg z := by
  induction z with
  | leaf a => exact ha
  | branch l r b ihl ihr =>
      rcases hz with ⟨hl, hr, hi, hb⟩
      have nl : Nonneg l := ihl hl ha
      have pl := nonneg_ports l nl
      have ar : 0 ≤ input r := by omega
      have nr : Nonneg r := ihr hr ar
      have pr := nonneg_ports r nr
      exact ⟨nl, nr, by omega⟩

theorem zero_input {k : ℕ} (z : Assignment k) (hz : Open z)
    (ha : input z = 0) : Zero z := by
  induction z with
  | leaf a => exact ha
  | branch l r b ihl ihr =>
      rcases hz with ⟨hl, hr, hi, hb⟩
      have zl : Zero l := ihl hl ha
      have pl := zero_ports l zl
      have ar : input r = 0 := by omega
      have zr : Zero r := ihr hr ar
      have pr := zero_ports r zr
      exact ⟨zl, zr, by omega⟩

theorem detector_nonneg {k : ℕ} (z : Assignment k) (hz : Open z)
    (ha : 0 ≤ input z) (hb : monitor z = 0) : exit2 z = 0 := by
  induction z with
  | leaf a => rfl
  | branch l r b ihl ihr =>
      rcases hz with ⟨hl, hr, hi, hm⟩
      have nn := nonneg_propagation (branch l r b) ⟨hl, hr, hi, hm⟩ ha
      rcases nn with ⟨nl, nr, nb⟩
      have pl := nonneg_ports l nl
      have pr := nonneg_ports r nr
      change b = 0 at hb
      have br : monitor r = 0 := by
        by_contra hbr
        have bl : monitor l = 0 := by omega
        have el : exit2 l = 0 := ihl hl ha bl
        have ar : input r = 0 := by omega
        have zr : Zero r := zero_input r hr ar
        exact hbr (zero_ports r zr).2.1
      have er : exit2 r = 0 := ihr hr pr.1 br
      change exit2 r + monitor r = 0
      omega

theorem zero_detector {k : ℕ} (z : Assignment k) (hz : Open z)
    (hb : monitor z = 0) : exit2 z = 0 := by
  by_cases ha : 0 ≤ input z
  · exact detector_nonneg z hz ha hb
  · have hn : 0 ≤ input (neg z) := by simp only [input_neg]; omega
    have hm : monitor (neg z) = 0 := by simp [hb]
    have he := detector_nonneg (neg z) (open_neg z hz) hn hm
    simp only [exit2_neg] at he
    omega

def Closed {k : ℕ} (z : Assignment k) : Prop :=
  Open z ∧ (-2 < 2 * input z - exit2 z ∧ 2 * input z - exit2 z < 2) ∧
    (-1 < monitor z ∧ monitor z < 1)

theorem closed_has_only_zero {k : ℕ} (z : Assignment k) (hz : Closed z) : Zero z := by
  rcases hz with ⟨ho, ha, hb⟩
  have bm : monitor z = 0 := by omega
  have ex : exit2 z = 0 := zero_detector z ho bm
  have ia : input z = 0 := by omega
  exact zero_input z ho ia

/-- Coordinates in the same postorder used by the integer matrix generator. -/
def values : {k : ℕ} → Assignment k → List ℤ
  | _, .leaf a => [a]
  | _, .branch l r b => values l ++ values r ++ [b]

/-- All nonsource residuals, multiplied by 2. -/
def openRows : {k : ℕ} → Assignment k → List ℤ
  | _, .leaf _ => []
  | _, .branch l r b => openRows l ++
      [2 * input r - exit2 l - monitor l] ++ openRows r ++
      [2 * b - monitor l - monitor r]

/-- Exactly the entries of `C_k z`, sink first, where `C_k = 2 M_k`. -/
def closedRows {k : ℕ} (z : Assignment k) : List ℤ :=
  [-2 * monitor z, 2 * input z - exit2 z] ++ openRows z

def Short (x : ℤ) : Prop := -2 < x ∧ x < 2

def AllShort (xs : List ℤ) : Prop := ∀ x ∈ xs, Short x

@[simp] theorem allShort_append (xs ys : List ℤ) :
    AllShort (xs ++ ys) ↔ AllShort xs ∧ AllShort ys := by
  simp [AllShort, List.mem_append, or_imp, forall_and]

@[simp] theorem allShort_singleton (x : ℤ) : AllShort [x] ↔ Short x := by
  simp [AllShort]

@[simp] theorem allShort_pair (x y : ℤ) :
    AllShort [x,y] ↔ Short x ∧ Short y := by
  simp [AllShort]

theorem open_iff_rows {k : ℕ} (z : Assignment k) : Open z ↔ AllShort (openRows z) := by
  induction z with
  | leaf a => simp [Open, openRows, AllShort]
  | branch l r b ihl ihr =>
      simp only [openRows, allShort_append, allShort_singleton, ← ihl, ← ihr]
      simp only [Open, Short]
      tauto

theorem closed_iff_rows {k : ℕ} (z : Assignment k) :
    Closed z ↔ AllShort (closedRows z) := by
  have hs : Short (-2 * monitor z) ↔ (-1 < monitor z ∧ monitor z < 1) := by
    unfold Short
    omega
  simp only [closedRows, allShort_append, allShort_pair, ← open_iff_rows, hs]
  simp only [Closed, Short]
  tauto

theorem all_residuals_short_implies_zero {k : ℕ} (z : Assignment k)
    (hz : ∀ x ∈ closedRows z, -2 < x ∧ x < 2) : Zero z := by
  exact closed_has_only_zero z ((closed_iff_rows z).mpr hz)

theorem zero_values {k : ℕ} (z : Assignment k) (hz : Zero z) :
    ∀ x ∈ values z, x = 0 := by
  induction z with
  | leaf a => simpa [values, Zero] using hz
  | branch l r b ihl ihr =>
      rcases hz with ⟨hl, hr, hb⟩
      simp only [values, List.mem_append, List.mem_singleton]
      intro x hx
      rcases hx with (hx | hx) | hx
      · exact ihl hl x hx
      · exact ihr hr x hx
      · exact hx.trans hb

theorem every_coordinate_zero {k : ℕ} (z : Assignment k)
    (hz : ∀ x ∈ closedRows z, -2 < x ∧ x < 2) : ∀ x ∈ values z, x = 0 := by
  exact zero_values z (all_residuals_short_implies_zero z hz)

theorem value_count {k : ℕ} (z : Assignment k) :
    (values z).length + 1 = 2 ^ (k + 1) := by
  induction z with
  | leaf a => rfl
  | @branch k l r b ihl ihr =>
      simp only [values, List.length_append, List.length_singleton]
      rw [pow_succ]
      omega

theorem open_row_count {k : ℕ} (z : Assignment k) :
    (openRows z).length + 1 = (values z).length := by
  induction z with
  | leaf a => rfl
  | branch l r b ihl ihr =>
      simp only [openRows, values, List.length_append, List.length_singleton]
      omega

theorem closed_row_count {k : ℕ} (z : Assignment k) :
    (closedRows z).length = (values z).length + 1 := by
  have h := open_row_count z
  simp only [closedRows, List.length_append, List.length_cons, List.length_nil]
  omega


end ErdosFlow.IntegerCore
