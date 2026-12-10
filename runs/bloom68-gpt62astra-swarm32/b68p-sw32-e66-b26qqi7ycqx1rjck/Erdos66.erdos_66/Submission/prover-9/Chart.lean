import FormalConjecturesUtil

/-! # Physical slots, stage windows and support keys -/

namespace Erdos66.Roll

open Finset Filter

/-- The labelling of an entire physical digit. `none` excludes it; the numeric tag
may encode guard digits, curve parameters, hash colours and singleton correction points. -/
structure Slot where
  r : ℕ
  hr : 2 ≤ r
  lab : ℕ → Option ℕ

theorem Slot.pos (s : Slot) : 0 < s.r := Nat.lt_of_lt_of_le (by decide : 0 < 2) s.hr

/-- Slots are numbered from 0, least significant first. Stage `i` can only constrain slots `<i`. -/
structure Chart where
  slot : ℕ → Slot
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  hlo : ∀ i, lo i ≤ hi i
  hhi : ∀ i, hi i ≤ i

/-- Independent activation is per *whole key*, not per represented integer. -/
@[ext] structure Key where
  i : ℕ
  top : ℕ
  bot : ℕ
  labels : ℕ →₀ ℕ
  deriving DecidableEq

namespace Chart
variable (c : Chart)

def place (j : ℕ) : ℕ := ∏ l ∈ range j, (c.slot l).r
@[simp] theorem place_zero : c.place 0 = 1 := by simp [place]
@[simp] theorem place_succ (j : ℕ) : c.place (j+1) = c.place j * (c.slot j).r := by
  simp [place, prod_range_succ]
theorem place_pos (j : ℕ) : 0 < c.place j := prod_pos fun l _ => (c.slot l).pos

theorem strictMono_place : StrictMono c.place := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [place_succ]
  have := c.place_pos i
  have := (c.slot i).hr
  nlinarith

theorem place_dvd {j k : ℕ} (h : j ≤ k) : c.place j ∣ c.place k := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => exact ih.trans (by rw [place_succ]; exact dvd_mul_right ..)

def digit (a j : ℕ) : ℕ := a / c.place j % (c.slot j).r
theorem digit_lt (a j : ℕ) : c.digit a j < (c.slot j).r := Nat.mod_lt _ (c.slot j).pos

private theorem stage_exists (a : ℕ) : ∃ i, a < c.place (i+1) :=
  ⟨a,(Nat.lt_succ_self _).trans_le (c.strictMono_place.id_le _)⟩

/-- `stage 0 = 0`; otherwise `stage a = i` iff `place i ≤ a < place (i+1)`. -/
def stage (a : ℕ) : ℕ := Nat.find (c.stage_exists a)

theorem lt_place_succ_stage (a : ℕ) : a < c.place (c.stage a+1) := Nat.find_spec (c.stage_exists a)

theorem place_stage_le {a : ℕ} (ha : 0 < a) : c.place (c.stage a) ≤ a := by
  cases h : c.stage a with
  | zero => rw [place_zero]; omega
  | succ k =>
    have hk : k < Nat.find (c.stage_exists a) := by change k < c.stage a; omega
    exact not_lt.mp (Nat.find_min (c.stage_exists a) hk)

theorem stage_eq_iff {a i : ℕ} (ha : 0 < a) : c.stage a = i ↔ c.place i ≤ a ∧ a < c.place (i+1) := by
  constructor
  · rintro rfl; exact ⟨c.place_stage_le ha,c.lt_place_succ_stage _⟩
  · rintro ⟨h₁,h₂⟩
    refine Nat.le_antisymm (Nat.find_min' _ h₂) (le_of_not_gt fun h => ?_)
    exact (not_lt_of_ge h₁) <| (c.lt_place_succ_stage _).trans_le (c.strictMono_place.monotone h)

theorem tendsto_stage : Tendsto c.stage atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (c.place b)] with a ha
  by_contra! hlt
  exact (not_lt_of_ge ha) <| (c.lt_place_succ_stage _).trans_le (c.strictMono_place.monotone hlt)

def active (i : ℕ) : Finset ℕ := Ico (c.lo i) (c.hi i)
def validAt (i a : ℕ) : Prop := ∀ j ∈ c.active i, ((c.slot j).lab (c.digit a j)).isSome
def support (a : ℕ) : Prop := 0 < a ∧ c.validAt (c.stage a) a

noncomputable def keyAt (i a : ℕ) : Key where
  i := i
  top := a / c.place (c.hi i)
  bot := a % c.place (c.lo i)
  labels := Finsupp.onFinset (c.active i)
    (fun j => if j ∈ c.active i then ((c.slot j).lab (c.digit a j)).getD 0 else 0)
    (by intro j h; by_contra hn; simp [hn] at h)

@[simp] theorem keyAt_i (i a : ℕ) : (c.keyAt i a).i = i := rfl
@[simp] theorem keyAt_top (i a : ℕ) : (c.keyAt i a).top = a / c.place (c.hi i) := rfl
@[simp] theorem keyAt_bot (i a : ℕ) : (c.keyAt i a).bot = a % c.place (c.lo i) := rfl
@[simp] theorem keyAt_labels (i a j : ℕ) : (c.keyAt i a).labels j =
    if j ∈ c.active i then ((c.slot j).lab (c.digit a j)).getD 0 else 0 := by
  simp [keyAt]

open scoped Classical in
noncomputable def key (a : ℕ) : Option Key := if c.support a then some (c.keyAt (c.stage a) a) else none

def inFiber (k : Key) (a : ℕ) : Prop := c.key a = some k

theorem key_eq_some {a : ℕ} {k : Key} : c.key a = some k ↔ c.support a ∧ c.keyAt (c.stage a) a = k := by
  classical
  by_cases h : c.support a <;> simp [key,h]

theorem stage_of_mem_fiber {k : Key} {a : ℕ} (h : c.inFiber k a) : c.stage a = k.i := by
  have e := congrArg Key.i (c.key_eq_some.mp h).2
  simpa using e

end Chart
end Erdos66.Roll
