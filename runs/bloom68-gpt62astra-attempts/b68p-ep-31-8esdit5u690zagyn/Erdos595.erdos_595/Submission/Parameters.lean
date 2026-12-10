import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Cardinal parameters for the disjoint-mask construction

Use the initial ordinal of the successor of the palette cardinal for the stages.
A position at `i` is either a natural number (leaving room for a dummy) or a
profile tagged by its earlier stage. Thus the space needed for the replays is
built into the recursion, even at limit stages.
-/

namespace Mask595

noncomputable section

open Cardinal Order

/-- More stages than there are palettes of natural-number colors. -/
def Stage : Type := (succ #(Set ℕ)).ord.ToType

instance : LinearOrder Stage := inferInstanceAs (LinearOrder (succ #(Set ℕ)).ord.ToType)
instance : WellFoundedLT Stage := inferInstanceAs (WellFoundedLT (succ #(Set ℕ)).ord.ToType)

private theorem stage_mk : #Stage = succ #(Set ℕ) := mk_ord_toType _

theorem no_palette_inj : ¬ Nonempty (Stage ↪ Set ℕ) := by
  rintro ⟨e⟩
  have h := e.cardinal_le
  rw [stage_mk] at h
  exact (lt_succ _).not_ge h

/-- Packet positions, with a separate slot for every possible earlier replay. -/
def Pos : Stage → Type :=
  wellFounded_lt.fix fun (i : Stage) (prev : ∀ j : Stage, j < i → Type) ↦
    ℕ ⊕ (Σ h : {h : Stage // h < i}, (prev h.val h.property → ℕ))

private theorem pos_eq (i : Stage) :
    Pos i = (ℕ ⊕ (Σ h : {h : Stage // h < i}, (Pos h.val → ℕ))) :=
  WellFounded.fix_eq _ _ i

theorem slot_embed (i : Stage) :
    Nonempty ((Σ h : {h : Stage // h < i}, (Pos h.val → ℕ)) ↪ Pos i) := by
  rw [pos_eq i]
  exact ⟨⟨Sum.inr, Sum.inr_injective⟩⟩

theorem profile_infinite (i : Stage) : ℵ₀ ≤ #(Pos i → ℕ) := by
  rw [pos_eq i]
  exact aleph0_le_mk _

/-- Bound all profiles by counting them with their stage tags still attached. -/
private def sigma : Cardinal.{0} := max #Stage #(Σ i : Stage, (Pos i → ℕ))

private theorem profile_le_sigma (i : Stage) : #(Pos i → ℕ) ≤ sigma := by
  apply le_trans _ (le_max_right _ _)
  rw [mk_sigma]
  exact le_sum (fun j : Stage ↦ #(Pos j → ℕ)) i

/-- A single cardinal closed under exponentiation by each profile size. -/
def tau : Cardinal.{0} := 2 ^ sigma

theorem profile_succ_le (i : Stage) : succ #(Pos i → ℕ) ≤ tau :=
  succ_le_of_lt ((profile_le_sigma i).trans_lt (cantor sigma))

theorem pow_profile (i : Stage) : tau ^ #(Pos i → ℕ) = tau := by
  have hν := profile_infinite i
  have hle := profile_le_sigma i
  rw [tau, ← power_mul, mul_eq_left (hν.trans hle) hle (aleph0_pos.trans_le hν).ne']

/-- The row and history labels are taken from a successor cardinal. -/
def Row : Type := (succ tau).out

theorem row_mk : #Row = succ tau := mk_out _

private theorem sigma_lt_row : sigma < #Row := by
  rw [row_mk]
  exact (cantor sigma).trans (lt_succ tau)

private theorem profile_le_row (i : Stage) : #(Pos i → ℕ) ≤ #Row :=
  (profile_le_sigma i).trans sigma_lt_row.le

theorem retire_lt : #(Σ i : Stage, (Pos i → ℕ)) < #Row :=
  (le_max_right #Stage _).trans_lt sigma_lt_row

/-- Bound for all partial profile tests on the common row set. -/
def budget : Cardinal.{0} := 2 ^ #Row

theorem row_le_budget : #Row ≤ budget := (cantor #Row).le

theorem stage_le_budget : #Stage ≤ budget :=
  (le_max_left _ _).trans (sigma_lt_row.le.trans row_le_budget)

theorem budget_inf : ℵ₀ ≤ budget := by
  refine (aleph0_le_mk (Set ℕ)).trans (le_trans ?_ stage_le_budget)
  rw [stage_mk]
  exact le_succ _

theorem pos_le_budget (i : Stage) : #(Pos i) ≤ budget := calc
  #(Pos i) ≤ #(Pos i → ℕ) := by
    rw [← power_def ℕ (Pos i), mk_nat]
    exact (cantor' _ one_lt_aleph0).le
  _ ≤ budget := (profile_le_row i).trans row_le_budget

theorem tests_le_budget (i : Stage) : #(Row → Option (Pos i → ℕ)) ≤ budget := by
  rw [← power_def (Option (Pos i → ℕ)) Row, mk_option, add_one_eq (profile_infinite i)]
  exact (power_le_power_right (profile_le_row i)).trans_eq
    (power_self_eq ((profile_infinite i).trans (profile_le_row i)))

end

end Mask595
