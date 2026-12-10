import Submission.Proof.BookReceipt13

/-! # A same-pivot assembly for empirical capture

The diagnostic readout may be shared between the analytic and counting
halves. Neither the density nor the bad rectangle may be weakened when the
common test family is extracted. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.CatchesJoin13
open Filter Finset Box21 ShelfFiscal17 RectRun17
open Brun18.DelMeso.Keys Origin13

/-- Complete wheel at the deterministic outer grid. -/
noncomputable def wheel (g H : ℕ) := (gridW g H)^2

def Shape (α : ℝ) (g T H : ℕ) (B : Finset Pair) (t : Box21.Key) : Prop :=
  Dense B H.sqrt (depth (gridW g H) T) (avoids (wheel g H).primesLE) α t

def Bounded (g L H : ℕ) (a : ℤ) (B : Finset Pair) (t : Box21.Key) : Prop :=
  ∀u∈edges B t, length (-a) H (t.1*u.1*u.2) ≤ (gridW g H)^L

/-- One fixed wheel and density for a given quantitative cap. `read` refers
only to this original signed row and its true dense pivot. -/
def Left (β α : ℝ) (g T : ℕ) (read : ℕ → ℤ → Finset Pair → Box21.Key → Prop) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀a : ℤ,
    2*H/(Real.log H+β*Real.log (Real.log H)) < (rough H a:ℝ) →
      ∃B t, Shape α g T H B t ∧ read H a B t

/-- The test index type is fixed, but the one scheme is computed anew on the
true run at the given height, origin and bad set. -/
def Right (κ : Type*) (α : ℝ) (g j T L C : ℕ)
    (read : ℕ → ℤ → Finset Pair → Box21.Key → Prop) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ (a:ℤ) (B:Finset Pair) (t:Box21.Key), Shape α g T H B t →
    read H a B t → Bounded g L H a B t ∧ ∃d : Scheme ℕ κ, Tests (run a H g j (wheel g H) B t) d H g j C

/-- No convergence in `τ` of the sets or of the test family is required: the
same fixed physical readout supplies the scheme, and only its fiscal size
upper bounds are strengthened when closing the local argument. -/
theorem catches {κ : Type*} {β α : ℝ} {g j T L C : ℕ} {read}
    (hg : 0<g) (hα : 0<α) (hα1 : α≤1) (hot : Left β α g T read)
    (bank : Right κ α g j T L C read) : Catches β ((α/4)^2) (2/5) := by
  intro τ ht
  filter_upwards [BookReceipt13.at_pivot (κ:=κ) hg j T L C hα hα1 ht,
    (grid_tends hg).eventually_ge_atTop 2, hot, bank] with H hp hw hl hr a ha
  obtain ⟨B,t,den,obs⟩ := hl a ha
  obtain ⟨len,d,ok⟩ := hr a B t den obs
  exact hp _ B a t (by nlinarith) le_rfl den len d ok

end Erdos970.CatchesJoin13
