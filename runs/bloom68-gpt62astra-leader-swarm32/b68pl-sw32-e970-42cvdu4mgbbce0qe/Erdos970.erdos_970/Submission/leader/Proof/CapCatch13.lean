import Submission.Proof.HeightShift13

/-! # Closing the Jacobsthal local cap on signed intervals

A `LineReceipt` is not a line-cap assumption: it is actual paired inverse
output together with the elementary catalogue height data. Its clock price
is a freely chosen exponent. Choosing that exponent *after* obtaining the
uniform structured-host cap permits one local contradiction at every
sufficiently large length and every signed origin. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Origin13
open Finset Filter HostArm20 Real

/-- The two counts have their exact signed and phase coordinates, respectively. -/
def rough (H : ℕ) (a : ℤ) : ℕ :=
  ((Ico a (a+H)).filter fun x=>∀p∈H.sqrt.primesLE,¬(p:ℤ)∣x).card

def onHost (H : ℕ) (r : ℕ→ℤ) : ℕ :=
  ((Ico 1 (1+(H:ℤ))).filter fun x => ∀p∈H.sqrt.primesLE,¬Int.ModEq p x (r p)).card

/-- Actual paired inverse data, with raw *pre-translation* heights only. -/
structure LineReceipt (δ κ τ : ℝ) (H : ℕ) (a : ℤ) where
  w : ℕ
  N : ℕ
  Q : ℕ
  U : ℕ
  graphN : ℕ
  envelope : ℕ
  D : Finset ℕ
  E : Finset ℕ
  edges : Finset (ℕ×ℕ)
  C : ℕ→ℤ
  r : ℕ→ℤ
  h : ℚ
  paired : Feed δ w N Q U C r h D E edges
  origin : ∀ p∈H.sqrt.primesLE, Int.ModEq p (-a) (r p)
  wheel : (w:ℝ) ≤ (H:ℝ)^τ
  pivots : (max Q U:ℝ) ≤ (H:ℝ)^τ
  scale : (H:ℝ)^κ ≤ N
  box : (graphN:ℝ) ≤ (H:ℝ)^(1+τ)
  fee : (envelope:ℝ) ≤ (H:ℝ)^τ
  line : ∃ (u:ℕ) (t:ℤ), 0<u ∧ u≤4*envelope^8 ∧ |t|≤8*(graphN:ℤ)*envelope^8 ∧ h=Rat.divInt t u

/-- The structured endpoint for one fixed `δ,κ,η,c` and one row length.
Its input is in the *translated* coordinates and has already been verified to
have small reduced numerator and denominator. -/
def HostCapAt (δ κ η c : ℝ) (H : ℕ) : Prop :=
  ∀ (w N Q U : ℕ) (C r : ℕ→ℤ) (h : ℚ) (D E : Finset ℕ) (Z : Finset (ℕ×ℕ)),
    (w:ℝ) ≤ (H:ℝ)^η → (max Q U:ℝ) ≤ (H:ℝ)^η → (H:ℝ)^κ ≤ N →
    Feed δ w N Q U C r h D E Z → (h.den:ℝ) ≤ (H:ℝ)^η →
    |(h.num:ℝ)| ≤ h.den*(H:ℝ)^(1+η) →
    (onHost H r:ℝ) ≤ H/(log H/2+c*log (log H))

lemma bound_rewrite (β : ℝ) (H : ℕ) : (H:ℝ)/(log H/2+(β/2)*log (log H)) =
    2*H/(log H+β*log (log H)) := by
  rw [show log H/2+(β/2)*log (log H)=(log H+β*log (log H))/2 by ring,div_div_eq_mul_div]; ring

/-- Combine an eventual structured cap and actual inverse. The inverse need
only work on violations of the requested cap; `η/64` is the sole raw exponent
tested. There is no uniformity in a clock hidden in an `Eventually` binder. -/
theorem close_hot {β δ κ η : ℝ} (hη : 0<η)
    (hcap : ∀ᶠ H : ℕ in atTop, HostCapAt δ κ η (β/2) H)
    (hinv : ∀ᶠ H : ℕ in atTop, ∀ a : ℤ,
      2*H/(log H+β*log (log H)) < (rough H a:ℝ) → Nonempty (LineReceipt δ κ (η/64) H a)) :
    ∀ᶠ H : ℕ in atTop, ∀ a : ℤ, (rough H a:ℝ) ≤ 2*H/(log H+β*log (log H)) := by
  filter_upwards [hcap,hinv,catalogue_height η hη,eventually_ge_atTop 1] with H hc hi hheight hH
  intro a
  by_contra! hbad
  obtain ⟨R⟩ := hi a hbad
  obtain ⟨u,t,hu,hue,ht,hf⟩ := R.line
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hpow : (H:ℝ)^(η/64) ≤ (H:ℝ)^η := rpow_le_rpow_of_exponent_le hH' (by linarith)
  obtain ⟨hd,_,ha⟩ := hheight R.graphN R.envelope u t R.h
    (R.box.trans (rpow_le_rpow_of_exponent_le hH' (by linarith))) R.fee hu hue ht hf
  obtain ⟨F,_,hcount⟩ := paired a H H.sqrt.primesLE R.paired R.origin
  have hS := hc R.w R.N R.Q R.U _ _ _ R.D R.E R.edges (R.wheel.trans hpow)
    (R.pivots.trans hpow) R.scale F hd ha
  rw [bound_rewrite] at hS
  change rough H a = onHost H (fun p=>R.r p+1) at hcount
  rw [hcount] at hbad
  exact hbad.not_ge hS

/-- The critical quantifier order: structured-cap tolerances follow a
fixed density and arm scale, but precede all varying rows. The inverse may
have arbitrarily poor convergence for each fixed requested tolerance. -/
def Catches (β δ κ : ℝ) : Prop := ∀ τ : ℝ, 0<τ → ∀ᶠ H : ℕ in atTop, ∀ a : ℤ,
  2*H/(log H+β*log (log H)) < (rough H a:ℝ) → Nonempty (LineReceipt δ κ τ H a)

def StructuredCap : Prop := ∀ δ κ : ℝ, 0<δ → 0<κ → ∃ η > (0:ℝ),
  ∀ c : ℝ, 0 ≤ c → ∀ᶠ H : ℕ in atTop, HostCapAt δ κ η c H

/-- Local cap sufficient for the sharp root reduction. Neither input is
claimed by this theorem; both are explicit and refer to the same inverse
`Feed`, not a fresh idealized incidence model. -/
theorem local_bound (β δ κ : ℝ) (hβ : 0 ≤ β) (hδ : 0<δ) (hκ : 0<κ)
    (cap : StructuredCap) (catch' : Catches β δ κ) :
    ∀ᶠ H : ℕ in atTop, ∀ a : ℤ, (rough H a:ℝ) ≤ 2*H/(log H+β*log (log H)) := by
  obtain ⟨η,hη,ht⟩ := cap δ κ hδ hκ
  exact close_hot hη (ht (β/2) (by linarith)) (catch' (η/64) (by linarith))

end Erdos970.Origin13
