import Submission.Compiler713.Lift

/-! # Pinned squares with specified, extendible corners

All four names are ordinary host vertices. In `OpenKernel` the helper is
adjacent to the **first** corner `r`. Forbidden labels can include either
terminal; every bus vertex (including each pin interior) avoids both terminals.
The existence assertion concerns the actual `BusFlags` of the compiler.
-/

namespace Compiler713

variable {V : Type*}

/-- An oriented square with distinct terminals and distinct corners. The
other four inequalities follow from looplessness. -/
structure PinnedSquare (G : SimpleGraph V) (h p r s : V) : Prop where
  hp : h ≠ p
  rs : r ≠ s
  hr : G.Adj h r
  pr : G.Adj p r
  hs : G.Adj h s
  ps : G.Adj p s

/-- Pinned bus completion with specified corners, uniform over forbidden sets
of size at most `B`. No choice of a bus is made in advance. -/
def OpenKernel (G : SimpleGraph V) (u K : ℕ) (h p r s : V) : Prop :=
  h ≠ p ∧ ∀ F : Finset V, F.card ≤ K → r ∉ F → s ∉ F →
    ∃ f : Bus u → V, BusFlags G h p f ∧ Function.Injective f ∧
      f (.corner false) = r ∧ f (.corner true) = s ∧
      ∀ i, f i ∉ F ∧ f i ≠ h ∧ f i ≠ p

/-- The terminal pair has at least one open, oriented square. -/
def OpenPair (G : SimpleGraph V) (u K : ℕ) (h p : V) : Prop :=
  ∃ r s, OpenKernel G u K h p r s

variable {G : SimpleGraph V} {u B b : ℕ} {h p r s : V}

theorem OpenKernel.pinnedSquare (ho : OpenKernel G u B h p r s) : PinnedSquare G h p r s := by
  obtain ⟨f,hf,hi,hr,hs,_⟩ := ho.2 ∅ (by simp) (by simp) (by simp)
  refine ⟨ho.1,?_,hr ▸ hf.xr false,hr ▸ hf.yr false,hs ▸ hf.xr true,hs ▸ hf.yr true⟩
  intro he
  have := hi (hr.trans (he.trans hs.symm))
  cases this

/-- Conjunction form, also convenient for tuple destructuring. -/
theorem OpenKernel.square {K : ℕ} (ho : OpenKernel G u K h p r s) :
    h ≠ p ∧ r ≠ s ∧ G.Adj h r ∧ G.Adj p r ∧ G.Adj h s ∧ G.Adj p s :=
  let q := ho.pinnedSquare
  ⟨q.hp,q.rs,q.hr,q.pr,q.hs,q.ps⟩

theorem OpenKernel.mono (ho : OpenKernel G u B h p r s) (hb : b ≤ B) :
    OpenKernel G u b h p r s := ⟨ho.1, fun F hF => ho.2 F (hF.trans hb)⟩

end Compiler713
