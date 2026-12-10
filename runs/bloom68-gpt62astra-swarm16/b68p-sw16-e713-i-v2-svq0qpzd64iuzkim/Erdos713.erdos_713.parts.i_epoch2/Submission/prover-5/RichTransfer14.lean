import Submission.RichOracle14
import Submission.RichSelectMark2
import Submission.RichMass4
import Submission.PaletteArms11

/-! Specialize the forbidden-set estimate to packed pages and to the actual good-pair
predicate used in marked incidence placement. The cap on books is per unoriented edge. -/

namespace Erdos713.Rich
open Finset SimpleGraph Filter E713.RichMass E713.RichSelect E713.Packing
open scoped Classical

/-- Direct specialization of `liftPair_of_arms` to the four packed pages.  In particular
only flags on opposite arms must be separated. -/
theorem packedPages_fit {V : Type*} [Fintype V] {J G : SimpleGraph V} [DecidableRel J.Adj]
    {m C : ℕ} (P : Palette G J m C) : FitsArms J (bag J) P.flag (LiftPair G m) := by
  intro A B a b T hab x y hx hy hxn hyn cross avoidL avoidR
  have hl (z : Bool) := adj_of_mem_bag J (hx z)
  have hr (z : Bool) := adj_of_mem_bag J (hy z)
  refine liftPair_of_arms x y (fun z ↦ P.page (hl z).2) (fun z ↦ P.page (hr z).2)
    (fun z ↦ (P.page (hl z).1).adj) (fun z ↦ (P.page (hr z).1).adj) (P.page hab).adj hxn hyn ?_ ?_ ?_
  · simpa only [Palette.page_foot] using cross
  · simpa only [Palette.page_foot] using avoidL
  · simpa only [Palette.page_foot] using avoidR

/-- Unnormalized mass of bad ordered pairs for the *actual* selector, with weights
from `RichMass4.walks`.  `L` controls the undirected cap; the dart load is at most twice that. -/
theorem eventually_bad_walks.{v} (h m K : ℕ) {D L ε : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj], Fintype.card V ≤ n →
      (completeBipartiteGraph (Fin h) (Fin h)).Free J → (J.maxDegree : ℝ) ≤ D * Real.sqrt n →
      ∀ {G : SimpleGraph V} {C : ℕ}, Palette G J m C → (C : ℝ) ≤ L * Real.sqrt n →
      (∑ A, ∑ B, if Good G m K A B then (0 : ℝ) else (walks J A B : ℝ)) ≤
        ε * (n : ℝ)^3 * Real.sqrt n := by
  filter_upwards [eventually_bad_mass.{v} h (2*m+2) K hD (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hL) he]
    with n hn V _ _ J _ hv hf hd G C P hC
  have hmass := hn J hv hf hd (bag J) P.flag (LiftPair G m)
    (fun _ _ _ hx ↦ adj_of_mem_bag J hx) (fun _ _ _ hx ↦ two_le_of_mem_bag J hx)
    (packedPages_fit P) (fun t ↦ P.card_flag_le t.fst t.snd) (fun w ↦ ?_)
  · simpa only [Good, walks_eq, fiberMass] using hmass
  · rw [dartFlagLoad_eq_card_filter]
    calc
      _ ≤ (2 : ℝ) * C := by exact_mod_cast P.card_dart_flag_le w
      _ ≤ _ := by rw [mul_assoc]; gcongr

end Erdos713.Rich
