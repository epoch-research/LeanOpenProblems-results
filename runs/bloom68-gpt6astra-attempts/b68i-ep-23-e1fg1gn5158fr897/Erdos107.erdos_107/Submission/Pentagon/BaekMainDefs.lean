/-
Copyright (c) 2026 Jineon Baek. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jineon Baek
-/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Basic
import Submission.Pentagon.BaekConfigDefault
import Submission.Pentagon.BaekEtvDefault

/-!
# LeanPool.ErdosTuzaValtr.Main.Defs

Source-only copy of `LeanPool.ErdosTuzaValtr.Main.Defs` by Jineon Baek.
Used here only for the eight-point, four-cap-or-five-gon bound.
The combinatorial declarations are isolated in `ErdosSzekeresPentagon.Baek`;
list and finset support retain their upstream namespaces. No LeanPool import is required.
-/

namespace ErdosSzekeresPentagon.Baek

noncomputable section

variable {α : Type _} [LinearOrder α] (C : Config α)

/-- The configuration-relative main goal at level `n`: any large cap-free, cup-free finset
contains an interweaved laced configuration. -/
def Config.MainGoal (n : ℕ) : Prop :=
  ∀ S : Finset α,
    Nat.choose (n + 2) 2 + 2 ≤ S.card →
      ¬C.HasNCap 4 S → ¬C.HasNCup (n + 3) S → ∃ p q r s, C.HasInterweavedLaced (n + 2) S p q r s

/-- The main goal under the without-loss-of-generality assumption that a certain join is absent. -/
def Config.MainGoalWlog (n : ℕ) : Prop :=
  ∀ S : Finset α,
    ¬C.HasJoin (n + 2) (n + 1) S →
      Nat.choose (n + 2) 2 + 2 ≤ S.card →
        ¬C.HasNCap 4 S → ¬C.HasNCup (n + 3) S → ∃ p q r s, C.HasInterweavedLaced (n + 2) S p q r s

end

end ErdosSzekeresPentagon.Baek
