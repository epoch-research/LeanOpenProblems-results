/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Distinct subset sums

This file defines finite sets of natural numbers with distinct subset sums and
records the cardinality of the powerset.
-/

namespace FiniteBoundSubmission.ErdosMoser

open Finset

/-- A finite set has distinct subset sums if the subset-sum map on its powerset
is injective. -/
def HasDistinctSubsetSums (A : Finset ℕ) : Prop :=
  ∀ S ∈ A.powerset, ∀ T ∈ A.powerset, S.sum id = T.sum id → S = T

/-- The powerset of a finite set has cardinality `2 ^ A.card`. -/
theorem powersetCardEqTwoPow (A : Finset ℕ) :
    A.powerset.card = 2 ^ A.card := by
  rw [Finset.card_powerset]

end FiniteBoundSubmission.ErdosMoser
