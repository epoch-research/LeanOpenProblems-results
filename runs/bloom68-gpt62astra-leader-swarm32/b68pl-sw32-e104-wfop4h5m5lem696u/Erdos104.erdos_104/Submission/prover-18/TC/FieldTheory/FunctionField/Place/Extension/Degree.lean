/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Submission.TC.FieldTheory.FunctionField.Place.Extension.Basic

public section

namespace TauCeti

namespace Place

universe u v v'

variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
variable [Algebra.IsIntegral F F'] (k F) (P' : Place k F')

instance instIsScalarTowerIntegers : IsScalarTower k (P'.restrict k F).integers P'.integers :=
  .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    rw [coe_algebraMap_integers, coe_algebraMap_constants, coe_algebraMap_constants,
      ← IsScalarTower.algebraMap_apply k F F']

theorem degree_eq_degree_restrict_mul_relativeDegree :
    P'.degree = (P'.restrict k F).degree * relativeDegree k F P' := by
  rw [degree_eq_finrank, degree_eq_finrank, relativeDegree_def,
    Module.finrank_mul_finrank k (P'.restrict k F).ResidueField P'.ResidueField]

end Place

end TauCeti
