import Submission.E101.Process.Code

/-! # First representatives of the used wire names

The fixed rank enumerates *flags*, not metric wires. At each rank look only at
live bits and equality bits to earlier live flags. The resulting sparse enumeration
has no dummy wire, in particular on an empty code. All measurability statements
hold on the full code space; the name laws are needed for correctness, not for
choosing a measurable version on a conull set.
-/

namespace E101.Process

-- Use the existing product σ-algebra without importing the orbit-limit construction.
local instance : BorelSpace Code := by
  let : BorelSpace (Cell → Tile) := inferInstance
  exact Prod.borelSpace

/-- The name portion of validity; these fields have the `root_same_*` signatures. -/
structure NameLaw (x : Code) : Prop where
  refl_iff (i : Flag) : x.same i i = true ↔ x.live i.1 = true
  symm (i j : Flag) : x.same i j = x.same j i
  trans {i j k : Flag} (hij : x.same i j = true) (hjk : x.same j k = true) : x.same i k = true
  same_data {i j : Flag} (hij : x.same i j = true) :
    x.live i.1 = true ∧ x.live j.1 = true ∧ x.vel i = x.vel j ∧ x.off i = x.off j

/-- The good-name locus can itself be used as a Borel restriction. -/
theorem measurableSet_nameLaw : MeasurableSet {x : Code | NameLaw x} := by
  have law (x : Code) : NameLaw x ↔
      (∀ i : Flag, x.same i i = true ↔ x.live i.1 = true) ∧ (∀ i j, x.same i j = x.same j i) ∧
      (∀ i j k, x.same i j = true → x.same j k = true → x.same i k = true) ∧
      ∀ i j, x.same i j = true → x.live i.1 = true ∧ x.live j.1 = true ∧ x.vel i = x.vel j ∧ x.off i = x.off j :=
    ⟨fun h ↦ ⟨h.refl_iff, h.symm, @h.trans, @h.same_data⟩, fun h ↦ ⟨h.1, h.2.1, @h.2.2.1, @h.2.2.2⟩⟩
  simp only [law]; apply Measurable.setOf; unfold Code.same Code.live Code.off Code.vel Code.pos Code.loc; fun_prop

/-- Read the cells in the fixed denumerable pairing order and the four roles in order. -/
def flagRank : Flag ≃ ℕ :=
  ((Denumerable.eqv Cell).prodCongr (Equiv.refl Role)).trans (Nat.divModEquiv 4).symm

/-- A live flag, with no earlier live flag reading its name. -/
def isRep (x : Code) (i : Flag) : Prop :=
  x.live i.1 = true ∧ ∀ n : Fin (flagRank i),
    ¬(x.live (flagRank.symm n).1 = true ∧ x.same i (flagRank.symm n) = true)

instance (x : Code) (i : Flag) : Decidable (isRep x i) := by unfold isRep; infer_instance

abbrev Rep (x : Code) := {i : Flag // isRep x i}

theorem isRep_iff (x : Code) (i : Flag) : isRep x i ↔ x.live i.1 = true ∧
    ∀ j, x.live j.1 = true → x.same i j = true → flagRank i ≤ flagRank j := by
  constructor
  · rintro ⟨hi, h⟩; refine ⟨hi, fun j hj hij ↦ le_of_not_gt fun lt ↦ ?_⟩
    exact h ⟨flagRank j, lt⟩ (by simpa only [Equiv.symm_apply_apply] using And.intro hj hij)
  · rintro ⟨hi, h⟩; refine ⟨hi, fun n ⟨hj, hij⟩ ↦ n.isLt.not_ge ?_⟩
    simpa only [Equiv.apply_symm_apply] using h _ hj hij

private theorem clopen_live (p : Cell) : IsClopen {x : Code | x.live p = true} :=
  (isClopen_discrete {true}).preimage (show Continuous (fun x : Code ↦ x.live p) by unfold Code.live; fun_prop)

private theorem clopen_same (i j : Flag) : IsClopen {x : Code | x.same i j = true} :=
  (isClopen_discrete {true}).preimage (show Continuous (fun x : Code ↦ x.same i j) by unfold Code.same; fun_prop)

/-- In fact only a finite prefix of the occupancy and name coordinates is tested. -/
theorem isClopen_isRep (i : Flag) : IsClopen {x : Code | isRep x i} := by
  apply (clopen_live i.1).inter
  change IsClopen {x : Code | ∀ n : Fin (flagRank i),
    ¬(x.live (flagRank.symm n).1 = true ∧ x.same i (flagRank.symm n) = true)}
  rw [Set.ofPred_forall]; apply isClopen_iInter_of_finite
  intro n; exact ((clopen_live (flagRank.symm n).1).inter (clopen_same i (flagRank.symm n))).compl

theorem measurableSet_isRep (i : Flag) : MeasurableSet {x : Code | isRep x i} :=
  (isClopen_isRep i).isOpen.measurableSet

@[fun_prop] theorem measurable_isRep (i : Flag) : Measurable (fun x : Code ↦ isRep x i) :=
  measurableSet_setOfPred.mp (measurableSet_isRep i)

theorem measurable_isRep_uncurry : Measurable (fun p : Code × Flag ↦ isRep p.1 p.2) :=
  measurable_from_prod_countable_left measurable_isRep

/-- A sequence of optional observations (`inl ()` = skipped index, `inr i` = emit `i`).
The sum type carries its usual measurable space. The non-skipped entries have no repeats. -/
def repEnum (x : Code) (n : ℕ) : Unit ⊕ Flag :=
  if isRep x (flagRank.symm n) then .inr (flagRank.symm n) else .inl ()

theorem measurable_repEnum : Measurable repEnum := measurable_pi_lambda _ fun n ↦
  Measurable.ite (measurableSet_isRep (flagRank.symm n)) measurable_const measurable_const

theorem repEnum_eq_inr_iff (x : Code) (n : ℕ) (i : Flag) :
    repEnum x n = .inr i ↔ isRep x i ∧ n = flagRank i := by
  by_cases h : isRep x (flagRank.symm n)
  · rw [repEnum, if_pos h, Sum.inr.injEq]
    exact ⟨fun e ↦ e ▸ ⟨h, (flagRank.apply_symm_apply n).symm⟩,
      fun ⟨_, e⟩ ↦ e ▸ flagRank.symm_apply_apply i⟩
  · rw [repEnum, if_neg h]; simp only [Sum.inl_ne_inr, false_iff]
    rintro ⟨hr, rfl⟩; exact h (by simpa only [Equiv.symm_apply_apply] using hr)

/-! A total measurable selector for transporting marks indexed by flags. On arbitrary
ill-formed codes it still returns a flag: `i` itself is a candidate fallback. -/

private def candidates (x : Code) (i : Flag) : Set Flag :=
  {j | j = i ∨ x.live j.1 = true ∧ x.same i j = true}

noncomputable def repOf (x : Code) (i : Flag) : Flag :=
  Function.argminOn flagRank (candidates x i) ⟨i, Or.inl rfl⟩

private theorem repOf_mem (x : Code) (i : Flag) : repOf x i ∈ candidates x i :=
  Function.argminOn_mem ..

private theorem repOf_le {x : Code} {i j : Flag} (hj : j ∈ candidates x i) :
    flagRank (repOf x i) ≤ flagRank j := Function.argminOn_le _ _ hj

private theorem repOf_eq_iff (x : Code) (i j : Flag) : repOf x i = j ↔
    j ∈ candidates x i ∧ ∀ k ∈ candidates x i, flagRank j ≤ flagRank k := by
  refine ⟨fun e ↦ e ▸ ⟨repOf_mem x i, fun _ hk ↦ repOf_le hk⟩, ?_⟩
  rintro ⟨hj, h⟩; exact flagRank.injective (le_antisymm (repOf_le hj) (h _ (repOf_mem x i)))

@[fun_prop] theorem measurable_repOf (i : Flag) : Measurable (fun x : Code ↦ repOf x i) := by
  have cand (j : Flag) : Measurable (fun x ↦ j ∈ candidates x i) :=
    measurable_const.or ((measurableSet_setOfPred.mp (clopen_live j.1).isOpen.measurableSet).and
      (measurableSet_setOfPred.mp (clopen_same i j).isOpen.measurableSet))
  apply measurable_to_countable'; intro j
  change MeasurableSet {x : Code | repOf x i = j}
  simp only [repOf_eq_iff]
  exact ((cand j).and (.forall fun k ↦ (cand k).imp measurable_const)).setOf

theorem measurable_repOf_uncurry : Measurable (fun p : Code × Flag ↦ repOf p.1 p.2) :=
  measurable_from_prod_countable_left measurable_repOf

namespace NameLaw
variable {x : Code} (h : NameLaw x)
include h

theorem same_rev {i j : Flag} (hij : x.same i j = true) : x.same j i = true :=
  (h.symm j i).trans hij

theorem eq_of_isRep_same {i j : Flag} (hi : isRep x i) (hj : isRep x j) (e : x.same i j = true) :
    i = j := flagRank.injective (le_antisymm ((isRep_iff ..).mp hi |>.2 j hj.1 e)
      ((isRep_iff ..).mp hj |>.2 i hi.1 (h.same_rev e)))

theorem same_repOf {i : Flag} (hi : x.live i.1 = true) : x.same i (repOf x i) = true := by
  rcases repOf_mem x i with e | e
  · rw [e]; exact (h.refl_iff i).mpr hi
  · exact e.2

theorem isRep_repOf {i : Flag} (hi : x.live i.1 = true) : isRep x (repOf x i) := by
  have e := h.same_repOf hi
  exact (isRep_iff ..).mpr ⟨(h.same_data e).2.1, fun j hj ej ↦ repOf_le (Or.inr ⟨hj, h.trans e ej⟩)⟩

theorem repOf_eq_of_same {i j : Flag} (e : x.same i j = true) : repOf x i = repOf x j := by
  obtain ⟨hi, hj, _⟩ := h.same_data e
  exact h.eq_of_isRep_same (h.isRep_repOf hi) (h.isRep_repOf hj)
    (h.trans (h.same_rev (h.same_repOf hi)) (h.trans e (h.same_repOf hj)))

/-- Equality of canonical indices is an exact equality-bit test on live flags. -/
theorem same_iff_repOf_eq {i j : Flag} (hi : x.live i.1 = true) (hj : x.live j.1 = true) :
    x.same i j = true ↔ repOf x i = repOf x j := by
  refine ⟨h.repOf_eq_of_same, fun e ↦ ?_⟩
  have bit := h.same_repOf hi
  rw [e] at bit; exact h.trans bit (h.same_rev (h.same_repOf hj))

theorem same_iff_rep_eq (i j : Rep x) : x.same i j = true ↔ i = j :=
  ⟨fun e ↦ Subtype.ext (h.eq_of_isRep_same i.property j.property e), fun e ↦ e ▸ (h.refl_iff j).2 j.property.1⟩

theorem repOf_of_isRep {i : Flag} (hi : isRep x i) : repOf x i = i :=
  h.eq_of_isRep_same (h.isRep_repOf hi.1) hi (h.same_rev (h.same_repOf hi.1))

/-- Each used name occurs at exactly one representative flag. -/
theorem existsUnique_rep {i : Flag} (hi : x.live i.1 = true) :
    ∃! j, isRep x j ∧ x.same i j = true :=
  ⟨repOf x i, ⟨h.isRep_repOf hi, h.same_repOf hi⟩, fun _ ⟨hr, e⟩ ↦
    h.eq_of_isRep_same hr (h.isRep_repOf hi) (h.trans (h.same_rev e) (h.same_repOf hi))⟩

theorem existsUnique_repEnum {i : Flag} (hi : x.live i.1 = true) :
    ∃! n, ∃ j, repEnum x n = .inr j ∧ x.same i j = true := by
  obtain ⟨j, ⟨hr, e⟩, hu⟩ := h.existsUnique_rep hi
  refine ⟨flagRank j, ⟨j, (repEnum_eq_inr_iff ..).2 ⟨hr, rfl⟩, e⟩, ?_⟩
  rintro n ⟨k, hk, ek⟩; obtain ⟨hrk, rfl⟩ := (repEnum_eq_inr_iff ..).1 hk
  exact congrArg flagRank (hu k ⟨hrk, ek⟩)

end NameLaw
end E101.Process
