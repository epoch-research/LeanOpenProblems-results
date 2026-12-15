import Submission.GraphCNF

/-!
# Universal `SYM48 × S_5` + `V_4` Root Normalization Verifier (Zero Mathlib Imports)
-/

namespace Erdos508

open Erdos508.LRAT

/-- Explicit 5-color mapping `Fin 5 → Fin 5`. -/
structure ColorPerm5 where
  c0 : Fin 5
  c1 : Fin 5
  c2 : Fin 5
  c3 : Fin 5
  c4 : Fin 5
deriving Repr, DecidableEq

def applyColorPerm (cp : ColorPerm5) (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => cp.c0
  | 1 => cp.c1
  | 2 => cp.c2
  | 3 => cp.c3
  | _ => cp.c4

def allFin5 : List (Fin 5) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]

theorem mem_allFin5 (x : Fin 5) : x ∈ allFin5 := by
  rcases x with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [allFin5]

def isInjective5B (cp : ColorPerm5) : Bool :=
  allFin5.all fun a =>
    allFin5.all fun b =>
      (a == b) || (applyColorPerm cp a != applyColorPerm cp b)

theorem applyColorPerm_injective {cp : ColorPerm5} (hinj : isInjective5B cp = true) :
    ∀ a b : Fin 5, applyColorPerm cp a = applyColorPerm cp b → a = b := by
  intro a b hab
  unfold isInjective5B at hinj
  rw [List.all_eq_true] at hinj
  have ha := hinj a (mem_allFin5 a)
  rw [List.all_eq_true] at ha
  have hb := ha b (mem_allFin5 b)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hb
  rcases hb with heq | hne
  · exact heq
  · exact absurd hab hne

def natToFin5 (c : Nat) : Fin 5 :=
  if h : c < 5 then ⟨c, h⟩ else ⟨0, by omega⟩

/-- Check that `path` records `(u, c)` for `u`. -/
def pathHasColorB (path : List (Nat × Nat)) (u c : Nat) : Bool :=
  path.any (· == (u, c))

def PathExtends (col : Nat → Fin 5) (path : List (Nat × Nat)) : Prop :=
  ∀ p ∈ path, (col p.1).val = p.2

theorem pathHasColorB_sound {col : Nat → Fin 5} {path : List (Nat × Nat)} {u c : Nat}
    (hext : PathExtends col path) (hhas : pathHasColorB path u c = true) :
    (col u).val = c := by
  unfold pathHasColorB at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨p, hp, heq⟩
  simp only [beq_iff_eq] at heq
  subst heq
  exact hext (u, c) hp

/-- Verify all automorphisms stored in `perms : BTree (Nat × BTree Nat)`. -/
def AllPermsValid (adj : AdjDB) : BTree (Nat × BTree Nat) → Prop
  | .leaf => True
  | .node none l r => AllPermsValid adj l ∧ AllPermsValid adj r
  | .node (some (_, perm)) l r =>
      checkAutoSubB adj perm adj = true ∧ AllPermsValid adj l ∧ AllPermsValid adj r

def checkAllPermsB (adj : AdjDB) : BTree (Nat × BTree Nat) → Bool
  | .leaf => true
  | .node none l r => checkAllPermsB adj l && checkAllPermsB adj r
  | .node (some (_, perm)) l r =>
      checkAutoSubB adj perm adj && checkAllPermsB adj l && checkAllPermsB adj r

theorem allPermsValid_of_check {adj : AdjDB} {perms : BTree (Nat × BTree Nat)}
    (hc : checkAllPermsB adj perms = true) : AllPermsValid adj perms := by
  induction perms with
  | leaf => trivial
  | node val l r ihl ihr =>
      cases val with
      | none =>
          simp only [checkAllPermsB, Bool.and_eq_true] at hc
          exact ⟨ihl hc.1, ihr hc.2⟩
      | some pair =>
          simp only [checkAllPermsB, Bool.and_eq_true] at hc
          exact ⟨hc.1.1, ihl hc.1.2, ihr hc.2⟩

theorem get?_permValid {adj : AdjDB} {perms : BTree (Nat × BTree Nat)}
    {idx pid : Nat} {perm : BTree Nat}
    (hv : AllPermsValid adj perms) (hget : perms.get? idx = some (pid, perm)) :
    checkAutoSubB adj perm adj = true := by
  induction perms generalizing idx with
  | leaf => simp [BTree.get?] at hget
  | node val l r ihl ihr =>
      simp only [BTree.get?] at hget
      split at hget
      · split at hget
        · subst hget; exact hv.1
        · contradiction
      · split at hget
        · cases val with
          | none => exact ihl hv.1 hget
          | some _ => exact ihl hv.2.1 hget
        · cases val with
          | none => exact ihr hv.2 hget
          | some _ => exact ihr hv.2.2 hget

/-- Entry for cube `cid`: `(cid, vcOpt, spec)`. -/
abbrev CubeEntry := Nat × Option Nat × CubeSpec

/-- Verify `V_4 = ⟨p4, p7⟩` + optional `(3 4)` color-swap soundness for `entry`. -/
def checkV4EntryB (p4 p7 : BTree Nat) (u5 v5 u11 v11 : Nat) (entry : CubeEntry) : Bool :=
  let (_, vcOpt, spec) := entry
  (applyPerm p4 u5 == v5) && (applyPerm p4 v5 == u5) &&
  (applyPerm p7 u11 == v11) && (applyPerm p7 v11 == u11) &&
  (applyPerm p7 u5 == u5) && (applyPerm p7 v5 == v5) &&
  (spec.lePairs == [(u5, v5), (u11, v11)]) &&
  (spec.posUnits.all fun wc => (applyPerm p4 wc.1 == wc.1) && (applyPerm p7 wc.1 == wc.1)) &&
  match vcOpt with
  | none => spec.negUnits.isEmpty
  | some vc =>
      (applyPerm p4 vc == vc) && (applyPerm p7 vc == vc) &&
      (spec.negUnits == [(vc, 4)]) &&
      (spec.posUnits.all fun wc => (wc.2 != 3) && (wc.2 != 4) && (wc.2 < 5))

theorem exists_v4Normalized {adj : AdjDB} {p4 p7 : BTree Nat}
    (hp4 : checkAutoSubB adj p4 adj = true) (hp7 : checkAutoSubB adj p7 adj = true)
    {u5 v5 u11 v11 : Nat} {entry : CubeEntry}
    (hv4 : checkV4EntryB p4 p7 u5 v5 u11 v11 entry = true)
    {col : Nat → Fin 5} (hprop : AdjTreeProper col adj)
    (hpos : ∀ p ∈ entry.2.2.posUnits, (col p.1).val = p.2) :
    ∃ col' : Nat → Fin 5, AdjTreeProper col' adj ∧ SatisfiesCubeSpec entry.2.2 col' := by
  rcases entry with ⟨cid, vcOpt, spec⟩
  unfold checkV4EntryB at hv4
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv4
  rcases hv4 with ⟨⟨⟨⟨⟨⟨⟨⟨hu5v5, hv5u5⟩, hu11v11⟩, hv11u11⟩, hp7u5⟩, hp7v5⟩, hlePairs⟩, hfixPos⟩, hvcPart⟩
  -- Step A: optional swapColor 3 4 on vcOpt
  have hStepA : ∃ colA : Nat → Fin 5,
      AdjTreeProper colA adj ∧
      (∀ p ∈ spec.posUnits, (colA p.1).val = p.2) ∧
      (∀ p ∈ spec.negUnits, (colA p.1).val ≠ p.2) ∧
      (∀ p ∈ spec.negUnits, applyPerm p4 p.1 = p.1 ∧ applyPerm p7 p.1 = p.1) := by
    cases vcOpt with
    | none =>
        simp only [List.isEmpty_iff] at hvcPart
        refine ⟨col, hprop, hpos, ?_, ?_⟩ <;> simp [hvcPart]
    | some vc =>
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at hvcPart
        rcases hvcPart with ⟨⟨⟨hp4vc, hp7vc⟩, hnegEq⟩, hno34⟩
        by_cases hvc4 : (col vc).val = 4
        · let c3 : Fin 5 := ⟨3, by omega⟩
          let c4 : Fin 5 := ⟨4, by omega⟩
          let colA := fun u => swapColor c3 c4 (col u)
          refine ⟨colA, adjTreeProper_comp_inj (swapColor_injective c3 c4) hprop, ?_, ?_, ?_⟩
          · intro p hp
            have hval := hpos p hp
            have hn := hno34 p hp
            have hne3 : col p.1 ≠ c3 := by intro he; have := congrArg Fin.val he; dsimp [c3] at this; omega
            have hne4 : col p.1 ≠ c4 := by intro he; have := congrArg Fin.val he; dsimp [c4] at this; omega
            have hsw : colA p.1 = col p.1 := by unfold colA swapColor; simp [hne3, hne4]
            rw [hsw, hval]
          · intro p hp
            rw [hnegEq] at hp; simp only [List.mem_singleton] at hp; subst hp
            have heq4 : col vc = c4 := Fin.ext hvc4
            have hsw : colA vc = c3 := by unfold colA swapColor; simp [heq4, c3, c4]
            rw [hsw]; dsimp [c3]; omega
          · intro p hp
            rw [hnegEq] at hp; simp only [List.mem_singleton] at hp; subst hp
            exact ⟨hp4vc, hp7vc⟩
        · refine ⟨col, hprop, hpos, ?_, ?_⟩
          · intro p hp
            rw [hnegEq] at hp; simp only [List.mem_singleton] at hp; subst hp
            exact hvc4
          · intro p hp
            rw [hnegEq] at hp; simp only [List.mem_singleton] at hp; subst hp
            exact ⟨hp4vc, hp7vc⟩
  rcases hStepA with ⟨colA, hpropA, hposA, hnegA, hfixNeg⟩
  -- Step B: apply p4 if colA u5 > colA v5
  have hStepB : ∃ colB : Nat → Fin 5,
      AdjTreeProper colB adj ∧
      (∀ p ∈ spec.posUnits, (colB p.1).val = p.2) ∧
      (∀ p ∈ spec.negUnits, (colB p.1).val ≠ p.2) ∧
      (colB u5).val ≤ (colB v5).val := by
    by_cases hle5 : (colA u5).val ≤ (colA v5).val
    · exact ⟨colA, hpropA, hposA, hnegA, hle5⟩
    · let colB := fun u => colA (applyPerm p4 u)
      refine ⟨colB, adjTreeProper_comp_perm hpropA hp4, ?_, ?_, ?_⟩
      · intro p hp; dsimp [colB]; rw [(hfixPos p hp).1]; exact hposA p hp
      · intro p hp; dsimp [colB]; rw [(hfixNeg p hp).1]; exact hnegA p hp
      · dsimp [colB]; rw [hu5v5, hv5u5]; omega
  rcases hStepB with ⟨colB, hpropB, hposB, hnegB, hle5B⟩
  -- Step C: apply p7 if colB u11 > colB v11
  by_cases hle11 : (colB u11).val ≤ (colB v11).val
  · refine ⟨colB, hpropB, hposB, hnegB, ?_⟩
    rw [hlePairs]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hle5B
    · exact hle11
  · let colC := fun u => colB (applyPerm p7 u)
    refine ⟨colC, adjTreeProper_comp_perm hpropB hp7, ?_, ?_, ?_⟩
    · intro p hp; dsimp [colC]; rw [(hfixPos p hp).2]; exact hposB p hp
    · intro p hp; dsimp [colC]; rw [(hfixNeg p hp).2]; exact hnegB p hp
    · rw [hlePairs]
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp [colC]; rw [hp7u5, hp7v5]; exact hle5B
      · dsimp [colC]; rw [hu11v11, hv11u11]; omega

/-- Decision tree normalizing arbitrary root colorings (`col u0 = 0`) into one of the 48 cubes. -/
inductive NormTree where
  | blocked (u v c : Nat) : NormTree
  | leaf (permIdx : Nat) (cp : ColorPerm5) (cubeIdx : Nat) (srcColors : List Nat) : NormTree
  | branch (vertex : Nat) (c0 c1 c2 c3 c4 : NormTree) : NormTree
deriving Repr

def checkLeafMatchB (perm : BTree Nat) (cp : ColorPerm5) (path : List (Nat × Nat)) :
    List (Nat × Nat) → List Nat → Bool
  | [], [] => true
  | (tu, tc) :: restPos, sc :: restSc =>
      (sc < 5) &&
      pathHasColorB path (applyPerm perm tu) sc &&
      ((applyColorPerm cp (natToFin5 sc)).val == tc) &&
      checkLeafMatchB perm cp path restPos restSc
  | _, _ => false

theorem checkLeafMatchB_sound {col : Nat → Fin 5} {perm : BTree Nat} {cp : ColorPerm5}
    {path : List (Nat × Nat)} (hext : PathExtends col path) :
    ∀ (posUnits : List (Nat × Nat)) (srcColors : List Nat),
      checkLeafMatchB perm cp path posUnits srcColors = true →
      ∀ p ∈ posUnits, (applyColorPerm cp (col (applyPerm perm p.1))).val = p.2 := by
  intro posUnits
  induction posUnits with
  | nil => intro _ _ p hp; simp at hp
  | cons hd tl ih =>
      intro srcColors hm p hp
      cases srcColors with
      | nil => simp [checkLeafMatchB] at hm
      | cons sc restSc =>
          rcases hd with ⟨tu, tc⟩
          simp only [checkLeafMatchB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
          rcases hm with ⟨⟨⟨hsc5, hhas⟩, hmap⟩, hrest⟩
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · have hcol_sc : (col (applyPerm perm tu)).val = sc := pathHasColorB_sound hext hhas
            have hfin_eq : col (applyPerm perm tu) = natToFin5 sc := by
              unfold natToFin5
              rw [dif_pos hsc5]
              exact Fin.ext hcol_sc
            rw [hfin_eq, hmap]
          · exact ih restSc hrest p hp

def verifyNormTreeB (adj : AdjDB) (perms : BTree (Nat × BTree Nat))
    (cubes : BTree CubeEntry) (path : List (Nat × Nat)) : NormTree → Bool
  | .blocked u v c =>
      pathHasColorB path u c && pathHasColorB path v c && hasEdgeB adj u v
  | .leaf permIdx cp cubeIdx srcColors =>
      isInjective5B cp &&
      match perms.get? (permIdx + 1), cubes.get? (cubeIdx + 1) with
      | some (pid, perm), some (cid, _, spec) =>
          (pid == permIdx) && (cid == cubeIdx) &&
          checkLeafMatchB perm cp path spec.posUnits srcColors
      | _, _ => false
  | .branch v t0 t1 t2 t3 t4 =>
      verifyNormTreeB adj perms cubes ((v, 0) :: path) t0 &&
      verifyNormTreeB adj perms cubes ((v, 1) :: path) t1 &&
      verifyNormTreeB adj perms cubes ((v, 2) :: path) t2 &&
      verifyNormTreeB adj perms cubes ((v, 3) :: path) t3 &&
      verifyNormTreeB adj perms cubes ((v, 4) :: path) t4

/-- All entries in `cubes` pass `checkV4EntryB` and have `cid < numCubes`. -/
def AllCubesV4Valid (p4 p7 : BTree Nat) (u5 v5 u11 v11 numCubes : Nat) : BTree CubeEntry → Prop
  | .leaf => True
  | .node none l r => AllCubesV4Valid p4 p7 u5 v5 u11 v11 numCubes l ∧
                      AllCubesV4Valid p4 p7 u5 v5 u11 v11 numCubes r
  | .node (some entry) l r =>
      (entry.1 < numCubes ∧ checkV4EntryB p4 p7 u5 v5 u11 v11 entry = true) ∧
      AllCubesV4Valid p4 p7 u5 v5 u11 v11 numCubes l ∧
      AllCubesV4Valid p4 p7 u5 v5 u11 v11 numCubes r

def checkAllCubesV4B (p4 p7 : BTree Nat) (u5 v5 u11 v11 numCubes : Nat) : BTree CubeEntry → Bool
  | .leaf => true
  | .node none l r => checkAllCubesV4B p4 p7 u5 v5 u11 v11 numCubes l &&
                      checkAllCubesV4B p4 p7 u5 v5 u11 v11 numCubes r
  | .node (some entry) l r =>
      decide (entry.1 < numCubes) && checkV4EntryB p4 p7 u5 v5 u11 v11 entry &&
      checkAllCubesV4B p4 p7 u5 v5 u11 v11 numCubes l &&
      checkAllCubesV4B p4 p7 u5 v5 u11 v11 numCubes r

theorem allCubesV4Valid_of_check {p4 p7 : BTree Nat} {u5 v5 u11 v11 numCubes : Nat}
    {cubes : BTree CubeEntry}
    (hc : checkAllCubesV4B p4 p7 u5 v5 u11 v11 numCubes cubes = true) :
    AllCubesV4Valid p4 p7 u5 v5 u11 v11 numCubes cubes := by
  induction cubes with
  | leaf => trivial
  | node val l r ihl ihr =>
      cases val with
      | none =>
          simp only [checkAllCubesV4B, Bool.and_eq_true] at hc
          exact ⟨ihl hc.1, ihr hc.2⟩
      | some entry =>
          simp only [checkAllCubesV4B, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ⟨⟨hc.1.1.1, hc.1.1.2⟩, ihl hc.1.2, ihr hc.2⟩

theorem get?_cubeV4Valid {p4 p7 : BTree Nat} {u5 v5 u11 v11 numCubes : Nat}
    {cubes : BTree CubeEntry} {idx : Nat} {entry : CubeEntry}
    (hv : AllCubesV4Valid p4 p7 u5 v5 u11 v11 numCubes cubes)
    (hget : cubes.get? idx = some entry) :
    entry.1 < numCubes ∧ checkV4EntryB p4 p7 u5 v5 u11 v11 entry = true := by
  induction cubes generalizing idx with
  | leaf => simp [BTree.get?] at hget
  | node val l r ihl ihr =>
      simp only [BTree.get?] at hget
      split at hget
      · split at hget
        · subst hget; exact hv.1
        · contradiction
      · split at hget
        · cases val with
          | none => exact ihl hv.1 hget
          | some _ => exact ihl hv.2.1 hget
        · cases val with
          | none => exact ihr hv.2 hget
          | some _ => exact ihr hv.2.2 hget

theorem verifyNormTreeB_sound {adj : AdjDB} {perms : BTree (Nat × BTree Nat)}
    {cubes : BTree CubeEntry} {p4 p7 : BTree Nat} {u5 v5 u11 v11 numCubes : Nat}
    (hperms : AllPermsValid adj perms)
    (hp4 : checkAutoSubB adj p4 adj = true) (hp7 : checkAutoSubB adj p7 adj = true)
    (hcubes : AllCubesV4Valid p4 p7 u5 v5 u11 v11 numCubes cubes)
    {col : Nat → Fin 5} (hprop : AdjTreeProper col adj) :
    ∀ (nt : NormTree) (path : List (Nat × Nat)),
      PathExtends col path →
      verifyNormTreeB adj perms cubes path nt = true →
      ∃ (entry : CubeEntry),
        cubes.get? (entry.1 + 1) = some entry ∧
        entry.1 < numCubes ∧
        ∃ col' : Nat → Fin 5, AdjTreeProper col' adj ∧ SatisfiesCubeSpec entry.2.2 col' := by
  intro nt
  induction nt with
  | blocked u v c =>
      intro path hext hv
      simp only [verifyNormTreeB, Bool.and_eq_true] at hv
      have hu := pathHasColorB_sound hext hv.1.1
      have hvv := pathHasColorB_sound hext hv.1.2
      have hne := hasEdgeB_proper hprop hv.2
      exact absurd (Fin.ext (hu.trans hvv.symm)) hne
  | leaf permIdx cp cubeIdx srcColors =>
      intro path hext hv
      unfold verifyNormTreeB at hv
      simp only [Bool.and_eq_true] at hv
      rcases hv with ⟨hinjB, hrest⟩
      cases hpget : perms.get? (permIdx + 1) with
      | none => simp [hpget] at hrest
      | some ppair =>
          rcases ppair with ⟨pid, perm⟩
          cases hcget : cubes.get? (cubeIdx + 1) with
          | none => simp [hpget, hcget] at hrest
          | some entry =>
              rcases entry with ⟨cid, vcOpt, spec⟩
              simp only [hpget, hcget, Bool.and_eq_true, beq_iff_eq] at hrest
              rcases hrest with ⟨⟨hpid, hcid⟩, hleaf⟩
              subst hcid
              have hpermOk := get?_permValid hperms hpget
              have hcV4 := get?_cubeV4Valid hcubes hcget
              let colMid := fun u => applyColorPerm cp (col (applyPerm perm u))
              have hpropMid : AdjTreeProper colMid adj :=
                adjTreeProper_comp_inj (applyColorPerm_injective hinjB)
                  (adjTreeProper_comp_perm hprop hpermOk)
              have hposMid := checkLeafMatchB_sound hext spec.posUnits srcColors hleaf
              rcases exists_v4Normalized hp4 hp7 hcV4.2 hpropMid hposMid with ⟨colF, hpF, hsF⟩
              exact ⟨(cid, vcOpt, spec), hcget, hcV4.1, colF, hpF, hsF⟩
  | branch v t0 t1 t2 t3 t4 ih0 ih1 ih2 ih3 ih4 =>
      intro path hext hv
      simp only [verifyNormTreeB, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩
      have hlt : (col v).val < 5 := (col v).isLt
      rcases (by omega : (col v).val = 0 ∨ (col v).val = 1 ∨ (col v).val = 2 ∨ (col v).val = 3 ∨ (col v).val = 4)
        with hc | hc | hc | hc | hc
      · apply ih0 ((v, 0) :: path) _ hv0
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hc
        · exact hext p hp
      · apply ih1 ((v, 1) :: path) _ hv1
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hc
        · exact hext p hp
      · apply ih2 ((v, 2) :: path) _ hv2
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hc
        · exact hext p hp
      · apply ih3 ((v, 3) :: path) _ hv3
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hc
        · exact hext p hp
      · apply ih4 ((v, 4) :: path) _ hv4
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hc
        · exact hext p hp

/-- Master top-level root reduction theorem: ANY proper 5-coloring of `adj` reduces to one of `numCubes` cubes! -/
def checkMasterRootB (adj : AdjDB) (u0 : Nat) (perms : BTree (Nat × BTree Nat))
    (p4 p7 : BTree Nat) (u5 v5 u11 v11 numCubes : Nat)
    (cubes : BTree CubeEntry) (nt : NormTree) : Bool :=
  checkAllPermsB adj perms &&
  checkAutoSubB adj p4 adj &&
  checkAutoSubB adj p7 adj &&
  checkAllCubesV4B p4 p7 u5 v5 u11 v11 numCubes cubes &&
  verifyNormTreeB adj perms cubes [(u0, 0)] nt

theorem masterRoot_reduce {adj : AdjDB} {u0 : Nat} {perms : BTree (Nat × BTree Nat)}
    {p4 p7 : BTree Nat} {u5 v5 u11 v11 numCubes : Nat}
    {cubes : BTree CubeEntry} {nt : NormTree}
    (hok : checkMasterRootB adj u0 perms p4 p7 u5 v5 u11 v11 numCubes cubes nt = true)
    {col0 : Nat → Fin 5} (hprop0 : AdjTreeProper col0 adj) :
    ∃ (entry : CubeEntry),
      cubes.get? (entry.1 + 1) = some entry ∧
      entry.1 < numCubes ∧
      ∃ col' : Nat → Fin 5, AdjTreeProper col' adj ∧ SatisfiesCubeSpec entry.2.2 col' := by
  unfold checkMasterRootB at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hperms, hp4⟩, hp7⟩, hcubes⟩, hnt⟩
  let z0 : Fin 5 := ⟨0, by omega⟩
  let col1 := fun u => swapColor (col0 u0) z0 (col0 u)
  have hprop1 : AdjTreeProper col1 adj :=
    adjTreeProper_comp_inj (swapColor_injective (col0 u0) z0) hprop0
  have hext1 : PathExtends col1 [(u0, 0)] := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    have hsw : col1 u0 = z0 := by unfold col1 swapColor; simp
    rw [hsw]
  exact verifyNormTreeB_sound
    (allPermsValid_of_check hperms) hp4 hp7
    (allCubesV4Valid_of_check hcubes) hprop1 nt [(u0, 0)] hext1 hnt

end Erdos508
