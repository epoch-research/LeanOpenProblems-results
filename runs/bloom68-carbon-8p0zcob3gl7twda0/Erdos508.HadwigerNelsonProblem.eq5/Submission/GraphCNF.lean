import Submission.LRATChecker

/-!
# Zero-Mathlib 5-coloring CNF & symmetry-reduction bridge
-/

namespace Erdos508

open Erdos508.LRAT

/-- Adjacency database: node at key `u + 1` stores `(u, neighbors_of_u)`. -/
abbrev AdjDB := BTree (Nat × List Nat)

/-- Proper 5-coloring wrt all directed edges stored in `adj`. -/
def AdjTreeProper (col : Nat → Fin 5) : AdjDB → Prop
  | .leaf => True
  | .node none l r => AdjTreeProper col l ∧ AdjTreeProper col r
  | .node (some (u, nbrs)) l r =>
      (∀ v ∈ nbrs, col u ≠ col v) ∧ AdjTreeProper col l ∧ AdjTreeProper col r

/-- `O(log |V| + deg)` edge query against `adj`. -/
def hasEdgeB (adj : AdjDB) (u v : Nat) : Bool :=
  match adj.get? (u + 1) with
  | some (u', nbrs) => (u' == u) && nbrs.any (· == v)
  | none => false

theorem get?_adjProper {col : Nat → Fin 5} {adj : AdjDB} {idx u : Nat} {nbrs : List Nat}
    (hp : AdjTreeProper col adj) (hget : adj.get? idx = some (u, nbrs)) :
    ∀ v ∈ nbrs, col u ≠ col v := by
  induction adj generalizing idx with
  | leaf => simp [BTree.get?] at hget
  | node val l r ihl ihr =>
      simp only [BTree.get?] at hget
      split at hget
      · split at hget
        · subst hget
          exact hp.1
        · contradiction
      · split at hget
        · cases val with
          | none => exact ihl hp.1 hget
          | some _ => exact ihl hp.2.1 hget
        · cases val with
          | none => exact ihr hp.2 hget
          | some _ => exact ihr hp.2.2 hget

theorem hasEdgeB_proper {col : Nat → Fin 5} {adj : AdjDB} {u v : Nat}
    (hp : AdjTreeProper col adj) (he : hasEdgeB adj u v = true) :
    col u ≠ col v := by
  unfold hasEdgeB at he
  cases hget : adj.get? (u + 1) with
  | none => simp [hget] at he
  | some pair =>
      rcases pair with ⟨u', nbrs⟩
      rw [hget] at he
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at he
      rcases he with ⟨hu, w, hw, hwv⟩
      subst hu; subst hwv
      exact get?_adjProper hp hget w hw

/-- Vertex permutation stored as a `BTree Nat` (defaulting to identity if absent). -/
def applyPerm (perm : BTree Nat) (u : Nat) : Nat :=
  match perm.get? (u + 1) with
  | some img => img
  | none => u

/-- Verify that `perm` maps every directed edge of `tgt` into `src`. -/
def checkAutoSubB (src : AdjDB) (perm : BTree Nat) : AdjDB → Bool
  | .leaf => true
  | .node none l r => checkAutoSubB src perm l && checkAutoSubB src perm r
  | .node (some (u, nbrs)) l r =>
      nbrs.all (fun v => hasEdgeB src (applyPerm perm u) (applyPerm perm v)) &&
      checkAutoSubB src perm l && checkAutoSubB src perm r

theorem adjTreeProper_comp_perm {col : Nat → Fin 5} {src tgt : AdjDB} {perm : BTree Nat}
    (hp : AdjTreeProper col src) (hauto : checkAutoSubB src perm tgt = true) :
    AdjTreeProper (fun u => col (applyPerm perm u)) tgt := by
  induction tgt with
  | leaf => trivial
  | node val l r ihl ihr =>
      cases val with
      | none =>
          simp only [checkAutoSubB, Bool.and_eq_true] at hauto
          exact ⟨ihl hauto.1, ihr hauto.2⟩
      | some pair =>
          rcases pair with ⟨u, nbrs⟩
          simp only [checkAutoSubB, Bool.and_eq_true, List.all_eq_true] at hauto
          refine ⟨?_, ihl hauto.1.2, ihr hauto.2⟩
          intro v hv
          exact hasEdgeB_proper hp (hauto.1.1 v hv)

theorem adjTreeProper_comp_inj {col : Nat → Fin 5} {sig : Fin 5 → Fin 5}
    (hinj : ∀ a b, sig a = sig b → a = b) {adj : AdjDB}
    (hp : AdjTreeProper col adj) :
    AdjTreeProper (fun u => sig (col u)) adj := by
  induction adj with
  | leaf => trivial
  | node val l r ihl ihr =>
      cases val with
      | none => exact ⟨ihl hp.1, ihr hp.2⟩
      | some pair =>
          rcases pair with ⟨u, nbrs⟩
          refine ⟨?_, ihl hp.2.1, ihr hp.2.2⟩
          intro v hv heq
          exact hp.1 v hv (hinj _ _ heq)

/-- Swap two colors in `Fin 5`. -/
def swapColor (a b c : Fin 5) : Fin 5 :=
  if c = a then b else if c = b then a else c

theorem swapColor_involutive (a b c : Fin 5) :
    swapColor a b (swapColor a b c) = c := by
  unfold swapColor
  by_cases hca : c = a
  · subst hca; simp
  · by_cases hcb : c = b
    · subst hcb; simp [hca]
    · simp [hca, hcb]

theorem swapColor_injective (a b : Fin 5) :
    ∀ x y, swapColor a b x = swapColor a b y → x = y := by
  intro x y hxy
  have hx := swapColor_involutive a b x
  have hy := swapColor_involutive a b y
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- Root cube specification for CNF soundness. -/
structure CubeSpec where
  posUnits : List (Nat × Nat)
  negUnits : List (Nat × Nat)
  lePairs  : List (Nat × Nat)
deriving Repr

/-- Cube constraint satisfaction by `col : Nat → Fin 5`. -/
def SatisfiesCubeSpec (spec : CubeSpec) (col : Nat → Fin 5) : Prop :=
  (∀ p ∈ spec.posUnits, (col p.1).val = p.2) ∧
  (∀ p ∈ spec.negUnits, (col p.1).val ≠ p.2) ∧
  (∀ p ∈ spec.lePairs, (col p.1).val ≤ (col p.2).val)

/-- Map `col : Nat → Fin 5` to DIMACS 1-based Boolean assignment `var : Nat → Bool`. -/
def colorAssign (col : Nat → Fin 5) (var : Nat) : Bool :=
  if var == 0 then false
  else decide ((col ((var - 1) / 5)).val = (var - 1) % 5)

theorem evalLit_pos_color (col : Nat → Fin 5) (u c : Nat) (hc : c < 5) :
    evalLit (colorAssign col) (2 * (5 * u + c + 1)) = decide ((col u).val = c) := by
  unfold evalLit colorAssign
  have h1 : ((2 * (5 * u + c + 1)) % 2 == 0) = true := by
    rw [beq_iff_eq]; omega
  have h2 : (2 * (5 * u + c + 1)) / 2 = 5 * u + c + 1 := by omega
  have h3 : (5 * u + c + 1 == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have h4 : (5 * u + c + 1 - 1) / 5 = u := by omega
  have h5 : (5 * u + c + 1 - 1) % 5 = c := by omega
  simp only [h1, ↓reduceIte, h2, h3, Bool.false_eq_true, h4, h5]

theorem evalLit_neg_color (col : Nat → Fin 5) (u c : Nat) (hc : c < 5) :
    evalLit (colorAssign col) (2 * (5 * u + c + 1) + 1) = !decide ((col u).val = c) := by
  have hneg : 2 * (5 * u + c + 1) + 1 = negLit (2 * (5 * u + c + 1)) := by
    unfold negLit
    have h1 : ((2 * (5 * u + c + 1)) % 2 == 0) = true := by rw [beq_iff_eq]; omega
    simp only [h1, ↓reduceIte]
  rw [hneg, evalLit_negLit, evalLit_pos_color col u c hc]

/-- Recognize valid initial 5-coloring + cube clauses without extra witness tags. -/
def checkInitClauseB (adj : AdjDB) (spec : CubeSpec) (c : List Nat) : Bool :=
  match c with
  | [l0, l1, l2, l3, l4] =>
      let u := (l0 / 2 - 1) / 5
      (l0 == 2 * (5 * u + 1)) &&
      (l1 == 2 * (5 * u + 2)) &&
      (l2 == 2 * (5 * u + 3)) &&
      (l3 == 2 * (5 * u + 4)) &&
      (l4 == 2 * (5 * u + 5))
  | [lit] =>
      if lit < 2 then false
      else if lit % 2 == 0 then
        let v := lit / 2 - 1
        let u := v / 5
        let col := v % 5
        (lit == 2 * (5 * u + col + 1)) && spec.posUnits.any (· == (u, col))
      else
        let v := lit / 2 - 1
        let u := v / 5
        let col := v % 5
        (lit == 2 * (5 * u + col + 1) + 1) && spec.negUnits.any (· == (u, col))
  | [la, lb] =>
      if la < 3 || lb < 3 || la % 2 == 0 || lb % 2 == 0 then false
      else
        let va := la / 2 - 1
        let ua := va / 5
        let ca := va % 5
        let vb := lb / 2 - 1
        let ub := vb / 5
        let cb := vb % 5
        (la == 2 * (5 * ua + ca + 1) + 1) &&
        (lb == 2 * (5 * ub + cb + 1) + 1) &&
        ((ua == ub && ca != cb) ||
         (ca == cb && (hasEdgeB adj ua ub || hasEdgeB adj ub ua)) ||
         (cb < ca && spec.lePairs.any (· == (ua, ub))))
  | _ => false

theorem checkInitClauseB_sat {col : Nat → Fin 5} {adj : AdjDB} {spec : CubeSpec}
    (hp : AdjTreeProper col adj) (hc : SatisfiesCubeSpec spec col)
    {cl : List Nat} (hv : checkInitClauseB adj spec cl = true) :
    evalClause (colorAssign col) cl = true := by
  match cl with
  | [] => simp [checkInitClauseB] at hv
  | [lit] =>
      simp only [checkInitClauseB] at hv
      split at hv
      · contradiction
      · split at hv
        · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hv
          rcases hv with ⟨hlit, ⟨u', c'⟩, hmem, heq⟩
          cases heq
          have hc5 : (lit / 2 - 1) % 5 < 5 := Nat.mod_lt _ (by omega)
          rw [hlit, evalClause, List.any_cons, List.any_nil, Bool.or_false,
            evalLit_pos_color col ((lit / 2 - 1) / 5) ((lit / 2 - 1) % 5) hc5]
          simp [hc.1 _ hmem]
        · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hv
          rcases hv with ⟨hlit, ⟨u', c'⟩, hmem, heq⟩
          cases heq
          have hc5 : (lit / 2 - 1) % 5 < 5 := Nat.mod_lt _ (by omega)
          rw [hlit, evalClause, List.any_cons, List.any_nil, Bool.or_false,
            evalLit_neg_color col ((lit / 2 - 1) / 5) ((lit / 2 - 1) % 5) hc5]
          simp [hc.2.1 _ hmem]
  | [la, lb] =>
      simp only [checkInitClauseB] at hv
      split at hv
      · contradiction
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
          decide_eq_true_eq, List.any_eq_true] at hv
        rcases hv with ⟨⟨hla, hlb⟩, hkind⟩
        have hca5 : (la / 2 - 1) % 5 < 5 := Nat.mod_lt _ (by omega)
        have hcb5 : (lb / 2 - 1) % 5 < 5 := Nat.mod_lt _ (by omega)
        generalize (la / 2 - 1) / 5 = ua at hla hkind
        generalize (la / 2 - 1) % 5 = ca at hla hkind hca5
        generalize (lb / 2 - 1) / 5 = ub at hlb hkind
        generalize (lb / 2 - 1) % 5 = cb at hlb hkind hcb5
        rw [hla, hlb, evalClause, List.any_cons, List.any_cons, List.any_nil, Bool.or_false,
          evalLit_neg_color col ua ca hca5, evalLit_neg_color col ub cb hcb5]
        rcases hkind with (⟨rfl, hne⟩ | ⟨rfl, hedge⟩) | ⟨hlt, ⟨p1, p2⟩, hmem, heq⟩
        · by_cases h1 : (col ua).val = ca
          · simp [h1, hne]
          · simp [h1]
        · have hne_col : col ua ≠ col ub := by
            rcases hedge with h1 | h2
            · exact hasEdgeB_proper hp h1
            · exact Ne.symm (hasEdgeB_proper hp h2)
          by_cases h1 : (col ua).val = ca
          · have h2 : (col ub).val ≠ ca := by
              intro h2
              apply hne_col
              exact Fin.ext (h1.trans h2.symm)
            simp [h1, h2]
          · simp [h1]
        · cases heq
          have hle : (col ua).val ≤ (col ub).val := hc.2.2 (ua, ub) hmem
          by_cases h1 : (col ua).val = ca
          · have h2 : (col ub).val ≠ cb := by omega
            simp [h1, h2]
          · simp [h1]
  | [_, _, _] => simp [checkInitClauseB] at hv
  | [_, _, _, _] => simp [checkInitClauseB] at hv
  | [l0, l1, l2, l3, l4] =>
      simp only [checkInitClauseB, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
      generalize (l0 / 2 - 1) / 5 = u at h0 h1 h2 h3 h4
      rw [h0, h1, h2, h3, h4, evalClause]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
      have he0 := evalLit_pos_color col u 0 (by omega)
      have he1 := evalLit_pos_color col u 1 (by omega)
      have he2 := evalLit_pos_color col u 2 (by omega)
      have he3 := evalLit_pos_color col u 3 (by omega)
      have he4 := evalLit_pos_color col u 4 (by omega)
      have hadd0 : 5 * u + 0 + 1 = 5 * u + 1 := by omega
      have hadd1 : 5 * u + 1 + 1 = 5 * u + 2 := by omega
      have hadd2 : 5 * u + 2 + 1 = 5 * u + 3 := by omega
      have hadd3 : 5 * u + 3 + 1 = 5 * u + 4 := by omega
      have hadd4 : 5 * u + 4 + 1 = 5 * u + 5 := by omega
      rw [hadd0] at he0; rw [hadd1] at he1; rw [hadd2] at he2; rw [hadd3] at he3; rw [hadd4] at he4
      rw [he0, he1, he2, he3, he4]
      have hlt : (col u).val < 5 := (col u).isLt
      rcases (by omega : (col u).val = 0 ∨ (col u).val = 1 ∨ (col u).val = 2 ∨ (col u).val = 3 ∨ (col u).val = 4)
        with hcv | hcv | hcv | hcv | hcv <;> simp [hcv]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [checkInitClauseB] at hv

/-- Validate every clause in initial `BTree` `db0`. -/
def checkAllInitB (adj : AdjDB) (spec : CubeSpec) : BTree (List Nat) → Bool
  | .leaf => true
  | .node none l r => checkAllInitB adj spec l && checkAllInitB adj spec r
  | .node (some cl) l r =>
      checkInitClauseB adj spec cl && checkAllInitB adj spec l && checkAllInitB adj spec r

theorem allSatTree_of_checkAllInitB {col : Nat → Fin 5} {adj : AdjDB} {spec : CubeSpec}
    (hp : AdjTreeProper col adj) (hc : SatisfiesCubeSpec spec col)
    {db0 : BTree (List Nat)} (hall : checkAllInitB adj spec db0 = true) :
    AllSatTree (colorAssign col) db0 := by
  induction db0 with
  | leaf => trivial
  | node val l r ihl ihr =>
      cases val with
      | none =>
          simp only [checkAllInitB, Bool.and_eq_true] at hall
          exact ⟨ihl hall.1, ihr hall.2⟩
      | some cl =>
          simp only [checkAllInitB, Bool.and_eq_true] at hall
          exact ⟨checkInitClauseB_sat hp hc hall.1.1, ihl hall.1.2, ihr hall.2⟩

end Erdos508
