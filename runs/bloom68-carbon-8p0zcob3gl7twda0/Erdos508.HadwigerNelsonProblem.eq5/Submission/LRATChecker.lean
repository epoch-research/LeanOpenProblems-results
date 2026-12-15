/-!
# Self-contained kernel-decidable RUP / LRAT chunk verifier

Designed for `by decide` in Lean 4's kernel (no `native_decide`, zero Mathlib imports,
`O(log N)` persistent binary heap trees with unboxed `Nat` literals).

Literal encoding:
- `l : Nat`: variable index is `l / 2`, polarity is `l % 2 == 0` (`true` for even, `false` for odd).
- `negLit l`: flips the low bit (`l + 1` if even, `l - 1` if odd).
-/

namespace Erdos508.LRAT

/-- Flip polarity of an encoded literal `2 * v + pol`. -/
def negLit (l : Nat) : Nat :=
  if l % 2 == 0 then l + 1 else l - 1

/-- Evaluate literal `l` under Boolean assignment `assign : Nat → Bool`. -/
def evalLit (assign : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 == 0 then assign (l / 2) else !(assign (l / 2))

theorem evalLit_negLit (assign : Nat → Bool) (l : Nat) :
    evalLit assign (negLit l) = !(evalLit assign l) := by
  unfold negLit evalLit
  by_cases h : (l % 2 == 0) = true
  · simp only [h, ↓reduceIte]
    have hm : l % 2 = 0 := beq_iff_eq.mp h
    have h1 : ((l + 1) % 2 == 0) = false := by
      rw [beq_eq_false_iff_ne]
      omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h1, h2]
  · have hf : (l % 2 == 0) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hm : l % 2 = 1 := by
      have := beq_eq_false_iff_ne.mp hf
      omega
    have h1 : ((l - 1) % 2 == 0) = true := by
      rw [beq_iff_eq]
      omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h1, h2]

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (assign : Nat → Bool) (c : List Nat) : Bool :=
  c.any (evalLit assign)

/-- Persistent 1-based binary heap tree (`O(log N)` lookup, insert, erase). -/
inductive BTree (α : Type) where
  | leaf : BTree α
  | node : Option α → BTree α → BTree α → BTree α
deriving Repr

namespace BTree

def get? {α : Type} : BTree α → Nat → Option α
  | .leaf, _ => none
  | .node val l r, idx =>
      if idx <= 1 then
        if idx == 1 then val else none
      else if idx % 2 == 0 then
        l.get? (idx / 2)
      else
        r.get? (idx / 2)

def insertAux {α : Type} : Nat → BTree α → Nat → α → BTree α
  | 0, t, _, _ => t
  | fuel + 1, .leaf, idx, v =>
      if idx <= 1 then
        if idx == 1 then .node (some v) .leaf .leaf else .leaf
      else if idx % 2 == 0 then
        .node none (insertAux fuel .leaf (idx / 2) v) .leaf
      else
        .node none .leaf (insertAux fuel .leaf (idx / 2) v)
  | fuel + 1, .node val l r, idx, v =>
      if idx <= 1 then
        if idx == 1 then .node (some v) l r else .node val l r
      else if idx % 2 == 0 then
        .node val (insertAux fuel l (idx / 2) v) r
      else
        .node val l (insertAux fuel r (idx / 2) v)

def insert {α : Type} (t : BTree α) (idx : Nat) (v : α) : BTree α :=
  insertAux 24 t idx v

def erase {α : Type} : BTree α → Nat → BTree α
  | .leaf, _ => .leaf
  | .node val l r, idx =>
      if idx <= 1 then
        if idx == 1 then .node none l r else .node val l r
      else if idx % 2 == 0 then
        .node val (l.erase (idx / 2)) r
      else
        .node val l (r.erase (idx / 2))

end BTree

/-- Every clause stored in `db` evaluates to `true` under `assign`. -/
def AllSatTree (assign : Nat → Bool) : BTree (List Nat) → Prop
  | .leaf => True
  | .node none l r => AllSatTree assign l ∧ AllSatTree assign r
  | .node (some c) l r => evalClause assign c = true ∧ AllSatTree assign l ∧ AllSatTree assign r

theorem get?_sat {assign : Nat → Bool} {db : BTree (List Nat)} {idx : Nat} {c : List Nat}
    (hsat : AllSatTree assign db) (hget : db.get? idx = some c) :
    evalClause assign c = true := by
  induction db generalizing idx with
  | leaf => simp [BTree.get?] at hget
  | node val l r ihl ihr =>
      simp only [BTree.get?] at hget
      split at hget
      · split at hget
        · subst hget
          exact hsat.1
        · contradiction
      · split at hget
        · cases val with
          | none => exact ihl hsat.1 hget
          | some _ => exact ihl hsat.2.1 hget
        · cases val with
          | none => exact ihr hsat.2 hget
          | some _ => exact ihr hsat.2.2 hget

theorem insertAux_sat {assign : Nat → Bool} {c : List Nat} (hc : evalClause assign c = true) :
    ∀ (fuel : Nat) {db : BTree (List Nat)} {idx : Nat},
      AllSatTree assign db → AllSatTree assign (BTree.insertAux fuel db idx c) := by
  intro fuel
  induction fuel with
  | zero => intro db idx hsat; exact hsat
  | succ fuel ih =>
      intro db idx hsat
      cases db with
      | leaf =>
          unfold BTree.insertAux
          split
          · split
            · exact ⟨hc, trivial, trivial⟩
            · trivial
          · split
            · exact ⟨ih trivial, trivial⟩
            · exact ⟨trivial, ih trivial⟩
      | node val l r =>
          unfold BTree.insertAux
          split
          · split
            · cases val with
              | none => exact ⟨hc, hsat.1, hsat.2⟩
              | some _ => exact ⟨hc, hsat.2.1, hsat.2.2⟩
            · exact hsat
          · split
            · cases val with
              | none => exact ⟨ih hsat.1, hsat.2⟩
              | some _ => exact ⟨hsat.1, ih hsat.2.1, hsat.2.2⟩
            · cases val with
              | none => exact ⟨hsat.1, ih hsat.2⟩
              | some _ => exact ⟨hsat.1, hsat.2.1, ih hsat.2.2⟩

theorem insert_sat {assign : Nat → Bool} {db : BTree (List Nat)} {idx : Nat} {c : List Nat}
    (hsat : AllSatTree assign db) (hc : evalClause assign c = true) :
    AllSatTree assign (db.insert idx c) :=
  insertAux_sat hc 24 hsat

theorem erase_sat {assign : Nat → Bool} {db : BTree (List Nat)} {idx : Nat}
    (hsat : AllSatTree assign db) :
    AllSatTree assign (db.erase idx) := by
  induction db generalizing idx with
  | leaf => trivial
  | node val l r ihl ihr =>
      unfold BTree.erase
      split
      · split
        · cases val with
          | none => exact hsat
          | some _ => exact ⟨hsat.2.1, hsat.2.2⟩
        · exact hsat
      · split
        · cases val with
          | none => exact ⟨ihl hsat.1, hsat.2⟩
          | some _ => exact ⟨hsat.1, ihl hsat.2.1, hsat.2.2⟩
        · cases val with
          | none => exact ⟨hsat.1, ihr hsat.2⟩
          | some _ => exact ⟨hsat.1, hsat.2.1, ihr hsat.2.2⟩

/-- Every literal stored in `ft` evaluates to `false` under `assign`. -/
def AllFalseTree (assign : Nat → Bool) : BTree Nat → Prop
  | .leaf => True
  | .node none l r => AllFalseTree assign l ∧ AllFalseTree assign r
  | .node (some lit) l r => evalLit assign lit = false ∧ AllFalseTree assign l ∧ AllFalseTree assign r

def markFalse (ft : BTree Nat) (lit : Nat) : BTree Nat :=
  ft.insert (lit + 1) lit

def isMarkedFalse (ft : BTree Nat) (lit : Nat) : Bool :=
  match ft.get? (lit + 1) with
  | some lit' => lit' == lit
  | none => false

theorem get?_allFalse {assign : Nat → Bool} {ft : BTree Nat} {idx lit : Nat}
    (hf : AllFalseTree assign ft) (hget : ft.get? idx = some lit) :
    evalLit assign lit = false := by
  induction ft generalizing idx with
  | leaf => simp [BTree.get?] at hget
  | node val l r ihl ihr =>
      simp only [BTree.get?] at hget
      split at hget
      · split at hget
        · subst hget
          exact hf.1
        · contradiction
      · split at hget
        · cases val with
          | none => exact ihl hf.1 hget
          | some _ => exact ihl hf.2.1 hget
        · cases val with
          | none => exact ihr hf.2 hget
          | some _ => exact ihr hf.2.2 hget

theorem insertAux_allFalse {assign : Nat → Bool} {lit : Nat} (hl : evalLit assign lit = false) :
    ∀ (fuel : Nat) {ft : BTree Nat} {idx : Nat},
      AllFalseTree assign ft → AllFalseTree assign (BTree.insertAux fuel ft idx lit) := by
  intro fuel
  induction fuel with
  | zero => intro ft idx hf; exact hf
  | succ fuel ih =>
      intro ft idx hf
      cases ft with
      | leaf =>
          unfold BTree.insertAux
          split
          · split
            · exact ⟨hl, trivial, trivial⟩
            · trivial
          · split
            · exact ⟨ih trivial, trivial⟩
            · exact ⟨trivial, ih trivial⟩
      | node val l r =>
          unfold BTree.insertAux
          split
          · split
            · cases val with
              | none => exact ⟨hl, hf.1, hf.2⟩
              | some _ => exact ⟨hl, hf.2.1, hf.2.2⟩
            · exact hf
          · split
            · cases val with
              | none => exact ⟨ih hf.1, hf.2⟩
              | some _ => exact ⟨hf.1, ih hf.2.1, hf.2.2⟩
            · cases val with
              | none => exact ⟨hf.1, ih hf.2⟩
              | some _ => exact ⟨hf.1, hf.2.1, ih hf.2.2⟩

theorem insert_allFalse {assign : Nat → Bool} {ft : BTree Nat} {idx lit : Nat}
    (hf : AllFalseTree assign ft) (hl : evalLit assign lit = false) :
    AllFalseTree assign (ft.insert idx lit) :=
  insertAux_allFalse hl 24 hf

theorem markFalse_sound {assign : Nat → Bool} {ft : BTree Nat} {lit : Nat}
    (hf : AllFalseTree assign ft) (hl : evalLit assign lit = false) :
    AllFalseTree assign (markFalse ft lit) :=
  insert_allFalse hf hl

theorem isMarkedFalse_sound {assign : Nat → Bool} {ft : BTree Nat} {lit : Nat}
    (hf : AllFalseTree assign ft) (hm : isMarkedFalse ft lit = true) :
    evalLit assign lit = false := by
  unfold isMarkedFalse at hm
  split at hm
  · rename_i lit' hget
    have heq : lit' = lit := beq_iff_eq.mp hm
    subst heq
    exact get?_allFalse hf hget
  · contradiction

/-- Result of scanning a hint clause under `ft`. -/
inductive ScanResult where
  | conflict : ScanResult
  | unit : Nat → ScanResult
  | stalled : ScanResult

def scanClause (ft : BTree Nat) : List Nat → Option Nat → ScanResult
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
      if isMarkedFalse ft l then
        scanClause ft ls acc
      else
        match acc with
        | none => scanClause ft ls (some l)
        | some _ => .stalled

theorem scanClause_sound {assign : Nat → Bool} {ft : BTree Nat}
    (hf : AllFalseTree assign ft) :
    ∀ (ls : List Nat) (acc : Option Nat),
      (match acc with
       | none => ls.any (evalLit assign) = true
       | some u => evalLit assign u = true ∨ ls.any (evalLit assign) = true) →
      match scanClause ft ls acc with
      | .conflict => False
      | .unit u => evalLit assign u = true
      | .stalled => True := by
  intro ls
  induction ls with
  | nil =>
      intro acc hsat
      cases acc with
      | none => simp at hsat
      | some u =>
          rcases hsat with hu | hnil
          · exact hu
          · simp at hnil
  | cons l ls ih =>
      intro acc hsat
      by_cases hmk : isMarkedFalse ft l = true
      · have hfalse : evalLit assign l = false := isMarkedFalse_sound hf hmk
        have hstep : scanClause ft (l :: ls) acc = scanClause ft ls acc := by
          simp [scanClause, hmk]
        rw [hstep]
        apply ih acc
        cases acc with
        | none =>
            simp only [List.any_cons, hfalse, Bool.false_or] at hsat
            exact hsat
        | some u =>
            simp only [List.any_cons, hfalse, Bool.false_or] at hsat
            exact hsat
      · have hmkf : isMarkedFalse ft l = false := Bool.eq_false_iff.mpr hmk
        cases acc with
        | none =>
            have hstep : scanClause ft (l :: ls) none = scanClause ft ls (some l) := by
              simp [scanClause, hmkf]
            rw [hstep]
            apply ih (some l)
            simp only [List.any_cons, Bool.or_eq_true] at hsat
            exact hsat
        | some u =>
            have hstep : scanClause ft (l :: ls) (some u) = .stalled := by
              simp [scanClause, hmkf]
            rw [hstep]
            trivial

/-- Run unit propagation along `hints` against `db`. -/
def runHints (db : BTree (List Nat)) : BTree Nat → List Nat → Bool
  | _, [] => false
  | ft, h :: hs =>
      match db.get? h with
      | none => false
      | some cl =>
          match scanClause ft cl none with
          | .conflict => true
          | .unit u => runHints db (markFalse ft (negLit u)) hs
          | .stalled => false

theorem runHints_unsat {assign : Nat → Bool} {db : BTree (List Nat)}
    (hsat : AllSatTree assign db) :
    ∀ (ft : BTree Nat) (hints : List Nat),
      AllFalseTree assign ft → runHints db ft hints = true → False := by
  intro ft hints
  induction hints generalizing ft with
  | nil => intro _ hr; simp [runHints] at hr
  | cons h hs ih =>
      intro hf hr
      simp only [runHints] at hr
      split at hr
      · contradiction
      · rename_i cl hget
        have hcl : evalClause assign cl = true := get?_sat hsat hget
        have hscan := scanClause_sound hf cl none hcl
        split at hr
        · rename_i hres
          rw [hres] at hscan
          exact hscan
        · rename_i u hres
          rw [hres] at hscan
          have hneg : evalLit assign (negLit u) = false := by
            rw [evalLit_negLit, hscan]
            rfl
          exact ih (markFalse ft (negLit u)) (markFalse_sound hf hneg) hr
        · contradiction

def initFalseTree : List Nat → BTree Nat
  | [] => .leaf
  | l :: ls => markFalse (initFalseTree ls) l

theorem initFalseTree_allFalse {assign : Nat → Bool} :
    ∀ (c : List Nat), evalClause assign c = false → AllFalseTree assign (initFalseTree c) := by
  intro c hc
  induction c with
  | nil => trivial
  | cons l ls ih =>
      unfold evalClause at hc
      simp only [List.any_cons, Bool.or_eq_false_iff] at hc
      exact markFalse_sound (ih hc.2) hc.1

/-- Check that `c` is RUP-implied by `db` using `hints`. -/
def checkRUP (db : BTree (List Nat)) (c : List Nat) (hints : List Nat) : Bool :=
  runHints db (initFalseTree c) hints

theorem checkRUP_sound {assign : Nat → Bool} {db : BTree (List Nat)} {c hints : List Nat}
    (hsat : AllSatTree assign db) (hrup : checkRUP db c hints = true) :
    evalClause assign c = true := by
  cases hc : evalClause assign c with
  | true => rfl
  | false =>
      exact False.elim (runHints_unsat hsat (initFalseTree c) hints (initFalseTree_allFalse c hc) hrup)

/-- An LRAT action in a proof chunk: add a RUP clause at slot `id`, delete slots, or derive contradiction! -/
inductive Step where
  | addRUP (id : Nat) (clause : List Nat) (hints : List Nat) : Step
  | del (ids : List Nat) : Step
  | emptyRUP (hints : List Nat) : Step
deriving Repr

def eraseMany : BTree (List Nat) → List Nat → BTree (List Nat)
  | db, [] => db
  | db, i :: is => eraseMany (db.erase i) is

theorem eraseMany_sat {assign : Nat → Bool} :
    ∀ (db : BTree (List Nat)) (ids : List Nat),
      AllSatTree assign db → AllSatTree assign (eraseMany db ids) := by
  intro db ids hsat
  induction ids generalizing db with
  | nil => exact hsat
  | cons i is ih => exact ih (db.erase i) (erase_sat hsat)

/-- Execute a chunk of LRAT steps transforming `db` into `Option (BTree (List Nat))`
(`some .leaf` when `.emptyRUP` succeeds, or `some db'` at checkpoint boundary). -/
def runChunk : BTree (List Nat) → List Step → Option (BTree (List Nat))
  | db, [] => some db
  | db, .addRUP id c hints :: rest =>
      if checkRUP db c hints then
        runChunk (db.insert id c) rest
      else
        none
  | db, .del ids :: rest =>
      runChunk (eraseMany db ids) rest
  | _, .emptyRUP _ :: _ => none

theorem runChunk_sound {assign : Nat → Bool} :
    ∀ (db db' : BTree (List Nat)) (steps : List Step),
      AllSatTree assign db → runChunk db steps = some db' → AllSatTree assign db' := by
  intro db db' steps hsat hrun
  induction steps generalizing db with
  | nil =>
      simp only [runChunk, Option.some.injEq] at hrun
      subst hrun
      exact hsat
  | cons st rest ih =>
      cases st with
      | addRUP id c hints =>
          simp only [runChunk] at hrun
          split at hrun
          · rename_i hrup
            exact ih (db.insert id c) (insert_sat hsat (checkRUP_sound hsat hrup)) hrun
          · contradiction
      | del ids =>
          simp only [runChunk] at hrun
          exact ih (eraseMany db ids) (eraseMany_sat db ids hsat) hrun
      | emptyRUP hints =>
          simp [runChunk] at hrun

/-- Verify a terminal chunk ending in an empty-clause RUP derivation! -/
def runRefute (db : BTree (List Nat)) (steps : List Step) (finalHints : List Nat) : Bool :=
  match runChunk db steps with
  | none => false
  | some db' => checkRUP db' [] finalHints

theorem runRefute_unsat {assign : Nat → Bool} {db : BTree (List Nat)}
    {steps : List Step} {finalHints : List Nat}
    (hsat : AllSatTree assign db) (href : runRefute db steps finalHints = true) :
    False := by
  unfold runRefute at href
  cases hchunk : runChunk db steps with
  | none =>
      rw [hchunk] at href
      contradiction
  | some db' =>
      rw [hchunk] at href
      have hsat' := runChunk_sound db db' steps hsat hchunk
      have hempty := checkRUP_sound hsat' href
      simp [evalClause] at hempty

/-- Verify that every clause in `target` appears verbatim in `source` at the same index
(used at chunk boundaries so independent chunks compile in parallel across all 48 cores!). -/
def treeSubsumed : BTree (List Nat) → BTree (List Nat) → Bool
  | _, .leaf => true
  | src, .node none l r =>
      match src with
      | .leaf => treeSubsumed .leaf l && treeSubsumed .leaf r
      | .node _ sl sr => treeSubsumed sl l && treeSubsumed sr r
  | src, .node (some c) l r =>
      match src with
      | .leaf => false
      | .node none _ _ => false
      | .node (some sc) sl sr => (sc == c) && treeSubsumed sl l && treeSubsumed sr r

theorem treeSubsumed_sound {assign : Nat → Bool} :
    ∀ (src tgt : BTree (List Nat)),
      AllSatTree assign src → treeSubsumed src tgt = true → AllSatTree assign tgt := by
  intro src tgt hsrc hsub
  induction tgt generalizing src with
  | leaf => trivial
  | node tval tl tr ihtl ihtr =>
      cases tval with
      | none =>
          cases src with
          | leaf =>
              simp only [treeSubsumed, Bool.and_eq_true] at hsub
              exact ⟨ihtl .leaf trivial hsub.1, ihtr .leaf trivial hsub.2⟩
          | node sval sl sr =>
              simp only [treeSubsumed, Bool.and_eq_true] at hsub
              cases sval with
              | none => exact ⟨ihtl sl hsrc.1 hsub.1, ihtr sr hsrc.2 hsub.2⟩
              | some _ => exact ⟨ihtl sl hsrc.2.1 hsub.1, ihtr sr hsrc.2.2 hsub.2⟩
      | some c =>
          cases src with
          | leaf => simp [treeSubsumed] at hsub
          | node sval sl sr =>
              cases sval with
              | none => simp [treeSubsumed] at hsub
              | some sc =>
                  simp only [treeSubsumed, Bool.and_eq_true] at hsub
                  have heq : sc = c := beq_iff_eq.mp hsub.1.1
                  subst heq
                  exact ⟨hsrc.1, ihtl sl hsrc.2.1 hsub.1.2, ihtr sr hsrc.2.2 hsub.2⟩

/-- Combined independent parallel checkpoint step: run `steps` from `dbIn` and check it subsumes `dbOut`. -/
def verifyCheckpoint (dbIn : BTree (List Nat)) (steps : List Step) (dbOut : BTree (List Nat)) : Bool :=
  match runChunk dbIn steps with
  | none => false
  | some dbMid => treeSubsumed dbMid dbOut

theorem verifyCheckpoint_sound {assign : Nat → Bool}
    {dbIn dbOut : BTree (List Nat)} {steps : List Step}
    (hsat : AllSatTree assign dbIn)
    (hchk : verifyCheckpoint dbIn steps dbOut = true) :
    AllSatTree assign dbOut := by
  unfold verifyCheckpoint at hchk
  split at hchk
  · contradiction
  · rename_i dbMid hrun
    exact treeSubsumed_sound dbMid dbOut (runChunk_sound dbIn dbMid steps hsat hrun) hchk

/-- Balanced binary tree of LRAT steps (`O(log N)` AST & recursion depth for fast elaboration and `by decide`). -/
inductive StepTree where
  | empty : StepTree
  | single : Step → StepTree
  | branch : StepTree → StepTree → StepTree
deriving Repr

def runStepTree : BTree (List Nat) → StepTree → Option (BTree (List Nat))
  | db, .empty => some db
  | db, .single (.addRUP id c hints) =>
      if checkRUP db c hints then some (db.insert id c) else none
  | db, .single (.del ids) => some (eraseMany db ids)
  | _, .single (.emptyRUP _) => none
  | db, .branch l r =>
      match runStepTree db l with
      | none => none
      | some dbMid => runStepTree dbMid r

theorem runStepTree_sound {assign : Nat → Bool} :
    ∀ (st : StepTree) (db db' : BTree (List Nat)),
      AllSatTree assign db → runStepTree db st = some db' → AllSatTree assign db' := by
  intro st
  induction st with
  | empty =>
      intro db db' hsat hrun
      simp only [runStepTree, Option.some.injEq] at hrun
      subst hrun
      exact hsat
  | single s =>
      intro db db' hsat hrun
      cases s with
      | addRUP id c hints =>
          simp only [runStepTree] at hrun
          split at hrun
          · rename_i hrup
            simp only [Option.some.injEq] at hrun
            subst hrun
            exact insert_sat hsat (checkRUP_sound hsat hrup)
          · contradiction
      | del ids =>
          simp only [runStepTree, Option.some.injEq] at hrun
          subst hrun
          exact eraseMany_sat db ids hsat
      | emptyRUP _ =>
          simp [runStepTree] at hrun
  | branch l r ihl ihr =>
      intro db db' hsat hrun
      simp only [runStepTree] at hrun
      cases hmid : runStepTree db l with
      | none =>
          rw [hmid] at hrun
          contradiction
      | some dbMid =>
          rw [hmid] at hrun
          exact ihr dbMid db' (ihl db dbMid hsat hmid) hrun

def runTreeRefute (db : BTree (List Nat)) (st : StepTree) (finalHints : List Nat) : Bool :=
  match runStepTree db st with
  | none => false
  | some db' => checkRUP db' [] finalHints

theorem runTreeRefute_unsat {assign : Nat → Bool} {db : BTree (List Nat)}
    {st : StepTree} {finalHints : List Nat}
    (hsat : AllSatTree assign db) (href : runTreeRefute db st finalHints = true) :
    False := by
  unfold runTreeRefute at href
  cases hmid : runStepTree db st with
  | none =>
      rw [hmid] at href
      contradiction
  | some db' =>
      rw [hmid] at href
      have hsat' := runStepTree_sound st db db' hsat hmid
      have hempty := checkRUP_sound hsat' href
      simp [evalClause] at hempty

def verifyTreeCheckpoint (dbIn : BTree (List Nat)) (st : StepTree) (dbOut : BTree (List Nat)) : Bool :=
  match runStepTree dbIn st with
  | none => false
  | some dbMid => treeSubsumed dbMid dbOut

theorem verifyTreeCheckpoint_sound {assign : Nat → Bool}
    {dbIn dbOut : BTree (List Nat)} {st : StepTree}
    (hsat : AllSatTree assign dbIn)
    (hchk : verifyTreeCheckpoint dbIn st dbOut = true) :
    AllSatTree assign dbOut := by
  unfold verifyTreeCheckpoint at hchk
  cases hmid : runStepTree dbIn st with
  | none =>
      rw [hmid] at hchk
      contradiction
  | some dbMid =>
      rw [hmid] at hchk
      exact treeSubsumed_sound dbMid dbOut (runStepTree_sound st dbIn dbMid hsat hmid) hchk

end Erdos508.LRAT
