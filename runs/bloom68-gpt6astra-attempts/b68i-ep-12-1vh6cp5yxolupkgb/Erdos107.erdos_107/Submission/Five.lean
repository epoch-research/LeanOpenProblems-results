import Submission.Four

/-!
# Nine points contain a convex pentagon

A generic linear projection orders the points. The orientations of their 84
triples form a rank-three signotope: each ordered four-point packet has at most
one sign change, as follows from three determinant identities.

The finite combinatorial step encodes the 126 four-subsets and 126
five-subsets. A generated resolution certificate proves that some five-subset
has its triple signs determined by the middle vertex. The certificate consists
solely of ordinary propositional proof terms, checked by Lean's kernel. The
small Boolean interface lemmas use `decide +kernel`. No native evaluation or
external solver is needed to build this module.

Every four-subset of those five points is convex-independent by the
quadrilateral lemmas. Planar Carathéodory then implies convex independence of
all five points.
-/

open EuclideanGeometry
namespace ESExistence

/- The certificate below is replayed into ordinary proof terms. This elaborator
only constructs applications of propositional inference rules; it neither
asserts an axiom nor uses a Boolean reflection oracle. -/
namespace FiveResolution
open Lean Meta Elab Tactic

private abbrev Clauses := Std.HashMap Nat (List Int × Expr)
private abbrev Assignment := Std.HashMap Nat (Bool × Expr)

private def atom (atoms : Array Expr) (l : Int) : Expr := atoms[l.natAbs - 1]!
private def literal (atoms : Array Expr) (l : Int) : Expr :=
  if l > 0 then atom atoms l else mkNot (atom atoms l)

private def disj (atoms : Array Expr) : List Int → Expr
  | [] => mkConst ``False
  | [l] => literal atoms l
  | l :: ls => mkOr (literal atoms l) (disj atoms ls)

private def negProof (a : Assignment) (l : Int) : MetaM Expr := do
  let some (_, p) := a[l.natAbs]? | throwError "Missing unit literal"
  if l > 0 then return p else mkAppM ``Iff.mpr #[mkApp (mkConst ``not_not) (← inferType p), p]

private def negDisj (a : Assignment) : List Int → MetaM Expr
  | [] => throwError "Empty negated clause"
  | [l] => negProof a l
  | l :: ls => do
    let p ← negProof a l
    let q ← negDisj a ls
    let .forallE _ pTy _ _ ← whnf (← inferType p) | throwError "Expected negation"
    let .forallE _ qTy _ _ ← whnf (← inferType q) | throwError "Expected negation"
    mkAppM ``Iff.mpr #[mkApp2 (mkConst ``not_or) pTy qTy,
      ← mkAppM ``And.intro #[p, q]]

private def unitProof (a : Assignment) (target : Option Int)
    (ls : List Int) (p : Expr) : MetaM Expr := do
  match ls with
  | [] => return p
  | [l] =>
    if target == some l then return p
    else return mkApp (← negProof a l) p
  | l :: ls =>
    if target == some l then
      mkAppM ``Or.resolve_right #[p, ← negDisj a ls]
    else
      unitProof a target ls (← mkAppM ``Or.resolve_left #[p, ← negProof a l])

private def inject (atoms : Array Expr) (ls : List Int) (i : Nat) (p : Expr) : Expr :=
  match ls, i with
  | [], _ => p
  | [_], _ => p
  | l :: ls, 0 => mkApp3 (mkConst ``Or.inl) (literal atoms l) (disj atoms ls) p
  | l :: ls, i + 1 => mkApp3 (mkConst ``Or.inr) (literal atoms l) (disj atoms ls)
      (inject atoms ls i p)

private partial def propagate (atoms : Array Expr) (cs : Clauses)
    (a : Assignment) (units : Array Expr) (hints : List Nat) : MetaM Expr := do
  let h :: hints := hints | throwError "Certificate did not reach a contradiction"
  let some (ls, cp) := cs[h]? | throwError "Missing certificate clause {h}"
  if ls.any (fun l => (a[l.natAbs]?).any (fun t => t.1 == decide (l > 0))) then
    return ← propagate atoms cs a units hints
  let unknown := ls.filter (fun l => !a.contains l.natAbs)
  match unknown with
  | [] => mkLetFVars units (← unitProof a none ls cp)
  | [l] =>
    let p ← unitProof a (some l) ls cp
    withLetDecl `unit (literal atoms l) p fun u =>
      propagate atoms cs (a.insert l.natAbs (decide (l > 0), u)) (units.push u) hints
  | _ => throwError "Certificate hint was not a unit clause"

private def proveRup (atoms : Array Expr) (cs : Clauses) (ls : List Int)
    (hints : List Nat) : MetaM Expr := do
  if ls.isEmpty then return ← propagate atoms cs {} #[] hints
  withLocalDeclD `negated (mkNot (disj atoms ls)) fun hn => do
    let mut a : Assignment := {}
    for i in [:ls.length] do
      let l := ls[i]!
      let np ← withLocalDeclD `lit (literal atoms l) fun p =>
        mkLambdaFVars #[p] (mkApp hn (inject atoms ls i p))
      let p ← if l > 0 then pure np else mkAppM ``Iff.mp #[mkApp (mkConst ``not_not) (atom atoms l), np]
      a := a.insert l.natAbs (decide (l < 0), p)
    let contradiction ← propagate atoms cs a #[] hints
    let f ← mkLambdaFVars #[hn] contradiction
    mkAppM ``Classical.byContradiction #[f]

private partial def replay (atoms : Array Expr) (cs : Clauses)
    (locals : Array Expr) (steps : List (Nat × List Int × List Nat))
    (last : Expr) : MetaM Expr := do
  match steps with
  | [] => mkLetFVars locals last
  | (id, ls, hints) :: steps =>
    let p ← proveRup atoms cs ls hints
    withLetDecl (Name.mkSimple s!"derived{id}") (disj atoms ls) p fun c =>
      replay atoms (cs.insert id (ls, c)) (locals.push c) steps c

private def localNamed (n : Name) : MetaM Expr := do
  let some d := (← getLCtx).findFromUserName? n | throwError "Missing local {n}"
  return d.toExpr

private def ints (s : String) : MetaM (List Int) :=
  (s.splitOn " ").filterM (fun s => pure (!s.isEmpty)) >>= fun ss =>
    ss.mapM (fun s => match s.toInt? with
      | some i => pure i
      | none => throwError "Invalid certificate integer")

elab "es_resolution " cert:str : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut atoms := #[]
    for i in [1:85] do
      let v ← localNamed (Name.mkSimple s!"v{i}")
      atoms := atoms.push (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) v (mkConst ``Bool.true))
    let mut cs : Clauses := {}
    let mut steps := []
    for line in cert.getString.splitOn "\n" do
      if line.isEmpty then continue
      let parts := line.splitOn ";"
      let [sid, sls, shints] := parts | throwError "Invalid certificate record"
      let some id := sid.toNat? | throwError "Invalid clause identifier"
      let ls ← ints sls
      if shints.isEmpty then
        cs := cs.insert id (ls, ← localNamed (Name.mkSimple s!"c{id}"))
      else
        let hints := (← ints shints).map Int.natAbs
        steps := (id, ls, hints) :: steps
    let p ← replay atoms cs #[] steps.reverse (mkConst ``False)
    g.assign p
  replaceMainGoal []

end FiveResolution


/-- A four-point orientation packet has at most one sign change. -/
private def Packet (a b c d : Bool) : Prop :=
  (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (a = b ∧ c = d)

/-- On a convex five-point set, orientation depends only on the middle vertex. -/
private def MiddleFive (s : Fin 9 → Fin 9 → Fin 9 → Bool)
    (a b c d e : Fin 9) : Prop :=
  s a b c = s a b d ∧ s a b d = s a b e ∧
  s a c d = s a c e ∧ s a c e = s b c d ∧ s b c d = s b c e ∧
  s a d e = s b d e ∧ s b d e = s c d e

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 10000 in
private theorem packet_cnf : ∀ a b c d : Bool, Packet a b c d →
  (¬ (a = true) ∨ (b = true) ∨ ¬ (c = true)) ∧
  ((a = true) ∨ ¬ (b = true) ∨ (c = true)) ∧
  (¬ (a = true) ∨ (b = true) ∨ ¬ (d = true)) ∧
  ((a = true) ∨ ¬ (b = true) ∨ (d = true)) ∧
  (¬ (a = true) ∨ (c = true) ∨ ¬ (d = true)) ∧
  ((a = true) ∨ ¬ (c = true) ∨ (d = true)) ∧
  (¬ (b = true) ∨ (c = true) ∨ ¬ (d = true)) ∧
  ((b = true) ∨ ¬ (c = true) ∨ (d = true)) := by
  unfold Packet
  decide +kernel

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem middle_cnf : ∀ v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool,
  ¬ (v1 = v2 ∧ v2 = v3 ∧ v4 = v5 ∧ v5 = v7 ∧ v7 = v8 ∧
    v6 = v9 ∧ v9 = v10) →
  ((v1 = true) ∨ (v2 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ (v6 = true) ∨ (v7 = true) ∨ (v8 = true) ∨ (v9 = true) ∨ (v10 = true)) ∧
  ((v1 = true) ∨ (v2 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ ¬ (v6 = true) ∨ (v7 = true) ∨ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true)) ∧
  ((v1 = true) ∨ (v2 = true) ∨ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v8 = true) ∨ (v9 = true) ∨ (v10 = true)) ∧
  ((v1 = true) ∨ (v2 = true) ∨ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true)) ∧
  (¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ (v6 = true) ∨ (v7 = true) ∨ (v8 = true) ∨ (v9 = true) ∨ (v10 = true)) ∧
  (¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ ¬ (v6 = true) ∨ (v7 = true) ∨ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true)) ∧
  (¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v8 = true) ∨ (v9 = true) ∨ (v10 = true)) ∧
  (¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true)) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The finite nine-point orientation theorem. The generated proof replays a
resolution certificate using only propositional inference. Generation scripts
and the original certificate are in `five_work/`, outside `Submission/`. -/
private theorem nine_signotope (s : Fin 9 → Fin 9 → Fin 9 → Bool)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      Packet (s a b c) (s a b d) (s a c d) (s b c d)) :
    ∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ MiddleFive s a b c d e := by
  by_contra bad
  let v1 := s 0 1 2
  let v2 := s 0 1 3
  let v3 := s 0 1 4
  let v4 := s 0 1 5
  let v5 := s 0 1 6
  let v6 := s 0 1 7
  let v7 := s 0 1 8
  let v8 := s 0 2 3
  let v9 := s 0 2 4
  let v10 := s 0 2 5
  let v11 := s 0 2 6
  let v12 := s 0 2 7
  let v13 := s 0 2 8
  let v14 := s 0 3 4
  let v15 := s 0 3 5
  let v16 := s 0 3 6
  let v17 := s 0 3 7
  let v18 := s 0 3 8
  let v19 := s 0 4 5
  let v20 := s 0 4 6
  let v21 := s 0 4 7
  let v22 := s 0 4 8
  let v23 := s 0 5 6
  let v24 := s 0 5 7
  let v25 := s 0 5 8
  let v26 := s 0 6 7
  let v27 := s 0 6 8
  let v28 := s 0 7 8
  let v29 := s 1 2 3
  let v30 := s 1 2 4
  let v31 := s 1 2 5
  let v32 := s 1 2 6
  let v33 := s 1 2 7
  let v34 := s 1 2 8
  let v35 := s 1 3 4
  let v36 := s 1 3 5
  let v37 := s 1 3 6
  let v38 := s 1 3 7
  let v39 := s 1 3 8
  let v40 := s 1 4 5
  let v41 := s 1 4 6
  let v42 := s 1 4 7
  let v43 := s 1 4 8
  let v44 := s 1 5 6
  let v45 := s 1 5 7
  let v46 := s 1 5 8
  let v47 := s 1 6 7
  let v48 := s 1 6 8
  let v49 := s 1 7 8
  let v50 := s 2 3 4
  let v51 := s 2 3 5
  let v52 := s 2 3 6
  let v53 := s 2 3 7
  let v54 := s 2 3 8
  let v55 := s 2 4 5
  let v56 := s 2 4 6
  let v57 := s 2 4 7
  let v58 := s 2 4 8
  let v59 := s 2 5 6
  let v60 := s 2 5 7
  let v61 := s 2 5 8
  let v62 := s 2 6 7
  let v63 := s 2 6 8
  let v64 := s 2 7 8
  let v65 := s 3 4 5
  let v66 := s 3 4 6
  let v67 := s 3 4 7
  let v68 := s 3 4 8
  let v69 := s 3 5 6
  let v70 := s 3 5 7
  let v71 := s 3 5 8
  let v72 := s 3 6 7
  let v73 := s 3 6 8
  let v74 := s 3 7 8
  let v75 := s 4 5 6
  let v76 := s 4 5 7
  let v77 := s 4 5 8
  let v78 := s 4 6 7
  let v79 := s 4 6 8
  let v80 := s 4 7 8
  let v81 := s 5 6 7
  let v82 := s 5 6 8
  let v83 := s 5 7 8
  let v84 := s 6 7 8
  have m01234 := middle_cnf v1 v2 v3 v8 v9 v14 v29 v30 v35 v50 (show ¬ MiddleFive s 0 1 2 3 4 from
    fun h => bad ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, h⟩)
  have m01235 := middle_cnf v1 v2 v4 v8 v10 v15 v29 v31 v36 v51 (show ¬ MiddleFive s 0 1 2 3 5 from
    fun h => bad ⟨0, 1, 2, 3, 5, by decide, by decide, by decide, by decide, h⟩)
  have m01236 := middle_cnf v1 v2 v5 v8 v11 v16 v29 v32 v37 v52 (show ¬ MiddleFive s 0 1 2 3 6 from
    fun h => bad ⟨0, 1, 2, 3, 6, by decide, by decide, by decide, by decide, h⟩)
  have m01237 := middle_cnf v1 v2 v6 v8 v12 v17 v29 v33 v38 v53 (show ¬ MiddleFive s 0 1 2 3 7 from
    fun h => bad ⟨0, 1, 2, 3, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01238 := middle_cnf v1 v2 v7 v8 v13 v18 v29 v34 v39 v54 (show ¬ MiddleFive s 0 1 2 3 8 from
    fun h => bad ⟨0, 1, 2, 3, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01245 := middle_cnf v1 v3 v4 v9 v10 v19 v30 v31 v40 v55 (show ¬ MiddleFive s 0 1 2 4 5 from
    fun h => bad ⟨0, 1, 2, 4, 5, by decide, by decide, by decide, by decide, h⟩)
  have m01246 := middle_cnf v1 v3 v5 v9 v11 v20 v30 v32 v41 v56 (show ¬ MiddleFive s 0 1 2 4 6 from
    fun h => bad ⟨0, 1, 2, 4, 6, by decide, by decide, by decide, by decide, h⟩)
  have m01247 := middle_cnf v1 v3 v6 v9 v12 v21 v30 v33 v42 v57 (show ¬ MiddleFive s 0 1 2 4 7 from
    fun h => bad ⟨0, 1, 2, 4, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01248 := middle_cnf v1 v3 v7 v9 v13 v22 v30 v34 v43 v58 (show ¬ MiddleFive s 0 1 2 4 8 from
    fun h => bad ⟨0, 1, 2, 4, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01256 := middle_cnf v1 v4 v5 v10 v11 v23 v31 v32 v44 v59 (show ¬ MiddleFive s 0 1 2 5 6 from
    fun h => bad ⟨0, 1, 2, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m01257 := middle_cnf v1 v4 v6 v10 v12 v24 v31 v33 v45 v60 (show ¬ MiddleFive s 0 1 2 5 7 from
    fun h => bad ⟨0, 1, 2, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01258 := middle_cnf v1 v4 v7 v10 v13 v25 v31 v34 v46 v61 (show ¬ MiddleFive s 0 1 2 5 8 from
    fun h => bad ⟨0, 1, 2, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01267 := middle_cnf v1 v5 v6 v11 v12 v26 v32 v33 v47 v62 (show ¬ MiddleFive s 0 1 2 6 7 from
    fun h => bad ⟨0, 1, 2, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01268 := middle_cnf v1 v5 v7 v11 v13 v27 v32 v34 v48 v63 (show ¬ MiddleFive s 0 1 2 6 8 from
    fun h => bad ⟨0, 1, 2, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01278 := middle_cnf v1 v6 v7 v12 v13 v28 v33 v34 v49 v64 (show ¬ MiddleFive s 0 1 2 7 8 from
    fun h => bad ⟨0, 1, 2, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01345 := middle_cnf v2 v3 v4 v14 v15 v19 v35 v36 v40 v65 (show ¬ MiddleFive s 0 1 3 4 5 from
    fun h => bad ⟨0, 1, 3, 4, 5, by decide, by decide, by decide, by decide, h⟩)
  have m01346 := middle_cnf v2 v3 v5 v14 v16 v20 v35 v37 v41 v66 (show ¬ MiddleFive s 0 1 3 4 6 from
    fun h => bad ⟨0, 1, 3, 4, 6, by decide, by decide, by decide, by decide, h⟩)
  have m01347 := middle_cnf v2 v3 v6 v14 v17 v21 v35 v38 v42 v67 (show ¬ MiddleFive s 0 1 3 4 7 from
    fun h => bad ⟨0, 1, 3, 4, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01348 := middle_cnf v2 v3 v7 v14 v18 v22 v35 v39 v43 v68 (show ¬ MiddleFive s 0 1 3 4 8 from
    fun h => bad ⟨0, 1, 3, 4, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01356 := middle_cnf v2 v4 v5 v15 v16 v23 v36 v37 v44 v69 (show ¬ MiddleFive s 0 1 3 5 6 from
    fun h => bad ⟨0, 1, 3, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m01357 := middle_cnf v2 v4 v6 v15 v17 v24 v36 v38 v45 v70 (show ¬ MiddleFive s 0 1 3 5 7 from
    fun h => bad ⟨0, 1, 3, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01358 := middle_cnf v2 v4 v7 v15 v18 v25 v36 v39 v46 v71 (show ¬ MiddleFive s 0 1 3 5 8 from
    fun h => bad ⟨0, 1, 3, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01367 := middle_cnf v2 v5 v6 v16 v17 v26 v37 v38 v47 v72 (show ¬ MiddleFive s 0 1 3 6 7 from
    fun h => bad ⟨0, 1, 3, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01368 := middle_cnf v2 v5 v7 v16 v18 v27 v37 v39 v48 v73 (show ¬ MiddleFive s 0 1 3 6 8 from
    fun h => bad ⟨0, 1, 3, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01378 := middle_cnf v2 v6 v7 v17 v18 v28 v38 v39 v49 v74 (show ¬ MiddleFive s 0 1 3 7 8 from
    fun h => bad ⟨0, 1, 3, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01456 := middle_cnf v3 v4 v5 v19 v20 v23 v40 v41 v44 v75 (show ¬ MiddleFive s 0 1 4 5 6 from
    fun h => bad ⟨0, 1, 4, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m01457 := middle_cnf v3 v4 v6 v19 v21 v24 v40 v42 v45 v76 (show ¬ MiddleFive s 0 1 4 5 7 from
    fun h => bad ⟨0, 1, 4, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01458 := middle_cnf v3 v4 v7 v19 v22 v25 v40 v43 v46 v77 (show ¬ MiddleFive s 0 1 4 5 8 from
    fun h => bad ⟨0, 1, 4, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01467 := middle_cnf v3 v5 v6 v20 v21 v26 v41 v42 v47 v78 (show ¬ MiddleFive s 0 1 4 6 7 from
    fun h => bad ⟨0, 1, 4, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01468 := middle_cnf v3 v5 v7 v20 v22 v27 v41 v43 v48 v79 (show ¬ MiddleFive s 0 1 4 6 8 from
    fun h => bad ⟨0, 1, 4, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01478 := middle_cnf v3 v6 v7 v21 v22 v28 v42 v43 v49 v80 (show ¬ MiddleFive s 0 1 4 7 8 from
    fun h => bad ⟨0, 1, 4, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01567 := middle_cnf v4 v5 v6 v23 v24 v26 v44 v45 v47 v81 (show ¬ MiddleFive s 0 1 5 6 7 from
    fun h => bad ⟨0, 1, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m01568 := middle_cnf v4 v5 v7 v23 v25 v27 v44 v46 v48 v82 (show ¬ MiddleFive s 0 1 5 6 8 from
    fun h => bad ⟨0, 1, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01578 := middle_cnf v4 v6 v7 v24 v25 v28 v45 v46 v49 v83 (show ¬ MiddleFive s 0 1 5 7 8 from
    fun h => bad ⟨0, 1, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m01678 := middle_cnf v5 v6 v7 v26 v27 v28 v47 v48 v49 v84 (show ¬ MiddleFive s 0 1 6 7 8 from
    fun h => bad ⟨0, 1, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02345 := middle_cnf v8 v9 v10 v14 v15 v19 v50 v51 v55 v65 (show ¬ MiddleFive s 0 2 3 4 5 from
    fun h => bad ⟨0, 2, 3, 4, 5, by decide, by decide, by decide, by decide, h⟩)
  have m02346 := middle_cnf v8 v9 v11 v14 v16 v20 v50 v52 v56 v66 (show ¬ MiddleFive s 0 2 3 4 6 from
    fun h => bad ⟨0, 2, 3, 4, 6, by decide, by decide, by decide, by decide, h⟩)
  have m02347 := middle_cnf v8 v9 v12 v14 v17 v21 v50 v53 v57 v67 (show ¬ MiddleFive s 0 2 3 4 7 from
    fun h => bad ⟨0, 2, 3, 4, 7, by decide, by decide, by decide, by decide, h⟩)
  have m02348 := middle_cnf v8 v9 v13 v14 v18 v22 v50 v54 v58 v68 (show ¬ MiddleFive s 0 2 3 4 8 from
    fun h => bad ⟨0, 2, 3, 4, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02356 := middle_cnf v8 v10 v11 v15 v16 v23 v51 v52 v59 v69 (show ¬ MiddleFive s 0 2 3 5 6 from
    fun h => bad ⟨0, 2, 3, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m02357 := middle_cnf v8 v10 v12 v15 v17 v24 v51 v53 v60 v70 (show ¬ MiddleFive s 0 2 3 5 7 from
    fun h => bad ⟨0, 2, 3, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m02358 := middle_cnf v8 v10 v13 v15 v18 v25 v51 v54 v61 v71 (show ¬ MiddleFive s 0 2 3 5 8 from
    fun h => bad ⟨0, 2, 3, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02367 := middle_cnf v8 v11 v12 v16 v17 v26 v52 v53 v62 v72 (show ¬ MiddleFive s 0 2 3 6 7 from
    fun h => bad ⟨0, 2, 3, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m02368 := middle_cnf v8 v11 v13 v16 v18 v27 v52 v54 v63 v73 (show ¬ MiddleFive s 0 2 3 6 8 from
    fun h => bad ⟨0, 2, 3, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02378 := middle_cnf v8 v12 v13 v17 v18 v28 v53 v54 v64 v74 (show ¬ MiddleFive s 0 2 3 7 8 from
    fun h => bad ⟨0, 2, 3, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02456 := middle_cnf v9 v10 v11 v19 v20 v23 v55 v56 v59 v75 (show ¬ MiddleFive s 0 2 4 5 6 from
    fun h => bad ⟨0, 2, 4, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m02457 := middle_cnf v9 v10 v12 v19 v21 v24 v55 v57 v60 v76 (show ¬ MiddleFive s 0 2 4 5 7 from
    fun h => bad ⟨0, 2, 4, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m02458 := middle_cnf v9 v10 v13 v19 v22 v25 v55 v58 v61 v77 (show ¬ MiddleFive s 0 2 4 5 8 from
    fun h => bad ⟨0, 2, 4, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02467 := middle_cnf v9 v11 v12 v20 v21 v26 v56 v57 v62 v78 (show ¬ MiddleFive s 0 2 4 6 7 from
    fun h => bad ⟨0, 2, 4, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m02468 := middle_cnf v9 v11 v13 v20 v22 v27 v56 v58 v63 v79 (show ¬ MiddleFive s 0 2 4 6 8 from
    fun h => bad ⟨0, 2, 4, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02478 := middle_cnf v9 v12 v13 v21 v22 v28 v57 v58 v64 v80 (show ¬ MiddleFive s 0 2 4 7 8 from
    fun h => bad ⟨0, 2, 4, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02567 := middle_cnf v10 v11 v12 v23 v24 v26 v59 v60 v62 v81 (show ¬ MiddleFive s 0 2 5 6 7 from
    fun h => bad ⟨0, 2, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m02568 := middle_cnf v10 v11 v13 v23 v25 v27 v59 v61 v63 v82 (show ¬ MiddleFive s 0 2 5 6 8 from
    fun h => bad ⟨0, 2, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02578 := middle_cnf v10 v12 v13 v24 v25 v28 v60 v61 v64 v83 (show ¬ MiddleFive s 0 2 5 7 8 from
    fun h => bad ⟨0, 2, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m02678 := middle_cnf v11 v12 v13 v26 v27 v28 v62 v63 v64 v84 (show ¬ MiddleFive s 0 2 6 7 8 from
    fun h => bad ⟨0, 2, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m03456 := middle_cnf v14 v15 v16 v19 v20 v23 v65 v66 v69 v75 (show ¬ MiddleFive s 0 3 4 5 6 from
    fun h => bad ⟨0, 3, 4, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m03457 := middle_cnf v14 v15 v17 v19 v21 v24 v65 v67 v70 v76 (show ¬ MiddleFive s 0 3 4 5 7 from
    fun h => bad ⟨0, 3, 4, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m03458 := middle_cnf v14 v15 v18 v19 v22 v25 v65 v68 v71 v77 (show ¬ MiddleFive s 0 3 4 5 8 from
    fun h => bad ⟨0, 3, 4, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m03467 := middle_cnf v14 v16 v17 v20 v21 v26 v66 v67 v72 v78 (show ¬ MiddleFive s 0 3 4 6 7 from
    fun h => bad ⟨0, 3, 4, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m03468 := middle_cnf v14 v16 v18 v20 v22 v27 v66 v68 v73 v79 (show ¬ MiddleFive s 0 3 4 6 8 from
    fun h => bad ⟨0, 3, 4, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m03478 := middle_cnf v14 v17 v18 v21 v22 v28 v67 v68 v74 v80 (show ¬ MiddleFive s 0 3 4 7 8 from
    fun h => bad ⟨0, 3, 4, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m03567 := middle_cnf v15 v16 v17 v23 v24 v26 v69 v70 v72 v81 (show ¬ MiddleFive s 0 3 5 6 7 from
    fun h => bad ⟨0, 3, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m03568 := middle_cnf v15 v16 v18 v23 v25 v27 v69 v71 v73 v82 (show ¬ MiddleFive s 0 3 5 6 8 from
    fun h => bad ⟨0, 3, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m03578 := middle_cnf v15 v17 v18 v24 v25 v28 v70 v71 v74 v83 (show ¬ MiddleFive s 0 3 5 7 8 from
    fun h => bad ⟨0, 3, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m03678 := middle_cnf v16 v17 v18 v26 v27 v28 v72 v73 v74 v84 (show ¬ MiddleFive s 0 3 6 7 8 from
    fun h => bad ⟨0, 3, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m04567 := middle_cnf v19 v20 v21 v23 v24 v26 v75 v76 v78 v81 (show ¬ MiddleFive s 0 4 5 6 7 from
    fun h => bad ⟨0, 4, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m04568 := middle_cnf v19 v20 v22 v23 v25 v27 v75 v77 v79 v82 (show ¬ MiddleFive s 0 4 5 6 8 from
    fun h => bad ⟨0, 4, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m04578 := middle_cnf v19 v21 v22 v24 v25 v28 v76 v77 v80 v83 (show ¬ MiddleFive s 0 4 5 7 8 from
    fun h => bad ⟨0, 4, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m04678 := middle_cnf v20 v21 v22 v26 v27 v28 v78 v79 v80 v84 (show ¬ MiddleFive s 0 4 6 7 8 from
    fun h => bad ⟨0, 4, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m05678 := middle_cnf v23 v24 v25 v26 v27 v28 v81 v82 v83 v84 (show ¬ MiddleFive s 0 5 6 7 8 from
    fun h => bad ⟨0, 5, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12345 := middle_cnf v29 v30 v31 v35 v36 v40 v50 v51 v55 v65 (show ¬ MiddleFive s 1 2 3 4 5 from
    fun h => bad ⟨1, 2, 3, 4, 5, by decide, by decide, by decide, by decide, h⟩)
  have m12346 := middle_cnf v29 v30 v32 v35 v37 v41 v50 v52 v56 v66 (show ¬ MiddleFive s 1 2 3 4 6 from
    fun h => bad ⟨1, 2, 3, 4, 6, by decide, by decide, by decide, by decide, h⟩)
  have m12347 := middle_cnf v29 v30 v33 v35 v38 v42 v50 v53 v57 v67 (show ¬ MiddleFive s 1 2 3 4 7 from
    fun h => bad ⟨1, 2, 3, 4, 7, by decide, by decide, by decide, by decide, h⟩)
  have m12348 := middle_cnf v29 v30 v34 v35 v39 v43 v50 v54 v58 v68 (show ¬ MiddleFive s 1 2 3 4 8 from
    fun h => bad ⟨1, 2, 3, 4, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12356 := middle_cnf v29 v31 v32 v36 v37 v44 v51 v52 v59 v69 (show ¬ MiddleFive s 1 2 3 5 6 from
    fun h => bad ⟨1, 2, 3, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m12357 := middle_cnf v29 v31 v33 v36 v38 v45 v51 v53 v60 v70 (show ¬ MiddleFive s 1 2 3 5 7 from
    fun h => bad ⟨1, 2, 3, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m12358 := middle_cnf v29 v31 v34 v36 v39 v46 v51 v54 v61 v71 (show ¬ MiddleFive s 1 2 3 5 8 from
    fun h => bad ⟨1, 2, 3, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12367 := middle_cnf v29 v32 v33 v37 v38 v47 v52 v53 v62 v72 (show ¬ MiddleFive s 1 2 3 6 7 from
    fun h => bad ⟨1, 2, 3, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m12368 := middle_cnf v29 v32 v34 v37 v39 v48 v52 v54 v63 v73 (show ¬ MiddleFive s 1 2 3 6 8 from
    fun h => bad ⟨1, 2, 3, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12378 := middle_cnf v29 v33 v34 v38 v39 v49 v53 v54 v64 v74 (show ¬ MiddleFive s 1 2 3 7 8 from
    fun h => bad ⟨1, 2, 3, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12456 := middle_cnf v30 v31 v32 v40 v41 v44 v55 v56 v59 v75 (show ¬ MiddleFive s 1 2 4 5 6 from
    fun h => bad ⟨1, 2, 4, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m12457 := middle_cnf v30 v31 v33 v40 v42 v45 v55 v57 v60 v76 (show ¬ MiddleFive s 1 2 4 5 7 from
    fun h => bad ⟨1, 2, 4, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m12458 := middle_cnf v30 v31 v34 v40 v43 v46 v55 v58 v61 v77 (show ¬ MiddleFive s 1 2 4 5 8 from
    fun h => bad ⟨1, 2, 4, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12467 := middle_cnf v30 v32 v33 v41 v42 v47 v56 v57 v62 v78 (show ¬ MiddleFive s 1 2 4 6 7 from
    fun h => bad ⟨1, 2, 4, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m12468 := middle_cnf v30 v32 v34 v41 v43 v48 v56 v58 v63 v79 (show ¬ MiddleFive s 1 2 4 6 8 from
    fun h => bad ⟨1, 2, 4, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12478 := middle_cnf v30 v33 v34 v42 v43 v49 v57 v58 v64 v80 (show ¬ MiddleFive s 1 2 4 7 8 from
    fun h => bad ⟨1, 2, 4, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12567 := middle_cnf v31 v32 v33 v44 v45 v47 v59 v60 v62 v81 (show ¬ MiddleFive s 1 2 5 6 7 from
    fun h => bad ⟨1, 2, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m12568 := middle_cnf v31 v32 v34 v44 v46 v48 v59 v61 v63 v82 (show ¬ MiddleFive s 1 2 5 6 8 from
    fun h => bad ⟨1, 2, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12578 := middle_cnf v31 v33 v34 v45 v46 v49 v60 v61 v64 v83 (show ¬ MiddleFive s 1 2 5 7 8 from
    fun h => bad ⟨1, 2, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m12678 := middle_cnf v32 v33 v34 v47 v48 v49 v62 v63 v64 v84 (show ¬ MiddleFive s 1 2 6 7 8 from
    fun h => bad ⟨1, 2, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m13456 := middle_cnf v35 v36 v37 v40 v41 v44 v65 v66 v69 v75 (show ¬ MiddleFive s 1 3 4 5 6 from
    fun h => bad ⟨1, 3, 4, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m13457 := middle_cnf v35 v36 v38 v40 v42 v45 v65 v67 v70 v76 (show ¬ MiddleFive s 1 3 4 5 7 from
    fun h => bad ⟨1, 3, 4, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m13458 := middle_cnf v35 v36 v39 v40 v43 v46 v65 v68 v71 v77 (show ¬ MiddleFive s 1 3 4 5 8 from
    fun h => bad ⟨1, 3, 4, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m13467 := middle_cnf v35 v37 v38 v41 v42 v47 v66 v67 v72 v78 (show ¬ MiddleFive s 1 3 4 6 7 from
    fun h => bad ⟨1, 3, 4, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m13468 := middle_cnf v35 v37 v39 v41 v43 v48 v66 v68 v73 v79 (show ¬ MiddleFive s 1 3 4 6 8 from
    fun h => bad ⟨1, 3, 4, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m13478 := middle_cnf v35 v38 v39 v42 v43 v49 v67 v68 v74 v80 (show ¬ MiddleFive s 1 3 4 7 8 from
    fun h => bad ⟨1, 3, 4, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m13567 := middle_cnf v36 v37 v38 v44 v45 v47 v69 v70 v72 v81 (show ¬ MiddleFive s 1 3 5 6 7 from
    fun h => bad ⟨1, 3, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m13568 := middle_cnf v36 v37 v39 v44 v46 v48 v69 v71 v73 v82 (show ¬ MiddleFive s 1 3 5 6 8 from
    fun h => bad ⟨1, 3, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m13578 := middle_cnf v36 v38 v39 v45 v46 v49 v70 v71 v74 v83 (show ¬ MiddleFive s 1 3 5 7 8 from
    fun h => bad ⟨1, 3, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m13678 := middle_cnf v37 v38 v39 v47 v48 v49 v72 v73 v74 v84 (show ¬ MiddleFive s 1 3 6 7 8 from
    fun h => bad ⟨1, 3, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m14567 := middle_cnf v40 v41 v42 v44 v45 v47 v75 v76 v78 v81 (show ¬ MiddleFive s 1 4 5 6 7 from
    fun h => bad ⟨1, 4, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m14568 := middle_cnf v40 v41 v43 v44 v46 v48 v75 v77 v79 v82 (show ¬ MiddleFive s 1 4 5 6 8 from
    fun h => bad ⟨1, 4, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m14578 := middle_cnf v40 v42 v43 v45 v46 v49 v76 v77 v80 v83 (show ¬ MiddleFive s 1 4 5 7 8 from
    fun h => bad ⟨1, 4, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m14678 := middle_cnf v41 v42 v43 v47 v48 v49 v78 v79 v80 v84 (show ¬ MiddleFive s 1 4 6 7 8 from
    fun h => bad ⟨1, 4, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m15678 := middle_cnf v44 v45 v46 v47 v48 v49 v81 v82 v83 v84 (show ¬ MiddleFive s 1 5 6 7 8 from
    fun h => bad ⟨1, 5, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m23456 := middle_cnf v50 v51 v52 v55 v56 v59 v65 v66 v69 v75 (show ¬ MiddleFive s 2 3 4 5 6 from
    fun h => bad ⟨2, 3, 4, 5, 6, by decide, by decide, by decide, by decide, h⟩)
  have m23457 := middle_cnf v50 v51 v53 v55 v57 v60 v65 v67 v70 v76 (show ¬ MiddleFive s 2 3 4 5 7 from
    fun h => bad ⟨2, 3, 4, 5, 7, by decide, by decide, by decide, by decide, h⟩)
  have m23458 := middle_cnf v50 v51 v54 v55 v58 v61 v65 v68 v71 v77 (show ¬ MiddleFive s 2 3 4 5 8 from
    fun h => bad ⟨2, 3, 4, 5, 8, by decide, by decide, by decide, by decide, h⟩)
  have m23467 := middle_cnf v50 v52 v53 v56 v57 v62 v66 v67 v72 v78 (show ¬ MiddleFive s 2 3 4 6 7 from
    fun h => bad ⟨2, 3, 4, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m23468 := middle_cnf v50 v52 v54 v56 v58 v63 v66 v68 v73 v79 (show ¬ MiddleFive s 2 3 4 6 8 from
    fun h => bad ⟨2, 3, 4, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m23478 := middle_cnf v50 v53 v54 v57 v58 v64 v67 v68 v74 v80 (show ¬ MiddleFive s 2 3 4 7 8 from
    fun h => bad ⟨2, 3, 4, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m23567 := middle_cnf v51 v52 v53 v59 v60 v62 v69 v70 v72 v81 (show ¬ MiddleFive s 2 3 5 6 7 from
    fun h => bad ⟨2, 3, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m23568 := middle_cnf v51 v52 v54 v59 v61 v63 v69 v71 v73 v82 (show ¬ MiddleFive s 2 3 5 6 8 from
    fun h => bad ⟨2, 3, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m23578 := middle_cnf v51 v53 v54 v60 v61 v64 v70 v71 v74 v83 (show ¬ MiddleFive s 2 3 5 7 8 from
    fun h => bad ⟨2, 3, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m23678 := middle_cnf v52 v53 v54 v62 v63 v64 v72 v73 v74 v84 (show ¬ MiddleFive s 2 3 6 7 8 from
    fun h => bad ⟨2, 3, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m24567 := middle_cnf v55 v56 v57 v59 v60 v62 v75 v76 v78 v81 (show ¬ MiddleFive s 2 4 5 6 7 from
    fun h => bad ⟨2, 4, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m24568 := middle_cnf v55 v56 v58 v59 v61 v63 v75 v77 v79 v82 (show ¬ MiddleFive s 2 4 5 6 8 from
    fun h => bad ⟨2, 4, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m24578 := middle_cnf v55 v57 v58 v60 v61 v64 v76 v77 v80 v83 (show ¬ MiddleFive s 2 4 5 7 8 from
    fun h => bad ⟨2, 4, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m24678 := middle_cnf v56 v57 v58 v62 v63 v64 v78 v79 v80 v84 (show ¬ MiddleFive s 2 4 6 7 8 from
    fun h => bad ⟨2, 4, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m25678 := middle_cnf v59 v60 v61 v62 v63 v64 v81 v82 v83 v84 (show ¬ MiddleFive s 2 5 6 7 8 from
    fun h => bad ⟨2, 5, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m34567 := middle_cnf v65 v66 v67 v69 v70 v72 v75 v76 v78 v81 (show ¬ MiddleFive s 3 4 5 6 7 from
    fun h => bad ⟨3, 4, 5, 6, 7, by decide, by decide, by decide, by decide, h⟩)
  have m34568 := middle_cnf v65 v66 v68 v69 v71 v73 v75 v77 v79 v82 (show ¬ MiddleFive s 3 4 5 6 8 from
    fun h => bad ⟨3, 4, 5, 6, 8, by decide, by decide, by decide, by decide, h⟩)
  have m34578 := middle_cnf v65 v67 v68 v70 v71 v74 v76 v77 v80 v83 (show ¬ MiddleFive s 3 4 5 7 8 from
    fun h => bad ⟨3, 4, 5, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m34678 := middle_cnf v66 v67 v68 v72 v73 v74 v78 v79 v80 v84 (show ¬ MiddleFive s 3 4 6 7 8 from
    fun h => bad ⟨3, 4, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m35678 := middle_cnf v69 v70 v71 v72 v73 v74 v81 v82 v83 v84 (show ¬ MiddleFive s 3 5 6 7 8 from
    fun h => bad ⟨3, 5, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have m45678 := middle_cnf v75 v76 v77 v78 v79 v80 v81 v82 v83 v84 (show ¬ MiddleFive s 4 5 6 7 8 from
    fun h => bad ⟨4, 5, 6, 7, 8, by decide, by decide, by decide, by decide, h⟩)
  have p0123 := packet_cnf v1 v2 v8 v29 (hp 0 1 2 3 (by decide) (by decide) (by decide))
  have p0124 := packet_cnf v1 v3 v9 v30 (hp 0 1 2 4 (by decide) (by decide) (by decide))
  have p0125 := packet_cnf v1 v4 v10 v31 (hp 0 1 2 5 (by decide) (by decide) (by decide))
  have p0126 := packet_cnf v1 v5 v11 v32 (hp 0 1 2 6 (by decide) (by decide) (by decide))
  have p0127 := packet_cnf v1 v6 v12 v33 (hp 0 1 2 7 (by decide) (by decide) (by decide))
  have p0128 := packet_cnf v1 v7 v13 v34 (hp 0 1 2 8 (by decide) (by decide) (by decide))
  have p0134 := packet_cnf v2 v3 v14 v35 (hp 0 1 3 4 (by decide) (by decide) (by decide))
  have p0135 := packet_cnf v2 v4 v15 v36 (hp 0 1 3 5 (by decide) (by decide) (by decide))
  have p0136 := packet_cnf v2 v5 v16 v37 (hp 0 1 3 6 (by decide) (by decide) (by decide))
  have p0137 := packet_cnf v2 v6 v17 v38 (hp 0 1 3 7 (by decide) (by decide) (by decide))
  have p0138 := packet_cnf v2 v7 v18 v39 (hp 0 1 3 8 (by decide) (by decide) (by decide))
  have p0145 := packet_cnf v3 v4 v19 v40 (hp 0 1 4 5 (by decide) (by decide) (by decide))
  have p0146 := packet_cnf v3 v5 v20 v41 (hp 0 1 4 6 (by decide) (by decide) (by decide))
  have p0147 := packet_cnf v3 v6 v21 v42 (hp 0 1 4 7 (by decide) (by decide) (by decide))
  have p0148 := packet_cnf v3 v7 v22 v43 (hp 0 1 4 8 (by decide) (by decide) (by decide))
  have p0156 := packet_cnf v4 v5 v23 v44 (hp 0 1 5 6 (by decide) (by decide) (by decide))
  have p0157 := packet_cnf v4 v6 v24 v45 (hp 0 1 5 7 (by decide) (by decide) (by decide))
  have p0158 := packet_cnf v4 v7 v25 v46 (hp 0 1 5 8 (by decide) (by decide) (by decide))
  have p0167 := packet_cnf v5 v6 v26 v47 (hp 0 1 6 7 (by decide) (by decide) (by decide))
  have p0168 := packet_cnf v5 v7 v27 v48 (hp 0 1 6 8 (by decide) (by decide) (by decide))
  have p0178 := packet_cnf v6 v7 v28 v49 (hp 0 1 7 8 (by decide) (by decide) (by decide))
  have p0234 := packet_cnf v8 v9 v14 v50 (hp 0 2 3 4 (by decide) (by decide) (by decide))
  have p0235 := packet_cnf v8 v10 v15 v51 (hp 0 2 3 5 (by decide) (by decide) (by decide))
  have p0236 := packet_cnf v8 v11 v16 v52 (hp 0 2 3 6 (by decide) (by decide) (by decide))
  have p0237 := packet_cnf v8 v12 v17 v53 (hp 0 2 3 7 (by decide) (by decide) (by decide))
  have p0238 := packet_cnf v8 v13 v18 v54 (hp 0 2 3 8 (by decide) (by decide) (by decide))
  have p0245 := packet_cnf v9 v10 v19 v55 (hp 0 2 4 5 (by decide) (by decide) (by decide))
  have p0246 := packet_cnf v9 v11 v20 v56 (hp 0 2 4 6 (by decide) (by decide) (by decide))
  have p0247 := packet_cnf v9 v12 v21 v57 (hp 0 2 4 7 (by decide) (by decide) (by decide))
  have p0248 := packet_cnf v9 v13 v22 v58 (hp 0 2 4 8 (by decide) (by decide) (by decide))
  have p0256 := packet_cnf v10 v11 v23 v59 (hp 0 2 5 6 (by decide) (by decide) (by decide))
  have p0257 := packet_cnf v10 v12 v24 v60 (hp 0 2 5 7 (by decide) (by decide) (by decide))
  have p0258 := packet_cnf v10 v13 v25 v61 (hp 0 2 5 8 (by decide) (by decide) (by decide))
  have p0267 := packet_cnf v11 v12 v26 v62 (hp 0 2 6 7 (by decide) (by decide) (by decide))
  have p0268 := packet_cnf v11 v13 v27 v63 (hp 0 2 6 8 (by decide) (by decide) (by decide))
  have p0278 := packet_cnf v12 v13 v28 v64 (hp 0 2 7 8 (by decide) (by decide) (by decide))
  have p0345 := packet_cnf v14 v15 v19 v65 (hp 0 3 4 5 (by decide) (by decide) (by decide))
  have p0346 := packet_cnf v14 v16 v20 v66 (hp 0 3 4 6 (by decide) (by decide) (by decide))
  have p0347 := packet_cnf v14 v17 v21 v67 (hp 0 3 4 7 (by decide) (by decide) (by decide))
  have p0348 := packet_cnf v14 v18 v22 v68 (hp 0 3 4 8 (by decide) (by decide) (by decide))
  have p0356 := packet_cnf v15 v16 v23 v69 (hp 0 3 5 6 (by decide) (by decide) (by decide))
  have p0357 := packet_cnf v15 v17 v24 v70 (hp 0 3 5 7 (by decide) (by decide) (by decide))
  have p0358 := packet_cnf v15 v18 v25 v71 (hp 0 3 5 8 (by decide) (by decide) (by decide))
  have p0367 := packet_cnf v16 v17 v26 v72 (hp 0 3 6 7 (by decide) (by decide) (by decide))
  have p0368 := packet_cnf v16 v18 v27 v73 (hp 0 3 6 8 (by decide) (by decide) (by decide))
  have p0378 := packet_cnf v17 v18 v28 v74 (hp 0 3 7 8 (by decide) (by decide) (by decide))
  have p0456 := packet_cnf v19 v20 v23 v75 (hp 0 4 5 6 (by decide) (by decide) (by decide))
  have p0457 := packet_cnf v19 v21 v24 v76 (hp 0 4 5 7 (by decide) (by decide) (by decide))
  have p0458 := packet_cnf v19 v22 v25 v77 (hp 0 4 5 8 (by decide) (by decide) (by decide))
  have p0467 := packet_cnf v20 v21 v26 v78 (hp 0 4 6 7 (by decide) (by decide) (by decide))
  have p0468 := packet_cnf v20 v22 v27 v79 (hp 0 4 6 8 (by decide) (by decide) (by decide))
  have p0478 := packet_cnf v21 v22 v28 v80 (hp 0 4 7 8 (by decide) (by decide) (by decide))
  have p0567 := packet_cnf v23 v24 v26 v81 (hp 0 5 6 7 (by decide) (by decide) (by decide))
  have p0568 := packet_cnf v23 v25 v27 v82 (hp 0 5 6 8 (by decide) (by decide) (by decide))
  have p0578 := packet_cnf v24 v25 v28 v83 (hp 0 5 7 8 (by decide) (by decide) (by decide))
  have p0678 := packet_cnf v26 v27 v28 v84 (hp 0 6 7 8 (by decide) (by decide) (by decide))
  have p1234 := packet_cnf v29 v30 v35 v50 (hp 1 2 3 4 (by decide) (by decide) (by decide))
  have p1235 := packet_cnf v29 v31 v36 v51 (hp 1 2 3 5 (by decide) (by decide) (by decide))
  have p1236 := packet_cnf v29 v32 v37 v52 (hp 1 2 3 6 (by decide) (by decide) (by decide))
  have p1237 := packet_cnf v29 v33 v38 v53 (hp 1 2 3 7 (by decide) (by decide) (by decide))
  have p1238 := packet_cnf v29 v34 v39 v54 (hp 1 2 3 8 (by decide) (by decide) (by decide))
  have p1245 := packet_cnf v30 v31 v40 v55 (hp 1 2 4 5 (by decide) (by decide) (by decide))
  have p1246 := packet_cnf v30 v32 v41 v56 (hp 1 2 4 6 (by decide) (by decide) (by decide))
  have p1247 := packet_cnf v30 v33 v42 v57 (hp 1 2 4 7 (by decide) (by decide) (by decide))
  have p1248 := packet_cnf v30 v34 v43 v58 (hp 1 2 4 8 (by decide) (by decide) (by decide))
  have p1256 := packet_cnf v31 v32 v44 v59 (hp 1 2 5 6 (by decide) (by decide) (by decide))
  have p1257 := packet_cnf v31 v33 v45 v60 (hp 1 2 5 7 (by decide) (by decide) (by decide))
  have p1258 := packet_cnf v31 v34 v46 v61 (hp 1 2 5 8 (by decide) (by decide) (by decide))
  have p1267 := packet_cnf v32 v33 v47 v62 (hp 1 2 6 7 (by decide) (by decide) (by decide))
  have p1268 := packet_cnf v32 v34 v48 v63 (hp 1 2 6 8 (by decide) (by decide) (by decide))
  have p1278 := packet_cnf v33 v34 v49 v64 (hp 1 2 7 8 (by decide) (by decide) (by decide))
  have p1345 := packet_cnf v35 v36 v40 v65 (hp 1 3 4 5 (by decide) (by decide) (by decide))
  have p1346 := packet_cnf v35 v37 v41 v66 (hp 1 3 4 6 (by decide) (by decide) (by decide))
  have p1347 := packet_cnf v35 v38 v42 v67 (hp 1 3 4 7 (by decide) (by decide) (by decide))
  have p1348 := packet_cnf v35 v39 v43 v68 (hp 1 3 4 8 (by decide) (by decide) (by decide))
  have p1356 := packet_cnf v36 v37 v44 v69 (hp 1 3 5 6 (by decide) (by decide) (by decide))
  have p1357 := packet_cnf v36 v38 v45 v70 (hp 1 3 5 7 (by decide) (by decide) (by decide))
  have p1358 := packet_cnf v36 v39 v46 v71 (hp 1 3 5 8 (by decide) (by decide) (by decide))
  have p1367 := packet_cnf v37 v38 v47 v72 (hp 1 3 6 7 (by decide) (by decide) (by decide))
  have p1368 := packet_cnf v37 v39 v48 v73 (hp 1 3 6 8 (by decide) (by decide) (by decide))
  have p1378 := packet_cnf v38 v39 v49 v74 (hp 1 3 7 8 (by decide) (by decide) (by decide))
  have p1456 := packet_cnf v40 v41 v44 v75 (hp 1 4 5 6 (by decide) (by decide) (by decide))
  have p1457 := packet_cnf v40 v42 v45 v76 (hp 1 4 5 7 (by decide) (by decide) (by decide))
  have p1458 := packet_cnf v40 v43 v46 v77 (hp 1 4 5 8 (by decide) (by decide) (by decide))
  have p1467 := packet_cnf v41 v42 v47 v78 (hp 1 4 6 7 (by decide) (by decide) (by decide))
  have p1468 := packet_cnf v41 v43 v48 v79 (hp 1 4 6 8 (by decide) (by decide) (by decide))
  have p1478 := packet_cnf v42 v43 v49 v80 (hp 1 4 7 8 (by decide) (by decide) (by decide))
  have p1567 := packet_cnf v44 v45 v47 v81 (hp 1 5 6 7 (by decide) (by decide) (by decide))
  have p1568 := packet_cnf v44 v46 v48 v82 (hp 1 5 6 8 (by decide) (by decide) (by decide))
  have p1578 := packet_cnf v45 v46 v49 v83 (hp 1 5 7 8 (by decide) (by decide) (by decide))
  have p1678 := packet_cnf v47 v48 v49 v84 (hp 1 6 7 8 (by decide) (by decide) (by decide))
  have p2345 := packet_cnf v50 v51 v55 v65 (hp 2 3 4 5 (by decide) (by decide) (by decide))
  have p2346 := packet_cnf v50 v52 v56 v66 (hp 2 3 4 6 (by decide) (by decide) (by decide))
  have p2347 := packet_cnf v50 v53 v57 v67 (hp 2 3 4 7 (by decide) (by decide) (by decide))
  have p2348 := packet_cnf v50 v54 v58 v68 (hp 2 3 4 8 (by decide) (by decide) (by decide))
  have p2356 := packet_cnf v51 v52 v59 v69 (hp 2 3 5 6 (by decide) (by decide) (by decide))
  have p2357 := packet_cnf v51 v53 v60 v70 (hp 2 3 5 7 (by decide) (by decide) (by decide))
  have p2358 := packet_cnf v51 v54 v61 v71 (hp 2 3 5 8 (by decide) (by decide) (by decide))
  have p2367 := packet_cnf v52 v53 v62 v72 (hp 2 3 6 7 (by decide) (by decide) (by decide))
  have p2368 := packet_cnf v52 v54 v63 v73 (hp 2 3 6 8 (by decide) (by decide) (by decide))
  have p2378 := packet_cnf v53 v54 v64 v74 (hp 2 3 7 8 (by decide) (by decide) (by decide))
  have p2456 := packet_cnf v55 v56 v59 v75 (hp 2 4 5 6 (by decide) (by decide) (by decide))
  have p2457 := packet_cnf v55 v57 v60 v76 (hp 2 4 5 7 (by decide) (by decide) (by decide))
  have p2458 := packet_cnf v55 v58 v61 v77 (hp 2 4 5 8 (by decide) (by decide) (by decide))
  have p2467 := packet_cnf v56 v57 v62 v78 (hp 2 4 6 7 (by decide) (by decide) (by decide))
  have p2468 := packet_cnf v56 v58 v63 v79 (hp 2 4 6 8 (by decide) (by decide) (by decide))
  have p2478 := packet_cnf v57 v58 v64 v80 (hp 2 4 7 8 (by decide) (by decide) (by decide))
  have p2567 := packet_cnf v59 v60 v62 v81 (hp 2 5 6 7 (by decide) (by decide) (by decide))
  have p2568 := packet_cnf v59 v61 v63 v82 (hp 2 5 6 8 (by decide) (by decide) (by decide))
  have p2578 := packet_cnf v60 v61 v64 v83 (hp 2 5 7 8 (by decide) (by decide) (by decide))
  have p2678 := packet_cnf v62 v63 v64 v84 (hp 2 6 7 8 (by decide) (by decide) (by decide))
  have p3456 := packet_cnf v65 v66 v69 v75 (hp 3 4 5 6 (by decide) (by decide) (by decide))
  have p3457 := packet_cnf v65 v67 v70 v76 (hp 3 4 5 7 (by decide) (by decide) (by decide))
  have p3458 := packet_cnf v65 v68 v71 v77 (hp 3 4 5 8 (by decide) (by decide) (by decide))
  have p3467 := packet_cnf v66 v67 v72 v78 (hp 3 4 6 7 (by decide) (by decide) (by decide))
  have p3468 := packet_cnf v66 v68 v73 v79 (hp 3 4 6 8 (by decide) (by decide) (by decide))
  have p3478 := packet_cnf v67 v68 v74 v80 (hp 3 4 7 8 (by decide) (by decide) (by decide))
  have p3567 := packet_cnf v69 v70 v72 v81 (hp 3 5 6 7 (by decide) (by decide) (by decide))
  have p3568 := packet_cnf v69 v71 v73 v82 (hp 3 5 6 8 (by decide) (by decide) (by decide))
  have p3578 := packet_cnf v70 v71 v74 v83 (hp 3 5 7 8 (by decide) (by decide) (by decide))
  have p3678 := packet_cnf v72 v73 v74 v84 (hp 3 6 7 8 (by decide) (by decide) (by decide))
  have p4567 := packet_cnf v75 v76 v78 v81 (hp 4 5 6 7 (by decide) (by decide) (by decide))
  have p4568 := packet_cnf v75 v77 v79 v82 (hp 4 5 6 8 (by decide) (by decide) (by decide))
  have p4578 := packet_cnf v76 v77 v80 v83 (hp 4 5 7 8 (by decide) (by decide) (by decide))
  have p4678 := packet_cnf v78 v79 v80 v84 (hp 4 6 7 8 (by decide) (by decide) (by decide))
  have p5678 := packet_cnf v81 v82 v83 v84 (hp 5 6 7 8 (by decide) (by decide) (by decide))
  have c1 : ¬ (v1 = true) ∨ (v2 = true) ∨ ¬ (v8 = true) := p0123.1
  have c2 : (v1 = true) ∨ ¬ (v2 = true) ∨ (v8 = true) := p0123.2.1
  have c3 : ¬ (v1 = true) ∨ (v2 = true) ∨ ¬ (v29 = true) := p0123.2.2.1
  have c4 : (v1 = true) ∨ ¬ (v2 = true) ∨ (v29 = true) := p0123.2.2.2.1
  have c5 : ¬ (v1 = true) ∨ (v8 = true) ∨ ¬ (v29 = true) := p0123.2.2.2.2.1
  have c6 : (v1 = true) ∨ ¬ (v8 = true) ∨ (v29 = true) := p0123.2.2.2.2.2.1
  have c7 : ¬ (v2 = true) ∨ (v8 = true) ∨ ¬ (v29 = true) := p0123.2.2.2.2.2.2.1
  have c8 : (v2 = true) ∨ ¬ (v8 = true) ∨ (v29 = true) := p0123.2.2.2.2.2.2.2
  have c9 : ¬ (v1 = true) ∨ (v3 = true) ∨ ¬ (v9 = true) := p0124.1
  have c10 : (v1 = true) ∨ ¬ (v3 = true) ∨ (v9 = true) := p0124.2.1
  have c11 : ¬ (v1 = true) ∨ (v3 = true) ∨ ¬ (v30 = true) := p0124.2.2.1
  have c12 : (v1 = true) ∨ ¬ (v3 = true) ∨ (v30 = true) := p0124.2.2.2.1
  have c13 : ¬ (v1 = true) ∨ (v9 = true) ∨ ¬ (v30 = true) := p0124.2.2.2.2.1
  have c14 : (v1 = true) ∨ ¬ (v9 = true) ∨ (v30 = true) := p0124.2.2.2.2.2.1
  have c15 : ¬ (v3 = true) ∨ (v9 = true) ∨ ¬ (v30 = true) := p0124.2.2.2.2.2.2.1
  have c16 : (v3 = true) ∨ ¬ (v9 = true) ∨ (v30 = true) := p0124.2.2.2.2.2.2.2
  have c17 : ¬ (v1 = true) ∨ (v4 = true) ∨ ¬ (v10 = true) := p0125.1
  have c18 : (v1 = true) ∨ ¬ (v4 = true) ∨ (v10 = true) := p0125.2.1
  have c19 : ¬ (v1 = true) ∨ (v4 = true) ∨ ¬ (v31 = true) := p0125.2.2.1
  have c20 : (v1 = true) ∨ ¬ (v4 = true) ∨ (v31 = true) := p0125.2.2.2.1
  have c21 : ¬ (v1 = true) ∨ (v10 = true) ∨ ¬ (v31 = true) := p0125.2.2.2.2.1
  have c22 : (v1 = true) ∨ ¬ (v10 = true) ∨ (v31 = true) := p0125.2.2.2.2.2.1
  have c23 : ¬ (v4 = true) ∨ (v10 = true) ∨ ¬ (v31 = true) := p0125.2.2.2.2.2.2.1
  have c24 : (v4 = true) ∨ ¬ (v10 = true) ∨ (v31 = true) := p0125.2.2.2.2.2.2.2
  have c27 : ¬ (v1 = true) ∨ (v5 = true) ∨ ¬ (v32 = true) := p0126.2.2.1
  have c28 : (v1 = true) ∨ ¬ (v5 = true) ∨ (v32 = true) := p0126.2.2.2.1
  have c29 : ¬ (v1 = true) ∨ (v11 = true) ∨ ¬ (v32 = true) := p0126.2.2.2.2.1
  have c30 : (v1 = true) ∨ ¬ (v11 = true) ∨ (v32 = true) := p0126.2.2.2.2.2.1
  have c31 : ¬ (v5 = true) ∨ (v11 = true) ∨ ¬ (v32 = true) := p0126.2.2.2.2.2.2.1
  have c32 : (v5 = true) ∨ ¬ (v11 = true) ∨ (v32 = true) := p0126.2.2.2.2.2.2.2
  have c34 : (v1 = true) ∨ ¬ (v6 = true) ∨ (v12 = true) := p0127.2.1
  have c35 : ¬ (v1 = true) ∨ (v6 = true) ∨ ¬ (v33 = true) := p0127.2.2.1
  have c36 : (v1 = true) ∨ ¬ (v6 = true) ∨ (v33 = true) := p0127.2.2.2.1
  have c37 : ¬ (v1 = true) ∨ (v12 = true) ∨ ¬ (v33 = true) := p0127.2.2.2.2.1
  have c38 : (v1 = true) ∨ ¬ (v12 = true) ∨ (v33 = true) := p0127.2.2.2.2.2.1
  have c40 : (v6 = true) ∨ ¬ (v12 = true) ∨ (v33 = true) := p0127.2.2.2.2.2.2.2
  have c41 : ¬ (v1 = true) ∨ (v7 = true) ∨ ¬ (v13 = true) := p0128.1
  have c42 : (v1 = true) ∨ ¬ (v7 = true) ∨ (v13 = true) := p0128.2.1
  have c43 : ¬ (v1 = true) ∨ (v7 = true) ∨ ¬ (v34 = true) := p0128.2.2.1
  have c44 : (v1 = true) ∨ ¬ (v7 = true) ∨ (v34 = true) := p0128.2.2.2.1
  have c45 : ¬ (v1 = true) ∨ (v13 = true) ∨ ¬ (v34 = true) := p0128.2.2.2.2.1
  have c46 : (v1 = true) ∨ ¬ (v13 = true) ∨ (v34 = true) := p0128.2.2.2.2.2.1
  have c47 : ¬ (v7 = true) ∨ (v13 = true) ∨ ¬ (v34 = true) := p0128.2.2.2.2.2.2.1
  have c48 : (v7 = true) ∨ ¬ (v13 = true) ∨ (v34 = true) := p0128.2.2.2.2.2.2.2
  have c49 : ¬ (v2 = true) ∨ (v3 = true) ∨ ¬ (v14 = true) := p0134.1
  have c50 : (v2 = true) ∨ ¬ (v3 = true) ∨ (v14 = true) := p0134.2.1
  have c51 : ¬ (v2 = true) ∨ (v3 = true) ∨ ¬ (v35 = true) := p0134.2.2.1
  have c52 : (v2 = true) ∨ ¬ (v3 = true) ∨ (v35 = true) := p0134.2.2.2.1
  have c53 : ¬ (v2 = true) ∨ (v14 = true) ∨ ¬ (v35 = true) := p0134.2.2.2.2.1
  have c54 : (v2 = true) ∨ ¬ (v14 = true) ∨ (v35 = true) := p0134.2.2.2.2.2.1
  have c55 : ¬ (v3 = true) ∨ (v14 = true) ∨ ¬ (v35 = true) := p0134.2.2.2.2.2.2.1
  have c56 : (v3 = true) ∨ ¬ (v14 = true) ∨ (v35 = true) := p0134.2.2.2.2.2.2.2
  have c57 : ¬ (v2 = true) ∨ (v4 = true) ∨ ¬ (v15 = true) := p0135.1
  have c58 : (v2 = true) ∨ ¬ (v4 = true) ∨ (v15 = true) := p0135.2.1
  have c59 : ¬ (v2 = true) ∨ (v4 = true) ∨ ¬ (v36 = true) := p0135.2.2.1
  have c60 : (v2 = true) ∨ ¬ (v4 = true) ∨ (v36 = true) := p0135.2.2.2.1
  have c61 : ¬ (v2 = true) ∨ (v15 = true) ∨ ¬ (v36 = true) := p0135.2.2.2.2.1
  have c62 : (v2 = true) ∨ ¬ (v15 = true) ∨ (v36 = true) := p0135.2.2.2.2.2.1
  have c63 : ¬ (v4 = true) ∨ (v15 = true) ∨ ¬ (v36 = true) := p0135.2.2.2.2.2.2.1
  have c64 : (v4 = true) ∨ ¬ (v15 = true) ∨ (v36 = true) := p0135.2.2.2.2.2.2.2
  have c65 : ¬ (v2 = true) ∨ (v5 = true) ∨ ¬ (v16 = true) := p0136.1
  have c66 : (v2 = true) ∨ ¬ (v5 = true) ∨ (v16 = true) := p0136.2.1
  have c67 : ¬ (v2 = true) ∨ (v5 = true) ∨ ¬ (v37 = true) := p0136.2.2.1
  have c68 : (v2 = true) ∨ ¬ (v5 = true) ∨ (v37 = true) := p0136.2.2.2.1
  have c69 : ¬ (v2 = true) ∨ (v16 = true) ∨ ¬ (v37 = true) := p0136.2.2.2.2.1
  have c70 : (v2 = true) ∨ ¬ (v16 = true) ∨ (v37 = true) := p0136.2.2.2.2.2.1
  have c71 : ¬ (v5 = true) ∨ (v16 = true) ∨ ¬ (v37 = true) := p0136.2.2.2.2.2.2.1
  have c72 : (v5 = true) ∨ ¬ (v16 = true) ∨ (v37 = true) := p0136.2.2.2.2.2.2.2
  have c73 : ¬ (v2 = true) ∨ (v6 = true) ∨ ¬ (v17 = true) := p0137.1
  have c75 : ¬ (v2 = true) ∨ (v6 = true) ∨ ¬ (v38 = true) := p0137.2.2.1
  have c76 : (v2 = true) ∨ ¬ (v6 = true) ∨ (v38 = true) := p0137.2.2.2.1
  have c77 : ¬ (v2 = true) ∨ (v17 = true) ∨ ¬ (v38 = true) := p0137.2.2.2.2.1
  have c78 : (v2 = true) ∨ ¬ (v17 = true) ∨ (v38 = true) := p0137.2.2.2.2.2.1
  have c79 : ¬ (v6 = true) ∨ (v17 = true) ∨ ¬ (v38 = true) := p0137.2.2.2.2.2.2.1
  have c80 : (v6 = true) ∨ ¬ (v17 = true) ∨ (v38 = true) := p0137.2.2.2.2.2.2.2
  have c81 : ¬ (v2 = true) ∨ (v7 = true) ∨ ¬ (v18 = true) := p0138.1
  have c83 : ¬ (v2 = true) ∨ (v7 = true) ∨ ¬ (v39 = true) := p0138.2.2.1
  have c84 : (v2 = true) ∨ ¬ (v7 = true) ∨ (v39 = true) := p0138.2.2.2.1
  have c85 : ¬ (v2 = true) ∨ (v18 = true) ∨ ¬ (v39 = true) := p0138.2.2.2.2.1
  have c86 : (v2 = true) ∨ ¬ (v18 = true) ∨ (v39 = true) := p0138.2.2.2.2.2.1
  have c87 : ¬ (v7 = true) ∨ (v18 = true) ∨ ¬ (v39 = true) := p0138.2.2.2.2.2.2.1
  have c89 : ¬ (v3 = true) ∨ (v4 = true) ∨ ¬ (v19 = true) := p0145.1
  have c90 : (v3 = true) ∨ ¬ (v4 = true) ∨ (v19 = true) := p0145.2.1
  have c91 : ¬ (v3 = true) ∨ (v4 = true) ∨ ¬ (v40 = true) := p0145.2.2.1
  have c92 : (v3 = true) ∨ ¬ (v4 = true) ∨ (v40 = true) := p0145.2.2.2.1
  have c93 : ¬ (v3 = true) ∨ (v19 = true) ∨ ¬ (v40 = true) := p0145.2.2.2.2.1
  have c94 : (v3 = true) ∨ ¬ (v19 = true) ∨ (v40 = true) := p0145.2.2.2.2.2.1
  have c95 : ¬ (v4 = true) ∨ (v19 = true) ∨ ¬ (v40 = true) := p0145.2.2.2.2.2.2.1
  have c96 : (v4 = true) ∨ ¬ (v19 = true) ∨ (v40 = true) := p0145.2.2.2.2.2.2.2
  have c99 : ¬ (v3 = true) ∨ (v5 = true) ∨ ¬ (v41 = true) := p0146.2.2.1
  have c100 : (v3 = true) ∨ ¬ (v5 = true) ∨ (v41 = true) := p0146.2.2.2.1
  have c101 : ¬ (v3 = true) ∨ (v20 = true) ∨ ¬ (v41 = true) := p0146.2.2.2.2.1
  have c102 : (v3 = true) ∨ ¬ (v20 = true) ∨ (v41 = true) := p0146.2.2.2.2.2.1
  have c103 : ¬ (v5 = true) ∨ (v20 = true) ∨ ¬ (v41 = true) := p0146.2.2.2.2.2.2.1
  have c104 : (v5 = true) ∨ ¬ (v20 = true) ∨ (v41 = true) := p0146.2.2.2.2.2.2.2
  have c106 : (v3 = true) ∨ ¬ (v6 = true) ∨ (v21 = true) := p0147.2.1
  have c107 : ¬ (v3 = true) ∨ (v6 = true) ∨ ¬ (v42 = true) := p0147.2.2.1
  have c108 : (v3 = true) ∨ ¬ (v6 = true) ∨ (v42 = true) := p0147.2.2.2.1
  have c109 : ¬ (v3 = true) ∨ (v21 = true) ∨ ¬ (v42 = true) := p0147.2.2.2.2.1
  have c110 : (v3 = true) ∨ ¬ (v21 = true) ∨ (v42 = true) := p0147.2.2.2.2.2.1
  have c111 : ¬ (v6 = true) ∨ (v21 = true) ∨ ¬ (v42 = true) := p0147.2.2.2.2.2.2.1
  have c112 : (v6 = true) ∨ ¬ (v21 = true) ∨ (v42 = true) := p0147.2.2.2.2.2.2.2
  have c114 : (v3 = true) ∨ ¬ (v7 = true) ∨ (v22 = true) := p0148.2.1
  have c115 : ¬ (v3 = true) ∨ (v7 = true) ∨ ¬ (v43 = true) := p0148.2.2.1
  have c116 : (v3 = true) ∨ ¬ (v7 = true) ∨ (v43 = true) := p0148.2.2.2.1
  have c117 : ¬ (v3 = true) ∨ (v22 = true) ∨ ¬ (v43 = true) := p0148.2.2.2.2.1
  have c118 : (v3 = true) ∨ ¬ (v22 = true) ∨ (v43 = true) := p0148.2.2.2.2.2.1
  have c119 : ¬ (v7 = true) ∨ (v22 = true) ∨ ¬ (v43 = true) := p0148.2.2.2.2.2.2.1
  have c122 : (v4 = true) ∨ ¬ (v5 = true) ∨ (v23 = true) := p0156.2.1
  have c123 : ¬ (v4 = true) ∨ (v5 = true) ∨ ¬ (v44 = true) := p0156.2.2.1
  have c124 : (v4 = true) ∨ ¬ (v5 = true) ∨ (v44 = true) := p0156.2.2.2.1
  have c125 : ¬ (v4 = true) ∨ (v23 = true) ∨ ¬ (v44 = true) := p0156.2.2.2.2.1
  have c126 : (v4 = true) ∨ ¬ (v23 = true) ∨ (v44 = true) := p0156.2.2.2.2.2.1
  have c127 : ¬ (v5 = true) ∨ (v23 = true) ∨ ¬ (v44 = true) := p0156.2.2.2.2.2.2.1
  have c128 : (v5 = true) ∨ ¬ (v23 = true) ∨ (v44 = true) := p0156.2.2.2.2.2.2.2
  have c129 : ¬ (v4 = true) ∨ (v6 = true) ∨ ¬ (v24 = true) := p0157.1
  have c131 : ¬ (v4 = true) ∨ (v6 = true) ∨ ¬ (v45 = true) := p0157.2.2.1
  have c132 : (v4 = true) ∨ ¬ (v6 = true) ∨ (v45 = true) := p0157.2.2.2.1
  have c133 : ¬ (v4 = true) ∨ (v24 = true) ∨ ¬ (v45 = true) := p0157.2.2.2.2.1
  have c134 : (v4 = true) ∨ ¬ (v24 = true) ∨ (v45 = true) := p0157.2.2.2.2.2.1
  have c136 : (v6 = true) ∨ ¬ (v24 = true) ∨ (v45 = true) := p0157.2.2.2.2.2.2.2
  have c137 : ¬ (v4 = true) ∨ (v7 = true) ∨ ¬ (v25 = true) := p0158.1
  have c138 : (v4 = true) ∨ ¬ (v7 = true) ∨ (v25 = true) := p0158.2.1
  have c139 : ¬ (v4 = true) ∨ (v7 = true) ∨ ¬ (v46 = true) := p0158.2.2.1
  have c140 : (v4 = true) ∨ ¬ (v7 = true) ∨ (v46 = true) := p0158.2.2.2.1
  have c141 : ¬ (v4 = true) ∨ (v25 = true) ∨ ¬ (v46 = true) := p0158.2.2.2.2.1
  have c142 : (v4 = true) ∨ ¬ (v25 = true) ∨ (v46 = true) := p0158.2.2.2.2.2.1
  have c146 : (v5 = true) ∨ ¬ (v6 = true) ∨ (v26 = true) := p0167.2.1
  have c147 : ¬ (v5 = true) ∨ (v6 = true) ∨ ¬ (v47 = true) := p0167.2.2.1
  have c148 : (v5 = true) ∨ ¬ (v6 = true) ∨ (v47 = true) := p0167.2.2.2.1
  have c149 : ¬ (v5 = true) ∨ (v26 = true) ∨ ¬ (v47 = true) := p0167.2.2.2.2.1
  have c150 : (v5 = true) ∨ ¬ (v26 = true) ∨ (v47 = true) := p0167.2.2.2.2.2.1
  have c151 : ¬ (v6 = true) ∨ (v26 = true) ∨ ¬ (v47 = true) := p0167.2.2.2.2.2.2.1
  have c154 : (v5 = true) ∨ ¬ (v7 = true) ∨ (v27 = true) := p0168.2.1
  have c155 : ¬ (v5 = true) ∨ (v7 = true) ∨ ¬ (v48 = true) := p0168.2.2.1
  have c156 : (v5 = true) ∨ ¬ (v7 = true) ∨ (v48 = true) := p0168.2.2.2.1
  have c157 : ¬ (v5 = true) ∨ (v27 = true) ∨ ¬ (v48 = true) := p0168.2.2.2.2.1
  have c158 : (v5 = true) ∨ ¬ (v27 = true) ∨ (v48 = true) := p0168.2.2.2.2.2.1
  have c160 : (v7 = true) ∨ ¬ (v27 = true) ∨ (v48 = true) := p0168.2.2.2.2.2.2.2
  have c161 : ¬ (v6 = true) ∨ (v7 = true) ∨ ¬ (v28 = true) := p0178.1
  have c165 : ¬ (v6 = true) ∨ (v28 = true) ∨ ¬ (v49 = true) := p0178.2.2.2.2.1
  have c166 : (v6 = true) ∨ ¬ (v28 = true) ∨ (v49 = true) := p0178.2.2.2.2.2.1
  have c167 : ¬ (v7 = true) ∨ (v28 = true) ∨ ¬ (v49 = true) := p0178.2.2.2.2.2.2.1
  have c169 : ¬ (v8 = true) ∨ (v9 = true) ∨ ¬ (v14 = true) := p0234.1
  have c170 : (v8 = true) ∨ ¬ (v9 = true) ∨ (v14 = true) := p0234.2.1
  have c171 : ¬ (v8 = true) ∨ (v9 = true) ∨ ¬ (v50 = true) := p0234.2.2.1
  have c172 : (v8 = true) ∨ ¬ (v9 = true) ∨ (v50 = true) := p0234.2.2.2.1
  have c173 : ¬ (v8 = true) ∨ (v14 = true) ∨ ¬ (v50 = true) := p0234.2.2.2.2.1
  have c174 : (v8 = true) ∨ ¬ (v14 = true) ∨ (v50 = true) := p0234.2.2.2.2.2.1
  have c175 : ¬ (v9 = true) ∨ (v14 = true) ∨ ¬ (v50 = true) := p0234.2.2.2.2.2.2.1
  have c176 : (v9 = true) ∨ ¬ (v14 = true) ∨ (v50 = true) := p0234.2.2.2.2.2.2.2
  have c179 : ¬ (v8 = true) ∨ (v10 = true) ∨ ¬ (v51 = true) := p0235.2.2.1
  have c180 : (v8 = true) ∨ ¬ (v10 = true) ∨ (v51 = true) := p0235.2.2.2.1
  have c181 : ¬ (v8 = true) ∨ (v15 = true) ∨ ¬ (v51 = true) := p0235.2.2.2.2.1
  have c182 : (v8 = true) ∨ ¬ (v15 = true) ∨ (v51 = true) := p0235.2.2.2.2.2.1
  have c183 : ¬ (v10 = true) ∨ (v15 = true) ∨ ¬ (v51 = true) := p0235.2.2.2.2.2.2.1
  have c184 : (v10 = true) ∨ ¬ (v15 = true) ∨ (v51 = true) := p0235.2.2.2.2.2.2.2
  have c185 : ¬ (v8 = true) ∨ (v11 = true) ∨ ¬ (v16 = true) := p0236.1
  have c187 : ¬ (v8 = true) ∨ (v11 = true) ∨ ¬ (v52 = true) := p0236.2.2.1
  have c188 : (v8 = true) ∨ ¬ (v11 = true) ∨ (v52 = true) := p0236.2.2.2.1
  have c189 : ¬ (v8 = true) ∨ (v16 = true) ∨ ¬ (v52 = true) := p0236.2.2.2.2.1
  have c190 : (v8 = true) ∨ ¬ (v16 = true) ∨ (v52 = true) := p0236.2.2.2.2.2.1
  have c191 : ¬ (v11 = true) ∨ (v16 = true) ∨ ¬ (v52 = true) := p0236.2.2.2.2.2.2.1
  have c192 : (v11 = true) ∨ ¬ (v16 = true) ∨ (v52 = true) := p0236.2.2.2.2.2.2.2
  have c193 : ¬ (v8 = true) ∨ (v12 = true) ∨ ¬ (v17 = true) := p0237.1
  have c194 : (v8 = true) ∨ ¬ (v12 = true) ∨ (v17 = true) := p0237.2.1
  have c195 : ¬ (v8 = true) ∨ (v12 = true) ∨ ¬ (v53 = true) := p0237.2.2.1
  have c196 : (v8 = true) ∨ ¬ (v12 = true) ∨ (v53 = true) := p0237.2.2.2.1
  have c197 : ¬ (v8 = true) ∨ (v17 = true) ∨ ¬ (v53 = true) := p0237.2.2.2.2.1
  have c198 : (v8 = true) ∨ ¬ (v17 = true) ∨ (v53 = true) := p0237.2.2.2.2.2.1
  have c200 : (v12 = true) ∨ ¬ (v17 = true) ∨ (v53 = true) := p0237.2.2.2.2.2.2.2
  have c201 : ¬ (v8 = true) ∨ (v13 = true) ∨ ¬ (v18 = true) := p0238.1
  have c203 : ¬ (v8 = true) ∨ (v13 = true) ∨ ¬ (v54 = true) := p0238.2.2.1
  have c204 : (v8 = true) ∨ ¬ (v13 = true) ∨ (v54 = true) := p0238.2.2.2.1
  have c205 : ¬ (v8 = true) ∨ (v18 = true) ∨ ¬ (v54 = true) := p0238.2.2.2.2.1
  have c206 : (v8 = true) ∨ ¬ (v18 = true) ∨ (v54 = true) := p0238.2.2.2.2.2.1
  have c207 : ¬ (v13 = true) ∨ (v18 = true) ∨ ¬ (v54 = true) := p0238.2.2.2.2.2.2.1
  have c209 : ¬ (v9 = true) ∨ (v10 = true) ∨ ¬ (v19 = true) := p0245.1
  have c210 : (v9 = true) ∨ ¬ (v10 = true) ∨ (v19 = true) := p0245.2.1
  have c211 : ¬ (v9 = true) ∨ (v10 = true) ∨ ¬ (v55 = true) := p0245.2.2.1
  have c212 : (v9 = true) ∨ ¬ (v10 = true) ∨ (v55 = true) := p0245.2.2.2.1
  have c213 : ¬ (v9 = true) ∨ (v19 = true) ∨ ¬ (v55 = true) := p0245.2.2.2.2.1
  have c214 : (v9 = true) ∨ ¬ (v19 = true) ∨ (v55 = true) := p0245.2.2.2.2.2.1
  have c215 : ¬ (v10 = true) ∨ (v19 = true) ∨ ¬ (v55 = true) := p0245.2.2.2.2.2.2.1
  have c216 : (v10 = true) ∨ ¬ (v19 = true) ∨ (v55 = true) := p0245.2.2.2.2.2.2.2
  have c217 : ¬ (v9 = true) ∨ (v11 = true) ∨ ¬ (v20 = true) := p0246.1
  have c219 : ¬ (v9 = true) ∨ (v11 = true) ∨ ¬ (v56 = true) := p0246.2.2.1
  have c220 : (v9 = true) ∨ ¬ (v11 = true) ∨ (v56 = true) := p0246.2.2.2.1
  have c221 : ¬ (v9 = true) ∨ (v20 = true) ∨ ¬ (v56 = true) := p0246.2.2.2.2.1
  have c222 : (v9 = true) ∨ ¬ (v20 = true) ∨ (v56 = true) := p0246.2.2.2.2.2.1
  have c223 : ¬ (v11 = true) ∨ (v20 = true) ∨ ¬ (v56 = true) := p0246.2.2.2.2.2.2.1
  have c224 : (v11 = true) ∨ ¬ (v20 = true) ∨ (v56 = true) := p0246.2.2.2.2.2.2.2
  have c225 : ¬ (v9 = true) ∨ (v12 = true) ∨ ¬ (v21 = true) := p0247.1
  have c226 : (v9 = true) ∨ ¬ (v12 = true) ∨ (v21 = true) := p0247.2.1
  have c227 : ¬ (v9 = true) ∨ (v12 = true) ∨ ¬ (v57 = true) := p0247.2.2.1
  have c228 : (v9 = true) ∨ ¬ (v12 = true) ∨ (v57 = true) := p0247.2.2.2.1
  have c229 : ¬ (v9 = true) ∨ (v21 = true) ∨ ¬ (v57 = true) := p0247.2.2.2.2.1
  have c230 : (v9 = true) ∨ ¬ (v21 = true) ∨ (v57 = true) := p0247.2.2.2.2.2.1
  have c233 : ¬ (v9 = true) ∨ (v13 = true) ∨ ¬ (v22 = true) := p0248.1
  have c234 : (v9 = true) ∨ ¬ (v13 = true) ∨ (v22 = true) := p0248.2.1
  have c235 : ¬ (v9 = true) ∨ (v13 = true) ∨ ¬ (v58 = true) := p0248.2.2.1
  have c236 : (v9 = true) ∨ ¬ (v13 = true) ∨ (v58 = true) := p0248.2.2.2.1
  have c237 : ¬ (v9 = true) ∨ (v22 = true) ∨ ¬ (v58 = true) := p0248.2.2.2.2.1
  have c238 : (v9 = true) ∨ ¬ (v22 = true) ∨ (v58 = true) := p0248.2.2.2.2.2.1
  have c243 : ¬ (v10 = true) ∨ (v11 = true) ∨ ¬ (v59 = true) := p0256.2.2.1
  have c244 : (v10 = true) ∨ ¬ (v11 = true) ∨ (v59 = true) := p0256.2.2.2.1
  have c245 : ¬ (v10 = true) ∨ (v23 = true) ∨ ¬ (v59 = true) := p0256.2.2.2.2.1
  have c246 : (v10 = true) ∨ ¬ (v23 = true) ∨ (v59 = true) := p0256.2.2.2.2.2.1
  have c247 : ¬ (v11 = true) ∨ (v23 = true) ∨ ¬ (v59 = true) := p0256.2.2.2.2.2.2.1
  have c248 : (v11 = true) ∨ ¬ (v23 = true) ∨ (v59 = true) := p0256.2.2.2.2.2.2.2
  have c250 : (v10 = true) ∨ ¬ (v12 = true) ∨ (v24 = true) := p0257.2.1
  have c251 : ¬ (v10 = true) ∨ (v12 = true) ∨ ¬ (v60 = true) := p0257.2.2.1
  have c252 : (v10 = true) ∨ ¬ (v12 = true) ∨ (v60 = true) := p0257.2.2.2.1
  have c253 : ¬ (v10 = true) ∨ (v24 = true) ∨ ¬ (v60 = true) := p0257.2.2.2.2.1
  have c254 : (v10 = true) ∨ ¬ (v24 = true) ∨ (v60 = true) := p0257.2.2.2.2.2.1
  have c255 : ¬ (v12 = true) ∨ (v24 = true) ∨ ¬ (v60 = true) := p0257.2.2.2.2.2.2.1
  have c257 : ¬ (v10 = true) ∨ (v13 = true) ∨ ¬ (v25 = true) := p0258.1
  have c259 : ¬ (v10 = true) ∨ (v13 = true) ∨ ¬ (v61 = true) := p0258.2.2.1
  have c260 : (v10 = true) ∨ ¬ (v13 = true) ∨ (v61 = true) := p0258.2.2.2.1
  have c261 : ¬ (v10 = true) ∨ (v25 = true) ∨ ¬ (v61 = true) := p0258.2.2.2.2.1
  have c262 : (v10 = true) ∨ ¬ (v25 = true) ∨ (v61 = true) := p0258.2.2.2.2.2.1
  have c263 : ¬ (v13 = true) ∨ (v25 = true) ∨ ¬ (v61 = true) := p0258.2.2.2.2.2.2.1
  have c267 : ¬ (v11 = true) ∨ (v12 = true) ∨ ¬ (v62 = true) := p0267.2.2.1
  have c268 : (v11 = true) ∨ ¬ (v12 = true) ∨ (v62 = true) := p0267.2.2.2.1
  have c269 : ¬ (v11 = true) ∨ (v26 = true) ∨ ¬ (v62 = true) := p0267.2.2.2.2.1
  have c270 : (v11 = true) ∨ ¬ (v26 = true) ∨ (v62 = true) := p0267.2.2.2.2.2.1
  have c275 : ¬ (v11 = true) ∨ (v13 = true) ∨ ¬ (v63 = true) := p0268.2.2.1
  have c276 : (v11 = true) ∨ ¬ (v13 = true) ∨ (v63 = true) := p0268.2.2.2.1
  have c277 : ¬ (v11 = true) ∨ (v27 = true) ∨ ¬ (v63 = true) := p0268.2.2.2.2.1
  have c278 : (v11 = true) ∨ ¬ (v27 = true) ∨ (v63 = true) := p0268.2.2.2.2.2.1
  have c279 : ¬ (v13 = true) ∨ (v27 = true) ∨ ¬ (v63 = true) := p0268.2.2.2.2.2.2.1
  have c283 : ¬ (v12 = true) ∨ (v13 = true) ∨ ¬ (v64 = true) := p0278.2.2.1
  have c284 : (v12 = true) ∨ ¬ (v13 = true) ∨ (v64 = true) := p0278.2.2.2.1
  have c285 : ¬ (v12 = true) ∨ (v28 = true) ∨ ¬ (v64 = true) := p0278.2.2.2.2.1
  have c286 : (v12 = true) ∨ ¬ (v28 = true) ∨ (v64 = true) := p0278.2.2.2.2.2.1
  have c287 : ¬ (v13 = true) ∨ (v28 = true) ∨ ¬ (v64 = true) := p0278.2.2.2.2.2.2.1
  have c291 : ¬ (v14 = true) ∨ (v15 = true) ∨ ¬ (v65 = true) := p0345.2.2.1
  have c292 : (v14 = true) ∨ ¬ (v15 = true) ∨ (v65 = true) := p0345.2.2.2.1
  have c293 : ¬ (v14 = true) ∨ (v19 = true) ∨ ¬ (v65 = true) := p0345.2.2.2.2.1
  have c294 : (v14 = true) ∨ ¬ (v19 = true) ∨ (v65 = true) := p0345.2.2.2.2.2.1
  have c295 : ¬ (v15 = true) ∨ (v19 = true) ∨ ¬ (v65 = true) := p0345.2.2.2.2.2.2.1
  have c296 : (v15 = true) ∨ ¬ (v19 = true) ∨ (v65 = true) := p0345.2.2.2.2.2.2.2
  have c297 : ¬ (v14 = true) ∨ (v16 = true) ∨ ¬ (v20 = true) := p0346.1
  have c298 : (v14 = true) ∨ ¬ (v16 = true) ∨ (v20 = true) := p0346.2.1
  have c299 : ¬ (v14 = true) ∨ (v16 = true) ∨ ¬ (v66 = true) := p0346.2.2.1
  have c300 : (v14 = true) ∨ ¬ (v16 = true) ∨ (v66 = true) := p0346.2.2.2.1
  have c301 : ¬ (v14 = true) ∨ (v20 = true) ∨ ¬ (v66 = true) := p0346.2.2.2.2.1
  have c302 : (v14 = true) ∨ ¬ (v20 = true) ∨ (v66 = true) := p0346.2.2.2.2.2.1
  have c303 : ¬ (v16 = true) ∨ (v20 = true) ∨ ¬ (v66 = true) := p0346.2.2.2.2.2.2.1
  have c307 : ¬ (v14 = true) ∨ (v17 = true) ∨ ¬ (v67 = true) := p0347.2.2.1
  have c308 : (v14 = true) ∨ ¬ (v17 = true) ∨ (v67 = true) := p0347.2.2.2.1
  have c309 : ¬ (v14 = true) ∨ (v21 = true) ∨ ¬ (v67 = true) := p0347.2.2.2.2.1
  have c310 : (v14 = true) ∨ ¬ (v21 = true) ∨ (v67 = true) := p0347.2.2.2.2.2.1
  have c315 : ¬ (v14 = true) ∨ (v18 = true) ∨ ¬ (v68 = true) := p0348.2.2.1
  have c316 : (v14 = true) ∨ ¬ (v18 = true) ∨ (v68 = true) := p0348.2.2.2.1
  have c317 : ¬ (v14 = true) ∨ (v22 = true) ∨ ¬ (v68 = true) := p0348.2.2.2.2.1
  have c318 : (v14 = true) ∨ ¬ (v22 = true) ∨ (v68 = true) := p0348.2.2.2.2.2.1
  have c320 : (v18 = true) ∨ ¬ (v22 = true) ∨ (v68 = true) := p0348.2.2.2.2.2.2.2
  have c323 : ¬ (v15 = true) ∨ (v16 = true) ∨ ¬ (v69 = true) := p0356.2.2.1
  have c324 : (v15 = true) ∨ ¬ (v16 = true) ∨ (v69 = true) := p0356.2.2.2.1
  have c325 : ¬ (v15 = true) ∨ (v23 = true) ∨ ¬ (v69 = true) := p0356.2.2.2.2.1
  have c326 : (v15 = true) ∨ ¬ (v23 = true) ∨ (v69 = true) := p0356.2.2.2.2.2.1
  have c327 : ¬ (v16 = true) ∨ (v23 = true) ∨ ¬ (v69 = true) := p0356.2.2.2.2.2.2.1
  have c328 : (v16 = true) ∨ ¬ (v23 = true) ∨ (v69 = true) := p0356.2.2.2.2.2.2.2
  have c329 : ¬ (v15 = true) ∨ (v17 = true) ∨ ¬ (v24 = true) := p0357.1
  have c330 : (v15 = true) ∨ ¬ (v17 = true) ∨ (v24 = true) := p0357.2.1
  have c331 : ¬ (v15 = true) ∨ (v17 = true) ∨ ¬ (v70 = true) := p0357.2.2.1
  have c332 : (v15 = true) ∨ ¬ (v17 = true) ∨ (v70 = true) := p0357.2.2.2.1
  have c333 : ¬ (v15 = true) ∨ (v24 = true) ∨ ¬ (v70 = true) := p0357.2.2.2.2.1
  have c334 : (v15 = true) ∨ ¬ (v24 = true) ∨ (v70 = true) := p0357.2.2.2.2.2.1
  have c335 : ¬ (v17 = true) ∨ (v24 = true) ∨ ¬ (v70 = true) := p0357.2.2.2.2.2.2.1
  have c337 : ¬ (v15 = true) ∨ (v18 = true) ∨ ¬ (v25 = true) := p0358.1
  have c338 : (v15 = true) ∨ ¬ (v18 = true) ∨ (v25 = true) := p0358.2.1
  have c339 : ¬ (v15 = true) ∨ (v18 = true) ∨ ¬ (v71 = true) := p0358.2.2.1
  have c340 : (v15 = true) ∨ ¬ (v18 = true) ∨ (v71 = true) := p0358.2.2.2.1
  have c341 : ¬ (v15 = true) ∨ (v25 = true) ∨ ¬ (v71 = true) := p0358.2.2.2.2.1
  have c342 : (v15 = true) ∨ ¬ (v25 = true) ∨ (v71 = true) := p0358.2.2.2.2.2.1
  have c343 : ¬ (v18 = true) ∨ (v25 = true) ∨ ¬ (v71 = true) := p0358.2.2.2.2.2.2.1
  have c344 : (v18 = true) ∨ ¬ (v25 = true) ∨ (v71 = true) := p0358.2.2.2.2.2.2.2
  have c347 : ¬ (v16 = true) ∨ (v17 = true) ∨ ¬ (v72 = true) := p0367.2.2.1
  have c348 : (v16 = true) ∨ ¬ (v17 = true) ∨ (v72 = true) := p0367.2.2.2.1
  have c349 : ¬ (v16 = true) ∨ (v26 = true) ∨ ¬ (v72 = true) := p0367.2.2.2.2.1
  have c350 : (v16 = true) ∨ ¬ (v26 = true) ∨ (v72 = true) := p0367.2.2.2.2.2.1
  have c352 : (v17 = true) ∨ ¬ (v26 = true) ∨ (v72 = true) := p0367.2.2.2.2.2.2.2
  have c355 : ¬ (v16 = true) ∨ (v18 = true) ∨ ¬ (v73 = true) := p0368.2.2.1
  have c356 : (v16 = true) ∨ ¬ (v18 = true) ∨ (v73 = true) := p0368.2.2.2.1
  have c357 : ¬ (v16 = true) ∨ (v27 = true) ∨ ¬ (v73 = true) := p0368.2.2.2.2.1
  have c358 : (v16 = true) ∨ ¬ (v27 = true) ∨ (v73 = true) := p0368.2.2.2.2.2.1
  have c361 : ¬ (v17 = true) ∨ (v18 = true) ∨ ¬ (v28 = true) := p0378.1
  have c362 : (v17 = true) ∨ ¬ (v18 = true) ∨ (v28 = true) := p0378.2.1
  have c363 : ¬ (v17 = true) ∨ (v18 = true) ∨ ¬ (v74 = true) := p0378.2.2.1
  have c365 : ¬ (v17 = true) ∨ (v28 = true) ∨ ¬ (v74 = true) := p0378.2.2.2.2.1
  have c366 : (v17 = true) ∨ ¬ (v28 = true) ∨ (v74 = true) := p0378.2.2.2.2.2.1
  have c367 : ¬ (v18 = true) ∨ (v28 = true) ∨ ¬ (v74 = true) := p0378.2.2.2.2.2.2.1
  have c371 : ¬ (v19 = true) ∨ (v20 = true) ∨ ¬ (v75 = true) := p0456.2.2.1
  have c372 : (v19 = true) ∨ ¬ (v20 = true) ∨ (v75 = true) := p0456.2.2.2.1
  have c373 : ¬ (v19 = true) ∨ (v23 = true) ∨ ¬ (v75 = true) := p0456.2.2.2.2.1
  have c374 : (v19 = true) ∨ ¬ (v23 = true) ∨ (v75 = true) := p0456.2.2.2.2.2.1
  have c375 : ¬ (v20 = true) ∨ (v23 = true) ∨ ¬ (v75 = true) := p0456.2.2.2.2.2.2.1
  have c376 : (v20 = true) ∨ ¬ (v23 = true) ∨ (v75 = true) := p0456.2.2.2.2.2.2.2
  have c379 : ¬ (v19 = true) ∨ (v21 = true) ∨ ¬ (v76 = true) := p0457.2.2.1
  have c380 : (v19 = true) ∨ ¬ (v21 = true) ∨ (v76 = true) := p0457.2.2.2.1
  have c381 : ¬ (v19 = true) ∨ (v24 = true) ∨ ¬ (v76 = true) := p0457.2.2.2.2.1
  have c382 : (v19 = true) ∨ ¬ (v24 = true) ∨ (v76 = true) := p0457.2.2.2.2.2.1
  have c383 : ¬ (v21 = true) ∨ (v24 = true) ∨ ¬ (v76 = true) := p0457.2.2.2.2.2.2.1
  have c384 : (v21 = true) ∨ ¬ (v24 = true) ∨ (v76 = true) := p0457.2.2.2.2.2.2.2
  have c385 : ¬ (v19 = true) ∨ (v22 = true) ∨ ¬ (v25 = true) := p0458.1
  have c387 : ¬ (v19 = true) ∨ (v22 = true) ∨ ¬ (v77 = true) := p0458.2.2.1
  have c388 : (v19 = true) ∨ ¬ (v22 = true) ∨ (v77 = true) := p0458.2.2.2.1
  have c389 : ¬ (v19 = true) ∨ (v25 = true) ∨ ¬ (v77 = true) := p0458.2.2.2.2.1
  have c390 : (v19 = true) ∨ ¬ (v25 = true) ∨ (v77 = true) := p0458.2.2.2.2.2.1
  have c391 : ¬ (v22 = true) ∨ (v25 = true) ∨ ¬ (v77 = true) := p0458.2.2.2.2.2.2.1
  have c392 : (v22 = true) ∨ ¬ (v25 = true) ∨ (v77 = true) := p0458.2.2.2.2.2.2.2
  have c395 : ¬ (v20 = true) ∨ (v21 = true) ∨ ¬ (v78 = true) := p0467.2.2.1
  have c396 : (v20 = true) ∨ ¬ (v21 = true) ∨ (v78 = true) := p0467.2.2.2.1
  have c397 : ¬ (v20 = true) ∨ (v26 = true) ∨ ¬ (v78 = true) := p0467.2.2.2.2.1
  have c398 : (v20 = true) ∨ ¬ (v26 = true) ∨ (v78 = true) := p0467.2.2.2.2.2.1
  have c402 : (v20 = true) ∨ ¬ (v22 = true) ∨ (v27 = true) := p0468.2.1
  have c403 : ¬ (v20 = true) ∨ (v22 = true) ∨ ¬ (v79 = true) := p0468.2.2.1
  have c404 : (v20 = true) ∨ ¬ (v22 = true) ∨ (v79 = true) := p0468.2.2.2.1
  have c405 : ¬ (v20 = true) ∨ (v27 = true) ∨ ¬ (v79 = true) := p0468.2.2.2.2.1
  have c406 : (v20 = true) ∨ ¬ (v27 = true) ∨ (v79 = true) := p0468.2.2.2.2.2.1
  have c407 : ¬ (v22 = true) ∨ (v27 = true) ∨ ¬ (v79 = true) := p0468.2.2.2.2.2.2.1
  have c409 : ¬ (v21 = true) ∨ (v22 = true) ∨ ¬ (v28 = true) := p0478.1
  have c411 : ¬ (v21 = true) ∨ (v22 = true) ∨ ¬ (v80 = true) := p0478.2.2.1
  have c412 : (v21 = true) ∨ ¬ (v22 = true) ∨ (v80 = true) := p0478.2.2.2.1
  have c413 : ¬ (v21 = true) ∨ (v28 = true) ∨ ¬ (v80 = true) := p0478.2.2.2.2.1
  have c414 : (v21 = true) ∨ ¬ (v28 = true) ∨ (v80 = true) := p0478.2.2.2.2.2.1
  have c415 : ¬ (v22 = true) ∨ (v28 = true) ∨ ¬ (v80 = true) := p0478.2.2.2.2.2.2.1
  have c416 : (v22 = true) ∨ ¬ (v28 = true) ∨ (v80 = true) := p0478.2.2.2.2.2.2.2
  have c417 : ¬ (v23 = true) ∨ (v24 = true) ∨ ¬ (v26 = true) := p0567.1
  have c419 : ¬ (v23 = true) ∨ (v24 = true) ∨ ¬ (v81 = true) := p0567.2.2.1
  have c420 : (v23 = true) ∨ ¬ (v24 = true) ∨ (v81 = true) := p0567.2.2.2.1
  have c421 : ¬ (v23 = true) ∨ (v26 = true) ∨ ¬ (v81 = true) := p0567.2.2.2.2.1
  have c422 : (v23 = true) ∨ ¬ (v26 = true) ∨ (v81 = true) := p0567.2.2.2.2.2.1
  have c423 : ¬ (v24 = true) ∨ (v26 = true) ∨ ¬ (v81 = true) := p0567.2.2.2.2.2.2.1
  have c424 : (v24 = true) ∨ ¬ (v26 = true) ∨ (v81 = true) := p0567.2.2.2.2.2.2.2
  have c426 : (v23 = true) ∨ ¬ (v25 = true) ∨ (v27 = true) := p0568.2.1
  have c427 : ¬ (v23 = true) ∨ (v25 = true) ∨ ¬ (v82 = true) := p0568.2.2.1
  have c428 : (v23 = true) ∨ ¬ (v25 = true) ∨ (v82 = true) := p0568.2.2.2.1
  have c429 : ¬ (v23 = true) ∨ (v27 = true) ∨ ¬ (v82 = true) := p0568.2.2.2.2.1
  have c430 : (v23 = true) ∨ ¬ (v27 = true) ∨ (v82 = true) := p0568.2.2.2.2.2.1
  have c432 : (v25 = true) ∨ ¬ (v27 = true) ∨ (v82 = true) := p0568.2.2.2.2.2.2.2
  have c433 : ¬ (v24 = true) ∨ (v25 = true) ∨ ¬ (v28 = true) := p0578.1
  have c435 : ¬ (v24 = true) ∨ (v25 = true) ∨ ¬ (v83 = true) := p0578.2.2.1
  have c436 : (v24 = true) ∨ ¬ (v25 = true) ∨ (v83 = true) := p0578.2.2.2.1
  have c437 : ¬ (v24 = true) ∨ (v28 = true) ∨ ¬ (v83 = true) := p0578.2.2.2.2.1
  have c438 : (v24 = true) ∨ ¬ (v28 = true) ∨ (v83 = true) := p0578.2.2.2.2.2.1
  have c439 : ¬ (v25 = true) ∨ (v28 = true) ∨ ¬ (v83 = true) := p0578.2.2.2.2.2.2.1
  have c443 : ¬ (v26 = true) ∨ (v27 = true) ∨ ¬ (v84 = true) := p0678.2.2.1
  have c444 : (v26 = true) ∨ ¬ (v27 = true) ∨ (v84 = true) := p0678.2.2.2.1
  have c445 : ¬ (v26 = true) ∨ (v28 = true) ∨ ¬ (v84 = true) := p0678.2.2.2.2.1
  have c446 : (v26 = true) ∨ ¬ (v28 = true) ∨ (v84 = true) := p0678.2.2.2.2.2.1
  have c449 : ¬ (v29 = true) ∨ (v30 = true) ∨ ¬ (v35 = true) := p1234.1
  have c450 : (v29 = true) ∨ ¬ (v30 = true) ∨ (v35 = true) := p1234.2.1
  have c451 : ¬ (v29 = true) ∨ (v30 = true) ∨ ¬ (v50 = true) := p1234.2.2.1
  have c452 : (v29 = true) ∨ ¬ (v30 = true) ∨ (v50 = true) := p1234.2.2.2.1
  have c453 : ¬ (v29 = true) ∨ (v35 = true) ∨ ¬ (v50 = true) := p1234.2.2.2.2.1
  have c454 : (v29 = true) ∨ ¬ (v35 = true) ∨ (v50 = true) := p1234.2.2.2.2.2.1
  have c455 : ¬ (v30 = true) ∨ (v35 = true) ∨ ¬ (v50 = true) := p1234.2.2.2.2.2.2.1
  have c456 : (v30 = true) ∨ ¬ (v35 = true) ∨ (v50 = true) := p1234.2.2.2.2.2.2.2
  have c457 : ¬ (v29 = true) ∨ (v31 = true) ∨ ¬ (v36 = true) := p1235.1
  have c458 : (v29 = true) ∨ ¬ (v31 = true) ∨ (v36 = true) := p1235.2.1
  have c459 : ¬ (v29 = true) ∨ (v31 = true) ∨ ¬ (v51 = true) := p1235.2.2.1
  have c460 : (v29 = true) ∨ ¬ (v31 = true) ∨ (v51 = true) := p1235.2.2.2.1
  have c461 : ¬ (v29 = true) ∨ (v36 = true) ∨ ¬ (v51 = true) := p1235.2.2.2.2.1
  have c462 : (v29 = true) ∨ ¬ (v36 = true) ∨ (v51 = true) := p1235.2.2.2.2.2.1
  have c463 : ¬ (v31 = true) ∨ (v36 = true) ∨ ¬ (v51 = true) := p1235.2.2.2.2.2.2.1
  have c464 : (v31 = true) ∨ ¬ (v36 = true) ∨ (v51 = true) := p1235.2.2.2.2.2.2.2
  have c465 : ¬ (v29 = true) ∨ (v32 = true) ∨ ¬ (v37 = true) := p1236.1
  have c466 : (v29 = true) ∨ ¬ (v32 = true) ∨ (v37 = true) := p1236.2.1
  have c467 : ¬ (v29 = true) ∨ (v32 = true) ∨ ¬ (v52 = true) := p1236.2.2.1
  have c468 : (v29 = true) ∨ ¬ (v32 = true) ∨ (v52 = true) := p1236.2.2.2.1
  have c469 : ¬ (v29 = true) ∨ (v37 = true) ∨ ¬ (v52 = true) := p1236.2.2.2.2.1
  have c470 : (v29 = true) ∨ ¬ (v37 = true) ∨ (v52 = true) := p1236.2.2.2.2.2.1
  have c471 : ¬ (v32 = true) ∨ (v37 = true) ∨ ¬ (v52 = true) := p1236.2.2.2.2.2.2.1
  have c472 : (v32 = true) ∨ ¬ (v37 = true) ∨ (v52 = true) := p1236.2.2.2.2.2.2.2
  have c473 : ¬ (v29 = true) ∨ (v33 = true) ∨ ¬ (v38 = true) := p1237.1
  have c474 : (v29 = true) ∨ ¬ (v33 = true) ∨ (v38 = true) := p1237.2.1
  have c475 : ¬ (v29 = true) ∨ (v33 = true) ∨ ¬ (v53 = true) := p1237.2.2.1
  have c476 : (v29 = true) ∨ ¬ (v33 = true) ∨ (v53 = true) := p1237.2.2.2.1
  have c477 : ¬ (v29 = true) ∨ (v38 = true) ∨ ¬ (v53 = true) := p1237.2.2.2.2.1
  have c478 : (v29 = true) ∨ ¬ (v38 = true) ∨ (v53 = true) := p1237.2.2.2.2.2.1
  have c479 : ¬ (v33 = true) ∨ (v38 = true) ∨ ¬ (v53 = true) := p1237.2.2.2.2.2.2.1
  have c480 : (v33 = true) ∨ ¬ (v38 = true) ∨ (v53 = true) := p1237.2.2.2.2.2.2.2
  have c481 : ¬ (v29 = true) ∨ (v34 = true) ∨ ¬ (v39 = true) := p1238.1
  have c482 : (v29 = true) ∨ ¬ (v34 = true) ∨ (v39 = true) := p1238.2.1
  have c483 : ¬ (v29 = true) ∨ (v34 = true) ∨ ¬ (v54 = true) := p1238.2.2.1
  have c484 : (v29 = true) ∨ ¬ (v34 = true) ∨ (v54 = true) := p1238.2.2.2.1
  have c485 : ¬ (v29 = true) ∨ (v39 = true) ∨ ¬ (v54 = true) := p1238.2.2.2.2.1
  have c486 : (v29 = true) ∨ ¬ (v39 = true) ∨ (v54 = true) := p1238.2.2.2.2.2.1
  have c488 : (v34 = true) ∨ ¬ (v39 = true) ∨ (v54 = true) := p1238.2.2.2.2.2.2.2
  have c489 : ¬ (v30 = true) ∨ (v31 = true) ∨ ¬ (v40 = true) := p1245.1
  have c490 : (v30 = true) ∨ ¬ (v31 = true) ∨ (v40 = true) := p1245.2.1
  have c491 : ¬ (v30 = true) ∨ (v31 = true) ∨ ¬ (v55 = true) := p1245.2.2.1
  have c492 : (v30 = true) ∨ ¬ (v31 = true) ∨ (v55 = true) := p1245.2.2.2.1
  have c493 : ¬ (v30 = true) ∨ (v40 = true) ∨ ¬ (v55 = true) := p1245.2.2.2.2.1
  have c494 : (v30 = true) ∨ ¬ (v40 = true) ∨ (v55 = true) := p1245.2.2.2.2.2.1
  have c495 : ¬ (v31 = true) ∨ (v40 = true) ∨ ¬ (v55 = true) := p1245.2.2.2.2.2.2.1
  have c496 : (v31 = true) ∨ ¬ (v40 = true) ∨ (v55 = true) := p1245.2.2.2.2.2.2.2
  have c497 : ¬ (v30 = true) ∨ (v32 = true) ∨ ¬ (v41 = true) := p1246.1
  have c498 : (v30 = true) ∨ ¬ (v32 = true) ∨ (v41 = true) := p1246.2.1
  have c499 : ¬ (v30 = true) ∨ (v32 = true) ∨ ¬ (v56 = true) := p1246.2.2.1
  have c500 : (v30 = true) ∨ ¬ (v32 = true) ∨ (v56 = true) := p1246.2.2.2.1
  have c501 : ¬ (v30 = true) ∨ (v41 = true) ∨ ¬ (v56 = true) := p1246.2.2.2.2.1
  have c502 : (v30 = true) ∨ ¬ (v41 = true) ∨ (v56 = true) := p1246.2.2.2.2.2.1
  have c503 : ¬ (v32 = true) ∨ (v41 = true) ∨ ¬ (v56 = true) := p1246.2.2.2.2.2.2.1
  have c504 : (v32 = true) ∨ ¬ (v41 = true) ∨ (v56 = true) := p1246.2.2.2.2.2.2.2
  have c505 : ¬ (v30 = true) ∨ (v33 = true) ∨ ¬ (v42 = true) := p1247.1
  have c506 : (v30 = true) ∨ ¬ (v33 = true) ∨ (v42 = true) := p1247.2.1
  have c507 : ¬ (v30 = true) ∨ (v33 = true) ∨ ¬ (v57 = true) := p1247.2.2.1
  have c508 : (v30 = true) ∨ ¬ (v33 = true) ∨ (v57 = true) := p1247.2.2.2.1
  have c509 : ¬ (v30 = true) ∨ (v42 = true) ∨ ¬ (v57 = true) := p1247.2.2.2.2.1
  have c510 : (v30 = true) ∨ ¬ (v42 = true) ∨ (v57 = true) := p1247.2.2.2.2.2.1
  have c512 : (v33 = true) ∨ ¬ (v42 = true) ∨ (v57 = true) := p1247.2.2.2.2.2.2.2
  have c513 : ¬ (v30 = true) ∨ (v34 = true) ∨ ¬ (v43 = true) := p1248.1
  have c514 : (v30 = true) ∨ ¬ (v34 = true) ∨ (v43 = true) := p1248.2.1
  have c515 : ¬ (v30 = true) ∨ (v34 = true) ∨ ¬ (v58 = true) := p1248.2.2.1
  have c516 : (v30 = true) ∨ ¬ (v34 = true) ∨ (v58 = true) := p1248.2.2.2.1
  have c517 : ¬ (v30 = true) ∨ (v43 = true) ∨ ¬ (v58 = true) := p1248.2.2.2.2.1
  have c518 : (v30 = true) ∨ ¬ (v43 = true) ∨ (v58 = true) := p1248.2.2.2.2.2.1
  have c521 : ¬ (v31 = true) ∨ (v32 = true) ∨ ¬ (v44 = true) := p1256.1
  have c522 : (v31 = true) ∨ ¬ (v32 = true) ∨ (v44 = true) := p1256.2.1
  have c523 : ¬ (v31 = true) ∨ (v32 = true) ∨ ¬ (v59 = true) := p1256.2.2.1
  have c524 : (v31 = true) ∨ ¬ (v32 = true) ∨ (v59 = true) := p1256.2.2.2.1
  have c525 : ¬ (v31 = true) ∨ (v44 = true) ∨ ¬ (v59 = true) := p1256.2.2.2.2.1
  have c526 : (v31 = true) ∨ ¬ (v44 = true) ∨ (v59 = true) := p1256.2.2.2.2.2.1
  have c527 : ¬ (v32 = true) ∨ (v44 = true) ∨ ¬ (v59 = true) := p1256.2.2.2.2.2.2.1
  have c528 : (v32 = true) ∨ ¬ (v44 = true) ∨ (v59 = true) := p1256.2.2.2.2.2.2.2
  have c529 : ¬ (v31 = true) ∨ (v33 = true) ∨ ¬ (v45 = true) := p1257.1
  have c530 : (v31 = true) ∨ ¬ (v33 = true) ∨ (v45 = true) := p1257.2.1
  have c531 : ¬ (v31 = true) ∨ (v33 = true) ∨ ¬ (v60 = true) := p1257.2.2.1
  have c532 : (v31 = true) ∨ ¬ (v33 = true) ∨ (v60 = true) := p1257.2.2.2.1
  have c533 : ¬ (v31 = true) ∨ (v45 = true) ∨ ¬ (v60 = true) := p1257.2.2.2.2.1
  have c534 : (v31 = true) ∨ ¬ (v45 = true) ∨ (v60 = true) := p1257.2.2.2.2.2.1
  have c535 : ¬ (v33 = true) ∨ (v45 = true) ∨ ¬ (v60 = true) := p1257.2.2.2.2.2.2.1
  have c536 : (v33 = true) ∨ ¬ (v45 = true) ∨ (v60 = true) := p1257.2.2.2.2.2.2.2
  have c537 : ¬ (v31 = true) ∨ (v34 = true) ∨ ¬ (v46 = true) := p1258.1
  have c538 : (v31 = true) ∨ ¬ (v34 = true) ∨ (v46 = true) := p1258.2.1
  have c539 : ¬ (v31 = true) ∨ (v34 = true) ∨ ¬ (v61 = true) := p1258.2.2.1
  have c540 : (v31 = true) ∨ ¬ (v34 = true) ∨ (v61 = true) := p1258.2.2.2.1
  have c541 : ¬ (v31 = true) ∨ (v46 = true) ∨ ¬ (v61 = true) := p1258.2.2.2.2.1
  have c542 : (v31 = true) ∨ ¬ (v46 = true) ∨ (v61 = true) := p1258.2.2.2.2.2.1
  have c543 : ¬ (v34 = true) ∨ (v46 = true) ∨ ¬ (v61 = true) := p1258.2.2.2.2.2.2.1
  have c545 : ¬ (v32 = true) ∨ (v33 = true) ∨ ¬ (v47 = true) := p1267.1
  have c546 : (v32 = true) ∨ ¬ (v33 = true) ∨ (v47 = true) := p1267.2.1
  have c547 : ¬ (v32 = true) ∨ (v33 = true) ∨ ¬ (v62 = true) := p1267.2.2.1
  have c548 : (v32 = true) ∨ ¬ (v33 = true) ∨ (v62 = true) := p1267.2.2.2.1
  have c549 : ¬ (v32 = true) ∨ (v47 = true) ∨ ¬ (v62 = true) := p1267.2.2.2.2.1
  have c550 : (v32 = true) ∨ ¬ (v47 = true) ∨ (v62 = true) := p1267.2.2.2.2.2.1
  have c551 : ¬ (v33 = true) ∨ (v47 = true) ∨ ¬ (v62 = true) := p1267.2.2.2.2.2.2.1
  have c553 : ¬ (v32 = true) ∨ (v34 = true) ∨ ¬ (v48 = true) := p1268.1
  have c554 : (v32 = true) ∨ ¬ (v34 = true) ∨ (v48 = true) := p1268.2.1
  have c555 : ¬ (v32 = true) ∨ (v34 = true) ∨ ¬ (v63 = true) := p1268.2.2.1
  have c556 : (v32 = true) ∨ ¬ (v34 = true) ∨ (v63 = true) := p1268.2.2.2.1
  have c557 : ¬ (v32 = true) ∨ (v48 = true) ∨ ¬ (v63 = true) := p1268.2.2.2.2.1
  have c558 : (v32 = true) ∨ ¬ (v48 = true) ∨ (v63 = true) := p1268.2.2.2.2.2.1
  have c561 : ¬ (v33 = true) ∨ (v34 = true) ∨ ¬ (v49 = true) := p1278.1
  have c562 : (v33 = true) ∨ ¬ (v34 = true) ∨ (v49 = true) := p1278.2.1
  have c563 : ¬ (v33 = true) ∨ (v34 = true) ∨ ¬ (v64 = true) := p1278.2.2.1
  have c564 : (v33 = true) ∨ ¬ (v34 = true) ∨ (v64 = true) := p1278.2.2.2.1
  have c565 : ¬ (v33 = true) ∨ (v49 = true) ∨ ¬ (v64 = true) := p1278.2.2.2.2.1
  have c566 : (v33 = true) ∨ ¬ (v49 = true) ∨ (v64 = true) := p1278.2.2.2.2.2.1
  have c567 : ¬ (v34 = true) ∨ (v49 = true) ∨ ¬ (v64 = true) := p1278.2.2.2.2.2.2.1
  have c568 : (v34 = true) ∨ ¬ (v49 = true) ∨ (v64 = true) := p1278.2.2.2.2.2.2.2
  have c569 : ¬ (v35 = true) ∨ (v36 = true) ∨ ¬ (v40 = true) := p1345.1
  have c570 : (v35 = true) ∨ ¬ (v36 = true) ∨ (v40 = true) := p1345.2.1
  have c571 : ¬ (v35 = true) ∨ (v36 = true) ∨ ¬ (v65 = true) := p1345.2.2.1
  have c572 : (v35 = true) ∨ ¬ (v36 = true) ∨ (v65 = true) := p1345.2.2.2.1
  have c573 : ¬ (v35 = true) ∨ (v40 = true) ∨ ¬ (v65 = true) := p1345.2.2.2.2.1
  have c574 : (v35 = true) ∨ ¬ (v40 = true) ∨ (v65 = true) := p1345.2.2.2.2.2.1
  have c575 : ¬ (v36 = true) ∨ (v40 = true) ∨ ¬ (v65 = true) := p1345.2.2.2.2.2.2.1
  have c576 : (v36 = true) ∨ ¬ (v40 = true) ∨ (v65 = true) := p1345.2.2.2.2.2.2.2
  have c577 : ¬ (v35 = true) ∨ (v37 = true) ∨ ¬ (v41 = true) := p1346.1
  have c578 : (v35 = true) ∨ ¬ (v37 = true) ∨ (v41 = true) := p1346.2.1
  have c579 : ¬ (v35 = true) ∨ (v37 = true) ∨ ¬ (v66 = true) := p1346.2.2.1
  have c580 : (v35 = true) ∨ ¬ (v37 = true) ∨ (v66 = true) := p1346.2.2.2.1
  have c581 : ¬ (v35 = true) ∨ (v41 = true) ∨ ¬ (v66 = true) := p1346.2.2.2.2.1
  have c582 : (v35 = true) ∨ ¬ (v41 = true) ∨ (v66 = true) := p1346.2.2.2.2.2.1
  have c583 : ¬ (v37 = true) ∨ (v41 = true) ∨ ¬ (v66 = true) := p1346.2.2.2.2.2.2.1
  have c584 : (v37 = true) ∨ ¬ (v41 = true) ∨ (v66 = true) := p1346.2.2.2.2.2.2.2
  have c585 : ¬ (v35 = true) ∨ (v38 = true) ∨ ¬ (v42 = true) := p1347.1
  have c586 : (v35 = true) ∨ ¬ (v38 = true) ∨ (v42 = true) := p1347.2.1
  have c587 : ¬ (v35 = true) ∨ (v38 = true) ∨ ¬ (v67 = true) := p1347.2.2.1
  have c588 : (v35 = true) ∨ ¬ (v38 = true) ∨ (v67 = true) := p1347.2.2.2.1
  have c589 : ¬ (v35 = true) ∨ (v42 = true) ∨ ¬ (v67 = true) := p1347.2.2.2.2.1
  have c590 : (v35 = true) ∨ ¬ (v42 = true) ∨ (v67 = true) := p1347.2.2.2.2.2.1
  have c591 : ¬ (v38 = true) ∨ (v42 = true) ∨ ¬ (v67 = true) := p1347.2.2.2.2.2.2.1
  have c592 : (v38 = true) ∨ ¬ (v42 = true) ∨ (v67 = true) := p1347.2.2.2.2.2.2.2
  have c593 : ¬ (v35 = true) ∨ (v39 = true) ∨ ¬ (v43 = true) := p1348.1
  have c594 : (v35 = true) ∨ ¬ (v39 = true) ∨ (v43 = true) := p1348.2.1
  have c595 : ¬ (v35 = true) ∨ (v39 = true) ∨ ¬ (v68 = true) := p1348.2.2.1
  have c596 : (v35 = true) ∨ ¬ (v39 = true) ∨ (v68 = true) := p1348.2.2.2.1
  have c597 : ¬ (v35 = true) ∨ (v43 = true) ∨ ¬ (v68 = true) := p1348.2.2.2.2.1
  have c598 : (v35 = true) ∨ ¬ (v43 = true) ∨ (v68 = true) := p1348.2.2.2.2.2.1
  have c601 : ¬ (v36 = true) ∨ (v37 = true) ∨ ¬ (v44 = true) := p1356.1
  have c602 : (v36 = true) ∨ ¬ (v37 = true) ∨ (v44 = true) := p1356.2.1
  have c603 : ¬ (v36 = true) ∨ (v37 = true) ∨ ¬ (v69 = true) := p1356.2.2.1
  have c604 : (v36 = true) ∨ ¬ (v37 = true) ∨ (v69 = true) := p1356.2.2.2.1
  have c605 : ¬ (v36 = true) ∨ (v44 = true) ∨ ¬ (v69 = true) := p1356.2.2.2.2.1
  have c606 : (v36 = true) ∨ ¬ (v44 = true) ∨ (v69 = true) := p1356.2.2.2.2.2.1
  have c607 : ¬ (v37 = true) ∨ (v44 = true) ∨ ¬ (v69 = true) := p1356.2.2.2.2.2.2.1
  have c608 : (v37 = true) ∨ ¬ (v44 = true) ∨ (v69 = true) := p1356.2.2.2.2.2.2.2
  have c609 : ¬ (v36 = true) ∨ (v38 = true) ∨ ¬ (v45 = true) := p1357.1
  have c610 : (v36 = true) ∨ ¬ (v38 = true) ∨ (v45 = true) := p1357.2.1
  have c611 : ¬ (v36 = true) ∨ (v38 = true) ∨ ¬ (v70 = true) := p1357.2.2.1
  have c612 : (v36 = true) ∨ ¬ (v38 = true) ∨ (v70 = true) := p1357.2.2.2.1
  have c613 : ¬ (v36 = true) ∨ (v45 = true) ∨ ¬ (v70 = true) := p1357.2.2.2.2.1
  have c614 : (v36 = true) ∨ ¬ (v45 = true) ∨ (v70 = true) := p1357.2.2.2.2.2.1
  have c615 : ¬ (v38 = true) ∨ (v45 = true) ∨ ¬ (v70 = true) := p1357.2.2.2.2.2.2.1
  have c616 : (v38 = true) ∨ ¬ (v45 = true) ∨ (v70 = true) := p1357.2.2.2.2.2.2.2
  have c617 : ¬ (v36 = true) ∨ (v39 = true) ∨ ¬ (v46 = true) := p1358.1
  have c619 : ¬ (v36 = true) ∨ (v39 = true) ∨ ¬ (v71 = true) := p1358.2.2.1
  have c620 : (v36 = true) ∨ ¬ (v39 = true) ∨ (v71 = true) := p1358.2.2.2.1
  have c621 : ¬ (v36 = true) ∨ (v46 = true) ∨ ¬ (v71 = true) := p1358.2.2.2.2.1
  have c622 : (v36 = true) ∨ ¬ (v46 = true) ∨ (v71 = true) := p1358.2.2.2.2.2.1
  have c623 : ¬ (v39 = true) ∨ (v46 = true) ∨ ¬ (v71 = true) := p1358.2.2.2.2.2.2.1
  have c625 : ¬ (v37 = true) ∨ (v38 = true) ∨ ¬ (v47 = true) := p1367.1
  have c626 : (v37 = true) ∨ ¬ (v38 = true) ∨ (v47 = true) := p1367.2.1
  have c627 : ¬ (v37 = true) ∨ (v38 = true) ∨ ¬ (v72 = true) := p1367.2.2.1
  have c628 : (v37 = true) ∨ ¬ (v38 = true) ∨ (v72 = true) := p1367.2.2.2.1
  have c629 : ¬ (v37 = true) ∨ (v47 = true) ∨ ¬ (v72 = true) := p1367.2.2.2.2.1
  have c630 : (v37 = true) ∨ ¬ (v47 = true) ∨ (v72 = true) := p1367.2.2.2.2.2.1
  have c631 : ¬ (v38 = true) ∨ (v47 = true) ∨ ¬ (v72 = true) := p1367.2.2.2.2.2.2.1
  have c632 : (v38 = true) ∨ ¬ (v47 = true) ∨ (v72 = true) := p1367.2.2.2.2.2.2.2
  have c633 : ¬ (v37 = true) ∨ (v39 = true) ∨ ¬ (v48 = true) := p1368.1
  have c634 : (v37 = true) ∨ ¬ (v39 = true) ∨ (v48 = true) := p1368.2.1
  have c635 : ¬ (v37 = true) ∨ (v39 = true) ∨ ¬ (v73 = true) := p1368.2.2.1
  have c636 : (v37 = true) ∨ ¬ (v39 = true) ∨ (v73 = true) := p1368.2.2.2.1
  have c637 : ¬ (v37 = true) ∨ (v48 = true) ∨ ¬ (v73 = true) := p1368.2.2.2.2.1
  have c638 : (v37 = true) ∨ ¬ (v48 = true) ∨ (v73 = true) := p1368.2.2.2.2.2.1
  have c639 : ¬ (v39 = true) ∨ (v48 = true) ∨ ¬ (v73 = true) := p1368.2.2.2.2.2.2.1
  have c640 : (v39 = true) ∨ ¬ (v48 = true) ∨ (v73 = true) := p1368.2.2.2.2.2.2.2
  have c641 : ¬ (v38 = true) ∨ (v39 = true) ∨ ¬ (v49 = true) := p1378.1
  have c642 : (v38 = true) ∨ ¬ (v39 = true) ∨ (v49 = true) := p1378.2.1
  have c643 : ¬ (v38 = true) ∨ (v39 = true) ∨ ¬ (v74 = true) := p1378.2.2.1
  have c644 : (v38 = true) ∨ ¬ (v39 = true) ∨ (v74 = true) := p1378.2.2.2.1
  have c645 : ¬ (v38 = true) ∨ (v49 = true) ∨ ¬ (v74 = true) := p1378.2.2.2.2.1
  have c646 : (v38 = true) ∨ ¬ (v49 = true) ∨ (v74 = true) := p1378.2.2.2.2.2.1
  have c647 : ¬ (v39 = true) ∨ (v49 = true) ∨ ¬ (v74 = true) := p1378.2.2.2.2.2.2.1
  have c648 : (v39 = true) ∨ ¬ (v49 = true) ∨ (v74 = true) := p1378.2.2.2.2.2.2.2
  have c649 : ¬ (v40 = true) ∨ (v41 = true) ∨ ¬ (v44 = true) := p1456.1
  have c650 : (v40 = true) ∨ ¬ (v41 = true) ∨ (v44 = true) := p1456.2.1
  have c651 : ¬ (v40 = true) ∨ (v41 = true) ∨ ¬ (v75 = true) := p1456.2.2.1
  have c652 : (v40 = true) ∨ ¬ (v41 = true) ∨ (v75 = true) := p1456.2.2.2.1
  have c653 : ¬ (v40 = true) ∨ (v44 = true) ∨ ¬ (v75 = true) := p1456.2.2.2.2.1
  have c654 : (v40 = true) ∨ ¬ (v44 = true) ∨ (v75 = true) := p1456.2.2.2.2.2.1
  have c655 : ¬ (v41 = true) ∨ (v44 = true) ∨ ¬ (v75 = true) := p1456.2.2.2.2.2.2.1
  have c656 : (v41 = true) ∨ ¬ (v44 = true) ∨ (v75 = true) := p1456.2.2.2.2.2.2.2
  have c657 : ¬ (v40 = true) ∨ (v42 = true) ∨ ¬ (v45 = true) := p1457.1
  have c658 : (v40 = true) ∨ ¬ (v42 = true) ∨ (v45 = true) := p1457.2.1
  have c659 : ¬ (v40 = true) ∨ (v42 = true) ∨ ¬ (v76 = true) := p1457.2.2.1
  have c660 : (v40 = true) ∨ ¬ (v42 = true) ∨ (v76 = true) := p1457.2.2.2.1
  have c661 : ¬ (v40 = true) ∨ (v45 = true) ∨ ¬ (v76 = true) := p1457.2.2.2.2.1
  have c662 : (v40 = true) ∨ ¬ (v45 = true) ∨ (v76 = true) := p1457.2.2.2.2.2.1
  have c663 : ¬ (v42 = true) ∨ (v45 = true) ∨ ¬ (v76 = true) := p1457.2.2.2.2.2.2.1
  have c664 : (v42 = true) ∨ ¬ (v45 = true) ∨ (v76 = true) := p1457.2.2.2.2.2.2.2
  have c665 : ¬ (v40 = true) ∨ (v43 = true) ∨ ¬ (v46 = true) := p1458.1
  have c666 : (v40 = true) ∨ ¬ (v43 = true) ∨ (v46 = true) := p1458.2.1
  have c667 : ¬ (v40 = true) ∨ (v43 = true) ∨ ¬ (v77 = true) := p1458.2.2.1
  have c668 : (v40 = true) ∨ ¬ (v43 = true) ∨ (v77 = true) := p1458.2.2.2.1
  have c669 : ¬ (v40 = true) ∨ (v46 = true) ∨ ¬ (v77 = true) := p1458.2.2.2.2.1
  have c670 : (v40 = true) ∨ ¬ (v46 = true) ∨ (v77 = true) := p1458.2.2.2.2.2.1
  have c671 : ¬ (v43 = true) ∨ (v46 = true) ∨ ¬ (v77 = true) := p1458.2.2.2.2.2.2.1
  have c672 : (v43 = true) ∨ ¬ (v46 = true) ∨ (v77 = true) := p1458.2.2.2.2.2.2.2
  have c675 : ¬ (v41 = true) ∨ (v42 = true) ∨ ¬ (v78 = true) := p1467.2.2.1
  have c676 : (v41 = true) ∨ ¬ (v42 = true) ∨ (v78 = true) := p1467.2.2.2.1
  have c677 : ¬ (v41 = true) ∨ (v47 = true) ∨ ¬ (v78 = true) := p1467.2.2.2.2.1
  have c678 : (v41 = true) ∨ ¬ (v47 = true) ∨ (v78 = true) := p1467.2.2.2.2.2.1
  have c679 : ¬ (v42 = true) ∨ (v47 = true) ∨ ¬ (v78 = true) := p1467.2.2.2.2.2.2.1
  have c680 : (v42 = true) ∨ ¬ (v47 = true) ∨ (v78 = true) := p1467.2.2.2.2.2.2.2
  have c681 : ¬ (v41 = true) ∨ (v43 = true) ∨ ¬ (v48 = true) := p1468.1
  have c682 : (v41 = true) ∨ ¬ (v43 = true) ∨ (v48 = true) := p1468.2.1
  have c683 : ¬ (v41 = true) ∨ (v43 = true) ∨ ¬ (v79 = true) := p1468.2.2.1
  have c684 : (v41 = true) ∨ ¬ (v43 = true) ∨ (v79 = true) := p1468.2.2.2.1
  have c685 : ¬ (v41 = true) ∨ (v48 = true) ∨ ¬ (v79 = true) := p1468.2.2.2.2.1
  have c686 : (v41 = true) ∨ ¬ (v48 = true) ∨ (v79 = true) := p1468.2.2.2.2.2.1
  have c687 : ¬ (v43 = true) ∨ (v48 = true) ∨ ¬ (v79 = true) := p1468.2.2.2.2.2.2.1
  have c691 : ¬ (v42 = true) ∨ (v43 = true) ∨ ¬ (v80 = true) := p1478.2.2.1
  have c692 : (v42 = true) ∨ ¬ (v43 = true) ∨ (v80 = true) := p1478.2.2.2.1
  have c693 : ¬ (v42 = true) ∨ (v49 = true) ∨ ¬ (v80 = true) := p1478.2.2.2.2.1
  have c694 : (v42 = true) ∨ ¬ (v49 = true) ∨ (v80 = true) := p1478.2.2.2.2.2.1
  have c695 : ¬ (v43 = true) ∨ (v49 = true) ∨ ¬ (v80 = true) := p1478.2.2.2.2.2.2.1
  have c696 : (v43 = true) ∨ ¬ (v49 = true) ∨ (v80 = true) := p1478.2.2.2.2.2.2.2
  have c697 : ¬ (v44 = true) ∨ (v45 = true) ∨ ¬ (v47 = true) := p1567.1
  have c699 : ¬ (v44 = true) ∨ (v45 = true) ∨ ¬ (v81 = true) := p1567.2.2.1
  have c700 : (v44 = true) ∨ ¬ (v45 = true) ∨ (v81 = true) := p1567.2.2.2.1
  have c701 : ¬ (v44 = true) ∨ (v47 = true) ∨ ¬ (v81 = true) := p1567.2.2.2.2.1
  have c702 : (v44 = true) ∨ ¬ (v47 = true) ∨ (v81 = true) := p1567.2.2.2.2.2.1
  have c704 : (v45 = true) ∨ ¬ (v47 = true) ∨ (v81 = true) := p1567.2.2.2.2.2.2.2
  have c706 : (v44 = true) ∨ ¬ (v46 = true) ∨ (v48 = true) := p1568.2.1
  have c707 : ¬ (v44 = true) ∨ (v46 = true) ∨ ¬ (v82 = true) := p1568.2.2.1
  have c708 : (v44 = true) ∨ ¬ (v46 = true) ∨ (v82 = true) := p1568.2.2.2.1
  have c709 : ¬ (v44 = true) ∨ (v48 = true) ∨ ¬ (v82 = true) := p1568.2.2.2.2.1
  have c710 : (v44 = true) ∨ ¬ (v48 = true) ∨ (v82 = true) := p1568.2.2.2.2.2.1
  have c712 : (v46 = true) ∨ ¬ (v48 = true) ∨ (v82 = true) := p1568.2.2.2.2.2.2.2
  have c714 : (v45 = true) ∨ ¬ (v46 = true) ∨ (v49 = true) := p1578.2.1
  have c715 : ¬ (v45 = true) ∨ (v46 = true) ∨ ¬ (v83 = true) := p1578.2.2.1
  have c716 : (v45 = true) ∨ ¬ (v46 = true) ∨ (v83 = true) := p1578.2.2.2.1
  have c717 : ¬ (v45 = true) ∨ (v49 = true) ∨ ¬ (v83 = true) := p1578.2.2.2.2.1
  have c718 : (v45 = true) ∨ ¬ (v49 = true) ∨ (v83 = true) := p1578.2.2.2.2.2.1
  have c719 : ¬ (v46 = true) ∨ (v49 = true) ∨ ¬ (v83 = true) := p1578.2.2.2.2.2.2.1
  have c720 : (v46 = true) ∨ ¬ (v49 = true) ∨ (v83 = true) := p1578.2.2.2.2.2.2.2
  have c723 : ¬ (v47 = true) ∨ (v48 = true) ∨ ¬ (v84 = true) := p1678.2.2.1
  have c724 : (v47 = true) ∨ ¬ (v48 = true) ∨ (v84 = true) := p1678.2.2.2.1
  have c725 : ¬ (v47 = true) ∨ (v49 = true) ∨ ¬ (v84 = true) := p1678.2.2.2.2.1
  have c726 : (v47 = true) ∨ ¬ (v49 = true) ∨ (v84 = true) := p1678.2.2.2.2.2.1
  have c728 : (v48 = true) ∨ ¬ (v49 = true) ∨ (v84 = true) := p1678.2.2.2.2.2.2.2
  have c729 : ¬ (v50 = true) ∨ (v51 = true) ∨ ¬ (v55 = true) := p2345.1
  have c730 : (v50 = true) ∨ ¬ (v51 = true) ∨ (v55 = true) := p2345.2.1
  have c731 : ¬ (v50 = true) ∨ (v51 = true) ∨ ¬ (v65 = true) := p2345.2.2.1
  have c732 : (v50 = true) ∨ ¬ (v51 = true) ∨ (v65 = true) := p2345.2.2.2.1
  have c733 : ¬ (v50 = true) ∨ (v55 = true) ∨ ¬ (v65 = true) := p2345.2.2.2.2.1
  have c734 : (v50 = true) ∨ ¬ (v55 = true) ∨ (v65 = true) := p2345.2.2.2.2.2.1
  have c735 : ¬ (v51 = true) ∨ (v55 = true) ∨ ¬ (v65 = true) := p2345.2.2.2.2.2.2.1
  have c736 : (v51 = true) ∨ ¬ (v55 = true) ∨ (v65 = true) := p2345.2.2.2.2.2.2.2
  have c737 : ¬ (v50 = true) ∨ (v52 = true) ∨ ¬ (v56 = true) := p2346.1
  have c738 : (v50 = true) ∨ ¬ (v52 = true) ∨ (v56 = true) := p2346.2.1
  have c739 : ¬ (v50 = true) ∨ (v52 = true) ∨ ¬ (v66 = true) := p2346.2.2.1
  have c740 : (v50 = true) ∨ ¬ (v52 = true) ∨ (v66 = true) := p2346.2.2.2.1
  have c741 : ¬ (v50 = true) ∨ (v56 = true) ∨ ¬ (v66 = true) := p2346.2.2.2.2.1
  have c742 : (v50 = true) ∨ ¬ (v56 = true) ∨ (v66 = true) := p2346.2.2.2.2.2.1
  have c743 : ¬ (v52 = true) ∨ (v56 = true) ∨ ¬ (v66 = true) := p2346.2.2.2.2.2.2.1
  have c744 : (v52 = true) ∨ ¬ (v56 = true) ∨ (v66 = true) := p2346.2.2.2.2.2.2.2
  have c745 : ¬ (v50 = true) ∨ (v53 = true) ∨ ¬ (v57 = true) := p2347.1
  have c746 : (v50 = true) ∨ ¬ (v53 = true) ∨ (v57 = true) := p2347.2.1
  have c747 : ¬ (v50 = true) ∨ (v53 = true) ∨ ¬ (v67 = true) := p2347.2.2.1
  have c748 : (v50 = true) ∨ ¬ (v53 = true) ∨ (v67 = true) := p2347.2.2.2.1
  have c749 : ¬ (v50 = true) ∨ (v57 = true) ∨ ¬ (v67 = true) := p2347.2.2.2.2.1
  have c750 : (v50 = true) ∨ ¬ (v57 = true) ∨ (v67 = true) := p2347.2.2.2.2.2.1
  have c752 : (v53 = true) ∨ ¬ (v57 = true) ∨ (v67 = true) := p2347.2.2.2.2.2.2.2
  have c753 : ¬ (v50 = true) ∨ (v54 = true) ∨ ¬ (v58 = true) := p2348.1
  have c754 : (v50 = true) ∨ ¬ (v54 = true) ∨ (v58 = true) := p2348.2.1
  have c755 : ¬ (v50 = true) ∨ (v54 = true) ∨ ¬ (v68 = true) := p2348.2.2.1
  have c756 : (v50 = true) ∨ ¬ (v54 = true) ∨ (v68 = true) := p2348.2.2.2.1
  have c757 : ¬ (v50 = true) ∨ (v58 = true) ∨ ¬ (v68 = true) := p2348.2.2.2.2.1
  have c758 : (v50 = true) ∨ ¬ (v58 = true) ∨ (v68 = true) := p2348.2.2.2.2.2.1
  have c761 : ¬ (v51 = true) ∨ (v52 = true) ∨ ¬ (v59 = true) := p2356.1
  have c762 : (v51 = true) ∨ ¬ (v52 = true) ∨ (v59 = true) := p2356.2.1
  have c763 : ¬ (v51 = true) ∨ (v52 = true) ∨ ¬ (v69 = true) := p2356.2.2.1
  have c764 : (v51 = true) ∨ ¬ (v52 = true) ∨ (v69 = true) := p2356.2.2.2.1
  have c765 : ¬ (v51 = true) ∨ (v59 = true) ∨ ¬ (v69 = true) := p2356.2.2.2.2.1
  have c766 : (v51 = true) ∨ ¬ (v59 = true) ∨ (v69 = true) := p2356.2.2.2.2.2.1
  have c767 : ¬ (v52 = true) ∨ (v59 = true) ∨ ¬ (v69 = true) := p2356.2.2.2.2.2.2.1
  have c768 : (v52 = true) ∨ ¬ (v59 = true) ∨ (v69 = true) := p2356.2.2.2.2.2.2.2
  have c769 : ¬ (v51 = true) ∨ (v53 = true) ∨ ¬ (v60 = true) := p2357.1
  have c770 : (v51 = true) ∨ ¬ (v53 = true) ∨ (v60 = true) := p2357.2.1
  have c771 : ¬ (v51 = true) ∨ (v53 = true) ∨ ¬ (v70 = true) := p2357.2.2.1
  have c772 : (v51 = true) ∨ ¬ (v53 = true) ∨ (v70 = true) := p2357.2.2.2.1
  have c773 : ¬ (v51 = true) ∨ (v60 = true) ∨ ¬ (v70 = true) := p2357.2.2.2.2.1
  have c774 : (v51 = true) ∨ ¬ (v60 = true) ∨ (v70 = true) := p2357.2.2.2.2.2.1
  have c775 : ¬ (v53 = true) ∨ (v60 = true) ∨ ¬ (v70 = true) := p2357.2.2.2.2.2.2.1
  have c776 : (v53 = true) ∨ ¬ (v60 = true) ∨ (v70 = true) := p2357.2.2.2.2.2.2.2
  have c777 : ¬ (v51 = true) ∨ (v54 = true) ∨ ¬ (v61 = true) := p2358.1
  have c778 : (v51 = true) ∨ ¬ (v54 = true) ∨ (v61 = true) := p2358.2.1
  have c779 : ¬ (v51 = true) ∨ (v54 = true) ∨ ¬ (v71 = true) := p2358.2.2.1
  have c780 : (v51 = true) ∨ ¬ (v54 = true) ∨ (v71 = true) := p2358.2.2.2.1
  have c781 : ¬ (v51 = true) ∨ (v61 = true) ∨ ¬ (v71 = true) := p2358.2.2.2.2.1
  have c782 : (v51 = true) ∨ ¬ (v61 = true) ∨ (v71 = true) := p2358.2.2.2.2.2.1
  have c783 : ¬ (v54 = true) ∨ (v61 = true) ∨ ¬ (v71 = true) := p2358.2.2.2.2.2.2.1
  have c784 : (v54 = true) ∨ ¬ (v61 = true) ∨ (v71 = true) := p2358.2.2.2.2.2.2.2
  have c785 : ¬ (v52 = true) ∨ (v53 = true) ∨ ¬ (v62 = true) := p2367.1
  have c786 : (v52 = true) ∨ ¬ (v53 = true) ∨ (v62 = true) := p2367.2.1
  have c787 : ¬ (v52 = true) ∨ (v53 = true) ∨ ¬ (v72 = true) := p2367.2.2.1
  have c788 : (v52 = true) ∨ ¬ (v53 = true) ∨ (v72 = true) := p2367.2.2.2.1
  have c789 : ¬ (v52 = true) ∨ (v62 = true) ∨ ¬ (v72 = true) := p2367.2.2.2.2.1
  have c790 : (v52 = true) ∨ ¬ (v62 = true) ∨ (v72 = true) := p2367.2.2.2.2.2.1
  have c791 : ¬ (v53 = true) ∨ (v62 = true) ∨ ¬ (v72 = true) := p2367.2.2.2.2.2.2.1
  have c792 : (v53 = true) ∨ ¬ (v62 = true) ∨ (v72 = true) := p2367.2.2.2.2.2.2.2
  have c793 : ¬ (v52 = true) ∨ (v54 = true) ∨ ¬ (v63 = true) := p2368.1
  have c794 : (v52 = true) ∨ ¬ (v54 = true) ∨ (v63 = true) := p2368.2.1
  have c795 : ¬ (v52 = true) ∨ (v54 = true) ∨ ¬ (v73 = true) := p2368.2.2.1
  have c796 : (v52 = true) ∨ ¬ (v54 = true) ∨ (v73 = true) := p2368.2.2.2.1
  have c797 : ¬ (v52 = true) ∨ (v63 = true) ∨ ¬ (v73 = true) := p2368.2.2.2.2.1
  have c798 : (v52 = true) ∨ ¬ (v63 = true) ∨ (v73 = true) := p2368.2.2.2.2.2.1
  have c799 : ¬ (v54 = true) ∨ (v63 = true) ∨ ¬ (v73 = true) := p2368.2.2.2.2.2.2.1
  have c800 : (v54 = true) ∨ ¬ (v63 = true) ∨ (v73 = true) := p2368.2.2.2.2.2.2.2
  have c801 : ¬ (v53 = true) ∨ (v54 = true) ∨ ¬ (v64 = true) := p2378.1
  have c802 : (v53 = true) ∨ ¬ (v54 = true) ∨ (v64 = true) := p2378.2.1
  have c803 : ¬ (v53 = true) ∨ (v54 = true) ∨ ¬ (v74 = true) := p2378.2.2.1
  have c804 : (v53 = true) ∨ ¬ (v54 = true) ∨ (v74 = true) := p2378.2.2.2.1
  have c805 : ¬ (v53 = true) ∨ (v64 = true) ∨ ¬ (v74 = true) := p2378.2.2.2.2.1
  have c806 : (v53 = true) ∨ ¬ (v64 = true) ∨ (v74 = true) := p2378.2.2.2.2.2.1
  have c807 : ¬ (v54 = true) ∨ (v64 = true) ∨ ¬ (v74 = true) := p2378.2.2.2.2.2.2.1
  have c808 : (v54 = true) ∨ ¬ (v64 = true) ∨ (v74 = true) := p2378.2.2.2.2.2.2.2
  have c809 : ¬ (v55 = true) ∨ (v56 = true) ∨ ¬ (v59 = true) := p2456.1
  have c810 : (v55 = true) ∨ ¬ (v56 = true) ∨ (v59 = true) := p2456.2.1
  have c811 : ¬ (v55 = true) ∨ (v56 = true) ∨ ¬ (v75 = true) := p2456.2.2.1
  have c812 : (v55 = true) ∨ ¬ (v56 = true) ∨ (v75 = true) := p2456.2.2.2.1
  have c813 : ¬ (v55 = true) ∨ (v59 = true) ∨ ¬ (v75 = true) := p2456.2.2.2.2.1
  have c814 : (v55 = true) ∨ ¬ (v59 = true) ∨ (v75 = true) := p2456.2.2.2.2.2.1
  have c815 : ¬ (v56 = true) ∨ (v59 = true) ∨ ¬ (v75 = true) := p2456.2.2.2.2.2.2.1
  have c816 : (v56 = true) ∨ ¬ (v59 = true) ∨ (v75 = true) := p2456.2.2.2.2.2.2.2
  have c817 : ¬ (v55 = true) ∨ (v57 = true) ∨ ¬ (v60 = true) := p2457.1
  have c818 : (v55 = true) ∨ ¬ (v57 = true) ∨ (v60 = true) := p2457.2.1
  have c819 : ¬ (v55 = true) ∨ (v57 = true) ∨ ¬ (v76 = true) := p2457.2.2.1
  have c820 : (v55 = true) ∨ ¬ (v57 = true) ∨ (v76 = true) := p2457.2.2.2.1
  have c821 : ¬ (v55 = true) ∨ (v60 = true) ∨ ¬ (v76 = true) := p2457.2.2.2.2.1
  have c822 : (v55 = true) ∨ ¬ (v60 = true) ∨ (v76 = true) := p2457.2.2.2.2.2.1
  have c823 : ¬ (v57 = true) ∨ (v60 = true) ∨ ¬ (v76 = true) := p2457.2.2.2.2.2.2.1
  have c824 : (v57 = true) ∨ ¬ (v60 = true) ∨ (v76 = true) := p2457.2.2.2.2.2.2.2
  have c825 : ¬ (v55 = true) ∨ (v58 = true) ∨ ¬ (v61 = true) := p2458.1
  have c827 : ¬ (v55 = true) ∨ (v58 = true) ∨ ¬ (v77 = true) := p2458.2.2.1
  have c828 : (v55 = true) ∨ ¬ (v58 = true) ∨ (v77 = true) := p2458.2.2.2.1
  have c829 : ¬ (v55 = true) ∨ (v61 = true) ∨ ¬ (v77 = true) := p2458.2.2.2.2.1
  have c830 : (v55 = true) ∨ ¬ (v61 = true) ∨ (v77 = true) := p2458.2.2.2.2.2.1
  have c831 : ¬ (v58 = true) ∨ (v61 = true) ∨ ¬ (v77 = true) := p2458.2.2.2.2.2.2.1
  have c832 : (v58 = true) ∨ ¬ (v61 = true) ∨ (v77 = true) := p2458.2.2.2.2.2.2.2
  have c833 : ¬ (v56 = true) ∨ (v57 = true) ∨ ¬ (v62 = true) := p2467.1
  have c834 : (v56 = true) ∨ ¬ (v57 = true) ∨ (v62 = true) := p2467.2.1
  have c835 : ¬ (v56 = true) ∨ (v57 = true) ∨ ¬ (v78 = true) := p2467.2.2.1
  have c836 : (v56 = true) ∨ ¬ (v57 = true) ∨ (v78 = true) := p2467.2.2.2.1
  have c837 : ¬ (v56 = true) ∨ (v62 = true) ∨ ¬ (v78 = true) := p2467.2.2.2.2.1
  have c838 : (v56 = true) ∨ ¬ (v62 = true) ∨ (v78 = true) := p2467.2.2.2.2.2.1
  have c839 : ¬ (v57 = true) ∨ (v62 = true) ∨ ¬ (v78 = true) := p2467.2.2.2.2.2.2.1
  have c840 : (v57 = true) ∨ ¬ (v62 = true) ∨ (v78 = true) := p2467.2.2.2.2.2.2.2
  have c841 : ¬ (v56 = true) ∨ (v58 = true) ∨ ¬ (v63 = true) := p2468.1
  have c842 : (v56 = true) ∨ ¬ (v58 = true) ∨ (v63 = true) := p2468.2.1
  have c843 : ¬ (v56 = true) ∨ (v58 = true) ∨ ¬ (v79 = true) := p2468.2.2.1
  have c844 : (v56 = true) ∨ ¬ (v58 = true) ∨ (v79 = true) := p2468.2.2.2.1
  have c845 : ¬ (v56 = true) ∨ (v63 = true) ∨ ¬ (v79 = true) := p2468.2.2.2.2.1
  have c846 : (v56 = true) ∨ ¬ (v63 = true) ∨ (v79 = true) := p2468.2.2.2.2.2.1
  have c847 : ¬ (v58 = true) ∨ (v63 = true) ∨ ¬ (v79 = true) := p2468.2.2.2.2.2.2.1
  have c848 : (v58 = true) ∨ ¬ (v63 = true) ∨ (v79 = true) := p2468.2.2.2.2.2.2.2
  have c849 : ¬ (v57 = true) ∨ (v58 = true) ∨ ¬ (v64 = true) := p2478.1
  have c850 : (v57 = true) ∨ ¬ (v58 = true) ∨ (v64 = true) := p2478.2.1
  have c851 : ¬ (v57 = true) ∨ (v58 = true) ∨ ¬ (v80 = true) := p2478.2.2.1
  have c852 : (v57 = true) ∨ ¬ (v58 = true) ∨ (v80 = true) := p2478.2.2.2.1
  have c853 : ¬ (v57 = true) ∨ (v64 = true) ∨ ¬ (v80 = true) := p2478.2.2.2.2.1
  have c854 : (v57 = true) ∨ ¬ (v64 = true) ∨ (v80 = true) := p2478.2.2.2.2.2.1
  have c855 : ¬ (v58 = true) ∨ (v64 = true) ∨ ¬ (v80 = true) := p2478.2.2.2.2.2.2.1
  have c856 : (v58 = true) ∨ ¬ (v64 = true) ∨ (v80 = true) := p2478.2.2.2.2.2.2.2
  have c857 : ¬ (v59 = true) ∨ (v60 = true) ∨ ¬ (v62 = true) := p2567.1
  have c858 : (v59 = true) ∨ ¬ (v60 = true) ∨ (v62 = true) := p2567.2.1
  have c859 : ¬ (v59 = true) ∨ (v60 = true) ∨ ¬ (v81 = true) := p2567.2.2.1
  have c860 : (v59 = true) ∨ ¬ (v60 = true) ∨ (v81 = true) := p2567.2.2.2.1
  have c861 : ¬ (v59 = true) ∨ (v62 = true) ∨ ¬ (v81 = true) := p2567.2.2.2.2.1
  have c862 : (v59 = true) ∨ ¬ (v62 = true) ∨ (v81 = true) := p2567.2.2.2.2.2.1
  have c863 : ¬ (v60 = true) ∨ (v62 = true) ∨ ¬ (v81 = true) := p2567.2.2.2.2.2.2.1
  have c864 : (v60 = true) ∨ ¬ (v62 = true) ∨ (v81 = true) := p2567.2.2.2.2.2.2.2
  have c865 : ¬ (v59 = true) ∨ (v61 = true) ∨ ¬ (v63 = true) := p2568.1
  have c866 : (v59 = true) ∨ ¬ (v61 = true) ∨ (v63 = true) := p2568.2.1
  have c867 : ¬ (v59 = true) ∨ (v61 = true) ∨ ¬ (v82 = true) := p2568.2.2.1
  have c868 : (v59 = true) ∨ ¬ (v61 = true) ∨ (v82 = true) := p2568.2.2.2.1
  have c869 : ¬ (v59 = true) ∨ (v63 = true) ∨ ¬ (v82 = true) := p2568.2.2.2.2.1
  have c870 : (v59 = true) ∨ ¬ (v63 = true) ∨ (v82 = true) := p2568.2.2.2.2.2.1
  have c872 : (v61 = true) ∨ ¬ (v63 = true) ∨ (v82 = true) := p2568.2.2.2.2.2.2.2
  have c873 : ¬ (v60 = true) ∨ (v61 = true) ∨ ¬ (v64 = true) := p2578.1
  have c874 : (v60 = true) ∨ ¬ (v61 = true) ∨ (v64 = true) := p2578.2.1
  have c875 : ¬ (v60 = true) ∨ (v61 = true) ∨ ¬ (v83 = true) := p2578.2.2.1
  have c876 : (v60 = true) ∨ ¬ (v61 = true) ∨ (v83 = true) := p2578.2.2.2.1
  have c877 : ¬ (v60 = true) ∨ (v64 = true) ∨ ¬ (v83 = true) := p2578.2.2.2.2.1
  have c878 : (v60 = true) ∨ ¬ (v64 = true) ∨ (v83 = true) := p2578.2.2.2.2.2.1
  have c879 : ¬ (v61 = true) ∨ (v64 = true) ∨ ¬ (v83 = true) := p2578.2.2.2.2.2.2.1
  have c880 : (v61 = true) ∨ ¬ (v64 = true) ∨ (v83 = true) := p2578.2.2.2.2.2.2.2
  have c881 : ¬ (v62 = true) ∨ (v63 = true) ∨ ¬ (v64 = true) := p2678.1
  have c883 : ¬ (v62 = true) ∨ (v63 = true) ∨ ¬ (v84 = true) := p2678.2.2.1
  have c884 : (v62 = true) ∨ ¬ (v63 = true) ∨ (v84 = true) := p2678.2.2.2.1
  have c885 : ¬ (v62 = true) ∨ (v64 = true) ∨ ¬ (v84 = true) := p2678.2.2.2.2.1
  have c886 : (v62 = true) ∨ ¬ (v64 = true) ∨ (v84 = true) := p2678.2.2.2.2.2.1
  have c887 : ¬ (v63 = true) ∨ (v64 = true) ∨ ¬ (v84 = true) := p2678.2.2.2.2.2.2.1
  have c888 : (v63 = true) ∨ ¬ (v64 = true) ∨ (v84 = true) := p2678.2.2.2.2.2.2.2
  have c889 : ¬ (v65 = true) ∨ (v66 = true) ∨ ¬ (v69 = true) := p3456.1
  have c890 : (v65 = true) ∨ ¬ (v66 = true) ∨ (v69 = true) := p3456.2.1
  have c891 : ¬ (v65 = true) ∨ (v66 = true) ∨ ¬ (v75 = true) := p3456.2.2.1
  have c892 : (v65 = true) ∨ ¬ (v66 = true) ∨ (v75 = true) := p3456.2.2.2.1
  have c893 : ¬ (v65 = true) ∨ (v69 = true) ∨ ¬ (v75 = true) := p3456.2.2.2.2.1
  have c894 : (v65 = true) ∨ ¬ (v69 = true) ∨ (v75 = true) := p3456.2.2.2.2.2.1
  have c895 : ¬ (v66 = true) ∨ (v69 = true) ∨ ¬ (v75 = true) := p3456.2.2.2.2.2.2.1
  have c896 : (v66 = true) ∨ ¬ (v69 = true) ∨ (v75 = true) := p3456.2.2.2.2.2.2.2
  have c897 : ¬ (v65 = true) ∨ (v67 = true) ∨ ¬ (v70 = true) := p3457.1
  have c898 : (v65 = true) ∨ ¬ (v67 = true) ∨ (v70 = true) := p3457.2.1
  have c899 : ¬ (v65 = true) ∨ (v67 = true) ∨ ¬ (v76 = true) := p3457.2.2.1
  have c900 : (v65 = true) ∨ ¬ (v67 = true) ∨ (v76 = true) := p3457.2.2.2.1
  have c901 : ¬ (v65 = true) ∨ (v70 = true) ∨ ¬ (v76 = true) := p3457.2.2.2.2.1
  have c902 : (v65 = true) ∨ ¬ (v70 = true) ∨ (v76 = true) := p3457.2.2.2.2.2.1
  have c903 : ¬ (v67 = true) ∨ (v70 = true) ∨ ¬ (v76 = true) := p3457.2.2.2.2.2.2.1
  have c904 : (v67 = true) ∨ ¬ (v70 = true) ∨ (v76 = true) := p3457.2.2.2.2.2.2.2
  have c905 : ¬ (v65 = true) ∨ (v68 = true) ∨ ¬ (v71 = true) := p3458.1
  have c906 : (v65 = true) ∨ ¬ (v68 = true) ∨ (v71 = true) := p3458.2.1
  have c907 : ¬ (v65 = true) ∨ (v68 = true) ∨ ¬ (v77 = true) := p3458.2.2.1
  have c908 : (v65 = true) ∨ ¬ (v68 = true) ∨ (v77 = true) := p3458.2.2.2.1
  have c909 : ¬ (v65 = true) ∨ (v71 = true) ∨ ¬ (v77 = true) := p3458.2.2.2.2.1
  have c910 : (v65 = true) ∨ ¬ (v71 = true) ∨ (v77 = true) := p3458.2.2.2.2.2.1
  have c911 : ¬ (v68 = true) ∨ (v71 = true) ∨ ¬ (v77 = true) := p3458.2.2.2.2.2.2.1
  have c912 : (v68 = true) ∨ ¬ (v71 = true) ∨ (v77 = true) := p3458.2.2.2.2.2.2.2
  have c913 : ¬ (v66 = true) ∨ (v67 = true) ∨ ¬ (v72 = true) := p3467.1
  have c914 : (v66 = true) ∨ ¬ (v67 = true) ∨ (v72 = true) := p3467.2.1
  have c915 : ¬ (v66 = true) ∨ (v67 = true) ∨ ¬ (v78 = true) := p3467.2.2.1
  have c916 : (v66 = true) ∨ ¬ (v67 = true) ∨ (v78 = true) := p3467.2.2.2.1
  have c917 : ¬ (v66 = true) ∨ (v72 = true) ∨ ¬ (v78 = true) := p3467.2.2.2.2.1
  have c918 : (v66 = true) ∨ ¬ (v72 = true) ∨ (v78 = true) := p3467.2.2.2.2.2.1
  have c919 : ¬ (v67 = true) ∨ (v72 = true) ∨ ¬ (v78 = true) := p3467.2.2.2.2.2.2.1
  have c920 : (v67 = true) ∨ ¬ (v72 = true) ∨ (v78 = true) := p3467.2.2.2.2.2.2.2
  have c921 : ¬ (v66 = true) ∨ (v68 = true) ∨ ¬ (v73 = true) := p3468.1
  have c922 : (v66 = true) ∨ ¬ (v68 = true) ∨ (v73 = true) := p3468.2.1
  have c923 : ¬ (v66 = true) ∨ (v68 = true) ∨ ¬ (v79 = true) := p3468.2.2.1
  have c924 : (v66 = true) ∨ ¬ (v68 = true) ∨ (v79 = true) := p3468.2.2.2.1
  have c925 : ¬ (v66 = true) ∨ (v73 = true) ∨ ¬ (v79 = true) := p3468.2.2.2.2.1
  have c926 : (v66 = true) ∨ ¬ (v73 = true) ∨ (v79 = true) := p3468.2.2.2.2.2.1
  have c927 : ¬ (v68 = true) ∨ (v73 = true) ∨ ¬ (v79 = true) := p3468.2.2.2.2.2.2.1
  have c928 : (v68 = true) ∨ ¬ (v73 = true) ∨ (v79 = true) := p3468.2.2.2.2.2.2.2
  have c929 : ¬ (v67 = true) ∨ (v68 = true) ∨ ¬ (v74 = true) := p3478.1
  have c930 : (v67 = true) ∨ ¬ (v68 = true) ∨ (v74 = true) := p3478.2.1
  have c931 : ¬ (v67 = true) ∨ (v68 = true) ∨ ¬ (v80 = true) := p3478.2.2.1
  have c932 : (v67 = true) ∨ ¬ (v68 = true) ∨ (v80 = true) := p3478.2.2.2.1
  have c933 : ¬ (v67 = true) ∨ (v74 = true) ∨ ¬ (v80 = true) := p3478.2.2.2.2.1
  have c934 : (v67 = true) ∨ ¬ (v74 = true) ∨ (v80 = true) := p3478.2.2.2.2.2.1
  have c935 : ¬ (v68 = true) ∨ (v74 = true) ∨ ¬ (v80 = true) := p3478.2.2.2.2.2.2.1
  have c936 : (v68 = true) ∨ ¬ (v74 = true) ∨ (v80 = true) := p3478.2.2.2.2.2.2.2
  have c937 : ¬ (v69 = true) ∨ (v70 = true) ∨ ¬ (v72 = true) := p3567.1
  have c938 : (v69 = true) ∨ ¬ (v70 = true) ∨ (v72 = true) := p3567.2.1
  have c939 : ¬ (v69 = true) ∨ (v70 = true) ∨ ¬ (v81 = true) := p3567.2.2.1
  have c940 : (v69 = true) ∨ ¬ (v70 = true) ∨ (v81 = true) := p3567.2.2.2.1
  have c941 : ¬ (v69 = true) ∨ (v72 = true) ∨ ¬ (v81 = true) := p3567.2.2.2.2.1
  have c942 : (v69 = true) ∨ ¬ (v72 = true) ∨ (v81 = true) := p3567.2.2.2.2.2.1
  have c943 : ¬ (v70 = true) ∨ (v72 = true) ∨ ¬ (v81 = true) := p3567.2.2.2.2.2.2.1
  have c944 : (v70 = true) ∨ ¬ (v72 = true) ∨ (v81 = true) := p3567.2.2.2.2.2.2.2
  have c945 : ¬ (v69 = true) ∨ (v71 = true) ∨ ¬ (v73 = true) := p3568.1
  have c946 : (v69 = true) ∨ ¬ (v71 = true) ∨ (v73 = true) := p3568.2.1
  have c947 : ¬ (v69 = true) ∨ (v71 = true) ∨ ¬ (v82 = true) := p3568.2.2.1
  have c948 : (v69 = true) ∨ ¬ (v71 = true) ∨ (v82 = true) := p3568.2.2.2.1
  have c949 : ¬ (v69 = true) ∨ (v73 = true) ∨ ¬ (v82 = true) := p3568.2.2.2.2.1
  have c950 : (v69 = true) ∨ ¬ (v73 = true) ∨ (v82 = true) := p3568.2.2.2.2.2.1
  have c951 : ¬ (v71 = true) ∨ (v73 = true) ∨ ¬ (v82 = true) := p3568.2.2.2.2.2.2.1
  have c952 : (v71 = true) ∨ ¬ (v73 = true) ∨ (v82 = true) := p3568.2.2.2.2.2.2.2
  have c953 : ¬ (v70 = true) ∨ (v71 = true) ∨ ¬ (v74 = true) := p3578.1
  have c954 : (v70 = true) ∨ ¬ (v71 = true) ∨ (v74 = true) := p3578.2.1
  have c955 : ¬ (v70 = true) ∨ (v71 = true) ∨ ¬ (v83 = true) := p3578.2.2.1
  have c956 : (v70 = true) ∨ ¬ (v71 = true) ∨ (v83 = true) := p3578.2.2.2.1
  have c957 : ¬ (v70 = true) ∨ (v74 = true) ∨ ¬ (v83 = true) := p3578.2.2.2.2.1
  have c958 : (v70 = true) ∨ ¬ (v74 = true) ∨ (v83 = true) := p3578.2.2.2.2.2.1
  have c959 : ¬ (v71 = true) ∨ (v74 = true) ∨ ¬ (v83 = true) := p3578.2.2.2.2.2.2.1
  have c960 : (v71 = true) ∨ ¬ (v74 = true) ∨ (v83 = true) := p3578.2.2.2.2.2.2.2
  have c961 : ¬ (v72 = true) ∨ (v73 = true) ∨ ¬ (v74 = true) := p3678.1
  have c962 : (v72 = true) ∨ ¬ (v73 = true) ∨ (v74 = true) := p3678.2.1
  have c963 : ¬ (v72 = true) ∨ (v73 = true) ∨ ¬ (v84 = true) := p3678.2.2.1
  have c964 : (v72 = true) ∨ ¬ (v73 = true) ∨ (v84 = true) := p3678.2.2.2.1
  have c965 : ¬ (v72 = true) ∨ (v74 = true) ∨ ¬ (v84 = true) := p3678.2.2.2.2.1
  have c966 : (v72 = true) ∨ ¬ (v74 = true) ∨ (v84 = true) := p3678.2.2.2.2.2.1
  have c967 : ¬ (v73 = true) ∨ (v74 = true) ∨ ¬ (v84 = true) := p3678.2.2.2.2.2.2.1
  have c968 : (v73 = true) ∨ ¬ (v74 = true) ∨ (v84 = true) := p3678.2.2.2.2.2.2.2
  have c969 : ¬ (v75 = true) ∨ (v76 = true) ∨ ¬ (v78 = true) := p4567.1
  have c970 : (v75 = true) ∨ ¬ (v76 = true) ∨ (v78 = true) := p4567.2.1
  have c971 : ¬ (v75 = true) ∨ (v76 = true) ∨ ¬ (v81 = true) := p4567.2.2.1
  have c972 : (v75 = true) ∨ ¬ (v76 = true) ∨ (v81 = true) := p4567.2.2.2.1
  have c973 : ¬ (v75 = true) ∨ (v78 = true) ∨ ¬ (v81 = true) := p4567.2.2.2.2.1
  have c974 : (v75 = true) ∨ ¬ (v78 = true) ∨ (v81 = true) := p4567.2.2.2.2.2.1
  have c975 : ¬ (v76 = true) ∨ (v78 = true) ∨ ¬ (v81 = true) := p4567.2.2.2.2.2.2.1
  have c976 : (v76 = true) ∨ ¬ (v78 = true) ∨ (v81 = true) := p4567.2.2.2.2.2.2.2
  have c977 : ¬ (v75 = true) ∨ (v77 = true) ∨ ¬ (v79 = true) := p4568.1
  have c978 : (v75 = true) ∨ ¬ (v77 = true) ∨ (v79 = true) := p4568.2.1
  have c979 : ¬ (v75 = true) ∨ (v77 = true) ∨ ¬ (v82 = true) := p4568.2.2.1
  have c980 : (v75 = true) ∨ ¬ (v77 = true) ∨ (v82 = true) := p4568.2.2.2.1
  have c981 : ¬ (v75 = true) ∨ (v79 = true) ∨ ¬ (v82 = true) := p4568.2.2.2.2.1
  have c982 : (v75 = true) ∨ ¬ (v79 = true) ∨ (v82 = true) := p4568.2.2.2.2.2.1
  have c983 : ¬ (v77 = true) ∨ (v79 = true) ∨ ¬ (v82 = true) := p4568.2.2.2.2.2.2.1
  have c984 : (v77 = true) ∨ ¬ (v79 = true) ∨ (v82 = true) := p4568.2.2.2.2.2.2.2
  have c985 : ¬ (v76 = true) ∨ (v77 = true) ∨ ¬ (v80 = true) := p4578.1
  have c986 : (v76 = true) ∨ ¬ (v77 = true) ∨ (v80 = true) := p4578.2.1
  have c987 : ¬ (v76 = true) ∨ (v77 = true) ∨ ¬ (v83 = true) := p4578.2.2.1
  have c988 : (v76 = true) ∨ ¬ (v77 = true) ∨ (v83 = true) := p4578.2.2.2.1
  have c989 : ¬ (v76 = true) ∨ (v80 = true) ∨ ¬ (v83 = true) := p4578.2.2.2.2.1
  have c990 : (v76 = true) ∨ ¬ (v80 = true) ∨ (v83 = true) := p4578.2.2.2.2.2.1
  have c991 : ¬ (v77 = true) ∨ (v80 = true) ∨ ¬ (v83 = true) := p4578.2.2.2.2.2.2.1
  have c992 : (v77 = true) ∨ ¬ (v80 = true) ∨ (v83 = true) := p4578.2.2.2.2.2.2.2
  have c993 : ¬ (v78 = true) ∨ (v79 = true) ∨ ¬ (v80 = true) := p4678.1
  have c994 : (v78 = true) ∨ ¬ (v79 = true) ∨ (v80 = true) := p4678.2.1
  have c995 : ¬ (v78 = true) ∨ (v79 = true) ∨ ¬ (v84 = true) := p4678.2.2.1
  have c996 : (v78 = true) ∨ ¬ (v79 = true) ∨ (v84 = true) := p4678.2.2.2.1
  have c997 : ¬ (v78 = true) ∨ (v80 = true) ∨ ¬ (v84 = true) := p4678.2.2.2.2.1
  have c998 : (v78 = true) ∨ ¬ (v80 = true) ∨ (v84 = true) := p4678.2.2.2.2.2.1
  have c999 : ¬ (v79 = true) ∨ (v80 = true) ∨ ¬ (v84 = true) := p4678.2.2.2.2.2.2.1
  have c1000 : (v79 = true) ∨ ¬ (v80 = true) ∨ (v84 = true) := p4678.2.2.2.2.2.2.2
  have c1001 : ¬ (v81 = true) ∨ (v82 = true) ∨ ¬ (v83 = true) := p5678.1
  have c1002 : (v81 = true) ∨ ¬ (v82 = true) ∨ (v83 = true) := p5678.2.1
  have c1003 : ¬ (v81 = true) ∨ (v82 = true) ∨ ¬ (v84 = true) := p5678.2.2.1
  have c1004 : (v81 = true) ∨ ¬ (v82 = true) ∨ (v84 = true) := p5678.2.2.2.1
  have c1005 : ¬ (v81 = true) ∨ (v83 = true) ∨ ¬ (v84 = true) := p5678.2.2.2.2.1
  have c1006 : (v81 = true) ∨ ¬ (v83 = true) ∨ (v84 = true) := p5678.2.2.2.2.2.1
  have c1007 : ¬ (v82 = true) ∨ (v83 = true) ∨ ¬ (v84 = true) := p5678.2.2.2.2.2.2.1
  have c1008 : (v82 = true) ∨ ¬ (v83 = true) ∨ (v84 = true) := p5678.2.2.2.2.2.2.2
  have c1009 : (v1 = true) ∨ (v2 = true) ∨ (v3 = true) ∨ (v8 = true) ∨ (v9 = true) ∨ (v14 = true) ∨ (v29 = true) ∨ (v30 = true) ∨ (v35 = true) ∨ (v50 = true) := m01234.1
  have c1010 : (v1 = true) ∨ (v2 = true) ∨ (v3 = true) ∨ (v8 = true) ∨ (v9 = true) ∨ ¬ (v14 = true) ∨ (v29 = true) ∨ (v30 = true) ∨ ¬ (v35 = true) ∨ ¬ (v50 = true) := m01234.2.1
  have c1011 : (v1 = true) ∨ (v2 = true) ∨ (v3 = true) ∨ ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ (v14 = true) ∨ ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ (v35 = true) ∨ (v50 = true) := m01234.2.2.1
  have c1012 : (v1 = true) ∨ (v2 = true) ∨ (v3 = true) ∨ ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v14 = true) ∨ ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v35 = true) ∨ ¬ (v50 = true) := m01234.2.2.2.1
  have c1013 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ (v8 = true) ∨ (v9 = true) ∨ (v14 = true) ∨ (v29 = true) ∨ (v30 = true) ∨ (v35 = true) ∨ (v50 = true) := m01234.2.2.2.2.1
  have c1014 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ (v8 = true) ∨ (v9 = true) ∨ ¬ (v14 = true) ∨ (v29 = true) ∨ (v30 = true) ∨ ¬ (v35 = true) ∨ ¬ (v50 = true) := m01234.2.2.2.2.2.1
  have c1015 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ (v14 = true) ∨ ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ (v35 = true) ∨ (v50 = true) := m01234.2.2.2.2.2.2.1
  have c1016 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v14 = true) ∨ ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v35 = true) ∨ ¬ (v50 = true) := m01234.2.2.2.2.2.2.2
  have c1017 : (v1 = true) ∨ (v2 = true) ∨ (v4 = true) ∨ (v8 = true) ∨ (v10 = true) ∨ (v15 = true) ∨ (v29 = true) ∨ (v31 = true) ∨ (v36 = true) ∨ (v51 = true) := m01235.1
  have c1018 : (v1 = true) ∨ (v2 = true) ∨ (v4 = true) ∨ (v8 = true) ∨ (v10 = true) ∨ ¬ (v15 = true) ∨ (v29 = true) ∨ (v31 = true) ∨ ¬ (v36 = true) ∨ ¬ (v51 = true) := m01235.2.1
  have c1019 : (v1 = true) ∨ (v2 = true) ∨ (v4 = true) ∨ ¬ (v8 = true) ∨ ¬ (v10 = true) ∨ (v15 = true) ∨ ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ (v36 = true) ∨ (v51 = true) := m01235.2.2.1
  have c1020 : (v1 = true) ∨ (v2 = true) ∨ (v4 = true) ∨ ¬ (v8 = true) ∨ ¬ (v10 = true) ∨ ¬ (v15 = true) ∨ ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v36 = true) ∨ ¬ (v51 = true) := m01235.2.2.2.1
  have c1021 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ (v8 = true) ∨ (v10 = true) ∨ (v15 = true) ∨ (v29 = true) ∨ (v31 = true) ∨ (v36 = true) ∨ (v51 = true) := m01235.2.2.2.2.1
  have c1022 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ (v8 = true) ∨ (v10 = true) ∨ ¬ (v15 = true) ∨ (v29 = true) ∨ (v31 = true) ∨ ¬ (v36 = true) ∨ ¬ (v51 = true) := m01235.2.2.2.2.2.1
  have c1023 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ ¬ (v8 = true) ∨ ¬ (v10 = true) ∨ (v15 = true) ∨ ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ (v36 = true) ∨ (v51 = true) := m01235.2.2.2.2.2.2.1
  have c1024 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ ¬ (v8 = true) ∨ ¬ (v10 = true) ∨ ¬ (v15 = true) ∨ ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v36 = true) ∨ ¬ (v51 = true) := m01235.2.2.2.2.2.2.2
  have c1025 : (v1 = true) ∨ (v2 = true) ∨ (v5 = true) ∨ (v8 = true) ∨ (v11 = true) ∨ (v16 = true) ∨ (v29 = true) ∨ (v32 = true) ∨ (v37 = true) ∨ (v52 = true) := m01236.1
  have c1026 : (v1 = true) ∨ (v2 = true) ∨ (v5 = true) ∨ (v8 = true) ∨ (v11 = true) ∨ ¬ (v16 = true) ∨ (v29 = true) ∨ (v32 = true) ∨ ¬ (v37 = true) ∨ ¬ (v52 = true) := m01236.2.1
  have c1027 : (v1 = true) ∨ (v2 = true) ∨ (v5 = true) ∨ ¬ (v8 = true) ∨ ¬ (v11 = true) ∨ (v16 = true) ∨ ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ (v37 = true) ∨ (v52 = true) := m01236.2.2.1
  have c1028 : (v1 = true) ∨ (v2 = true) ∨ (v5 = true) ∨ ¬ (v8 = true) ∨ ¬ (v11 = true) ∨ ¬ (v16 = true) ∨ ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ ¬ (v37 = true) ∨ ¬ (v52 = true) := m01236.2.2.2.1
  have c1029 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v5 = true) ∨ (v8 = true) ∨ (v11 = true) ∨ (v16 = true) ∨ (v29 = true) ∨ (v32 = true) ∨ (v37 = true) ∨ (v52 = true) := m01236.2.2.2.2.1
  have c1030 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v5 = true) ∨ (v8 = true) ∨ (v11 = true) ∨ ¬ (v16 = true) ∨ (v29 = true) ∨ (v32 = true) ∨ ¬ (v37 = true) ∨ ¬ (v52 = true) := m01236.2.2.2.2.2.1
  have c1031 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v5 = true) ∨ ¬ (v8 = true) ∨ ¬ (v11 = true) ∨ (v16 = true) ∨ ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ (v37 = true) ∨ (v52 = true) := m01236.2.2.2.2.2.2.1
  have c1032 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v5 = true) ∨ ¬ (v8 = true) ∨ ¬ (v11 = true) ∨ ¬ (v16 = true) ∨ ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ ¬ (v37 = true) ∨ ¬ (v52 = true) := m01236.2.2.2.2.2.2.2
  have c1033 : (v1 = true) ∨ (v2 = true) ∨ (v6 = true) ∨ (v8 = true) ∨ (v12 = true) ∨ (v17 = true) ∨ (v29 = true) ∨ (v33 = true) ∨ (v38 = true) ∨ (v53 = true) := m01237.1
  have c1040 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v6 = true) ∨ ¬ (v8 = true) ∨ ¬ (v12 = true) ∨ ¬ (v17 = true) ∨ ¬ (v29 = true) ∨ ¬ (v33 = true) ∨ ¬ (v38 = true) ∨ ¬ (v53 = true) := m01237.2.2.2.2.2.2.2
  have c1041 : (v1 = true) ∨ (v2 = true) ∨ (v7 = true) ∨ (v8 = true) ∨ (v13 = true) ∨ (v18 = true) ∨ (v29 = true) ∨ (v34 = true) ∨ (v39 = true) ∨ (v54 = true) := m01238.1
  have c1048 : ¬ (v1 = true) ∨ ¬ (v2 = true) ∨ ¬ (v7 = true) ∨ ¬ (v8 = true) ∨ ¬ (v13 = true) ∨ ¬ (v18 = true) ∨ ¬ (v29 = true) ∨ ¬ (v34 = true) ∨ ¬ (v39 = true) ∨ ¬ (v54 = true) := m01238.2.2.2.2.2.2.2
  have c1049 : (v1 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ (v9 = true) ∨ (v10 = true) ∨ (v19 = true) ∨ (v30 = true) ∨ (v31 = true) ∨ (v40 = true) ∨ (v55 = true) := m01245.1
  have c1050 : (v1 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ (v9 = true) ∨ (v10 = true) ∨ ¬ (v19 = true) ∨ (v30 = true) ∨ (v31 = true) ∨ ¬ (v40 = true) ∨ ¬ (v55 = true) := m01245.2.1
  have c1051 : (v1 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ (v19 = true) ∨ ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ (v40 = true) ∨ (v55 = true) := m01245.2.2.1
  have c1052 : (v1 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ ¬ (v19 = true) ∨ ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v40 = true) ∨ ¬ (v55 = true) := m01245.2.2.2.1
  have c1053 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ (v9 = true) ∨ (v10 = true) ∨ (v19 = true) ∨ (v30 = true) ∨ (v31 = true) ∨ (v40 = true) ∨ (v55 = true) := m01245.2.2.2.2.1
  have c1054 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ (v9 = true) ∨ (v10 = true) ∨ ¬ (v19 = true) ∨ (v30 = true) ∨ (v31 = true) ∨ ¬ (v40 = true) ∨ ¬ (v55 = true) := m01245.2.2.2.2.2.1
  have c1055 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ (v19 = true) ∨ ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ (v40 = true) ∨ (v55 = true) := m01245.2.2.2.2.2.2.1
  have c1056 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ ¬ (v19 = true) ∨ ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v40 = true) ∨ ¬ (v55 = true) := m01245.2.2.2.2.2.2.2
  have c1057 : (v1 = true) ∨ (v3 = true) ∨ (v5 = true) ∨ (v9 = true) ∨ (v11 = true) ∨ (v20 = true) ∨ (v30 = true) ∨ (v32 = true) ∨ (v41 = true) ∨ (v56 = true) := m01246.1
  have c1058 : (v1 = true) ∨ (v3 = true) ∨ (v5 = true) ∨ (v9 = true) ∨ (v11 = true) ∨ ¬ (v20 = true) ∨ (v30 = true) ∨ (v32 = true) ∨ ¬ (v41 = true) ∨ ¬ (v56 = true) := m01246.2.1
  have c1059 : (v1 = true) ∨ (v3 = true) ∨ (v5 = true) ∨ ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ (v20 = true) ∨ ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ (v41 = true) ∨ (v56 = true) := m01246.2.2.1
  have c1060 : (v1 = true) ∨ (v3 = true) ∨ (v5 = true) ∨ ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ ¬ (v20 = true) ∨ ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v41 = true) ∨ ¬ (v56 = true) := m01246.2.2.2.1
  have c1061 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ (v9 = true) ∨ (v11 = true) ∨ (v20 = true) ∨ (v30 = true) ∨ (v32 = true) ∨ (v41 = true) ∨ (v56 = true) := m01246.2.2.2.2.1
  have c1062 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ (v9 = true) ∨ (v11 = true) ∨ ¬ (v20 = true) ∨ (v30 = true) ∨ (v32 = true) ∨ ¬ (v41 = true) ∨ ¬ (v56 = true) := m01246.2.2.2.2.2.1
  have c1063 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ (v20 = true) ∨ ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ (v41 = true) ∨ (v56 = true) := m01246.2.2.2.2.2.2.1
  have c1064 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ ¬ (v20 = true) ∨ ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v41 = true) ∨ ¬ (v56 = true) := m01246.2.2.2.2.2.2.2
  have c1065 : (v1 = true) ∨ (v3 = true) ∨ (v6 = true) ∨ (v9 = true) ∨ (v12 = true) ∨ (v21 = true) ∨ (v30 = true) ∨ (v33 = true) ∨ (v42 = true) ∨ (v57 = true) := m01247.1
  have c1072 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v6 = true) ∨ ¬ (v9 = true) ∨ ¬ (v12 = true) ∨ ¬ (v21 = true) ∨ ¬ (v30 = true) ∨ ¬ (v33 = true) ∨ ¬ (v42 = true) ∨ ¬ (v57 = true) := m01247.2.2.2.2.2.2.2
  have c1073 : (v1 = true) ∨ (v3 = true) ∨ (v7 = true) ∨ (v9 = true) ∨ (v13 = true) ∨ (v22 = true) ∨ (v30 = true) ∨ (v34 = true) ∨ (v43 = true) ∨ (v58 = true) := m01248.1
  have c1080 : ¬ (v1 = true) ∨ ¬ (v3 = true) ∨ ¬ (v7 = true) ∨ ¬ (v9 = true) ∨ ¬ (v13 = true) ∨ ¬ (v22 = true) ∨ ¬ (v30 = true) ∨ ¬ (v34 = true) ∨ ¬ (v43 = true) ∨ ¬ (v58 = true) := m01248.2.2.2.2.2.2.2
  have c1081 : (v1 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ (v23 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ (v44 = true) ∨ (v59 = true) := m01256.1
  have c1082 : (v1 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ ¬ (v23 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ ¬ (v44 = true) ∨ ¬ (v59 = true) := m01256.2.1
  have c1083 : (v1 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ (v23 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ (v44 = true) ∨ (v59 = true) := m01256.2.2.1
  have c1086 : ¬ (v1 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ ¬ (v23 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ ¬ (v44 = true) ∨ ¬ (v59 = true) := m01256.2.2.2.2.2.1
  have c1087 : ¬ (v1 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ (v23 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ (v44 = true) ∨ (v59 = true) := m01256.2.2.2.2.2.2.1
  have c1088 : ¬ (v1 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ ¬ (v23 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v44 = true) ∨ ¬ (v59 = true) := m01256.2.2.2.2.2.2.2
  have c1089 : (v1 = true) ∨ (v4 = true) ∨ (v6 = true) ∨ (v10 = true) ∨ (v12 = true) ∨ (v24 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ (v45 = true) ∨ (v60 = true) := m01257.1
  have c1096 : ¬ (v1 = true) ∨ ¬ (v4 = true) ∨ ¬ (v6 = true) ∨ ¬ (v10 = true) ∨ ¬ (v12 = true) ∨ ¬ (v24 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ ¬ (v45 = true) ∨ ¬ (v60 = true) := m01257.2.2.2.2.2.2.2
  have c1097 : (v1 = true) ∨ (v4 = true) ∨ (v7 = true) ∨ (v10 = true) ∨ (v13 = true) ∨ (v25 = true) ∨ (v31 = true) ∨ (v34 = true) ∨ (v46 = true) ∨ (v61 = true) := m01258.1
  have c1104 : ¬ (v1 = true) ∨ ¬ (v4 = true) ∨ ¬ (v7 = true) ∨ ¬ (v10 = true) ∨ ¬ (v13 = true) ∨ ¬ (v25 = true) ∨ ¬ (v31 = true) ∨ ¬ (v34 = true) ∨ ¬ (v46 = true) ∨ ¬ (v61 = true) := m01258.2.2.2.2.2.2.2
  have c1105 : (v1 = true) ∨ (v5 = true) ∨ (v6 = true) ∨ (v11 = true) ∨ (v12 = true) ∨ (v26 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ (v47 = true) ∨ (v62 = true) := m01267.1
  have c1112 : ¬ (v1 = true) ∨ ¬ (v5 = true) ∨ ¬ (v6 = true) ∨ ¬ (v11 = true) ∨ ¬ (v12 = true) ∨ ¬ (v26 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ ¬ (v47 = true) ∨ ¬ (v62 = true) := m01267.2.2.2.2.2.2.2
  have c1113 : (v1 = true) ∨ (v5 = true) ∨ (v7 = true) ∨ (v11 = true) ∨ (v13 = true) ∨ (v27 = true) ∨ (v32 = true) ∨ (v34 = true) ∨ (v48 = true) ∨ (v63 = true) := m01268.1
  have c1120 : ¬ (v1 = true) ∨ ¬ (v5 = true) ∨ ¬ (v7 = true) ∨ ¬ (v11 = true) ∨ ¬ (v13 = true) ∨ ¬ (v27 = true) ∨ ¬ (v32 = true) ∨ ¬ (v34 = true) ∨ ¬ (v48 = true) ∨ ¬ (v63 = true) := m01268.2.2.2.2.2.2.2
  have c1121 : (v1 = true) ∨ (v6 = true) ∨ (v7 = true) ∨ (v12 = true) ∨ (v13 = true) ∨ (v28 = true) ∨ (v33 = true) ∨ (v34 = true) ∨ (v49 = true) ∨ (v64 = true) := m01278.1
  have c1128 : ¬ (v1 = true) ∨ ¬ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v12 = true) ∨ ¬ (v13 = true) ∨ ¬ (v28 = true) ∨ ¬ (v33 = true) ∨ ¬ (v34 = true) ∨ ¬ (v49 = true) ∨ ¬ (v64 = true) := m01278.2.2.2.2.2.2.2
  have c1129 : (v2 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ (v14 = true) ∨ (v15 = true) ∨ (v19 = true) ∨ (v35 = true) ∨ (v36 = true) ∨ (v40 = true) ∨ (v65 = true) := m01345.1
  have c1130 : (v2 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ (v14 = true) ∨ (v15 = true) ∨ ¬ (v19 = true) ∨ (v35 = true) ∨ (v36 = true) ∨ ¬ (v40 = true) ∨ ¬ (v65 = true) := m01345.2.1
  have c1131 : (v2 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ (v19 = true) ∨ ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ (v40 = true) ∨ (v65 = true) := m01345.2.2.1
  have c1132 : (v2 = true) ∨ (v3 = true) ∨ (v4 = true) ∨ ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ ¬ (v19 = true) ∨ ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v40 = true) ∨ ¬ (v65 = true) := m01345.2.2.2.1
  have c1133 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ (v14 = true) ∨ (v15 = true) ∨ (v19 = true) ∨ (v35 = true) ∨ (v36 = true) ∨ (v40 = true) ∨ (v65 = true) := m01345.2.2.2.2.1
  have c1134 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ (v14 = true) ∨ (v15 = true) ∨ ¬ (v19 = true) ∨ (v35 = true) ∨ (v36 = true) ∨ ¬ (v40 = true) ∨ ¬ (v65 = true) := m01345.2.2.2.2.2.1
  have c1135 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ (v19 = true) ∨ ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ (v40 = true) ∨ (v65 = true) := m01345.2.2.2.2.2.2.1
  have c1136 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ ¬ (v19 = true) ∨ ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v40 = true) ∨ ¬ (v65 = true) := m01345.2.2.2.2.2.2.2
  have c1137 : (v2 = true) ∨ (v3 = true) ∨ (v5 = true) ∨ (v14 = true) ∨ (v16 = true) ∨ (v20 = true) ∨ (v35 = true) ∨ (v37 = true) ∨ (v41 = true) ∨ (v66 = true) := m01346.1
  have c1138 : (v2 = true) ∨ (v3 = true) ∨ (v5 = true) ∨ (v14 = true) ∨ (v16 = true) ∨ ¬ (v20 = true) ∨ (v35 = true) ∨ (v37 = true) ∨ ¬ (v41 = true) ∨ ¬ (v66 = true) := m01346.2.1
  have c1139 : (v2 = true) ∨ (v3 = true) ∨ (v5 = true) ∨ ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ (v20 = true) ∨ ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ (v41 = true) ∨ (v66 = true) := m01346.2.2.1
  have c1140 : (v2 = true) ∨ (v3 = true) ∨ (v5 = true) ∨ ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ ¬ (v20 = true) ∨ ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v41 = true) ∨ ¬ (v66 = true) := m01346.2.2.2.1
  have c1141 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ (v14 = true) ∨ (v16 = true) ∨ (v20 = true) ∨ (v35 = true) ∨ (v37 = true) ∨ (v41 = true) ∨ (v66 = true) := m01346.2.2.2.2.1
  have c1142 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ (v14 = true) ∨ (v16 = true) ∨ ¬ (v20 = true) ∨ (v35 = true) ∨ (v37 = true) ∨ ¬ (v41 = true) ∨ ¬ (v66 = true) := m01346.2.2.2.2.2.1
  have c1143 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ (v20 = true) ∨ ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ (v41 = true) ∨ (v66 = true) := m01346.2.2.2.2.2.2.1
  have c1144 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ ¬ (v20 = true) ∨ ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v41 = true) ∨ ¬ (v66 = true) := m01346.2.2.2.2.2.2.2
  have c1145 : (v2 = true) ∨ (v3 = true) ∨ (v6 = true) ∨ (v14 = true) ∨ (v17 = true) ∨ (v21 = true) ∨ (v35 = true) ∨ (v38 = true) ∨ (v42 = true) ∨ (v67 = true) := m01347.1
  have c1152 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v6 = true) ∨ ¬ (v14 = true) ∨ ¬ (v17 = true) ∨ ¬ (v21 = true) ∨ ¬ (v35 = true) ∨ ¬ (v38 = true) ∨ ¬ (v42 = true) ∨ ¬ (v67 = true) := m01347.2.2.2.2.2.2.2
  have c1153 : (v2 = true) ∨ (v3 = true) ∨ (v7 = true) ∨ (v14 = true) ∨ (v18 = true) ∨ (v22 = true) ∨ (v35 = true) ∨ (v39 = true) ∨ (v43 = true) ∨ (v68 = true) := m01348.1
  have c1160 : ¬ (v2 = true) ∨ ¬ (v3 = true) ∨ ¬ (v7 = true) ∨ ¬ (v14 = true) ∨ ¬ (v18 = true) ∨ ¬ (v22 = true) ∨ ¬ (v35 = true) ∨ ¬ (v39 = true) ∨ ¬ (v43 = true) ∨ ¬ (v68 = true) := m01348.2.2.2.2.2.2.2
  have c1161 : (v2 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ (v23 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ (v44 = true) ∨ (v69 = true) := m01356.1
  have c1162 : (v2 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ ¬ (v23 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ ¬ (v44 = true) ∨ ¬ (v69 = true) := m01356.2.1
  have c1163 : (v2 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ (v23 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ (v44 = true) ∨ (v69 = true) := m01356.2.2.1
  have c1164 : (v2 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ ¬ (v23 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v44 = true) ∨ ¬ (v69 = true) := m01356.2.2.2.1
  have c1166 : ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ ¬ (v23 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ ¬ (v44 = true) ∨ ¬ (v69 = true) := m01356.2.2.2.2.2.1
  have c1167 : ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ (v23 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ (v44 = true) ∨ (v69 = true) := m01356.2.2.2.2.2.2.1
  have c1168 : ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ ¬ (v23 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v44 = true) ∨ ¬ (v69 = true) := m01356.2.2.2.2.2.2.2
  have c1169 : (v2 = true) ∨ (v4 = true) ∨ (v6 = true) ∨ (v15 = true) ∨ (v17 = true) ∨ (v24 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ (v45 = true) ∨ (v70 = true) := m01357.1
  have c1176 : ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ ¬ (v6 = true) ∨ ¬ (v15 = true) ∨ ¬ (v17 = true) ∨ ¬ (v24 = true) ∨ ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ ¬ (v45 = true) ∨ ¬ (v70 = true) := m01357.2.2.2.2.2.2.2
  have c1177 : (v2 = true) ∨ (v4 = true) ∨ (v7 = true) ∨ (v15 = true) ∨ (v18 = true) ∨ (v25 = true) ∨ (v36 = true) ∨ (v39 = true) ∨ (v46 = true) ∨ (v71 = true) := m01358.1
  have c1184 : ¬ (v2 = true) ∨ ¬ (v4 = true) ∨ ¬ (v7 = true) ∨ ¬ (v15 = true) ∨ ¬ (v18 = true) ∨ ¬ (v25 = true) ∨ ¬ (v36 = true) ∨ ¬ (v39 = true) ∨ ¬ (v46 = true) ∨ ¬ (v71 = true) := m01358.2.2.2.2.2.2.2
  have c1185 : (v2 = true) ∨ (v5 = true) ∨ (v6 = true) ∨ (v16 = true) ∨ (v17 = true) ∨ (v26 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ (v47 = true) ∨ (v72 = true) := m01367.1
  have c1191 : ¬ (v2 = true) ∨ ¬ (v5 = true) ∨ ¬ (v6 = true) ∨ ¬ (v16 = true) ∨ ¬ (v17 = true) ∨ (v26 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ (v47 = true) ∨ (v72 = true) := m01367.2.2.2.2.2.2.1
  have c1192 : ¬ (v2 = true) ∨ ¬ (v5 = true) ∨ ¬ (v6 = true) ∨ ¬ (v16 = true) ∨ ¬ (v17 = true) ∨ ¬ (v26 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ ¬ (v47 = true) ∨ ¬ (v72 = true) := m01367.2.2.2.2.2.2.2
  have c1193 : (v2 = true) ∨ (v5 = true) ∨ (v7 = true) ∨ (v16 = true) ∨ (v18 = true) ∨ (v27 = true) ∨ (v37 = true) ∨ (v39 = true) ∨ (v48 = true) ∨ (v73 = true) := m01368.1
  have c1200 : ¬ (v2 = true) ∨ ¬ (v5 = true) ∨ ¬ (v7 = true) ∨ ¬ (v16 = true) ∨ ¬ (v18 = true) ∨ ¬ (v27 = true) ∨ ¬ (v37 = true) ∨ ¬ (v39 = true) ∨ ¬ (v48 = true) ∨ ¬ (v73 = true) := m01368.2.2.2.2.2.2.2
  have c1201 : (v2 = true) ∨ (v6 = true) ∨ (v7 = true) ∨ (v17 = true) ∨ (v18 = true) ∨ (v28 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ (v49 = true) ∨ (v74 = true) := m01378.1
  have c1208 : ¬ (v2 = true) ∨ ¬ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v17 = true) ∨ ¬ (v18 = true) ∨ ¬ (v28 = true) ∨ ¬ (v38 = true) ∨ ¬ (v39 = true) ∨ ¬ (v49 = true) ∨ ¬ (v74 = true) := m01378.2.2.2.2.2.2.2
  have c1209 : (v3 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ (v19 = true) ∨ (v20 = true) ∨ (v23 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ (v44 = true) ∨ (v75 = true) := m01456.1
  have c1210 : (v3 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ (v19 = true) ∨ (v20 = true) ∨ ¬ (v23 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ ¬ (v44 = true) ∨ ¬ (v75 = true) := m01456.2.1
  have c1212 : (v3 = true) ∨ (v4 = true) ∨ (v5 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ ¬ (v23 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v44 = true) ∨ ¬ (v75 = true) := m01456.2.2.2.1
  have c1215 : ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ (v23 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ (v44 = true) ∨ (v75 = true) := m01456.2.2.2.2.2.2.1
  have c1216 : ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ ¬ (v23 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v44 = true) ∨ ¬ (v75 = true) := m01456.2.2.2.2.2.2.2
  have c1217 : (v3 = true) ∨ (v4 = true) ∨ (v6 = true) ∨ (v19 = true) ∨ (v21 = true) ∨ (v24 = true) ∨ (v40 = true) ∨ (v42 = true) ∨ (v45 = true) ∨ (v76 = true) := m01457.1
  have c1219 : (v3 = true) ∨ (v4 = true) ∨ (v6 = true) ∨ ¬ (v19 = true) ∨ ¬ (v21 = true) ∨ (v24 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ (v45 = true) ∨ (v76 = true) := m01457.2.2.1
  have c1224 : ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v6 = true) ∨ ¬ (v19 = true) ∨ ¬ (v21 = true) ∨ ¬ (v24 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ ¬ (v45 = true) ∨ ¬ (v76 = true) := m01457.2.2.2.2.2.2.2
  have c1225 : (v3 = true) ∨ (v4 = true) ∨ (v7 = true) ∨ (v19 = true) ∨ (v22 = true) ∨ (v25 = true) ∨ (v40 = true) ∨ (v43 = true) ∨ (v46 = true) ∨ (v77 = true) := m01458.1
  have c1232 : ¬ (v3 = true) ∨ ¬ (v4 = true) ∨ ¬ (v7 = true) ∨ ¬ (v19 = true) ∨ ¬ (v22 = true) ∨ ¬ (v25 = true) ∨ ¬ (v40 = true) ∨ ¬ (v43 = true) ∨ ¬ (v46 = true) ∨ ¬ (v77 = true) := m01458.2.2.2.2.2.2.2
  have c1233 : (v3 = true) ∨ (v5 = true) ∨ (v6 = true) ∨ (v20 = true) ∨ (v21 = true) ∨ (v26 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ (v47 = true) ∨ (v78 = true) := m01467.1
  have c1240 : ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ ¬ (v6 = true) ∨ ¬ (v20 = true) ∨ ¬ (v21 = true) ∨ ¬ (v26 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ ¬ (v47 = true) ∨ ¬ (v78 = true) := m01467.2.2.2.2.2.2.2
  have c1241 : (v3 = true) ∨ (v5 = true) ∨ (v7 = true) ∨ (v20 = true) ∨ (v22 = true) ∨ (v27 = true) ∨ (v41 = true) ∨ (v43 = true) ∨ (v48 = true) ∨ (v79 = true) := m01468.1
  have c1248 : ¬ (v3 = true) ∨ ¬ (v5 = true) ∨ ¬ (v7 = true) ∨ ¬ (v20 = true) ∨ ¬ (v22 = true) ∨ ¬ (v27 = true) ∨ ¬ (v41 = true) ∨ ¬ (v43 = true) ∨ ¬ (v48 = true) ∨ ¬ (v79 = true) := m01468.2.2.2.2.2.2.2
  have c1249 : (v3 = true) ∨ (v6 = true) ∨ (v7 = true) ∨ (v21 = true) ∨ (v22 = true) ∨ (v28 = true) ∨ (v42 = true) ∨ (v43 = true) ∨ (v49 = true) ∨ (v80 = true) := m01478.1
  have c1256 : ¬ (v3 = true) ∨ ¬ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v21 = true) ∨ ¬ (v22 = true) ∨ ¬ (v28 = true) ∨ ¬ (v42 = true) ∨ ¬ (v43 = true) ∨ ¬ (v49 = true) ∨ ¬ (v80 = true) := m01478.2.2.2.2.2.2.2
  have c1257 : (v4 = true) ∨ (v5 = true) ∨ (v6 = true) ∨ (v23 = true) ∨ (v24 = true) ∨ (v26 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ (v47 = true) ∨ (v81 = true) := m01567.1
  have c1264 : ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v6 = true) ∨ ¬ (v23 = true) ∨ ¬ (v24 = true) ∨ ¬ (v26 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ ¬ (v47 = true) ∨ ¬ (v81 = true) := m01567.2.2.2.2.2.2.2
  have c1265 : (v4 = true) ∨ (v5 = true) ∨ (v7 = true) ∨ (v23 = true) ∨ (v25 = true) ∨ (v27 = true) ∨ (v44 = true) ∨ (v46 = true) ∨ (v48 = true) ∨ (v82 = true) := m01568.1
  have c1272 : ¬ (v4 = true) ∨ ¬ (v5 = true) ∨ ¬ (v7 = true) ∨ ¬ (v23 = true) ∨ ¬ (v25 = true) ∨ ¬ (v27 = true) ∨ ¬ (v44 = true) ∨ ¬ (v46 = true) ∨ ¬ (v48 = true) ∨ ¬ (v82 = true) := m01568.2.2.2.2.2.2.2
  have c1273 : (v4 = true) ∨ (v6 = true) ∨ (v7 = true) ∨ (v24 = true) ∨ (v25 = true) ∨ (v28 = true) ∨ (v45 = true) ∨ (v46 = true) ∨ (v49 = true) ∨ (v83 = true) := m01578.1
  have c1280 : ¬ (v4 = true) ∨ ¬ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v24 = true) ∨ ¬ (v25 = true) ∨ ¬ (v28 = true) ∨ ¬ (v45 = true) ∨ ¬ (v46 = true) ∨ ¬ (v49 = true) ∨ ¬ (v83 = true) := m01578.2.2.2.2.2.2.2
  have c1281 : (v5 = true) ∨ (v6 = true) ∨ (v7 = true) ∨ (v26 = true) ∨ (v27 = true) ∨ (v28 = true) ∨ (v47 = true) ∨ (v48 = true) ∨ (v49 = true) ∨ (v84 = true) := m01678.1
  have c1288 : ¬ (v5 = true) ∨ ¬ (v6 = true) ∨ ¬ (v7 = true) ∨ ¬ (v26 = true) ∨ ¬ (v27 = true) ∨ ¬ (v28 = true) ∨ ¬ (v47 = true) ∨ ¬ (v48 = true) ∨ ¬ (v49 = true) ∨ ¬ (v84 = true) := m01678.2.2.2.2.2.2.2
  have c1289 : (v8 = true) ∨ (v9 = true) ∨ (v10 = true) ∨ (v14 = true) ∨ (v15 = true) ∨ (v19 = true) ∨ (v50 = true) ∨ (v51 = true) ∨ (v55 = true) ∨ (v65 = true) := m02345.1
  have c1290 : (v8 = true) ∨ (v9 = true) ∨ (v10 = true) ∨ (v14 = true) ∨ (v15 = true) ∨ ¬ (v19 = true) ∨ (v50 = true) ∨ (v51 = true) ∨ ¬ (v55 = true) ∨ ¬ (v65 = true) := m02345.2.1
  have c1291 : (v8 = true) ∨ (v9 = true) ∨ (v10 = true) ∨ ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ (v19 = true) ∨ ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ (v55 = true) ∨ (v65 = true) := m02345.2.2.1
  have c1292 : (v8 = true) ∨ (v9 = true) ∨ (v10 = true) ∨ ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ ¬ (v19 = true) ∨ ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v55 = true) ∨ ¬ (v65 = true) := m02345.2.2.2.1
  have c1293 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ (v14 = true) ∨ (v15 = true) ∨ (v19 = true) ∨ (v50 = true) ∨ (v51 = true) ∨ (v55 = true) ∨ (v65 = true) := m02345.2.2.2.2.1
  have c1294 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ (v14 = true) ∨ (v15 = true) ∨ ¬ (v19 = true) ∨ (v50 = true) ∨ (v51 = true) ∨ ¬ (v55 = true) ∨ ¬ (v65 = true) := m02345.2.2.2.2.2.1
  have c1295 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ (v19 = true) ∨ ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ (v55 = true) ∨ (v65 = true) := m02345.2.2.2.2.2.2.1
  have c1296 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ ¬ (v19 = true) ∨ ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v55 = true) ∨ ¬ (v65 = true) := m02345.2.2.2.2.2.2.2
  have c1297 : (v8 = true) ∨ (v9 = true) ∨ (v11 = true) ∨ (v14 = true) ∨ (v16 = true) ∨ (v20 = true) ∨ (v50 = true) ∨ (v52 = true) ∨ (v56 = true) ∨ (v66 = true) := m02346.1
  have c1298 : (v8 = true) ∨ (v9 = true) ∨ (v11 = true) ∨ (v14 = true) ∨ (v16 = true) ∨ ¬ (v20 = true) ∨ (v50 = true) ∨ (v52 = true) ∨ ¬ (v56 = true) ∨ ¬ (v66 = true) := m02346.2.1
  have c1299 : (v8 = true) ∨ (v9 = true) ∨ (v11 = true) ∨ ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ (v20 = true) ∨ ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ (v56 = true) ∨ (v66 = true) := m02346.2.2.1
  have c1300 : (v8 = true) ∨ (v9 = true) ∨ (v11 = true) ∨ ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ ¬ (v20 = true) ∨ ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v56 = true) ∨ ¬ (v66 = true) := m02346.2.2.2.1
  have c1301 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ (v14 = true) ∨ (v16 = true) ∨ (v20 = true) ∨ (v50 = true) ∨ (v52 = true) ∨ (v56 = true) ∨ (v66 = true) := m02346.2.2.2.2.1
  have c1302 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ (v14 = true) ∨ (v16 = true) ∨ ¬ (v20 = true) ∨ (v50 = true) ∨ (v52 = true) ∨ ¬ (v56 = true) ∨ ¬ (v66 = true) := m02346.2.2.2.2.2.1
  have c1303 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ (v20 = true) ∨ ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ (v56 = true) ∨ (v66 = true) := m02346.2.2.2.2.2.2.1
  have c1304 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ ¬ (v20 = true) ∨ ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v56 = true) ∨ ¬ (v66 = true) := m02346.2.2.2.2.2.2.2
  have c1305 : (v8 = true) ∨ (v9 = true) ∨ (v12 = true) ∨ (v14 = true) ∨ (v17 = true) ∨ (v21 = true) ∨ (v50 = true) ∨ (v53 = true) ∨ (v57 = true) ∨ (v67 = true) := m02347.1
  have c1308 : (v8 = true) ∨ (v9 = true) ∨ (v12 = true) ∨ ¬ (v14 = true) ∨ ¬ (v17 = true) ∨ ¬ (v21 = true) ∨ ¬ (v50 = true) ∨ ¬ (v53 = true) ∨ ¬ (v57 = true) ∨ ¬ (v67 = true) := m02347.2.2.2.1
  have c1312 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v12 = true) ∨ ¬ (v14 = true) ∨ ¬ (v17 = true) ∨ ¬ (v21 = true) ∨ ¬ (v50 = true) ∨ ¬ (v53 = true) ∨ ¬ (v57 = true) ∨ ¬ (v67 = true) := m02347.2.2.2.2.2.2.2
  have c1313 : (v8 = true) ∨ (v9 = true) ∨ (v13 = true) ∨ (v14 = true) ∨ (v18 = true) ∨ (v22 = true) ∨ (v50 = true) ∨ (v54 = true) ∨ (v58 = true) ∨ (v68 = true) := m02348.1
  have c1320 : ¬ (v8 = true) ∨ ¬ (v9 = true) ∨ ¬ (v13 = true) ∨ ¬ (v14 = true) ∨ ¬ (v18 = true) ∨ ¬ (v22 = true) ∨ ¬ (v50 = true) ∨ ¬ (v54 = true) ∨ ¬ (v58 = true) ∨ ¬ (v68 = true) := m02348.2.2.2.2.2.2.2
  have c1321 : (v8 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ (v23 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ (v59 = true) ∨ (v69 = true) := m02356.1
  have c1322 : (v8 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ ¬ (v23 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ ¬ (v59 = true) ∨ ¬ (v69 = true) := m02356.2.1
  have c1323 : (v8 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ (v23 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ (v59 = true) ∨ (v69 = true) := m02356.2.2.1
  have c1327 : ¬ (v8 = true) ∨ ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ (v23 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ (v59 = true) ∨ (v69 = true) := m02356.2.2.2.2.2.2.1
  have c1328 : ¬ (v8 = true) ∨ ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ ¬ (v23 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v59 = true) ∨ ¬ (v69 = true) := m02356.2.2.2.2.2.2.2
  have c1329 : (v8 = true) ∨ (v10 = true) ∨ (v12 = true) ∨ (v15 = true) ∨ (v17 = true) ∨ (v24 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ (v60 = true) ∨ (v70 = true) := m02357.1
  have c1336 : ¬ (v8 = true) ∨ ¬ (v10 = true) ∨ ¬ (v12 = true) ∨ ¬ (v15 = true) ∨ ¬ (v17 = true) ∨ ¬ (v24 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ ¬ (v60 = true) ∨ ¬ (v70 = true) := m02357.2.2.2.2.2.2.2
  have c1337 : (v8 = true) ∨ (v10 = true) ∨ (v13 = true) ∨ (v15 = true) ∨ (v18 = true) ∨ (v25 = true) ∨ (v51 = true) ∨ (v54 = true) ∨ (v61 = true) ∨ (v71 = true) := m02358.1
  have c1344 : ¬ (v8 = true) ∨ ¬ (v10 = true) ∨ ¬ (v13 = true) ∨ ¬ (v15 = true) ∨ ¬ (v18 = true) ∨ ¬ (v25 = true) ∨ ¬ (v51 = true) ∨ ¬ (v54 = true) ∨ ¬ (v61 = true) ∨ ¬ (v71 = true) := m02358.2.2.2.2.2.2.2
  have c1345 : (v8 = true) ∨ (v11 = true) ∨ (v12 = true) ∨ (v16 = true) ∨ (v17 = true) ∨ (v26 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ (v62 = true) ∨ (v72 = true) := m02367.1
  have c1352 : ¬ (v8 = true) ∨ ¬ (v11 = true) ∨ ¬ (v12 = true) ∨ ¬ (v16 = true) ∨ ¬ (v17 = true) ∨ ¬ (v26 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v62 = true) ∨ ¬ (v72 = true) := m02367.2.2.2.2.2.2.2
  have c1353 : (v8 = true) ∨ (v11 = true) ∨ (v13 = true) ∨ (v16 = true) ∨ (v18 = true) ∨ (v27 = true) ∨ (v52 = true) ∨ (v54 = true) ∨ (v63 = true) ∨ (v73 = true) := m02368.1
  have c1360 : ¬ (v8 = true) ∨ ¬ (v11 = true) ∨ ¬ (v13 = true) ∨ ¬ (v16 = true) ∨ ¬ (v18 = true) ∨ ¬ (v27 = true) ∨ ¬ (v52 = true) ∨ ¬ (v54 = true) ∨ ¬ (v63 = true) ∨ ¬ (v73 = true) := m02368.2.2.2.2.2.2.2
  have c1361 : (v8 = true) ∨ (v12 = true) ∨ (v13 = true) ∨ (v17 = true) ∨ (v18 = true) ∨ (v28 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ (v64 = true) ∨ (v74 = true) := m02378.1
  have c1368 : ¬ (v8 = true) ∨ ¬ (v12 = true) ∨ ¬ (v13 = true) ∨ ¬ (v17 = true) ∨ ¬ (v18 = true) ∨ ¬ (v28 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ ¬ (v64 = true) ∨ ¬ (v74 = true) := m02378.2.2.2.2.2.2.2
  have c1369 : (v9 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ (v19 = true) ∨ (v20 = true) ∨ (v23 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ (v59 = true) ∨ (v75 = true) := m02456.1
  have c1370 : (v9 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ (v19 = true) ∨ (v20 = true) ∨ ¬ (v23 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ ¬ (v59 = true) ∨ ¬ (v75 = true) := m02456.2.1
  have c1371 : (v9 = true) ∨ (v10 = true) ∨ (v11 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ (v23 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ (v59 = true) ∨ (v75 = true) := m02456.2.2.1
  have c1375 : ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ (v23 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ (v59 = true) ∨ (v75 = true) := m02456.2.2.2.2.2.2.1
  have c1376 : ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ ¬ (v23 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v59 = true) ∨ ¬ (v75 = true) := m02456.2.2.2.2.2.2.2
  have c1377 : (v9 = true) ∨ (v10 = true) ∨ (v12 = true) ∨ (v19 = true) ∨ (v21 = true) ∨ (v24 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ (v60 = true) ∨ (v76 = true) := m02457.1
  have c1384 : ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ ¬ (v12 = true) ∨ ¬ (v19 = true) ∨ ¬ (v21 = true) ∨ ¬ (v24 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v60 = true) ∨ ¬ (v76 = true) := m02457.2.2.2.2.2.2.2
  have c1385 : (v9 = true) ∨ (v10 = true) ∨ (v13 = true) ∨ (v19 = true) ∨ (v22 = true) ∨ (v25 = true) ∨ (v55 = true) ∨ (v58 = true) ∨ (v61 = true) ∨ (v77 = true) := m02458.1
  have c1392 : ¬ (v9 = true) ∨ ¬ (v10 = true) ∨ ¬ (v13 = true) ∨ ¬ (v19 = true) ∨ ¬ (v22 = true) ∨ ¬ (v25 = true) ∨ ¬ (v55 = true) ∨ ¬ (v58 = true) ∨ ¬ (v61 = true) ∨ ¬ (v77 = true) := m02458.2.2.2.2.2.2.2
  have c1393 : (v9 = true) ∨ (v11 = true) ∨ (v12 = true) ∨ (v20 = true) ∨ (v21 = true) ∨ (v26 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ (v62 = true) ∨ (v78 = true) := m02467.1
  have c1400 : ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ ¬ (v12 = true) ∨ ¬ (v20 = true) ∨ ¬ (v21 = true) ∨ ¬ (v26 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v62 = true) ∨ ¬ (v78 = true) := m02467.2.2.2.2.2.2.2
  have c1401 : (v9 = true) ∨ (v11 = true) ∨ (v13 = true) ∨ (v20 = true) ∨ (v22 = true) ∨ (v27 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ (v63 = true) ∨ (v79 = true) := m02468.1
  have c1408 : ¬ (v9 = true) ∨ ¬ (v11 = true) ∨ ¬ (v13 = true) ∨ ¬ (v20 = true) ∨ ¬ (v22 = true) ∨ ¬ (v27 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ ¬ (v63 = true) ∨ ¬ (v79 = true) := m02468.2.2.2.2.2.2.2
  have c1409 : (v9 = true) ∨ (v12 = true) ∨ (v13 = true) ∨ (v21 = true) ∨ (v22 = true) ∨ (v28 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ (v64 = true) ∨ (v80 = true) := m02478.1
  have c1416 : ¬ (v9 = true) ∨ ¬ (v12 = true) ∨ ¬ (v13 = true) ∨ ¬ (v21 = true) ∨ ¬ (v22 = true) ∨ ¬ (v28 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ ¬ (v64 = true) ∨ ¬ (v80 = true) := m02478.2.2.2.2.2.2.2
  have c1417 : (v10 = true) ∨ (v11 = true) ∨ (v12 = true) ∨ (v23 = true) ∨ (v24 = true) ∨ (v26 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ (v62 = true) ∨ (v81 = true) := m02567.1
  have c1424 : ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ ¬ (v12 = true) ∨ ¬ (v23 = true) ∨ ¬ (v24 = true) ∨ ¬ (v26 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v81 = true) := m02567.2.2.2.2.2.2.2
  have c1425 : (v10 = true) ∨ (v11 = true) ∨ (v13 = true) ∨ (v23 = true) ∨ (v25 = true) ∨ (v27 = true) ∨ (v59 = true) ∨ (v61 = true) ∨ (v63 = true) ∨ (v82 = true) := m02568.1
  have c1432 : ¬ (v10 = true) ∨ ¬ (v11 = true) ∨ ¬ (v13 = true) ∨ ¬ (v23 = true) ∨ ¬ (v25 = true) ∨ ¬ (v27 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ ¬ (v63 = true) ∨ ¬ (v82 = true) := m02568.2.2.2.2.2.2.2
  have c1433 : (v10 = true) ∨ (v12 = true) ∨ (v13 = true) ∨ (v24 = true) ∨ (v25 = true) ∨ (v28 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ (v64 = true) ∨ (v83 = true) := m02578.1
  have c1440 : ¬ (v10 = true) ∨ ¬ (v12 = true) ∨ ¬ (v13 = true) ∨ ¬ (v24 = true) ∨ ¬ (v25 = true) ∨ ¬ (v28 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v64 = true) ∨ ¬ (v83 = true) := m02578.2.2.2.2.2.2.2
  have c1441 : (v11 = true) ∨ (v12 = true) ∨ (v13 = true) ∨ (v26 = true) ∨ (v27 = true) ∨ (v28 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ (v64 = true) ∨ (v84 = true) := m02678.1
  have c1448 : ¬ (v11 = true) ∨ ¬ (v12 = true) ∨ ¬ (v13 = true) ∨ ¬ (v26 = true) ∨ ¬ (v27 = true) ∨ ¬ (v28 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ ¬ (v64 = true) ∨ ¬ (v84 = true) := m02678.2.2.2.2.2.2.2
  have c1449 : (v14 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ (v19 = true) ∨ (v20 = true) ∨ (v23 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m03456.1
  have c1450 : (v14 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ (v19 = true) ∨ (v20 = true) ∨ ¬ (v23 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m03456.2.1
  have c1451 : (v14 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ (v23 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m03456.2.2.1
  have c1452 : (v14 = true) ∨ (v15 = true) ∨ (v16 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ ¬ (v23 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m03456.2.2.2.1
  have c1455 : ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ (v23 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m03456.2.2.2.2.2.2.1
  have c1456 : ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ ¬ (v23 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m03456.2.2.2.2.2.2.2
  have c1457 : (v14 = true) ∨ (v15 = true) ∨ (v17 = true) ∨ (v19 = true) ∨ (v21 = true) ∨ (v24 = true) ∨ (v65 = true) ∨ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m03457.1
  have c1464 : ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ ¬ (v17 = true) ∨ ¬ (v19 = true) ∨ ¬ (v21 = true) ∨ ¬ (v24 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v70 = true) ∨ ¬ (v76 = true) := m03457.2.2.2.2.2.2.2
  have c1465 : (v14 = true) ∨ (v15 = true) ∨ (v18 = true) ∨ (v19 = true) ∨ (v22 = true) ∨ (v25 = true) ∨ (v65 = true) ∨ (v68 = true) ∨ (v71 = true) ∨ (v77 = true) := m03458.1
  have c1472 : ¬ (v14 = true) ∨ ¬ (v15 = true) ∨ ¬ (v18 = true) ∨ ¬ (v19 = true) ∨ ¬ (v22 = true) ∨ ¬ (v25 = true) ∨ ¬ (v65 = true) ∨ ¬ (v68 = true) ∨ ¬ (v71 = true) ∨ ¬ (v77 = true) := m03458.2.2.2.2.2.2.2
  have c1473 : (v14 = true) ∨ (v16 = true) ∨ (v17 = true) ∨ (v20 = true) ∨ (v21 = true) ∨ (v26 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m03467.1
  have c1479 : ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ ¬ (v17 = true) ∨ ¬ (v20 = true) ∨ ¬ (v21 = true) ∨ (v26 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m03467.2.2.2.2.2.2.1
  have c1480 : ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ ¬ (v17 = true) ∨ ¬ (v20 = true) ∨ ¬ (v21 = true) ∨ ¬ (v26 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m03467.2.2.2.2.2.2.2
  have c1481 : (v14 = true) ∨ (v16 = true) ∨ (v18 = true) ∨ (v20 = true) ∨ (v22 = true) ∨ (v27 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ (v73 = true) ∨ (v79 = true) := m03468.1
  have c1484 : (v14 = true) ∨ (v16 = true) ∨ (v18 = true) ∨ ¬ (v20 = true) ∨ ¬ (v22 = true) ∨ ¬ (v27 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ ¬ (v73 = true) ∨ ¬ (v79 = true) := m03468.2.2.2.1
  have c1488 : ¬ (v14 = true) ∨ ¬ (v16 = true) ∨ ¬ (v18 = true) ∨ ¬ (v20 = true) ∨ ¬ (v22 = true) ∨ ¬ (v27 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ ¬ (v73 = true) ∨ ¬ (v79 = true) := m03468.2.2.2.2.2.2.2
  have c1489 : (v14 = true) ∨ (v17 = true) ∨ (v18 = true) ∨ (v21 = true) ∨ (v22 = true) ∨ (v28 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v74 = true) ∨ (v80 = true) := m03478.1
  have c1496 : ¬ (v14 = true) ∨ ¬ (v17 = true) ∨ ¬ (v18 = true) ∨ ¬ (v21 = true) ∨ ¬ (v22 = true) ∨ ¬ (v28 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v74 = true) ∨ ¬ (v80 = true) := m03478.2.2.2.2.2.2.2
  have c1497 : (v15 = true) ∨ (v16 = true) ∨ (v17 = true) ∨ (v23 = true) ∨ (v24 = true) ∨ (v26 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m03567.1
  have c1504 : ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ ¬ (v17 = true) ∨ ¬ (v23 = true) ∨ ¬ (v24 = true) ∨ ¬ (v26 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m03567.2.2.2.2.2.2.2
  have c1505 : (v15 = true) ∨ (v16 = true) ∨ (v18 = true) ∨ (v23 = true) ∨ (v25 = true) ∨ (v27 = true) ∨ (v69 = true) ∨ (v71 = true) ∨ (v73 = true) ∨ (v82 = true) := m03568.1
  have c1512 : ¬ (v15 = true) ∨ ¬ (v16 = true) ∨ ¬ (v18 = true) ∨ ¬ (v23 = true) ∨ ¬ (v25 = true) ∨ ¬ (v27 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ ¬ (v73 = true) ∨ ¬ (v82 = true) := m03568.2.2.2.2.2.2.2
  have c1513 : (v15 = true) ∨ (v17 = true) ∨ (v18 = true) ∨ (v24 = true) ∨ (v25 = true) ∨ (v28 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ (v74 = true) ∨ (v83 = true) := m03578.1
  have c1520 : ¬ (v15 = true) ∨ ¬ (v17 = true) ∨ ¬ (v18 = true) ∨ ¬ (v24 = true) ∨ ¬ (v25 = true) ∨ ¬ (v28 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v83 = true) := m03578.2.2.2.2.2.2.2
  have c1521 : (v16 = true) ∨ (v17 = true) ∨ (v18 = true) ∨ (v26 = true) ∨ (v27 = true) ∨ (v28 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ (v74 = true) ∨ (v84 = true) := m03678.1
  have c1528 : ¬ (v16 = true) ∨ ¬ (v17 = true) ∨ ¬ (v18 = true) ∨ ¬ (v26 = true) ∨ ¬ (v27 = true) ∨ ¬ (v28 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v84 = true) := m03678.2.2.2.2.2.2.2
  have c1529 : (v19 = true) ∨ (v20 = true) ∨ (v21 = true) ∨ (v23 = true) ∨ (v24 = true) ∨ (v26 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m04567.1
  have c1536 : ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ ¬ (v21 = true) ∨ ¬ (v23 = true) ∨ ¬ (v24 = true) ∨ ¬ (v26 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m04567.2.2.2.2.2.2.2
  have c1537 : (v19 = true) ∨ (v20 = true) ∨ (v22 = true) ∨ (v23 = true) ∨ (v25 = true) ∨ (v27 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m04568.1
  have c1544 : ¬ (v19 = true) ∨ ¬ (v20 = true) ∨ ¬ (v22 = true) ∨ ¬ (v23 = true) ∨ ¬ (v25 = true) ∨ ¬ (v27 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m04568.2.2.2.2.2.2.2
  have c1545 : (v19 = true) ∨ (v21 = true) ∨ (v22 = true) ∨ (v24 = true) ∨ (v25 = true) ∨ (v28 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m04578.1
  have c1552 : ¬ (v19 = true) ∨ ¬ (v21 = true) ∨ ¬ (v22 = true) ∨ ¬ (v24 = true) ∨ ¬ (v25 = true) ∨ ¬ (v28 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m04578.2.2.2.2.2.2.2
  have c1553 : (v20 = true) ∨ (v21 = true) ∨ (v22 = true) ∨ (v26 = true) ∨ (v27 = true) ∨ (v28 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m04678.1
  have c1560 : ¬ (v20 = true) ∨ ¬ (v21 = true) ∨ ¬ (v22 = true) ∨ ¬ (v26 = true) ∨ ¬ (v27 = true) ∨ ¬ (v28 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m04678.2.2.2.2.2.2.2
  have c1561 : (v23 = true) ∨ (v24 = true) ∨ (v25 = true) ∨ (v26 = true) ∨ (v27 = true) ∨ (v28 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m05678.1
  have c1568 : ¬ (v23 = true) ∨ ¬ (v24 = true) ∨ ¬ (v25 = true) ∨ ¬ (v26 = true) ∨ ¬ (v27 = true) ∨ ¬ (v28 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m05678.2.2.2.2.2.2.2
  have c1569 : (v29 = true) ∨ (v30 = true) ∨ (v31 = true) ∨ (v35 = true) ∨ (v36 = true) ∨ (v40 = true) ∨ (v50 = true) ∨ (v51 = true) ∨ (v55 = true) ∨ (v65 = true) := m12345.1
  have c1570 : (v29 = true) ∨ (v30 = true) ∨ (v31 = true) ∨ (v35 = true) ∨ (v36 = true) ∨ ¬ (v40 = true) ∨ (v50 = true) ∨ (v51 = true) ∨ ¬ (v55 = true) ∨ ¬ (v65 = true) := m12345.2.1
  have c1571 : (v29 = true) ∨ (v30 = true) ∨ (v31 = true) ∨ ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ (v40 = true) ∨ ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ (v55 = true) ∨ (v65 = true) := m12345.2.2.1
  have c1572 : (v29 = true) ∨ (v30 = true) ∨ (v31 = true) ∨ ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v40 = true) ∨ ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v55 = true) ∨ ¬ (v65 = true) := m12345.2.2.2.1
  have c1573 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ (v35 = true) ∨ (v36 = true) ∨ (v40 = true) ∨ (v50 = true) ∨ (v51 = true) ∨ (v55 = true) ∨ (v65 = true) := m12345.2.2.2.2.1
  have c1574 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ (v35 = true) ∨ (v36 = true) ∨ ¬ (v40 = true) ∨ (v50 = true) ∨ (v51 = true) ∨ ¬ (v55 = true) ∨ ¬ (v65 = true) := m12345.2.2.2.2.2.1
  have c1575 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ (v40 = true) ∨ ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ (v55 = true) ∨ (v65 = true) := m12345.2.2.2.2.2.2.1
  have c1576 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v40 = true) ∨ ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v55 = true) ∨ ¬ (v65 = true) := m12345.2.2.2.2.2.2.2
  have c1577 : (v29 = true) ∨ (v30 = true) ∨ (v32 = true) ∨ (v35 = true) ∨ (v37 = true) ∨ (v41 = true) ∨ (v50 = true) ∨ (v52 = true) ∨ (v56 = true) ∨ (v66 = true) := m12346.1
  have c1578 : (v29 = true) ∨ (v30 = true) ∨ (v32 = true) ∨ (v35 = true) ∨ (v37 = true) ∨ ¬ (v41 = true) ∨ (v50 = true) ∨ (v52 = true) ∨ ¬ (v56 = true) ∨ ¬ (v66 = true) := m12346.2.1
  have c1579 : (v29 = true) ∨ (v30 = true) ∨ (v32 = true) ∨ ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ (v41 = true) ∨ ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ (v56 = true) ∨ (v66 = true) := m12346.2.2.1
  have c1580 : (v29 = true) ∨ (v30 = true) ∨ (v32 = true) ∨ ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v41 = true) ∨ ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v56 = true) ∨ ¬ (v66 = true) := m12346.2.2.2.1
  have c1581 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ (v35 = true) ∨ (v37 = true) ∨ (v41 = true) ∨ (v50 = true) ∨ (v52 = true) ∨ (v56 = true) ∨ (v66 = true) := m12346.2.2.2.2.1
  have c1582 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ (v35 = true) ∨ (v37 = true) ∨ ¬ (v41 = true) ∨ (v50 = true) ∨ (v52 = true) ∨ ¬ (v56 = true) ∨ ¬ (v66 = true) := m12346.2.2.2.2.2.1
  have c1583 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ (v41 = true) ∨ ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ (v56 = true) ∨ (v66 = true) := m12346.2.2.2.2.2.2.1
  have c1584 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v41 = true) ∨ ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v56 = true) ∨ ¬ (v66 = true) := m12346.2.2.2.2.2.2.2
  have c1585 : (v29 = true) ∨ (v30 = true) ∨ (v33 = true) ∨ (v35 = true) ∨ (v38 = true) ∨ (v42 = true) ∨ (v50 = true) ∨ (v53 = true) ∨ (v57 = true) ∨ (v67 = true) := m12347.1
  have c1587 : (v29 = true) ∨ (v30 = true) ∨ (v33 = true) ∨ ¬ (v35 = true) ∨ ¬ (v38 = true) ∨ (v42 = true) ∨ ¬ (v50 = true) ∨ ¬ (v53 = true) ∨ (v57 = true) ∨ (v67 = true) := m12347.2.2.1
  have c1588 : (v29 = true) ∨ (v30 = true) ∨ (v33 = true) ∨ ¬ (v35 = true) ∨ ¬ (v38 = true) ∨ ¬ (v42 = true) ∨ ¬ (v50 = true) ∨ ¬ (v53 = true) ∨ ¬ (v57 = true) ∨ ¬ (v67 = true) := m12347.2.2.2.1
  have c1589 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v33 = true) ∨ (v35 = true) ∨ (v38 = true) ∨ (v42 = true) ∨ (v50 = true) ∨ (v53 = true) ∨ (v57 = true) ∨ (v67 = true) := m12347.2.2.2.2.1
  have c1590 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v33 = true) ∨ (v35 = true) ∨ (v38 = true) ∨ ¬ (v42 = true) ∨ (v50 = true) ∨ (v53 = true) ∨ ¬ (v57 = true) ∨ ¬ (v67 = true) := m12347.2.2.2.2.2.1
  have c1592 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v33 = true) ∨ ¬ (v35 = true) ∨ ¬ (v38 = true) ∨ ¬ (v42 = true) ∨ ¬ (v50 = true) ∨ ¬ (v53 = true) ∨ ¬ (v57 = true) ∨ ¬ (v67 = true) := m12347.2.2.2.2.2.2.2
  have c1593 : (v29 = true) ∨ (v30 = true) ∨ (v34 = true) ∨ (v35 = true) ∨ (v39 = true) ∨ (v43 = true) ∨ (v50 = true) ∨ (v54 = true) ∨ (v58 = true) ∨ (v68 = true) := m12348.1
  have c1596 : (v29 = true) ∨ (v30 = true) ∨ (v34 = true) ∨ ¬ (v35 = true) ∨ ¬ (v39 = true) ∨ ¬ (v43 = true) ∨ ¬ (v50 = true) ∨ ¬ (v54 = true) ∨ ¬ (v58 = true) ∨ ¬ (v68 = true) := m12348.2.2.2.1
  have c1600 : ¬ (v29 = true) ∨ ¬ (v30 = true) ∨ ¬ (v34 = true) ∨ ¬ (v35 = true) ∨ ¬ (v39 = true) ∨ ¬ (v43 = true) ∨ ¬ (v50 = true) ∨ ¬ (v54 = true) ∨ ¬ (v58 = true) ∨ ¬ (v68 = true) := m12348.2.2.2.2.2.2.2
  have c1601 : (v29 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ (v44 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ (v59 = true) ∨ (v69 = true) := m12356.1
  have c1602 : (v29 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ ¬ (v44 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ ¬ (v59 = true) ∨ ¬ (v69 = true) := m12356.2.1
  have c1603 : (v29 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ (v44 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ (v59 = true) ∨ (v69 = true) := m12356.2.2.1
  have c1604 : (v29 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v44 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v59 = true) ∨ ¬ (v69 = true) := m12356.2.2.2.1
  have c1605 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ (v44 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ (v59 = true) ∨ (v69 = true) := m12356.2.2.2.2.1
  have c1606 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ ¬ (v44 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ ¬ (v59 = true) ∨ ¬ (v69 = true) := m12356.2.2.2.2.2.1
  have c1607 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ (v44 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ (v59 = true) ∨ (v69 = true) := m12356.2.2.2.2.2.2.1
  have c1608 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v44 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v59 = true) ∨ ¬ (v69 = true) := m12356.2.2.2.2.2.2.2
  have c1609 : (v29 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ (v45 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ (v60 = true) ∨ (v70 = true) := m12357.1
  have c1610 : (v29 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ ¬ (v45 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ ¬ (v60 = true) ∨ ¬ (v70 = true) := m12357.2.1
  have c1611 : (v29 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ (v45 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ (v60 = true) ∨ (v70 = true) := m12357.2.2.1
  have c1612 : (v29 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ ¬ (v45 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ ¬ (v60 = true) ∨ ¬ (v70 = true) := m12357.2.2.2.1
  have c1613 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ (v45 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ (v60 = true) ∨ (v70 = true) := m12357.2.2.2.2.1
  have c1614 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ ¬ (v45 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ ¬ (v60 = true) ∨ ¬ (v70 = true) := m12357.2.2.2.2.2.1
  have c1615 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ (v45 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ (v60 = true) ∨ (v70 = true) := m12357.2.2.2.2.2.2.1
  have c1616 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ ¬ (v45 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ ¬ (v60 = true) ∨ ¬ (v70 = true) := m12357.2.2.2.2.2.2.2
  have c1617 : (v29 = true) ∨ (v31 = true) ∨ (v34 = true) ∨ (v36 = true) ∨ (v39 = true) ∨ (v46 = true) ∨ (v51 = true) ∨ (v54 = true) ∨ (v61 = true) ∨ (v71 = true) := m12358.1
  have c1620 : (v29 = true) ∨ (v31 = true) ∨ (v34 = true) ∨ ¬ (v36 = true) ∨ ¬ (v39 = true) ∨ ¬ (v46 = true) ∨ ¬ (v51 = true) ∨ ¬ (v54 = true) ∨ ¬ (v61 = true) ∨ ¬ (v71 = true) := m12358.2.2.2.1
  have c1624 : ¬ (v29 = true) ∨ ¬ (v31 = true) ∨ ¬ (v34 = true) ∨ ¬ (v36 = true) ∨ ¬ (v39 = true) ∨ ¬ (v46 = true) ∨ ¬ (v51 = true) ∨ ¬ (v54 = true) ∨ ¬ (v61 = true) ∨ ¬ (v71 = true) := m12358.2.2.2.2.2.2.2
  have c1625 : (v29 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ (v47 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ (v62 = true) ∨ (v72 = true) := m12367.1
  have c1626 : (v29 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ ¬ (v47 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ ¬ (v62 = true) ∨ ¬ (v72 = true) := m12367.2.1
  have c1627 : (v29 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ (v47 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ (v62 = true) ∨ (v72 = true) := m12367.2.2.1
  have c1628 : (v29 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ ¬ (v47 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v62 = true) ∨ ¬ (v72 = true) := m12367.2.2.2.1
  have c1629 : ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ (v47 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ (v62 = true) ∨ (v72 = true) := m12367.2.2.2.2.1
  have c1630 : ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ ¬ (v47 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ ¬ (v62 = true) ∨ ¬ (v72 = true) := m12367.2.2.2.2.2.1
  have c1631 : ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ (v47 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ (v62 = true) ∨ (v72 = true) := m12367.2.2.2.2.2.2.1
  have c1632 : ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ ¬ (v47 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v62 = true) ∨ ¬ (v72 = true) := m12367.2.2.2.2.2.2.2
  have c1633 : (v29 = true) ∨ (v32 = true) ∨ (v34 = true) ∨ (v37 = true) ∨ (v39 = true) ∨ (v48 = true) ∨ (v52 = true) ∨ (v54 = true) ∨ (v63 = true) ∨ (v73 = true) := m12368.1
  have c1640 : ¬ (v29 = true) ∨ ¬ (v32 = true) ∨ ¬ (v34 = true) ∨ ¬ (v37 = true) ∨ ¬ (v39 = true) ∨ ¬ (v48 = true) ∨ ¬ (v52 = true) ∨ ¬ (v54 = true) ∨ ¬ (v63 = true) ∨ ¬ (v73 = true) := m12368.2.2.2.2.2.2.2
  have c1641 : (v29 = true) ∨ (v33 = true) ∨ (v34 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ (v49 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ (v64 = true) ∨ (v74 = true) := m12378.1
  have c1648 : ¬ (v29 = true) ∨ ¬ (v33 = true) ∨ ¬ (v34 = true) ∨ ¬ (v38 = true) ∨ ¬ (v39 = true) ∨ ¬ (v49 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ ¬ (v64 = true) ∨ ¬ (v74 = true) := m12378.2.2.2.2.2.2.2
  have c1649 : (v30 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ (v44 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ (v59 = true) ∨ (v75 = true) := m12456.1
  have c1650 : (v30 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ ¬ (v44 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ ¬ (v59 = true) ∨ ¬ (v75 = true) := m12456.2.1
  have c1651 : (v30 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ (v44 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ (v59 = true) ∨ (v75 = true) := m12456.2.2.1
  have c1652 : (v30 = true) ∨ (v31 = true) ∨ (v32 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v44 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v59 = true) ∨ ¬ (v75 = true) := m12456.2.2.2.1
  have c1653 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ (v44 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ (v59 = true) ∨ (v75 = true) := m12456.2.2.2.2.1
  have c1654 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ ¬ (v44 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ ¬ (v59 = true) ∨ ¬ (v75 = true) := m12456.2.2.2.2.2.1
  have c1655 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ (v44 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ (v59 = true) ∨ (v75 = true) := m12456.2.2.2.2.2.2.1
  have c1656 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v44 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v59 = true) ∨ ¬ (v75 = true) := m12456.2.2.2.2.2.2.2
  have c1657 : (v30 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ (v40 = true) ∨ (v42 = true) ∨ (v45 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ (v60 = true) ∨ (v76 = true) := m12457.1
  have c1658 : (v30 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ (v40 = true) ∨ (v42 = true) ∨ ¬ (v45 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ ¬ (v60 = true) ∨ ¬ (v76 = true) := m12457.2.1
  have c1659 : (v30 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ (v45 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ (v60 = true) ∨ (v76 = true) := m12457.2.2.1
  have c1660 : (v30 = true) ∨ (v31 = true) ∨ (v33 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ ¬ (v45 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v60 = true) ∨ ¬ (v76 = true) := m12457.2.2.2.1
  have c1661 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ (v40 = true) ∨ (v42 = true) ∨ (v45 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ (v60 = true) ∨ (v76 = true) := m12457.2.2.2.2.1
  have c1662 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ (v40 = true) ∨ (v42 = true) ∨ ¬ (v45 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ ¬ (v60 = true) ∨ ¬ (v76 = true) := m12457.2.2.2.2.2.1
  have c1663 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ (v45 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ (v60 = true) ∨ (v76 = true) := m12457.2.2.2.2.2.2.1
  have c1664 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ ¬ (v45 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v60 = true) ∨ ¬ (v76 = true) := m12457.2.2.2.2.2.2.2
  have c1665 : (v30 = true) ∨ (v31 = true) ∨ (v34 = true) ∨ (v40 = true) ∨ (v43 = true) ∨ (v46 = true) ∨ (v55 = true) ∨ (v58 = true) ∨ (v61 = true) ∨ (v77 = true) := m12458.1
  have c1672 : ¬ (v30 = true) ∨ ¬ (v31 = true) ∨ ¬ (v34 = true) ∨ ¬ (v40 = true) ∨ ¬ (v43 = true) ∨ ¬ (v46 = true) ∨ ¬ (v55 = true) ∨ ¬ (v58 = true) ∨ ¬ (v61 = true) ∨ ¬ (v77 = true) := m12458.2.2.2.2.2.2.2
  have c1673 : (v30 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ (v47 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ (v62 = true) ∨ (v78 = true) := m12467.1
  have c1674 : (v30 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ ¬ (v47 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ ¬ (v62 = true) ∨ ¬ (v78 = true) := m12467.2.1
  have c1675 : (v30 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ (v47 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ (v62 = true) ∨ (v78 = true) := m12467.2.2.1
  have c1676 : (v30 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ ¬ (v47 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v62 = true) ∨ ¬ (v78 = true) := m12467.2.2.2.1
  have c1677 : ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ (v47 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ (v62 = true) ∨ (v78 = true) := m12467.2.2.2.2.1
  have c1678 : ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ ¬ (v47 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ ¬ (v62 = true) ∨ ¬ (v78 = true) := m12467.2.2.2.2.2.1
  have c1679 : ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ (v47 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ (v62 = true) ∨ (v78 = true) := m12467.2.2.2.2.2.2.1
  have c1680 : ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ ¬ (v47 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v62 = true) ∨ ¬ (v78 = true) := m12467.2.2.2.2.2.2.2
  have c1681 : (v30 = true) ∨ (v32 = true) ∨ (v34 = true) ∨ (v41 = true) ∨ (v43 = true) ∨ (v48 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ (v63 = true) ∨ (v79 = true) := m12468.1
  have c1684 : (v30 = true) ∨ (v32 = true) ∨ (v34 = true) ∨ ¬ (v41 = true) ∨ ¬ (v43 = true) ∨ ¬ (v48 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ ¬ (v63 = true) ∨ ¬ (v79 = true) := m12468.2.2.2.1
  have c1685 : ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v34 = true) ∨ (v41 = true) ∨ (v43 = true) ∨ (v48 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ (v63 = true) ∨ (v79 = true) := m12468.2.2.2.2.1
  have c1688 : ¬ (v30 = true) ∨ ¬ (v32 = true) ∨ ¬ (v34 = true) ∨ ¬ (v41 = true) ∨ ¬ (v43 = true) ∨ ¬ (v48 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ ¬ (v63 = true) ∨ ¬ (v79 = true) := m12468.2.2.2.2.2.2.2
  have c1689 : (v30 = true) ∨ (v33 = true) ∨ (v34 = true) ∨ (v42 = true) ∨ (v43 = true) ∨ (v49 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ (v64 = true) ∨ (v80 = true) := m12478.1
  have c1696 : ¬ (v30 = true) ∨ ¬ (v33 = true) ∨ ¬ (v34 = true) ∨ ¬ (v42 = true) ∨ ¬ (v43 = true) ∨ ¬ (v49 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ ¬ (v64 = true) ∨ ¬ (v80 = true) := m12478.2.2.2.2.2.2.2
  have c1697 : (v31 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ (v47 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ (v62 = true) ∨ (v81 = true) := m12567.1
  have c1698 : (v31 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ ¬ (v47 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v81 = true) := m12567.2.1
  have c1699 : (v31 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ (v47 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ (v62 = true) ∨ (v81 = true) := m12567.2.2.1
  have c1700 : (v31 = true) ∨ (v32 = true) ∨ (v33 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ ¬ (v47 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v81 = true) := m12567.2.2.2.1
  have c1701 : ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ (v47 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ (v62 = true) ∨ (v81 = true) := m12567.2.2.2.2.1
  have c1702 : ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ ¬ (v47 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v81 = true) := m12567.2.2.2.2.2.1
  have c1703 : ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ (v47 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ (v62 = true) ∨ (v81 = true) := m12567.2.2.2.2.2.2.1
  have c1704 : ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ ¬ (v47 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v81 = true) := m12567.2.2.2.2.2.2.2
  have c1705 : (v31 = true) ∨ (v32 = true) ∨ (v34 = true) ∨ (v44 = true) ∨ (v46 = true) ∨ (v48 = true) ∨ (v59 = true) ∨ (v61 = true) ∨ (v63 = true) ∨ (v82 = true) := m12568.1
  have c1708 : (v31 = true) ∨ (v32 = true) ∨ (v34 = true) ∨ ¬ (v44 = true) ∨ ¬ (v46 = true) ∨ ¬ (v48 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ ¬ (v63 = true) ∨ ¬ (v82 = true) := m12568.2.2.2.1
  have c1712 : ¬ (v31 = true) ∨ ¬ (v32 = true) ∨ ¬ (v34 = true) ∨ ¬ (v44 = true) ∨ ¬ (v46 = true) ∨ ¬ (v48 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ ¬ (v63 = true) ∨ ¬ (v82 = true) := m12568.2.2.2.2.2.2.2
  have c1713 : (v31 = true) ∨ (v33 = true) ∨ (v34 = true) ∨ (v45 = true) ∨ (v46 = true) ∨ (v49 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ (v64 = true) ∨ (v83 = true) := m12578.1
  have c1716 : (v31 = true) ∨ (v33 = true) ∨ (v34 = true) ∨ ¬ (v45 = true) ∨ ¬ (v46 = true) ∨ ¬ (v49 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v64 = true) ∨ ¬ (v83 = true) := m12578.2.2.2.1
  have c1720 : ¬ (v31 = true) ∨ ¬ (v33 = true) ∨ ¬ (v34 = true) ∨ ¬ (v45 = true) ∨ ¬ (v46 = true) ∨ ¬ (v49 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v64 = true) ∨ ¬ (v83 = true) := m12578.2.2.2.2.2.2.2
  have c1721 : (v32 = true) ∨ (v33 = true) ∨ (v34 = true) ∨ (v47 = true) ∨ (v48 = true) ∨ (v49 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ (v64 = true) ∨ (v84 = true) := m12678.1
  have c1728 : ¬ (v32 = true) ∨ ¬ (v33 = true) ∨ ¬ (v34 = true) ∨ ¬ (v47 = true) ∨ ¬ (v48 = true) ∨ ¬ (v49 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ ¬ (v64 = true) ∨ ¬ (v84 = true) := m12678.2.2.2.2.2.2.2
  have c1729 : (v35 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ (v44 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m13456.1
  have c1730 : (v35 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ ¬ (v44 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m13456.2.1
  have c1731 : (v35 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ (v44 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m13456.2.2.1
  have c1732 : (v35 = true) ∨ (v36 = true) ∨ (v37 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v44 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m13456.2.2.2.1
  have c1733 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ (v44 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m13456.2.2.2.2.1
  have c1734 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ (v40 = true) ∨ (v41 = true) ∨ ¬ (v44 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m13456.2.2.2.2.2.1
  have c1735 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ (v44 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m13456.2.2.2.2.2.2.1
  have c1736 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v44 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m13456.2.2.2.2.2.2.2
  have c1737 : (v35 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ (v40 = true) ∨ (v42 = true) ∨ (v45 = true) ∨ (v65 = true) ∨ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m13457.1
  have c1738 : (v35 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ (v40 = true) ∨ (v42 = true) ∨ ¬ (v45 = true) ∨ (v65 = true) ∨ (v67 = true) ∨ ¬ (v70 = true) ∨ ¬ (v76 = true) := m13457.2.1
  have c1739 : (v35 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ (v45 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m13457.2.2.1
  have c1740 : (v35 = true) ∨ (v36 = true) ∨ (v38 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ ¬ (v45 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v70 = true) ∨ ¬ (v76 = true) := m13457.2.2.2.1
  have c1741 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ (v40 = true) ∨ (v42 = true) ∨ (v45 = true) ∨ (v65 = true) ∨ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m13457.2.2.2.2.1
  have c1743 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ (v45 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m13457.2.2.2.2.2.2.1
  have c1744 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ ¬ (v45 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v70 = true) ∨ ¬ (v76 = true) := m13457.2.2.2.2.2.2.2
  have c1745 : (v35 = true) ∨ (v36 = true) ∨ (v39 = true) ∨ (v40 = true) ∨ (v43 = true) ∨ (v46 = true) ∨ (v65 = true) ∨ (v68 = true) ∨ (v71 = true) ∨ (v77 = true) := m13458.1
  have c1751 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v39 = true) ∨ ¬ (v40 = true) ∨ ¬ (v43 = true) ∨ (v46 = true) ∨ ¬ (v65 = true) ∨ ¬ (v68 = true) ∨ (v71 = true) ∨ (v77 = true) := m13458.2.2.2.2.2.2.1
  have c1752 : ¬ (v35 = true) ∨ ¬ (v36 = true) ∨ ¬ (v39 = true) ∨ ¬ (v40 = true) ∨ ¬ (v43 = true) ∨ ¬ (v46 = true) ∨ ¬ (v65 = true) ∨ ¬ (v68 = true) ∨ ¬ (v71 = true) ∨ ¬ (v77 = true) := m13458.2.2.2.2.2.2.2
  have c1753 : (v35 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ (v47 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m13467.1
  have c1754 : (v35 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ ¬ (v47 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m13467.2.1
  have c1755 : (v35 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ (v47 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m13467.2.2.1
  have c1756 : (v35 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ ¬ (v47 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m13467.2.2.2.1
  have c1757 : ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ (v47 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m13467.2.2.2.2.1
  have c1758 : ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ ¬ (v47 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m13467.2.2.2.2.2.1
  have c1759 : ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ (v47 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m13467.2.2.2.2.2.2.1
  have c1760 : ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ ¬ (v47 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m13467.2.2.2.2.2.2.2
  have c1761 : (v35 = true) ∨ (v37 = true) ∨ (v39 = true) ∨ (v41 = true) ∨ (v43 = true) ∨ (v48 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ (v73 = true) ∨ (v79 = true) := m13468.1
  have c1764 : (v35 = true) ∨ (v37 = true) ∨ (v39 = true) ∨ ¬ (v41 = true) ∨ ¬ (v43 = true) ∨ ¬ (v48 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ ¬ (v73 = true) ∨ ¬ (v79 = true) := m13468.2.2.2.1
  have c1765 : ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v39 = true) ∨ (v41 = true) ∨ (v43 = true) ∨ (v48 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ (v73 = true) ∨ (v79 = true) := m13468.2.2.2.2.1
  have c1767 : ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v39 = true) ∨ ¬ (v41 = true) ∨ ¬ (v43 = true) ∨ (v48 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ (v73 = true) ∨ (v79 = true) := m13468.2.2.2.2.2.2.1
  have c1768 : ¬ (v35 = true) ∨ ¬ (v37 = true) ∨ ¬ (v39 = true) ∨ ¬ (v41 = true) ∨ ¬ (v43 = true) ∨ ¬ (v48 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ ¬ (v73 = true) ∨ ¬ (v79 = true) := m13468.2.2.2.2.2.2.2
  have c1769 : (v35 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ (v42 = true) ∨ (v43 = true) ∨ (v49 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v74 = true) ∨ (v80 = true) := m13478.1
  have c1772 : (v35 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ ¬ (v42 = true) ∨ ¬ (v43 = true) ∨ ¬ (v49 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v74 = true) ∨ ¬ (v80 = true) := m13478.2.2.2.1
  have c1773 : ¬ (v35 = true) ∨ ¬ (v38 = true) ∨ ¬ (v39 = true) ∨ (v42 = true) ∨ (v43 = true) ∨ (v49 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v74 = true) ∨ (v80 = true) := m13478.2.2.2.2.1
  have c1776 : ¬ (v35 = true) ∨ ¬ (v38 = true) ∨ ¬ (v39 = true) ∨ ¬ (v42 = true) ∨ ¬ (v43 = true) ∨ ¬ (v49 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v74 = true) ∨ ¬ (v80 = true) := m13478.2.2.2.2.2.2.2
  have c1777 : (v36 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ (v47 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m13567.1
  have c1778 : (v36 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ ¬ (v47 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m13567.2.1
  have c1779 : (v36 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ (v47 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m13567.2.2.1
  have c1780 : (v36 = true) ∨ (v37 = true) ∨ (v38 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ ¬ (v47 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m13567.2.2.2.1
  have c1781 : ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ (v47 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m13567.2.2.2.2.1
  have c1782 : ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ ¬ (v47 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m13567.2.2.2.2.2.1
  have c1783 : ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ (v47 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m13567.2.2.2.2.2.2.1
  have c1784 : ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ ¬ (v47 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m13567.2.2.2.2.2.2.2
  have c1785 : (v36 = true) ∨ (v37 = true) ∨ (v39 = true) ∨ (v44 = true) ∨ (v46 = true) ∨ (v48 = true) ∨ (v69 = true) ∨ (v71 = true) ∨ (v73 = true) ∨ (v82 = true) := m13568.1
  have c1788 : (v36 = true) ∨ (v37 = true) ∨ (v39 = true) ∨ ¬ (v44 = true) ∨ ¬ (v46 = true) ∨ ¬ (v48 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ ¬ (v73 = true) ∨ ¬ (v82 = true) := m13568.2.2.2.1
  have c1792 : ¬ (v36 = true) ∨ ¬ (v37 = true) ∨ ¬ (v39 = true) ∨ ¬ (v44 = true) ∨ ¬ (v46 = true) ∨ ¬ (v48 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ ¬ (v73 = true) ∨ ¬ (v82 = true) := m13568.2.2.2.2.2.2.2
  have c1793 : (v36 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ (v45 = true) ∨ (v46 = true) ∨ (v49 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ (v74 = true) ∨ (v83 = true) := m13578.1
  have c1794 : (v36 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ (v45 = true) ∨ (v46 = true) ∨ ¬ (v49 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v83 = true) := m13578.2.1
  have c1796 : (v36 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ ¬ (v45 = true) ∨ ¬ (v46 = true) ∨ ¬ (v49 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v83 = true) := m13578.2.2.2.1
  have c1800 : ¬ (v36 = true) ∨ ¬ (v38 = true) ∨ ¬ (v39 = true) ∨ ¬ (v45 = true) ∨ ¬ (v46 = true) ∨ ¬ (v49 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v83 = true) := m13578.2.2.2.2.2.2.2
  have c1801 : (v37 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ (v47 = true) ∨ (v48 = true) ∨ (v49 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ (v74 = true) ∨ (v84 = true) := m13678.1
  have c1802 : (v37 = true) ∨ (v38 = true) ∨ (v39 = true) ∨ (v47 = true) ∨ (v48 = true) ∨ ¬ (v49 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v84 = true) := m13678.2.1
  have c1808 : ¬ (v37 = true) ∨ ¬ (v38 = true) ∨ ¬ (v39 = true) ∨ ¬ (v47 = true) ∨ ¬ (v48 = true) ∨ ¬ (v49 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v84 = true) := m13678.2.2.2.2.2.2.2
  have c1809 : (v40 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ (v47 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m14567.1
  have c1810 : (v40 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ ¬ (v47 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m14567.2.1
  have c1811 : (v40 = true) ∨ (v41 = true) ∨ (v42 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ (v47 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m14567.2.2.1
  have c1813 : ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ (v47 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m14567.2.2.2.2.1
  have c1814 : ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ (v44 = true) ∨ (v45 = true) ∨ ¬ (v47 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m14567.2.2.2.2.2.1
  have c1816 : ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ ¬ (v47 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m14567.2.2.2.2.2.2.2
  have c1817 : (v40 = true) ∨ (v41 = true) ∨ (v43 = true) ∨ (v44 = true) ∨ (v46 = true) ∨ (v48 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m14568.1
  have c1818 : (v40 = true) ∨ (v41 = true) ∨ (v43 = true) ∨ (v44 = true) ∨ (v46 = true) ∨ ¬ (v48 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m14568.2.1
  have c1820 : (v40 = true) ∨ (v41 = true) ∨ (v43 = true) ∨ ¬ (v44 = true) ∨ ¬ (v46 = true) ∨ ¬ (v48 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m14568.2.2.2.1
  have c1822 : ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v43 = true) ∨ (v44 = true) ∨ (v46 = true) ∨ ¬ (v48 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m14568.2.2.2.2.2.1
  have c1824 : ¬ (v40 = true) ∨ ¬ (v41 = true) ∨ ¬ (v43 = true) ∨ ¬ (v44 = true) ∨ ¬ (v46 = true) ∨ ¬ (v48 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m14568.2.2.2.2.2.2.2
  have c1825 : (v40 = true) ∨ (v42 = true) ∨ (v43 = true) ∨ (v45 = true) ∨ (v46 = true) ∨ (v49 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m14578.1
  have c1827 : (v40 = true) ∨ (v42 = true) ∨ (v43 = true) ∨ ¬ (v45 = true) ∨ ¬ (v46 = true) ∨ (v49 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m14578.2.2.1
  have c1832 : ¬ (v40 = true) ∨ ¬ (v42 = true) ∨ ¬ (v43 = true) ∨ ¬ (v45 = true) ∨ ¬ (v46 = true) ∨ ¬ (v49 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m14578.2.2.2.2.2.2.2
  have c1833 : (v41 = true) ∨ (v42 = true) ∨ (v43 = true) ∨ (v47 = true) ∨ (v48 = true) ∨ (v49 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m14678.1
  have c1834 : (v41 = true) ∨ (v42 = true) ∨ (v43 = true) ∨ (v47 = true) ∨ (v48 = true) ∨ ¬ (v49 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m14678.2.1
  have c1839 : ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ ¬ (v43 = true) ∨ ¬ (v47 = true) ∨ ¬ (v48 = true) ∨ (v49 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m14678.2.2.2.2.2.2.1
  have c1840 : ¬ (v41 = true) ∨ ¬ (v42 = true) ∨ ¬ (v43 = true) ∨ ¬ (v47 = true) ∨ ¬ (v48 = true) ∨ ¬ (v49 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m14678.2.2.2.2.2.2.2
  have c1841 : (v44 = true) ∨ (v45 = true) ∨ (v46 = true) ∨ (v47 = true) ∨ (v48 = true) ∨ (v49 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m15678.1
  have c1843 : (v44 = true) ∨ (v45 = true) ∨ (v46 = true) ∨ ¬ (v47 = true) ∨ ¬ (v48 = true) ∨ (v49 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m15678.2.2.1
  have c1848 : ¬ (v44 = true) ∨ ¬ (v45 = true) ∨ ¬ (v46 = true) ∨ ¬ (v47 = true) ∨ ¬ (v48 = true) ∨ ¬ (v49 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m15678.2.2.2.2.2.2.2
  have c1849 : (v50 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ (v59 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m23456.1
  have c1850 : (v50 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ ¬ (v59 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m23456.2.1
  have c1851 : (v50 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ (v59 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m23456.2.2.1
  have c1852 : (v50 = true) ∨ (v51 = true) ∨ (v52 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v59 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m23456.2.2.2.1
  have c1853 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ (v59 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m23456.2.2.2.2.1
  have c1854 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ (v55 = true) ∨ (v56 = true) ∨ ¬ (v59 = true) ∨ (v65 = true) ∨ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m23456.2.2.2.2.2.1
  have c1855 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ (v59 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ (v69 = true) ∨ (v75 = true) := m23456.2.2.2.2.2.2.1
  have c1856 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v59 = true) ∨ ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v69 = true) ∨ ¬ (v75 = true) := m23456.2.2.2.2.2.2.2
  have c1857 : (v50 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ (v60 = true) ∨ (v65 = true) ∨ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m23457.1
  have c1858 : (v50 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ ¬ (v60 = true) ∨ (v65 = true) ∨ (v67 = true) ∨ ¬ (v70 = true) ∨ ¬ (v76 = true) := m23457.2.1
  have c1859 : (v50 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ (v60 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m23457.2.2.1
  have c1860 : (v50 = true) ∨ (v51 = true) ∨ (v53 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v60 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v70 = true) ∨ ¬ (v76 = true) := m23457.2.2.2.1
  have c1861 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ (v60 = true) ∨ (v65 = true) ∨ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m23457.2.2.2.2.1
  have c1862 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ (v55 = true) ∨ (v57 = true) ∨ ¬ (v60 = true) ∨ (v65 = true) ∨ (v67 = true) ∨ ¬ (v70 = true) ∨ ¬ (v76 = true) := m23457.2.2.2.2.2.1
  have c1863 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ (v60 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ (v70 = true) ∨ (v76 = true) := m23457.2.2.2.2.2.2.1
  have c1864 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v60 = true) ∨ ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v70 = true) ∨ ¬ (v76 = true) := m23457.2.2.2.2.2.2.2
  have c1865 : (v50 = true) ∨ (v51 = true) ∨ (v54 = true) ∨ (v55 = true) ∨ (v58 = true) ∨ (v61 = true) ∨ (v65 = true) ∨ (v68 = true) ∨ (v71 = true) ∨ (v77 = true) := m23458.1
  have c1868 : (v50 = true) ∨ (v51 = true) ∨ (v54 = true) ∨ ¬ (v55 = true) ∨ ¬ (v58 = true) ∨ ¬ (v61 = true) ∨ ¬ (v65 = true) ∨ ¬ (v68 = true) ∨ ¬ (v71 = true) ∨ ¬ (v77 = true) := m23458.2.2.2.1
  have c1869 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v54 = true) ∨ (v55 = true) ∨ (v58 = true) ∨ (v61 = true) ∨ (v65 = true) ∨ (v68 = true) ∨ (v71 = true) ∨ (v77 = true) := m23458.2.2.2.2.1
  have c1871 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v54 = true) ∨ ¬ (v55 = true) ∨ ¬ (v58 = true) ∨ (v61 = true) ∨ ¬ (v65 = true) ∨ ¬ (v68 = true) ∨ (v71 = true) ∨ (v77 = true) := m23458.2.2.2.2.2.2.1
  have c1872 : ¬ (v50 = true) ∨ ¬ (v51 = true) ∨ ¬ (v54 = true) ∨ ¬ (v55 = true) ∨ ¬ (v58 = true) ∨ ¬ (v61 = true) ∨ ¬ (v65 = true) ∨ ¬ (v68 = true) ∨ ¬ (v71 = true) ∨ ¬ (v77 = true) := m23458.2.2.2.2.2.2.2
  have c1873 : (v50 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ (v62 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m23467.1
  have c1874 : (v50 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ ¬ (v62 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m23467.2.1
  have c1875 : (v50 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ (v62 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m23467.2.2.1
  have c1876 : (v50 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v62 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m23467.2.2.2.1
  have c1877 : ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ (v62 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m23467.2.2.2.2.1
  have c1878 : ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ ¬ (v62 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m23467.2.2.2.2.2.1
  have c1879 : ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ (v62 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ (v72 = true) ∨ (v78 = true) := m23467.2.2.2.2.2.2.1
  have c1880 : ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v62 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v72 = true) ∨ ¬ (v78 = true) := m23467.2.2.2.2.2.2.2
  have c1881 : (v50 = true) ∨ (v52 = true) ∨ (v54 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ (v63 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ (v73 = true) ∨ (v79 = true) := m23468.1
  have c1882 : (v50 = true) ∨ (v52 = true) ∨ (v54 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ ¬ (v63 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ ¬ (v73 = true) ∨ ¬ (v79 = true) := m23468.2.1
  have c1884 : (v50 = true) ∨ (v52 = true) ∨ (v54 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ ¬ (v63 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ ¬ (v73 = true) ∨ ¬ (v79 = true) := m23468.2.2.2.1
  have c1885 : ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v54 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ (v63 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ (v73 = true) ∨ (v79 = true) := m23468.2.2.2.2.1
  have c1887 : ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v54 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ (v63 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ (v73 = true) ∨ (v79 = true) := m23468.2.2.2.2.2.2.1
  have c1888 : ¬ (v50 = true) ∨ ¬ (v52 = true) ∨ ¬ (v54 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ ¬ (v63 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ ¬ (v73 = true) ∨ ¬ (v79 = true) := m23468.2.2.2.2.2.2.2
  have c1889 : (v50 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ (v64 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v74 = true) ∨ (v80 = true) := m23478.1
  have c1890 : (v50 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ ¬ (v64 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ ¬ (v74 = true) ∨ ¬ (v80 = true) := m23478.2.1
  have c1891 : (v50 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ (v64 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ (v74 = true) ∨ (v80 = true) := m23478.2.2.1
  have c1892 : (v50 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ ¬ (v64 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v74 = true) ∨ ¬ (v80 = true) := m23478.2.2.2.1
  have c1893 : ¬ (v50 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ (v64 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v74 = true) ∨ (v80 = true) := m23478.2.2.2.2.1
  have c1895 : ¬ (v50 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ (v64 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ (v74 = true) ∨ (v80 = true) := m23478.2.2.2.2.2.2.1
  have c1896 : ¬ (v50 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ ¬ (v64 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v74 = true) ∨ ¬ (v80 = true) := m23478.2.2.2.2.2.2.2
  have c1897 : (v51 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ (v62 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m23567.1
  have c1898 : (v51 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ ¬ (v62 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m23567.2.1
  have c1899 : (v51 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ (v62 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m23567.2.2.1
  have c1900 : (v51 = true) ∨ (v52 = true) ∨ (v53 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m23567.2.2.2.1
  have c1901 : ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ (v62 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m23567.2.2.2.2.1
  have c1902 : ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ ¬ (v62 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m23567.2.2.2.2.2.1
  have c1903 : ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ (v62 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ (v72 = true) ∨ (v81 = true) := m23567.2.2.2.2.2.2.1
  have c1904 : ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v81 = true) := m23567.2.2.2.2.2.2.2
  have c1905 : (v51 = true) ∨ (v52 = true) ∨ (v54 = true) ∨ (v59 = true) ∨ (v61 = true) ∨ (v63 = true) ∨ (v69 = true) ∨ (v71 = true) ∨ (v73 = true) ∨ (v82 = true) := m23568.1
  have c1908 : (v51 = true) ∨ (v52 = true) ∨ (v54 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ ¬ (v63 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ ¬ (v73 = true) ∨ ¬ (v82 = true) := m23568.2.2.2.1
  have c1909 : ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v54 = true) ∨ (v59 = true) ∨ (v61 = true) ∨ (v63 = true) ∨ (v69 = true) ∨ (v71 = true) ∨ (v73 = true) ∨ (v82 = true) := m23568.2.2.2.2.1
  have c1911 : ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v54 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ (v63 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ (v73 = true) ∨ (v82 = true) := m23568.2.2.2.2.2.2.1
  have c1912 : ¬ (v51 = true) ∨ ¬ (v52 = true) ∨ ¬ (v54 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ ¬ (v63 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ ¬ (v73 = true) ∨ ¬ (v82 = true) := m23568.2.2.2.2.2.2.2
  have c1913 : (v51 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ (v64 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ (v74 = true) ∨ (v83 = true) := m23578.1
  have c1914 : (v51 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ ¬ (v64 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v83 = true) := m23578.2.1
  have c1916 : (v51 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v64 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v83 = true) := m23578.2.2.2.1
  have c1917 : ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ (v64 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ (v74 = true) ∨ (v83 = true) := m23578.2.2.2.2.1
  have c1919 : ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ (v64 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ (v74 = true) ∨ (v83 = true) := m23578.2.2.2.2.2.2.1
  have c1920 : ¬ (v51 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v64 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v83 = true) := m23578.2.2.2.2.2.2.2
  have c1921 : (v52 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ (v64 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ (v74 = true) ∨ (v84 = true) := m23678.1
  have c1923 : (v52 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ (v64 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ (v74 = true) ∨ (v84 = true) := m23678.2.2.1
  have c1924 : (v52 = true) ∨ (v53 = true) ∨ (v54 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ ¬ (v64 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v84 = true) := m23678.2.2.2.1
  have c1925 : ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ (v64 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ (v74 = true) ∨ (v84 = true) := m23678.2.2.2.2.1
  have c1926 : ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ ¬ (v64 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v84 = true) := m23678.2.2.2.2.2.1
  have c1928 : ¬ (v52 = true) ∨ ¬ (v53 = true) ∨ ¬ (v54 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ ¬ (v64 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v84 = true) := m23678.2.2.2.2.2.2.2
  have c1929 : (v55 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ (v62 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m24567.1
  have c1930 : (v55 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ ¬ (v62 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m24567.2.1
  have c1931 : (v55 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ (v62 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m24567.2.2.1
  have c1932 : (v55 = true) ∨ (v56 = true) ∨ (v57 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m24567.2.2.2.1
  have c1933 : ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ (v62 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m24567.2.2.2.2.1
  have c1934 : ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ (v59 = true) ∨ (v60 = true) ∨ ¬ (v62 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m24567.2.2.2.2.2.1
  have c1935 : ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ (v62 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m24567.2.2.2.2.2.2.1
  have c1936 : ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v62 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m24567.2.2.2.2.2.2.2
  have c1937 : (v55 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ (v59 = true) ∨ (v61 = true) ∨ (v63 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m24568.1
  have c1938 : (v55 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ (v59 = true) ∨ (v61 = true) ∨ ¬ (v63 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m24568.2.1
  have c1939 : (v55 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ (v63 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m24568.2.2.1
  have c1940 : (v55 = true) ∨ (v56 = true) ∨ (v58 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ ¬ (v63 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m24568.2.2.2.1
  have c1941 : ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ (v59 = true) ∨ (v61 = true) ∨ (v63 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m24568.2.2.2.2.1
  have c1942 : ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ (v59 = true) ∨ (v61 = true) ∨ ¬ (v63 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m24568.2.2.2.2.2.1
  have c1943 : ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ (v63 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m24568.2.2.2.2.2.2.1
  have c1944 : ¬ (v55 = true) ∨ ¬ (v56 = true) ∨ ¬ (v58 = true) ∨ ¬ (v59 = true) ∨ ¬ (v61 = true) ∨ ¬ (v63 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m24568.2.2.2.2.2.2.2
  have c1945 : (v55 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ (v64 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m24578.1
  have c1946 : (v55 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ ¬ (v64 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m24578.2.1
  have c1947 : (v55 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ (v64 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m24578.2.2.1
  have c1948 : (v55 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v64 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m24578.2.2.2.1
  have c1949 : ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ (v64 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m24578.2.2.2.2.1
  have c1950 : ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ ¬ (v64 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m24578.2.2.2.2.2.1
  have c1951 : ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ (v64 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m24578.2.2.2.2.2.2.1
  have c1952 : ¬ (v55 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v64 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m24578.2.2.2.2.2.2.2
  have c1953 : (v56 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ (v64 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m24678.1
  have c1954 : (v56 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ ¬ (v64 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m24678.2.1
  have c1955 : (v56 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ (v64 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m24678.2.2.1
  have c1956 : (v56 = true) ∨ (v57 = true) ∨ (v58 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ ¬ (v64 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m24678.2.2.2.1
  have c1957 : ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ (v64 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m24678.2.2.2.2.1
  have c1958 : ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ ¬ (v64 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m24678.2.2.2.2.2.1
  have c1959 : ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ (v64 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m24678.2.2.2.2.2.2.1
  have c1960 : ¬ (v56 = true) ∨ ¬ (v57 = true) ∨ ¬ (v58 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ ¬ (v64 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m24678.2.2.2.2.2.2.2
  have c1961 : (v59 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ (v64 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m25678.1
  have c1962 : (v59 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ ¬ (v64 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m25678.2.1
  have c1963 : (v59 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ (v64 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m25678.2.2.1
  have c1964 : (v59 = true) ∨ (v60 = true) ∨ (v61 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ ¬ (v64 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m25678.2.2.2.1
  have c1965 : ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ (v64 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m25678.2.2.2.2.1
  have c1966 : ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ (v62 = true) ∨ (v63 = true) ∨ ¬ (v64 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m25678.2.2.2.2.2.1
  have c1967 : ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ (v64 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m25678.2.2.2.2.2.2.1
  have c1968 : ¬ (v59 = true) ∨ ¬ (v60 = true) ∨ ¬ (v61 = true) ∨ ¬ (v62 = true) ∨ ¬ (v63 = true) ∨ ¬ (v64 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m25678.2.2.2.2.2.2.2
  have c1969 : (v65 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ (v72 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m34567.1
  have c1970 : (v65 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ ¬ (v72 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m34567.2.1
  have c1971 : (v65 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ (v72 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m34567.2.2.1
  have c1972 : (v65 = true) ∨ (v66 = true) ∨ (v67 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m34567.2.2.2.1
  have c1973 : ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ (v72 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m34567.2.2.2.2.1
  have c1974 : ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ (v69 = true) ∨ (v70 = true) ∨ ¬ (v72 = true) ∨ (v75 = true) ∨ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m34567.2.2.2.2.2.1
  have c1975 : ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ (v72 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ (v78 = true) ∨ (v81 = true) := m34567.2.2.2.2.2.2.1
  have c1976 : ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v72 = true) ∨ ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v78 = true) ∨ ¬ (v81 = true) := m34567.2.2.2.2.2.2.2
  have c1977 : (v65 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ (v69 = true) ∨ (v71 = true) ∨ (v73 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m34568.1
  have c1978 : (v65 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ (v69 = true) ∨ (v71 = true) ∨ ¬ (v73 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m34568.2.1
  have c1979 : (v65 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ (v73 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m34568.2.2.1
  have c1980 : (v65 = true) ∨ (v66 = true) ∨ (v68 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ ¬ (v73 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m34568.2.2.2.1
  have c1981 : ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ (v69 = true) ∨ (v71 = true) ∨ (v73 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m34568.2.2.2.2.1
  have c1982 : ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ (v69 = true) ∨ (v71 = true) ∨ ¬ (v73 = true) ∨ (v75 = true) ∨ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m34568.2.2.2.2.2.1
  have c1983 : ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ (v73 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ (v79 = true) ∨ (v82 = true) := m34568.2.2.2.2.2.2.1
  have c1984 : ¬ (v65 = true) ∨ ¬ (v66 = true) ∨ ¬ (v68 = true) ∨ ¬ (v69 = true) ∨ ¬ (v71 = true) ∨ ¬ (v73 = true) ∨ ¬ (v75 = true) ∨ ¬ (v77 = true) ∨ ¬ (v79 = true) ∨ ¬ (v82 = true) := m34568.2.2.2.2.2.2.2
  have c1985 : (v65 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ (v74 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m34578.1
  have c1986 : (v65 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ ¬ (v74 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m34578.2.1
  have c1987 : (v65 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ (v74 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m34578.2.2.1
  have c1988 : (v65 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m34578.2.2.2.1
  have c1989 : ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ (v74 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m34578.2.2.2.2.1
  have c1990 : ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ ¬ (v74 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m34578.2.2.2.2.2.1
  have c1991 : ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ (v74 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ (v80 = true) ∨ (v83 = true) := m34578.2.2.2.2.2.2.1
  have c1992 : ¬ (v65 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v74 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ ¬ (v80 = true) ∨ ¬ (v83 = true) := m34578.2.2.2.2.2.2.2
  have c1993 : (v66 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ (v74 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m34678.1
  have c1994 : (v66 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ ¬ (v74 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m34678.2.1
  have c1995 : (v66 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ (v74 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m34678.2.2.1
  have c1996 : (v66 = true) ∨ (v67 = true) ∨ (v68 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m34678.2.2.2.1
  have c1997 : ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ (v74 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m34678.2.2.2.2.1
  have c1998 : ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ ¬ (v74 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m34678.2.2.2.2.2.1
  have c1999 : ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ (v74 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ (v80 = true) ∨ (v84 = true) := m34678.2.2.2.2.2.2.1
  have c2000 : ¬ (v66 = true) ∨ ¬ (v67 = true) ∨ ¬ (v68 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v84 = true) := m34678.2.2.2.2.2.2.2
  have c2001 : (v69 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ (v74 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m35678.1
  have c2002 : (v69 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ ¬ (v74 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m35678.2.1
  have c2003 : (v69 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ (v74 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m35678.2.2.1
  have c2004 : (v69 = true) ∨ (v70 = true) ∨ (v71 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m35678.2.2.2.1
  have c2005 : ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ (v74 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m35678.2.2.2.2.1
  have c2006 : ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ (v72 = true) ∨ (v73 = true) ∨ ¬ (v74 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m35678.2.2.2.2.2.1
  have c2007 : ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ (v74 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m35678.2.2.2.2.2.2.1
  have c2008 : ¬ (v69 = true) ∨ ¬ (v70 = true) ∨ ¬ (v71 = true) ∨ ¬ (v72 = true) ∨ ¬ (v73 = true) ∨ ¬ (v74 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m35678.2.2.2.2.2.2.2
  have c2009 : (v75 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ (v80 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m45678.1
  have c2010 : (v75 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ ¬ (v80 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m45678.2.1
  have c2011 : (v75 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ (v80 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m45678.2.2.1
  have c2012 : (v75 = true) ∨ (v76 = true) ∨ (v77 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m45678.2.2.2.1
  have c2013 : ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ (v80 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m45678.2.2.2.2.1
  have c2014 : ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ (v78 = true) ∨ (v79 = true) ∨ ¬ (v80 = true) ∨ (v81 = true) ∨ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m45678.2.2.2.2.2.1
  have c2015 : ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ (v80 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ (v83 = true) ∨ (v84 = true) := m45678.2.2.2.2.2.2.1
  have c2016 : ¬ (v75 = true) ∨ ¬ (v76 = true) ∨ ¬ (v77 = true) ∨ ¬ (v78 = true) ∨ ¬ (v79 = true) ∨ ¬ (v80 = true) ∨ ¬ (v81 = true) ∨ ¬ (v82 = true) ∨ ¬ (v83 = true) ∨ ¬ (v84 = true) := m45678.2.2.2.2.2.2.2
  es_resolution "1;-1 2 -8;\n2;1 -2 8;\n3;-1 2 -29;\n4;1 -2 29;\n5;-1 8 -29;\n6;1 -8 29;\n7;-2 8 -29;\n8;2 -8 29;\n9;-1 3 -9;\n10;1 -3 9;\n11;-1 3 -30;\n12;1 -3 30;\n13;-1 9 -30;\n14;1 -9 30;\n15;-3 9 -30;\n16;3 -9 30;\n17;-1 4 -10;\n18;1 -4 10;\n19;-1 4 -31;\n20;1 -4 31;\n21;-1 10 -31;\n22;1 -10 31;\n23;-4 10 -31;\n24;4 -10 31;\n27;-1 5 -32;\n28;1 -5 32;\n29;-1 11 -32;\n30;1 -11 32;\n31;-5 11 -32;\n32;5 -11 32;\n34;1 -6 12;\n35;-1 6 -33;\n36;1 -6 33;\n37;-1 12 -33;\n38;1 -12 33;\n40;6 -12 33;\n41;-1 7 -13;\n42;1 -7 13;\n43;-1 7 -34;\n44;1 -7 34;\n45;-1 13 -34;\n46;1 -13 34;\n47;-7 13 -34;\n48;7 -13 34;\n49;-2 3 -14;\n50;2 -3 14;\n51;-2 3 -35;\n52;2 -3 35;\n53;-2 14 -35;\n54;2 -14 35;\n55;-3 14 -35;\n56;3 -14 35;\n57;-2 4 -15;\n58;2 -4 15;\n59;-2 4 -36;\n60;2 -4 36;\n61;-2 15 -36;\n62;2 -15 36;\n63;-4 15 -36;\n64;4 -15 36;\n65;-2 5 -16;\n66;2 -5 16;\n67;-2 5 -37;\n68;2 -5 37;\n69;-2 16 -37;\n70;2 -16 37;\n71;-5 16 -37;\n72;5 -16 37;\n73;-2 6 -17;\n75;-2 6 -38;\n76;2 -6 38;\n77;-2 17 -38;\n78;2 -17 38;\n79;-6 17 -38;\n80;6 -17 38;\n81;-2 7 -18;\n83;-2 7 -39;\n84;2 -7 39;\n85;-2 18 -39;\n86;2 -18 39;\n87;-7 18 -39;\n89;-3 4 -19;\n90;3 -4 19;\n91;-3 4 -40;\n92;3 -4 40;\n93;-3 19 -40;\n94;3 -19 40;\n95;-4 19 -40;\n96;4 -19 40;\n99;-3 5 -41;\n100;3 -5 41;\n101;-3 20 -41;\n102;3 -20 41;\n103;-5 20 -41;\n104;5 -20 41;\n106;3 -6 21;\n107;-3 6 -42;\n108;3 -6 42;\n109;-3 21 -42;\n110;3 -21 42;\n111;-6 21 -42;\n112;6 -21 42;\n114;3 -7 22;\n115;-3 7 -43;\n116;3 -7 43;\n117;-3 22 -43;\n118;3 -22 43;\n119;-7 22 -43;\n122;4 -5 23;\n123;-4 5 -44;\n124;4 -5 44;\n125;-4 23 -44;\n126;4 -23 44;\n127;-5 23 -44;\n128;5 -23 44;\n129;-4 6 -24;\n131;-4 6 -45;\n132;4 -6 45;\n133;-4 24 -45;\n134;4 -24 45;\n136;6 -24 45;\n137;-4 7 -25;\n138;4 -7 25;\n139;-4 7 -46;\n140;4 -7 46;\n141;-4 25 -46;\n142;4 -25 46;\n146;5 -6 26;\n147;-5 6 -47;\n148;5 -6 47;\n149;-5 26 -47;\n150;5 -26 47;\n151;-6 26 -47;\n154;5 -7 27;\n155;-5 7 -48;\n156;5 -7 48;\n157;-5 27 -48;\n158;5 -27 48;\n160;7 -27 48;\n161;-6 7 -28;\n165;-6 28 -49;\n166;6 -28 49;\n167;-7 28 -49;\n169;-8 9 -14;\n170;8 -9 14;\n171;-8 9 -50;\n172;8 -9 50;\n173;-8 14 -50;\n174;8 -14 50;\n175;-9 14 -50;\n176;9 -14 50;\n179;-8 10 -51;\n180;8 -10 51;\n181;-8 15 -51;\n182;8 -15 51;\n183;-10 15 -51;\n184;10 -15 51;\n185;-8 11 -16;\n187;-8 11 -52;\n188;8 -11 52;\n189;-8 16 -52;\n190;8 -16 52;\n191;-11 16 -52;\n192;11 -16 52;\n193;-8 12 -17;\n194;8 -12 17;\n195;-8 12 -53;\n196;8 -12 53;\n197;-8 17 -53;\n198;8 -17 53;\n200;12 -17 53;\n201;-8 13 -18;\n203;-8 13 -54;\n204;8 -13 54;\n205;-8 18 -54;\n206;8 -18 54;\n207;-13 18 -54;\n209;-9 10 -19;\n210;9 -10 19;\n211;-9 10 -55;\n212;9 -10 55;\n213;-9 19 -55;\n214;9 -19 55;\n215;-10 19 -55;\n216;10 -19 55;\n217;-9 11 -20;\n219;-9 11 -56;\n220;9 -11 56;\n221;-9 20 -56;\n222;9 -20 56;\n223;-11 20 -56;\n224;11 -20 56;\n225;-9 12 -21;\n226;9 -12 21;\n227;-9 12 -57;\n228;9 -12 57;\n229;-9 21 -57;\n230;9 -21 57;\n233;-9 13 -22;\n234;9 -13 22;\n235;-9 13 -58;\n236;9 -13 58;\n237;-9 22 -58;\n238;9 -22 58;\n243;-10 11 -59;\n244;10 -11 59;\n245;-10 23 -59;\n246;10 -23 59;\n247;-11 23 -59;\n248;11 -23 59;\n250;10 -12 24;\n251;-10 12 -60;\n252;10 -12 60;\n253;-10 24 -60;\n254;10 -24 60;\n255;-12 24 -60;\n257;-10 13 -25;\n259;-10 13 -61;\n260;10 -13 61;\n261;-10 25 -61;\n262;10 -25 61;\n263;-13 25 -61;\n267;-11 12 -62;\n268;11 -12 62;\n269;-11 26 -62;\n270;11 -26 62;\n275;-11 13 -63;\n276;11 -13 63;\n277;-11 27 -63;\n278;11 -27 63;\n279;-13 27 -63;\n283;-12 13 -64;\n284;12 -13 64;\n285;-12 28 -64;\n286;12 -28 64;\n287;-13 28 -64;\n291;-14 15 -65;\n292;14 -15 65;\n293;-14 19 -65;\n294;14 -19 65;\n295;-15 19 -65;\n296;15 -19 65;\n297;-14 16 -20;\n298;14 -16 20;\n299;-14 16 -66;\n300;14 -16 66;\n301;-14 20 -66;\n302;14 -20 66;\n303;-16 20 -66;\n307;-14 17 -67;\n308;14 -17 67;\n309;-14 21 -67;\n310;14 -21 67;\n315;-14 18 -68;\n316;14 -18 68;\n317;-14 22 -68;\n318;14 -22 68;\n320;18 -22 68;\n323;-15 16 -69;\n324;15 -16 69;\n325;-15 23 -69;\n326;15 -23 69;\n327;-16 23 -69;\n328;16 -23 69;\n329;-15 17 -24;\n330;15 -17 24;\n331;-15 17 -70;\n332;15 -17 70;\n333;-15 24 -70;\n334;15 -24 70;\n335;-17 24 -70;\n337;-15 18 -25;\n338;15 -18 25;\n339;-15 18 -71;\n340;15 -18 71;\n341;-15 25 -71;\n342;15 -25 71;\n343;-18 25 -71;\n344;18 -25 71;\n347;-16 17 -72;\n348;16 -17 72;\n349;-16 26 -72;\n350;16 -26 72;\n352;17 -26 72;\n355;-16 18 -73;\n356;16 -18 73;\n357;-16 27 -73;\n358;16 -27 73;\n361;-17 18 -28;\n362;17 -18 28;\n363;-17 18 -74;\n365;-17 28 -74;\n366;17 -28 74;\n367;-18 28 -74;\n371;-19 20 -75;\n372;19 -20 75;\n373;-19 23 -75;\n374;19 -23 75;\n375;-20 23 -75;\n376;20 -23 75;\n379;-19 21 -76;\n380;19 -21 76;\n381;-19 24 -76;\n382;19 -24 76;\n383;-21 24 -76;\n384;21 -24 76;\n385;-19 22 -25;\n387;-19 22 -77;\n388;19 -22 77;\n389;-19 25 -77;\n390;19 -25 77;\n391;-22 25 -77;\n392;22 -25 77;\n395;-20 21 -78;\n396;20 -21 78;\n397;-20 26 -78;\n398;20 -26 78;\n402;20 -22 27;\n403;-20 22 -79;\n404;20 -22 79;\n405;-20 27 -79;\n406;20 -27 79;\n407;-22 27 -79;\n409;-21 22 -28;\n411;-21 22 -80;\n412;21 -22 80;\n413;-21 28 -80;\n414;21 -28 80;\n415;-22 28 -80;\n416;22 -28 80;\n417;-23 24 -26;\n419;-23 24 -81;\n420;23 -24 81;\n421;-23 26 -81;\n422;23 -26 81;\n423;-24 26 -81;\n424;24 -26 81;\n426;23 -25 27;\n427;-23 25 -82;\n428;23 -25 82;\n429;-23 27 -82;\n430;23 -27 82;\n432;25 -27 82;\n433;-24 25 -28;\n435;-24 25 -83;\n436;24 -25 83;\n437;-24 28 -83;\n438;24 -28 83;\n439;-25 28 -83;\n443;-26 27 -84;\n444;26 -27 84;\n445;-26 28 -84;\n446;26 -28 84;\n449;-29 30 -35;\n450;29 -30 35;\n451;-29 30 -50;\n452;29 -30 50;\n453;-29 35 -50;\n454;29 -35 50;\n455;-30 35 -50;\n456;30 -35 50;\n457;-29 31 -36;\n458;29 -31 36;\n459;-29 31 -51;\n460;29 -31 51;\n461;-29 36 -51;\n462;29 -36 51;\n463;-31 36 -51;\n464;31 -36 51;\n465;-29 32 -37;\n466;29 -32 37;\n467;-29 32 -52;\n468;29 -32 52;\n469;-29 37 -52;\n470;29 -37 52;\n471;-32 37 -52;\n472;32 -37 52;\n473;-29 33 -38;\n474;29 -33 38;\n475;-29 33 -53;\n476;29 -33 53;\n477;-29 38 -53;\n478;29 -38 53;\n479;-33 38 -53;\n480;33 -38 53;\n481;-29 34 -39;\n482;29 -34 39;\n483;-29 34 -54;\n484;29 -34 54;\n485;-29 39 -54;\n486;29 -39 54;\n488;34 -39 54;\n489;-30 31 -40;\n490;30 -31 40;\n491;-30 31 -55;\n492;30 -31 55;\n493;-30 40 -55;\n494;30 -40 55;\n495;-31 40 -55;\n496;31 -40 55;\n497;-30 32 -41;\n498;30 -32 41;\n499;-30 32 -56;\n500;30 -32 56;\n501;-30 41 -56;\n502;30 -41 56;\n503;-32 41 -56;\n504;32 -41 56;\n505;-30 33 -42;\n506;30 -33 42;\n507;-30 33 -57;\n508;30 -33 57;\n509;-30 42 -57;\n510;30 -42 57;\n512;33 -42 57;\n513;-30 34 -43;\n514;30 -34 43;\n515;-30 34 -58;\n516;30 -34 58;\n517;-30 43 -58;\n518;30 -43 58;\n521;-31 32 -44;\n522;31 -32 44;\n523;-31 32 -59;\n524;31 -32 59;\n525;-31 44 -59;\n526;31 -44 59;\n527;-32 44 -59;\n528;32 -44 59;\n529;-31 33 -45;\n530;31 -33 45;\n531;-31 33 -60;\n532;31 -33 60;\n533;-31 45 -60;\n534;31 -45 60;\n535;-33 45 -60;\n536;33 -45 60;\n537;-31 34 -46;\n538;31 -34 46;\n539;-31 34 -61;\n540;31 -34 61;\n541;-31 46 -61;\n542;31 -46 61;\n543;-34 46 -61;\n545;-32 33 -47;\n546;32 -33 47;\n547;-32 33 -62;\n548;32 -33 62;\n549;-32 47 -62;\n550;32 -47 62;\n551;-33 47 -62;\n553;-32 34 -48;\n554;32 -34 48;\n555;-32 34 -63;\n556;32 -34 63;\n557;-32 48 -63;\n558;32 -48 63;\n561;-33 34 -49;\n562;33 -34 49;\n563;-33 34 -64;\n564;33 -34 64;\n565;-33 49 -64;\n566;33 -49 64;\n567;-34 49 -64;\n568;34 -49 64;\n569;-35 36 -40;\n570;35 -36 40;\n571;-35 36 -65;\n572;35 -36 65;\n573;-35 40 -65;\n574;35 -40 65;\n575;-36 40 -65;\n576;36 -40 65;\n577;-35 37 -41;\n578;35 -37 41;\n579;-35 37 -66;\n580;35 -37 66;\n581;-35 41 -66;\n582;35 -41 66;\n583;-37 41 -66;\n584;37 -41 66;\n585;-35 38 -42;\n586;35 -38 42;\n587;-35 38 -67;\n588;35 -38 67;\n589;-35 42 -67;\n590;35 -42 67;\n591;-38 42 -67;\n592;38 -42 67;\n593;-35 39 -43;\n594;35 -39 43;\n595;-35 39 -68;\n596;35 -39 68;\n597;-35 43 -68;\n598;35 -43 68;\n601;-36 37 -44;\n602;36 -37 44;\n603;-36 37 -69;\n604;36 -37 69;\n605;-36 44 -69;\n606;36 -44 69;\n607;-37 44 -69;\n608;37 -44 69;\n609;-36 38 -45;\n610;36 -38 45;\n611;-36 38 -70;\n612;36 -38 70;\n613;-36 45 -70;\n614;36 -45 70;\n615;-38 45 -70;\n616;38 -45 70;\n617;-36 39 -46;\n619;-36 39 -71;\n620;36 -39 71;\n621;-36 46 -71;\n622;36 -46 71;\n623;-39 46 -71;\n625;-37 38 -47;\n626;37 -38 47;\n627;-37 38 -72;\n628;37 -38 72;\n629;-37 47 -72;\n630;37 -47 72;\n631;-38 47 -72;\n632;38 -47 72;\n633;-37 39 -48;\n634;37 -39 48;\n635;-37 39 -73;\n636;37 -39 73;\n637;-37 48 -73;\n638;37 -48 73;\n639;-39 48 -73;\n640;39 -48 73;\n641;-38 39 -49;\n642;38 -39 49;\n643;-38 39 -74;\n644;38 -39 74;\n645;-38 49 -74;\n646;38 -49 74;\n647;-39 49 -74;\n648;39 -49 74;\n649;-40 41 -44;\n650;40 -41 44;\n651;-40 41 -75;\n652;40 -41 75;\n653;-40 44 -75;\n654;40 -44 75;\n655;-41 44 -75;\n656;41 -44 75;\n657;-40 42 -45;\n658;40 -42 45;\n659;-40 42 -76;\n660;40 -42 76;\n661;-40 45 -76;\n662;40 -45 76;\n663;-42 45 -76;\n664;42 -45 76;\n665;-40 43 -46;\n666;40 -43 46;\n667;-40 43 -77;\n668;40 -43 77;\n669;-40 46 -77;\n670;40 -46 77;\n671;-43 46 -77;\n672;43 -46 77;\n675;-41 42 -78;\n676;41 -42 78;\n677;-41 47 -78;\n678;41 -47 78;\n679;-42 47 -78;\n680;42 -47 78;\n681;-41 43 -48;\n682;41 -43 48;\n683;-41 43 -79;\n684;41 -43 79;\n685;-41 48 -79;\n686;41 -48 79;\n687;-43 48 -79;\n691;-42 43 -80;\n692;42 -43 80;\n693;-42 49 -80;\n694;42 -49 80;\n695;-43 49 -80;\n696;43 -49 80;\n697;-44 45 -47;\n699;-44 45 -81;\n700;44 -45 81;\n701;-44 47 -81;\n702;44 -47 81;\n704;45 -47 81;\n706;44 -46 48;\n707;-44 46 -82;\n708;44 -46 82;\n709;-44 48 -82;\n710;44 -48 82;\n712;46 -48 82;\n714;45 -46 49;\n715;-45 46 -83;\n716;45 -46 83;\n717;-45 49 -83;\n718;45 -49 83;\n719;-46 49 -83;\n720;46 -49 83;\n723;-47 48 -84;\n724;47 -48 84;\n725;-47 49 -84;\n726;47 -49 84;\n728;48 -49 84;\n729;-50 51 -55;\n730;50 -51 55;\n731;-50 51 -65;\n732;50 -51 65;\n733;-50 55 -65;\n734;50 -55 65;\n735;-51 55 -65;\n736;51 -55 65;\n737;-50 52 -56;\n738;50 -52 56;\n739;-50 52 -66;\n740;50 -52 66;\n741;-50 56 -66;\n742;50 -56 66;\n743;-52 56 -66;\n744;52 -56 66;\n745;-50 53 -57;\n746;50 -53 57;\n747;-50 53 -67;\n748;50 -53 67;\n749;-50 57 -67;\n750;50 -57 67;\n752;53 -57 67;\n753;-50 54 -58;\n754;50 -54 58;\n755;-50 54 -68;\n756;50 -54 68;\n757;-50 58 -68;\n758;50 -58 68;\n761;-51 52 -59;\n762;51 -52 59;\n763;-51 52 -69;\n764;51 -52 69;\n765;-51 59 -69;\n766;51 -59 69;\n767;-52 59 -69;\n768;52 -59 69;\n769;-51 53 -60;\n770;51 -53 60;\n771;-51 53 -70;\n772;51 -53 70;\n773;-51 60 -70;\n774;51 -60 70;\n775;-53 60 -70;\n776;53 -60 70;\n777;-51 54 -61;\n778;51 -54 61;\n779;-51 54 -71;\n780;51 -54 71;\n781;-51 61 -71;\n782;51 -61 71;\n783;-54 61 -71;\n784;54 -61 71;\n785;-52 53 -62;\n786;52 -53 62;\n787;-52 53 -72;\n788;52 -53 72;\n789;-52 62 -72;\n790;52 -62 72;\n791;-53 62 -72;\n792;53 -62 72;\n793;-52 54 -63;\n794;52 -54 63;\n795;-52 54 -73;\n796;52 -54 73;\n797;-52 63 -73;\n798;52 -63 73;\n799;-54 63 -73;\n800;54 -63 73;\n801;-53 54 -64;\n802;53 -54 64;\n803;-53 54 -74;\n804;53 -54 74;\n805;-53 64 -74;\n806;53 -64 74;\n807;-54 64 -74;\n808;54 -64 74;\n809;-55 56 -59;\n810;55 -56 59;\n811;-55 56 -75;\n812;55 -56 75;\n813;-55 59 -75;\n814;55 -59 75;\n815;-56 59 -75;\n816;56 -59 75;\n817;-55 57 -60;\n818;55 -57 60;\n819;-55 57 -76;\n820;55 -57 76;\n821;-55 60 -76;\n822;55 -60 76;\n823;-57 60 -76;\n824;57 -60 76;\n825;-55 58 -61;\n827;-55 58 -77;\n828;55 -58 77;\n829;-55 61 -77;\n830;55 -61 77;\n831;-58 61 -77;\n832;58 -61 77;\n833;-56 57 -62;\n834;56 -57 62;\n835;-56 57 -78;\n836;56 -57 78;\n837;-56 62 -78;\n838;56 -62 78;\n839;-57 62 -78;\n840;57 -62 78;\n841;-56 58 -63;\n842;56 -58 63;\n843;-56 58 -79;\n844;56 -58 79;\n845;-56 63 -79;\n846;56 -63 79;\n847;-58 63 -79;\n848;58 -63 79;\n849;-57 58 -64;\n850;57 -58 64;\n851;-57 58 -80;\n852;57 -58 80;\n853;-57 64 -80;\n854;57 -64 80;\n855;-58 64 -80;\n856;58 -64 80;\n857;-59 60 -62;\n858;59 -60 62;\n859;-59 60 -81;\n860;59 -60 81;\n861;-59 62 -81;\n862;59 -62 81;\n863;-60 62 -81;\n864;60 -62 81;\n865;-59 61 -63;\n866;59 -61 63;\n867;-59 61 -82;\n868;59 -61 82;\n869;-59 63 -82;\n870;59 -63 82;\n872;61 -63 82;\n873;-60 61 -64;\n874;60 -61 64;\n875;-60 61 -83;\n876;60 -61 83;\n877;-60 64 -83;\n878;60 -64 83;\n879;-61 64 -83;\n880;61 -64 83;\n881;-62 63 -64;\n883;-62 63 -84;\n884;62 -63 84;\n885;-62 64 -84;\n886;62 -64 84;\n887;-63 64 -84;\n888;63 -64 84;\n889;-65 66 -69;\n890;65 -66 69;\n891;-65 66 -75;\n892;65 -66 75;\n893;-65 69 -75;\n894;65 -69 75;\n895;-66 69 -75;\n896;66 -69 75;\n897;-65 67 -70;\n898;65 -67 70;\n899;-65 67 -76;\n900;65 -67 76;\n901;-65 70 -76;\n902;65 -70 76;\n903;-67 70 -76;\n904;67 -70 76;\n905;-65 68 -71;\n906;65 -68 71;\n907;-65 68 -77;\n908;65 -68 77;\n909;-65 71 -77;\n910;65 -71 77;\n911;-68 71 -77;\n912;68 -71 77;\n913;-66 67 -72;\n914;66 -67 72;\n915;-66 67 -78;\n916;66 -67 78;\n917;-66 72 -78;\n918;66 -72 78;\n919;-67 72 -78;\n920;67 -72 78;\n921;-66 68 -73;\n922;66 -68 73;\n923;-66 68 -79;\n924;66 -68 79;\n925;-66 73 -79;\n926;66 -73 79;\n927;-68 73 -79;\n928;68 -73 79;\n929;-67 68 -74;\n930;67 -68 74;\n931;-67 68 -80;\n932;67 -68 80;\n933;-67 74 -80;\n934;67 -74 80;\n935;-68 74 -80;\n936;68 -74 80;\n937;-69 70 -72;\n938;69 -70 72;\n939;-69 70 -81;\n940;69 -70 81;\n941;-69 72 -81;\n942;69 -72 81;\n943;-70 72 -81;\n944;70 -72 81;\n945;-69 71 -73;\n946;69 -71 73;\n947;-69 71 -82;\n948;69 -71 82;\n949;-69 73 -82;\n950;69 -73 82;\n951;-71 73 -82;\n952;71 -73 82;\n953;-70 71 -74;\n954;70 -71 74;\n955;-70 71 -83;\n956;70 -71 83;\n957;-70 74 -83;\n958;70 -74 83;\n959;-71 74 -83;\n960;71 -74 83;\n961;-72 73 -74;\n962;72 -73 74;\n963;-72 73 -84;\n964;72 -73 84;\n965;-72 74 -84;\n966;72 -74 84;\n967;-73 74 -84;\n968;73 -74 84;\n969;-75 76 -78;\n970;75 -76 78;\n971;-75 76 -81;\n972;75 -76 81;\n973;-75 78 -81;\n974;75 -78 81;\n975;-76 78 -81;\n976;76 -78 81;\n977;-75 77 -79;\n978;75 -77 79;\n979;-75 77 -82;\n980;75 -77 82;\n981;-75 79 -82;\n982;75 -79 82;\n983;-77 79 -82;\n984;77 -79 82;\n985;-76 77 -80;\n986;76 -77 80;\n987;-76 77 -83;\n988;76 -77 83;\n989;-76 80 -83;\n990;76 -80 83;\n991;-77 80 -83;\n992;77 -80 83;\n993;-78 79 -80;\n994;78 -79 80;\n995;-78 79 -84;\n996;78 -79 84;\n997;-78 80 -84;\n998;78 -80 84;\n999;-79 80 -84;\n1000;79 -80 84;\n1001;-81 82 -83;\n1002;81 -82 83;\n1003;-81 82 -84;\n1004;81 -82 84;\n1005;-81 83 -84;\n1006;81 -83 84;\n1007;-82 83 -84;\n1008;82 -83 84;\n1009;1 2 3 8 9 14 29 30 35 50;\n1010;1 2 3 8 9 -14 29 30 -35 -50;\n1011;1 2 3 -8 -9 14 -29 -30 35 50;\n1012;1 2 3 -8 -9 -14 -29 -30 -35 -50;\n1013;-1 -2 -3 8 9 14 29 30 35 50;\n1014;-1 -2 -3 8 9 -14 29 30 -35 -50;\n1015;-1 -2 -3 -8 -9 14 -29 -30 35 50;\n1016;-1 -2 -3 -8 -9 -14 -29 -30 -35 -50;\n1017;1 2 4 8 10 15 29 31 36 51;\n1018;1 2 4 8 10 -15 29 31 -36 -51;\n1019;1 2 4 -8 -10 15 -29 -31 36 51;\n1020;1 2 4 -8 -10 -15 -29 -31 -36 -51;\n1021;-1 -2 -4 8 10 15 29 31 36 51;\n1022;-1 -2 -4 8 10 -15 29 31 -36 -51;\n1023;-1 -2 -4 -8 -10 15 -29 -31 36 51;\n1024;-1 -2 -4 -8 -10 -15 -29 -31 -36 -51;\n1025;1 2 5 8 11 16 29 32 37 52;\n1026;1 2 5 8 11 -16 29 32 -37 -52;\n1027;1 2 5 -8 -11 16 -29 -32 37 52;\n1028;1 2 5 -8 -11 -16 -29 -32 -37 -52;\n1029;-1 -2 -5 8 11 16 29 32 37 52;\n1030;-1 -2 -5 8 11 -16 29 32 -37 -52;\n1031;-1 -2 -5 -8 -11 16 -29 -32 37 52;\n1032;-1 -2 -5 -8 -11 -16 -29 -32 -37 -52;\n1033;1 2 6 8 12 17 29 33 38 53;\n1040;-1 -2 -6 -8 -12 -17 -29 -33 -38 -53;\n1041;1 2 7 8 13 18 29 34 39 54;\n1048;-1 -2 -7 -8 -13 -18 -29 -34 -39 -54;\n1049;1 3 4 9 10 19 30 31 40 55;\n1050;1 3 4 9 10 -19 30 31 -40 -55;\n1051;1 3 4 -9 -10 19 -30 -31 40 55;\n1052;1 3 4 -9 -10 -19 -30 -31 -40 -55;\n1053;-1 -3 -4 9 10 19 30 31 40 55;\n1054;-1 -3 -4 9 10 -19 30 31 -40 -55;\n1055;-1 -3 -4 -9 -10 19 -30 -31 40 55;\n1056;-1 -3 -4 -9 -10 -19 -30 -31 -40 -55;\n1057;1 3 5 9 11 20 30 32 41 56;\n1058;1 3 5 9 11 -20 30 32 -41 -56;\n1059;1 3 5 -9 -11 20 -30 -32 41 56;\n1060;1 3 5 -9 -11 -20 -30 -32 -41 -56;\n1061;-1 -3 -5 9 11 20 30 32 41 56;\n1062;-1 -3 -5 9 11 -20 30 32 -41 -56;\n1063;-1 -3 -5 -9 -11 20 -30 -32 41 56;\n1064;-1 -3 -5 -9 -11 -20 -30 -32 -41 -56;\n1065;1 3 6 9 12 21 30 33 42 57;\n1072;-1 -3 -6 -9 -12 -21 -30 -33 -42 -57;\n1073;1 3 7 9 13 22 30 34 43 58;\n1080;-1 -3 -7 -9 -13 -22 -30 -34 -43 -58;\n1081;1 4 5 10 11 23 31 32 44 59;\n1082;1 4 5 10 11 -23 31 32 -44 -59;\n1083;1 4 5 -10 -11 23 -31 -32 44 59;\n1086;-1 -4 -5 10 11 -23 31 32 -44 -59;\n1087;-1 -4 -5 -10 -11 23 -31 -32 44 59;\n1088;-1 -4 -5 -10 -11 -23 -31 -32 -44 -59;\n1089;1 4 6 10 12 24 31 33 45 60;\n1096;-1 -4 -6 -10 -12 -24 -31 -33 -45 -60;\n1097;1 4 7 10 13 25 31 34 46 61;\n1104;-1 -4 -7 -10 -13 -25 -31 -34 -46 -61;\n1105;1 5 6 11 12 26 32 33 47 62;\n1112;-1 -5 -6 -11 -12 -26 -32 -33 -47 -62;\n1113;1 5 7 11 13 27 32 34 48 63;\n1120;-1 -5 -7 -11 -13 -27 -32 -34 -48 -63;\n1121;1 6 7 12 13 28 33 34 49 64;\n1128;-1 -6 -7 -12 -13 -28 -33 -34 -49 -64;\n1129;2 3 4 14 15 19 35 36 40 65;\n1130;2 3 4 14 15 -19 35 36 -40 -65;\n1131;2 3 4 -14 -15 19 -35 -36 40 65;\n1132;2 3 4 -14 -15 -19 -35 -36 -40 -65;\n1133;-2 -3 -4 14 15 19 35 36 40 65;\n1134;-2 -3 -4 14 15 -19 35 36 -40 -65;\n1135;-2 -3 -4 -14 -15 19 -35 -36 40 65;\n1136;-2 -3 -4 -14 -15 -19 -35 -36 -40 -65;\n1137;2 3 5 14 16 20 35 37 41 66;\n1138;2 3 5 14 16 -20 35 37 -41 -66;\n1139;2 3 5 -14 -16 20 -35 -37 41 66;\n1140;2 3 5 -14 -16 -20 -35 -37 -41 -66;\n1141;-2 -3 -5 14 16 20 35 37 41 66;\n1142;-2 -3 -5 14 16 -20 35 37 -41 -66;\n1143;-2 -3 -5 -14 -16 20 -35 -37 41 66;\n1144;-2 -3 -5 -14 -16 -20 -35 -37 -41 -66;\n1145;2 3 6 14 17 21 35 38 42 67;\n1152;-2 -3 -6 -14 -17 -21 -35 -38 -42 -67;\n1153;2 3 7 14 18 22 35 39 43 68;\n1160;-2 -3 -7 -14 -18 -22 -35 -39 -43 -68;\n1161;2 4 5 15 16 23 36 37 44 69;\n1162;2 4 5 15 16 -23 36 37 -44 -69;\n1163;2 4 5 -15 -16 23 -36 -37 44 69;\n1164;2 4 5 -15 -16 -23 -36 -37 -44 -69;\n1166;-2 -4 -5 15 16 -23 36 37 -44 -69;\n1167;-2 -4 -5 -15 -16 23 -36 -37 44 69;\n1168;-2 -4 -5 -15 -16 -23 -36 -37 -44 -69;\n1169;2 4 6 15 17 24 36 38 45 70;\n1176;-2 -4 -6 -15 -17 -24 -36 -38 -45 -70;\n1177;2 4 7 15 18 25 36 39 46 71;\n1184;-2 -4 -7 -15 -18 -25 -36 -39 -46 -71;\n1185;2 5 6 16 17 26 37 38 47 72;\n1191;-2 -5 -6 -16 -17 26 -37 -38 47 72;\n1192;-2 -5 -6 -16 -17 -26 -37 -38 -47 -72;\n1193;2 5 7 16 18 27 37 39 48 73;\n1200;-2 -5 -7 -16 -18 -27 -37 -39 -48 -73;\n1201;2 6 7 17 18 28 38 39 49 74;\n1208;-2 -6 -7 -17 -18 -28 -38 -39 -49 -74;\n1209;3 4 5 19 20 23 40 41 44 75;\n1210;3 4 5 19 20 -23 40 41 -44 -75;\n1212;3 4 5 -19 -20 -23 -40 -41 -44 -75;\n1215;-3 -4 -5 -19 -20 23 -40 -41 44 75;\n1216;-3 -4 -5 -19 -20 -23 -40 -41 -44 -75;\n1217;3 4 6 19 21 24 40 42 45 76;\n1219;3 4 6 -19 -21 24 -40 -42 45 76;\n1224;-3 -4 -6 -19 -21 -24 -40 -42 -45 -76;\n1225;3 4 7 19 22 25 40 43 46 77;\n1232;-3 -4 -7 -19 -22 -25 -40 -43 -46 -77;\n1233;3 5 6 20 21 26 41 42 47 78;\n1240;-3 -5 -6 -20 -21 -26 -41 -42 -47 -78;\n1241;3 5 7 20 22 27 41 43 48 79;\n1248;-3 -5 -7 -20 -22 -27 -41 -43 -48 -79;\n1249;3 6 7 21 22 28 42 43 49 80;\n1256;-3 -6 -7 -21 -22 -28 -42 -43 -49 -80;\n1257;4 5 6 23 24 26 44 45 47 81;\n1264;-4 -5 -6 -23 -24 -26 -44 -45 -47 -81;\n1265;4 5 7 23 25 27 44 46 48 82;\n1272;-4 -5 -7 -23 -25 -27 -44 -46 -48 -82;\n1273;4 6 7 24 25 28 45 46 49 83;\n1280;-4 -6 -7 -24 -25 -28 -45 -46 -49 -83;\n1281;5 6 7 26 27 28 47 48 49 84;\n1288;-5 -6 -7 -26 -27 -28 -47 -48 -49 -84;\n1289;8 9 10 14 15 19 50 51 55 65;\n1290;8 9 10 14 15 -19 50 51 -55 -65;\n1291;8 9 10 -14 -15 19 -50 -51 55 65;\n1292;8 9 10 -14 -15 -19 -50 -51 -55 -65;\n1293;-8 -9 -10 14 15 19 50 51 55 65;\n1294;-8 -9 -10 14 15 -19 50 51 -55 -65;\n1295;-8 -9 -10 -14 -15 19 -50 -51 55 65;\n1296;-8 -9 -10 -14 -15 -19 -50 -51 -55 -65;\n1297;8 9 11 14 16 20 50 52 56 66;\n1298;8 9 11 14 16 -20 50 52 -56 -66;\n1299;8 9 11 -14 -16 20 -50 -52 56 66;\n1300;8 9 11 -14 -16 -20 -50 -52 -56 -66;\n1301;-8 -9 -11 14 16 20 50 52 56 66;\n1302;-8 -9 -11 14 16 -20 50 52 -56 -66;\n1303;-8 -9 -11 -14 -16 20 -50 -52 56 66;\n1304;-8 -9 -11 -14 -16 -20 -50 -52 -56 -66;\n1305;8 9 12 14 17 21 50 53 57 67;\n1308;8 9 12 -14 -17 -21 -50 -53 -57 -67;\n1312;-8 -9 -12 -14 -17 -21 -50 -53 -57 -67;\n1313;8 9 13 14 18 22 50 54 58 68;\n1320;-8 -9 -13 -14 -18 -22 -50 -54 -58 -68;\n1321;8 10 11 15 16 23 51 52 59 69;\n1322;8 10 11 15 16 -23 51 52 -59 -69;\n1323;8 10 11 -15 -16 23 -51 -52 59 69;\n1327;-8 -10 -11 -15 -16 23 -51 -52 59 69;\n1328;-8 -10 -11 -15 -16 -23 -51 -52 -59 -69;\n1329;8 10 12 15 17 24 51 53 60 70;\n1336;-8 -10 -12 -15 -17 -24 -51 -53 -60 -70;\n1337;8 10 13 15 18 25 51 54 61 71;\n1344;-8 -10 -13 -15 -18 -25 -51 -54 -61 -71;\n1345;8 11 12 16 17 26 52 53 62 72;\n1352;-8 -11 -12 -16 -17 -26 -52 -53 -62 -72;\n1353;8 11 13 16 18 27 52 54 63 73;\n1360;-8 -11 -13 -16 -18 -27 -52 -54 -63 -73;\n1361;8 12 13 17 18 28 53 54 64 74;\n1368;-8 -12 -13 -17 -18 -28 -53 -54 -64 -74;\n1369;9 10 11 19 20 23 55 56 59 75;\n1370;9 10 11 19 20 -23 55 56 -59 -75;\n1371;9 10 11 -19 -20 23 -55 -56 59 75;\n1375;-9 -10 -11 -19 -20 23 -55 -56 59 75;\n1376;-9 -10 -11 -19 -20 -23 -55 -56 -59 -75;\n1377;9 10 12 19 21 24 55 57 60 76;\n1384;-9 -10 -12 -19 -21 -24 -55 -57 -60 -76;\n1385;9 10 13 19 22 25 55 58 61 77;\n1392;-9 -10 -13 -19 -22 -25 -55 -58 -61 -77;\n1393;9 11 12 20 21 26 56 57 62 78;\n1400;-9 -11 -12 -20 -21 -26 -56 -57 -62 -78;\n1401;9 11 13 20 22 27 56 58 63 79;\n1408;-9 -11 -13 -20 -22 -27 -56 -58 -63 -79;\n1409;9 12 13 21 22 28 57 58 64 80;\n1416;-9 -12 -13 -21 -22 -28 -57 -58 -64 -80;\n1417;10 11 12 23 24 26 59 60 62 81;\n1424;-10 -11 -12 -23 -24 -26 -59 -60 -62 -81;\n1425;10 11 13 23 25 27 59 61 63 82;\n1432;-10 -11 -13 -23 -25 -27 -59 -61 -63 -82;\n1433;10 12 13 24 25 28 60 61 64 83;\n1440;-10 -12 -13 -24 -25 -28 -60 -61 -64 -83;\n1441;11 12 13 26 27 28 62 63 64 84;\n1448;-11 -12 -13 -26 -27 -28 -62 -63 -64 -84;\n1449;14 15 16 19 20 23 65 66 69 75;\n1450;14 15 16 19 20 -23 65 66 -69 -75;\n1451;14 15 16 -19 -20 23 -65 -66 69 75;\n1452;14 15 16 -19 -20 -23 -65 -66 -69 -75;\n1455;-14 -15 -16 -19 -20 23 -65 -66 69 75;\n1456;-14 -15 -16 -19 -20 -23 -65 -66 -69 -75;\n1457;14 15 17 19 21 24 65 67 70 76;\n1464;-14 -15 -17 -19 -21 -24 -65 -67 -70 -76;\n1465;14 15 18 19 22 25 65 68 71 77;\n1472;-14 -15 -18 -19 -22 -25 -65 -68 -71 -77;\n1473;14 16 17 20 21 26 66 67 72 78;\n1479;-14 -16 -17 -20 -21 26 -66 -67 72 78;\n1480;-14 -16 -17 -20 -21 -26 -66 -67 -72 -78;\n1481;14 16 18 20 22 27 66 68 73 79;\n1484;14 16 18 -20 -22 -27 -66 -68 -73 -79;\n1488;-14 -16 -18 -20 -22 -27 -66 -68 -73 -79;\n1489;14 17 18 21 22 28 67 68 74 80;\n1496;-14 -17 -18 -21 -22 -28 -67 -68 -74 -80;\n1497;15 16 17 23 24 26 69 70 72 81;\n1504;-15 -16 -17 -23 -24 -26 -69 -70 -72 -81;\n1505;15 16 18 23 25 27 69 71 73 82;\n1512;-15 -16 -18 -23 -25 -27 -69 -71 -73 -82;\n1513;15 17 18 24 25 28 70 71 74 83;\n1520;-15 -17 -18 -24 -25 -28 -70 -71 -74 -83;\n1521;16 17 18 26 27 28 72 73 74 84;\n1528;-16 -17 -18 -26 -27 -28 -72 -73 -74 -84;\n1529;19 20 21 23 24 26 75 76 78 81;\n1536;-19 -20 -21 -23 -24 -26 -75 -76 -78 -81;\n1537;19 20 22 23 25 27 75 77 79 82;\n1544;-19 -20 -22 -23 -25 -27 -75 -77 -79 -82;\n1545;19 21 22 24 25 28 76 77 80 83;\n1552;-19 -21 -22 -24 -25 -28 -76 -77 -80 -83;\n1553;20 21 22 26 27 28 78 79 80 84;\n1560;-20 -21 -22 -26 -27 -28 -78 -79 -80 -84;\n1561;23 24 25 26 27 28 81 82 83 84;\n1568;-23 -24 -25 -26 -27 -28 -81 -82 -83 -84;\n1569;29 30 31 35 36 40 50 51 55 65;\n1570;29 30 31 35 36 -40 50 51 -55 -65;\n1571;29 30 31 -35 -36 40 -50 -51 55 65;\n1572;29 30 31 -35 -36 -40 -50 -51 -55 -65;\n1573;-29 -30 -31 35 36 40 50 51 55 65;\n1574;-29 -30 -31 35 36 -40 50 51 -55 -65;\n1575;-29 -30 -31 -35 -36 40 -50 -51 55 65;\n1576;-29 -30 -31 -35 -36 -40 -50 -51 -55 -65;\n1577;29 30 32 35 37 41 50 52 56 66;\n1578;29 30 32 35 37 -41 50 52 -56 -66;\n1579;29 30 32 -35 -37 41 -50 -52 56 66;\n1580;29 30 32 -35 -37 -41 -50 -52 -56 -66;\n1581;-29 -30 -32 35 37 41 50 52 56 66;\n1582;-29 -30 -32 35 37 -41 50 52 -56 -66;\n1583;-29 -30 -32 -35 -37 41 -50 -52 56 66;\n1584;-29 -30 -32 -35 -37 -41 -50 -52 -56 -66;\n1585;29 30 33 35 38 42 50 53 57 67;\n1587;29 30 33 -35 -38 42 -50 -53 57 67;\n1588;29 30 33 -35 -38 -42 -50 -53 -57 -67;\n1589;-29 -30 -33 35 38 42 50 53 57 67;\n1590;-29 -30 -33 35 38 -42 50 53 -57 -67;\n1592;-29 -30 -33 -35 -38 -42 -50 -53 -57 -67;\n1593;29 30 34 35 39 43 50 54 58 68;\n1596;29 30 34 -35 -39 -43 -50 -54 -58 -68;\n1600;-29 -30 -34 -35 -39 -43 -50 -54 -58 -68;\n1601;29 31 32 36 37 44 51 52 59 69;\n1602;29 31 32 36 37 -44 51 52 -59 -69;\n1603;29 31 32 -36 -37 44 -51 -52 59 69;\n1604;29 31 32 -36 -37 -44 -51 -52 -59 -69;\n1605;-29 -31 -32 36 37 44 51 52 59 69;\n1606;-29 -31 -32 36 37 -44 51 52 -59 -69;\n1607;-29 -31 -32 -36 -37 44 -51 -52 59 69;\n1608;-29 -31 -32 -36 -37 -44 -51 -52 -59 -69;\n1609;29 31 33 36 38 45 51 53 60 70;\n1610;29 31 33 36 38 -45 51 53 -60 -70;\n1611;29 31 33 -36 -38 45 -51 -53 60 70;\n1612;29 31 33 -36 -38 -45 -51 -53 -60 -70;\n1613;-29 -31 -33 36 38 45 51 53 60 70;\n1614;-29 -31 -33 36 38 -45 51 53 -60 -70;\n1615;-29 -31 -33 -36 -38 45 -51 -53 60 70;\n1616;-29 -31 -33 -36 -38 -45 -51 -53 -60 -70;\n1617;29 31 34 36 39 46 51 54 61 71;\n1620;29 31 34 -36 -39 -46 -51 -54 -61 -71;\n1624;-29 -31 -34 -36 -39 -46 -51 -54 -61 -71;\n1625;29 32 33 37 38 47 52 53 62 72;\n1626;29 32 33 37 38 -47 52 53 -62 -72;\n1627;29 32 33 -37 -38 47 -52 -53 62 72;\n1628;29 32 33 -37 -38 -47 -52 -53 -62 -72;\n1629;-29 -32 -33 37 38 47 52 53 62 72;\n1630;-29 -32 -33 37 38 -47 52 53 -62 -72;\n1631;-29 -32 -33 -37 -38 47 -52 -53 62 72;\n1632;-29 -32 -33 -37 -38 -47 -52 -53 -62 -72;\n1633;29 32 34 37 39 48 52 54 63 73;\n1640;-29 -32 -34 -37 -39 -48 -52 -54 -63 -73;\n1641;29 33 34 38 39 49 53 54 64 74;\n1648;-29 -33 -34 -38 -39 -49 -53 -54 -64 -74;\n1649;30 31 32 40 41 44 55 56 59 75;\n1650;30 31 32 40 41 -44 55 56 -59 -75;\n1651;30 31 32 -40 -41 44 -55 -56 59 75;\n1652;30 31 32 -40 -41 -44 -55 -56 -59 -75;\n1653;-30 -31 -32 40 41 44 55 56 59 75;\n1654;-30 -31 -32 40 41 -44 55 56 -59 -75;\n1655;-30 -31 -32 -40 -41 44 -55 -56 59 75;\n1656;-30 -31 -32 -40 -41 -44 -55 -56 -59 -75;\n1657;30 31 33 40 42 45 55 57 60 76;\n1658;30 31 33 40 42 -45 55 57 -60 -76;\n1659;30 31 33 -40 -42 45 -55 -57 60 76;\n1660;30 31 33 -40 -42 -45 -55 -57 -60 -76;\n1661;-30 -31 -33 40 42 45 55 57 60 76;\n1662;-30 -31 -33 40 42 -45 55 57 -60 -76;\n1663;-30 -31 -33 -40 -42 45 -55 -57 60 76;\n1664;-30 -31 -33 -40 -42 -45 -55 -57 -60 -76;\n1665;30 31 34 40 43 46 55 58 61 77;\n1672;-30 -31 -34 -40 -43 -46 -55 -58 -61 -77;\n1673;30 32 33 41 42 47 56 57 62 78;\n1674;30 32 33 41 42 -47 56 57 -62 -78;\n1675;30 32 33 -41 -42 47 -56 -57 62 78;\n1676;30 32 33 -41 -42 -47 -56 -57 -62 -78;\n1677;-30 -32 -33 41 42 47 56 57 62 78;\n1678;-30 -32 -33 41 42 -47 56 57 -62 -78;\n1679;-30 -32 -33 -41 -42 47 -56 -57 62 78;\n1680;-30 -32 -33 -41 -42 -47 -56 -57 -62 -78;\n1681;30 32 34 41 43 48 56 58 63 79;\n1684;30 32 34 -41 -43 -48 -56 -58 -63 -79;\n1685;-30 -32 -34 41 43 48 56 58 63 79;\n1688;-30 -32 -34 -41 -43 -48 -56 -58 -63 -79;\n1689;30 33 34 42 43 49 57 58 64 80;\n1696;-30 -33 -34 -42 -43 -49 -57 -58 -64 -80;\n1697;31 32 33 44 45 47 59 60 62 81;\n1698;31 32 33 44 45 -47 59 60 -62 -81;\n1699;31 32 33 -44 -45 47 -59 -60 62 81;\n1700;31 32 33 -44 -45 -47 -59 -60 -62 -81;\n1701;-31 -32 -33 44 45 47 59 60 62 81;\n1702;-31 -32 -33 44 45 -47 59 60 -62 -81;\n1703;-31 -32 -33 -44 -45 47 -59 -60 62 81;\n1704;-31 -32 -33 -44 -45 -47 -59 -60 -62 -81;\n1705;31 32 34 44 46 48 59 61 63 82;\n1708;31 32 34 -44 -46 -48 -59 -61 -63 -82;\n1712;-31 -32 -34 -44 -46 -48 -59 -61 -63 -82;\n1713;31 33 34 45 46 49 60 61 64 83;\n1716;31 33 34 -45 -46 -49 -60 -61 -64 -83;\n1720;-31 -33 -34 -45 -46 -49 -60 -61 -64 -83;\n1721;32 33 34 47 48 49 62 63 64 84;\n1728;-32 -33 -34 -47 -48 -49 -62 -63 -64 -84;\n1729;35 36 37 40 41 44 65 66 69 75;\n1730;35 36 37 40 41 -44 65 66 -69 -75;\n1731;35 36 37 -40 -41 44 -65 -66 69 75;\n1732;35 36 37 -40 -41 -44 -65 -66 -69 -75;\n1733;-35 -36 -37 40 41 44 65 66 69 75;\n1734;-35 -36 -37 40 41 -44 65 66 -69 -75;\n1735;-35 -36 -37 -40 -41 44 -65 -66 69 75;\n1736;-35 -36 -37 -40 -41 -44 -65 -66 -69 -75;\n1737;35 36 38 40 42 45 65 67 70 76;\n1738;35 36 38 40 42 -45 65 67 -70 -76;\n1739;35 36 38 -40 -42 45 -65 -67 70 76;\n1740;35 36 38 -40 -42 -45 -65 -67 -70 -76;\n1741;-35 -36 -38 40 42 45 65 67 70 76;\n1743;-35 -36 -38 -40 -42 45 -65 -67 70 76;\n1744;-35 -36 -38 -40 -42 -45 -65 -67 -70 -76;\n1745;35 36 39 40 43 46 65 68 71 77;\n1751;-35 -36 -39 -40 -43 46 -65 -68 71 77;\n1752;-35 -36 -39 -40 -43 -46 -65 -68 -71 -77;\n1753;35 37 38 41 42 47 66 67 72 78;\n1754;35 37 38 41 42 -47 66 67 -72 -78;\n1755;35 37 38 -41 -42 47 -66 -67 72 78;\n1756;35 37 38 -41 -42 -47 -66 -67 -72 -78;\n1757;-35 -37 -38 41 42 47 66 67 72 78;\n1758;-35 -37 -38 41 42 -47 66 67 -72 -78;\n1759;-35 -37 -38 -41 -42 47 -66 -67 72 78;\n1760;-35 -37 -38 -41 -42 -47 -66 -67 -72 -78;\n1761;35 37 39 41 43 48 66 68 73 79;\n1764;35 37 39 -41 -43 -48 -66 -68 -73 -79;\n1765;-35 -37 -39 41 43 48 66 68 73 79;\n1767;-35 -37 -39 -41 -43 48 -66 -68 73 79;\n1768;-35 -37 -39 -41 -43 -48 -66 -68 -73 -79;\n1769;35 38 39 42 43 49 67 68 74 80;\n1772;35 38 39 -42 -43 -49 -67 -68 -74 -80;\n1773;-35 -38 -39 42 43 49 67 68 74 80;\n1776;-35 -38 -39 -42 -43 -49 -67 -68 -74 -80;\n1777;36 37 38 44 45 47 69 70 72 81;\n1778;36 37 38 44 45 -47 69 70 -72 -81;\n1779;36 37 38 -44 -45 47 -69 -70 72 81;\n1780;36 37 38 -44 -45 -47 -69 -70 -72 -81;\n1781;-36 -37 -38 44 45 47 69 70 72 81;\n1782;-36 -37 -38 44 45 -47 69 70 -72 -81;\n1783;-36 -37 -38 -44 -45 47 -69 -70 72 81;\n1784;-36 -37 -38 -44 -45 -47 -69 -70 -72 -81;\n1785;36 37 39 44 46 48 69 71 73 82;\n1788;36 37 39 -44 -46 -48 -69 -71 -73 -82;\n1792;-36 -37 -39 -44 -46 -48 -69 -71 -73 -82;\n1793;36 38 39 45 46 49 70 71 74 83;\n1794;36 38 39 45 46 -49 70 71 -74 -83;\n1796;36 38 39 -45 -46 -49 -70 -71 -74 -83;\n1800;-36 -38 -39 -45 -46 -49 -70 -71 -74 -83;\n1801;37 38 39 47 48 49 72 73 74 84;\n1802;37 38 39 47 48 -49 72 73 -74 -84;\n1808;-37 -38 -39 -47 -48 -49 -72 -73 -74 -84;\n1809;40 41 42 44 45 47 75 76 78 81;\n1810;40 41 42 44 45 -47 75 76 -78 -81;\n1811;40 41 42 -44 -45 47 -75 -76 78 81;\n1813;-40 -41 -42 44 45 47 75 76 78 81;\n1814;-40 -41 -42 44 45 -47 75 76 -78 -81;\n1816;-40 -41 -42 -44 -45 -47 -75 -76 -78 -81;\n1817;40 41 43 44 46 48 75 77 79 82;\n1818;40 41 43 44 46 -48 75 77 -79 -82;\n1820;40 41 43 -44 -46 -48 -75 -77 -79 -82;\n1822;-40 -41 -43 44 46 -48 75 77 -79 -82;\n1824;-40 -41 -43 -44 -46 -48 -75 -77 -79 -82;\n1825;40 42 43 45 46 49 76 77 80 83;\n1827;40 42 43 -45 -46 49 -76 -77 80 83;\n1832;-40 -42 -43 -45 -46 -49 -76 -77 -80 -83;\n1833;41 42 43 47 48 49 78 79 80 84;\n1834;41 42 43 47 48 -49 78 79 -80 -84;\n1839;-41 -42 -43 -47 -48 49 -78 -79 80 84;\n1840;-41 -42 -43 -47 -48 -49 -78 -79 -80 -84;\n1841;44 45 46 47 48 49 81 82 83 84;\n1843;44 45 46 -47 -48 49 -81 -82 83 84;\n1848;-44 -45 -46 -47 -48 -49 -81 -82 -83 -84;\n1849;50 51 52 55 56 59 65 66 69 75;\n1850;50 51 52 55 56 -59 65 66 -69 -75;\n1851;50 51 52 -55 -56 59 -65 -66 69 75;\n1852;50 51 52 -55 -56 -59 -65 -66 -69 -75;\n1853;-50 -51 -52 55 56 59 65 66 69 75;\n1854;-50 -51 -52 55 56 -59 65 66 -69 -75;\n1855;-50 -51 -52 -55 -56 59 -65 -66 69 75;\n1856;-50 -51 -52 -55 -56 -59 -65 -66 -69 -75;\n1857;50 51 53 55 57 60 65 67 70 76;\n1858;50 51 53 55 57 -60 65 67 -70 -76;\n1859;50 51 53 -55 -57 60 -65 -67 70 76;\n1860;50 51 53 -55 -57 -60 -65 -67 -70 -76;\n1861;-50 -51 -53 55 57 60 65 67 70 76;\n1862;-50 -51 -53 55 57 -60 65 67 -70 -76;\n1863;-50 -51 -53 -55 -57 60 -65 -67 70 76;\n1864;-50 -51 -53 -55 -57 -60 -65 -67 -70 -76;\n1865;50 51 54 55 58 61 65 68 71 77;\n1868;50 51 54 -55 -58 -61 -65 -68 -71 -77;\n1869;-50 -51 -54 55 58 61 65 68 71 77;\n1871;-50 -51 -54 -55 -58 61 -65 -68 71 77;\n1872;-50 -51 -54 -55 -58 -61 -65 -68 -71 -77;\n1873;50 52 53 56 57 62 66 67 72 78;\n1874;50 52 53 56 57 -62 66 67 -72 -78;\n1875;50 52 53 -56 -57 62 -66 -67 72 78;\n1876;50 52 53 -56 -57 -62 -66 -67 -72 -78;\n1877;-50 -52 -53 56 57 62 66 67 72 78;\n1878;-50 -52 -53 56 57 -62 66 67 -72 -78;\n1879;-50 -52 -53 -56 -57 62 -66 -67 72 78;\n1880;-50 -52 -53 -56 -57 -62 -66 -67 -72 -78;\n1881;50 52 54 56 58 63 66 68 73 79;\n1882;50 52 54 56 58 -63 66 68 -73 -79;\n1884;50 52 54 -56 -58 -63 -66 -68 -73 -79;\n1885;-50 -52 -54 56 58 63 66 68 73 79;\n1887;-50 -52 -54 -56 -58 63 -66 -68 73 79;\n1888;-50 -52 -54 -56 -58 -63 -66 -68 -73 -79;\n1889;50 53 54 57 58 64 67 68 74 80;\n1890;50 53 54 57 58 -64 67 68 -74 -80;\n1891;50 53 54 -57 -58 64 -67 -68 74 80;\n1892;50 53 54 -57 -58 -64 -67 -68 -74 -80;\n1893;-50 -53 -54 57 58 64 67 68 74 80;\n1895;-50 -53 -54 -57 -58 64 -67 -68 74 80;\n1896;-50 -53 -54 -57 -58 -64 -67 -68 -74 -80;\n1897;51 52 53 59 60 62 69 70 72 81;\n1898;51 52 53 59 60 -62 69 70 -72 -81;\n1899;51 52 53 -59 -60 62 -69 -70 72 81;\n1900;51 52 53 -59 -60 -62 -69 -70 -72 -81;\n1901;-51 -52 -53 59 60 62 69 70 72 81;\n1902;-51 -52 -53 59 60 -62 69 70 -72 -81;\n1903;-51 -52 -53 -59 -60 62 -69 -70 72 81;\n1904;-51 -52 -53 -59 -60 -62 -69 -70 -72 -81;\n1905;51 52 54 59 61 63 69 71 73 82;\n1908;51 52 54 -59 -61 -63 -69 -71 -73 -82;\n1909;-51 -52 -54 59 61 63 69 71 73 82;\n1911;-51 -52 -54 -59 -61 63 -69 -71 73 82;\n1912;-51 -52 -54 -59 -61 -63 -69 -71 -73 -82;\n1913;51 53 54 60 61 64 70 71 74 83;\n1914;51 53 54 60 61 -64 70 71 -74 -83;\n1916;51 53 54 -60 -61 -64 -70 -71 -74 -83;\n1917;-51 -53 -54 60 61 64 70 71 74 83;\n1919;-51 -53 -54 -60 -61 64 -70 -71 74 83;\n1920;-51 -53 -54 -60 -61 -64 -70 -71 -74 -83;\n1921;52 53 54 62 63 64 72 73 74 84;\n1923;52 53 54 -62 -63 64 -72 -73 74 84;\n1924;52 53 54 -62 -63 -64 -72 -73 -74 -84;\n1925;-52 -53 -54 62 63 64 72 73 74 84;\n1926;-52 -53 -54 62 63 -64 72 73 -74 -84;\n1928;-52 -53 -54 -62 -63 -64 -72 -73 -74 -84;\n1929;55 56 57 59 60 62 75 76 78 81;\n1930;55 56 57 59 60 -62 75 76 -78 -81;\n1931;55 56 57 -59 -60 62 -75 -76 78 81;\n1932;55 56 57 -59 -60 -62 -75 -76 -78 -81;\n1933;-55 -56 -57 59 60 62 75 76 78 81;\n1934;-55 -56 -57 59 60 -62 75 76 -78 -81;\n1935;-55 -56 -57 -59 -60 62 -75 -76 78 81;\n1936;-55 -56 -57 -59 -60 -62 -75 -76 -78 -81;\n1937;55 56 58 59 61 63 75 77 79 82;\n1938;55 56 58 59 61 -63 75 77 -79 -82;\n1939;55 56 58 -59 -61 63 -75 -77 79 82;\n1940;55 56 58 -59 -61 -63 -75 -77 -79 -82;\n1941;-55 -56 -58 59 61 63 75 77 79 82;\n1942;-55 -56 -58 59 61 -63 75 77 -79 -82;\n1943;-55 -56 -58 -59 -61 63 -75 -77 79 82;\n1944;-55 -56 -58 -59 -61 -63 -75 -77 -79 -82;\n1945;55 57 58 60 61 64 76 77 80 83;\n1946;55 57 58 60 61 -64 76 77 -80 -83;\n1947;55 57 58 -60 -61 64 -76 -77 80 83;\n1948;55 57 58 -60 -61 -64 -76 -77 -80 -83;\n1949;-55 -57 -58 60 61 64 76 77 80 83;\n1950;-55 -57 -58 60 61 -64 76 77 -80 -83;\n1951;-55 -57 -58 -60 -61 64 -76 -77 80 83;\n1952;-55 -57 -58 -60 -61 -64 -76 -77 -80 -83;\n1953;56 57 58 62 63 64 78 79 80 84;\n1954;56 57 58 62 63 -64 78 79 -80 -84;\n1955;56 57 58 -62 -63 64 -78 -79 80 84;\n1956;56 57 58 -62 -63 -64 -78 -79 -80 -84;\n1957;-56 -57 -58 62 63 64 78 79 80 84;\n1958;-56 -57 -58 62 63 -64 78 79 -80 -84;\n1959;-56 -57 -58 -62 -63 64 -78 -79 80 84;\n1960;-56 -57 -58 -62 -63 -64 -78 -79 -80 -84;\n1961;59 60 61 62 63 64 81 82 83 84;\n1962;59 60 61 62 63 -64 81 82 -83 -84;\n1963;59 60 61 -62 -63 64 -81 -82 83 84;\n1964;59 60 61 -62 -63 -64 -81 -82 -83 -84;\n1965;-59 -60 -61 62 63 64 81 82 83 84;\n1966;-59 -60 -61 62 63 -64 81 82 -83 -84;\n1967;-59 -60 -61 -62 -63 64 -81 -82 83 84;\n1968;-59 -60 -61 -62 -63 -64 -81 -82 -83 -84;\n1969;65 66 67 69 70 72 75 76 78 81;\n1970;65 66 67 69 70 -72 75 76 -78 -81;\n1971;65 66 67 -69 -70 72 -75 -76 78 81;\n1972;65 66 67 -69 -70 -72 -75 -76 -78 -81;\n1973;-65 -66 -67 69 70 72 75 76 78 81;\n1974;-65 -66 -67 69 70 -72 75 76 -78 -81;\n1975;-65 -66 -67 -69 -70 72 -75 -76 78 81;\n1976;-65 -66 -67 -69 -70 -72 -75 -76 -78 -81;\n1977;65 66 68 69 71 73 75 77 79 82;\n1978;65 66 68 69 71 -73 75 77 -79 -82;\n1979;65 66 68 -69 -71 73 -75 -77 79 82;\n1980;65 66 68 -69 -71 -73 -75 -77 -79 -82;\n1981;-65 -66 -68 69 71 73 75 77 79 82;\n1982;-65 -66 -68 69 71 -73 75 77 -79 -82;\n1983;-65 -66 -68 -69 -71 73 -75 -77 79 82;\n1984;-65 -66 -68 -69 -71 -73 -75 -77 -79 -82;\n1985;65 67 68 70 71 74 76 77 80 83;\n1986;65 67 68 70 71 -74 76 77 -80 -83;\n1987;65 67 68 -70 -71 74 -76 -77 80 83;\n1988;65 67 68 -70 -71 -74 -76 -77 -80 -83;\n1989;-65 -67 -68 70 71 74 76 77 80 83;\n1990;-65 -67 -68 70 71 -74 76 77 -80 -83;\n1991;-65 -67 -68 -70 -71 74 -76 -77 80 83;\n1992;-65 -67 -68 -70 -71 -74 -76 -77 -80 -83;\n1993;66 67 68 72 73 74 78 79 80 84;\n1994;66 67 68 72 73 -74 78 79 -80 -84;\n1995;66 67 68 -72 -73 74 -78 -79 80 84;\n1996;66 67 68 -72 -73 -74 -78 -79 -80 -84;\n1997;-66 -67 -68 72 73 74 78 79 80 84;\n1998;-66 -67 -68 72 73 -74 78 79 -80 -84;\n1999;-66 -67 -68 -72 -73 74 -78 -79 80 84;\n2000;-66 -67 -68 -72 -73 -74 -78 -79 -80 -84;\n2001;69 70 71 72 73 74 81 82 83 84;\n2002;69 70 71 72 73 -74 81 82 -83 -84;\n2003;69 70 71 -72 -73 74 -81 -82 83 84;\n2004;69 70 71 -72 -73 -74 -81 -82 -83 -84;\n2005;-69 -70 -71 72 73 74 81 82 83 84;\n2006;-69 -70 -71 72 73 -74 81 82 -83 -84;\n2007;-69 -70 -71 -72 -73 74 -81 -82 83 84;\n2008;-69 -70 -71 -72 -73 -74 -81 -82 -83 -84;\n2009;75 76 77 78 79 80 81 82 83 84;\n2010;75 76 77 78 79 -80 81 82 -83 -84;\n2011;75 76 77 -78 -79 80 -81 -82 83 84;\n2012;75 76 77 -78 -79 -80 -81 -82 -83 -84;\n2013;-75 -76 -77 78 79 80 81 82 83 84;\n2014;-75 -76 -77 78 79 -80 81 82 -83 -84;\n2015;-75 -76 -77 -78 -79 80 -81 -82 83 84;\n2016;-75 -76 -77 -78 -79 -80 -81 -82 -83 -84;\n2017;-53 -54 55 56 -57 -58 59 -60 -61 -62 -63 -64 66 65 -67 -68 69 -70 -71 -72 -73 -74 75 -80 -83 -84;1896 1928 1920 1849\n2018;53 55 56 -57 59 -60 -62 66 65 69 75;745 769 785 1849\n2019;-57 -58 59 -60 -61 -62 -63 -64 -67 -68 69 -70 -71 -72 -73 -74 75 -76 -77 -78 -79 -80 -83 -84;2000 1992 1960 1952 2018 803 2017\n2020;57 59 -60 -62 66 65 -67 69 75;749 817 833 740 732 1849\n2021;-60 -61 -62 -63 -64 -67 -68 -70 -71 -72 -73 -74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2000 1992 2008 2016 1968 2020 851 2019\n2022;60 -62 66 65 -67 69 -70 75 -76;773 775 821 857 764 747 812 1849\n2023;-62 -63 -64 -67 -68 -70 -71 -72 -73 -74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2000 1992 2008 2016 2022 873 2021\n2024;62 66 65 -67 69 -70 -72 75 -76 -78 -81;789 791 837 839 861 747 771 819 1849\n2025;-64 -67 -68 -70 -71 -72 -73 -74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2016 2008 1992 2000 2024 881 2023\n2026;-67 -68 -70 -71 -72 -73 -74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2008 2016 1992 2000 2024 2025 885\n2027;64 66 65 -68 69 -70 -72 -74 75 -76 -78 -80 -81 -83;805 807 853 877 771 787 755 819 835 859 1849\n2028;-29 -30 -50 -68 -34 -35 -39 -54 -58;1600 517\n2029;-32 -50 52 56 -68;755 794 757 468 500 555 485 453 2028\n2033;29 32 51 52 59 69;472 528 460 462 1601\n2034;-30 -58 -50 -68 -34 -35 -29 -54;2028 485\n2035;51 52 55 56 59 66 65 -68 69 75;1849 755 757 2029 2033 483 451 453 2034\n2036;-51 -64 -70 -71 -74 -83;779 781 771 773 1920\n2037;56 51 75 52 55 66 65 -68 69;2035 766\n2038;-68 -70 -71 -72 -73 -74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2008 2016 2026 897 913 2027 2036 764 736 744 2037\n2039;68 -72 -73 -74 -78 -79 -80 -84;921 929 1996\n2040;51 52 56 69 65 -68 75;892 736 2037\n2041;-5 -35 37 41 -68;595 634 597 68 100 155 53 85 117 1160\n2042;-3 -7 -14 -18 -22 -30 -34 5 -35 32 -54 -50 52 -68;47 757 2034 472 72 32 597 595 15 1160 1080 1320 1025\n2043;3 19 44 41 5 75 20 23 40;1209 92\n2044;-3 -30 -34 5 -35 32 -54 -50 52 -68;597 595 115 55 87 2042 117\n2045;3 40 44 41 5 75 20 23;2043 94\n2047;30 55 32 56 75;504 816 528 492 494 1649\n2048;-30 41 32 -54 -50 52 -68;472 757 515 455 2034 2041 32 72 2044 51 11 8 1025\n2049;52 56 69 65 -71 -68 -74 75 -76 -77 -80 -83;2040 732 779 781 757 2029 807 504 2048 2047 819 821 1952\n2050;-52 -72 -73 -74 -84;795 797 787 789 807 1928\n2051;-71 -72 -73 -74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2050 2039 2016 2038 901 937 892 744 2049\n2052;-72 -73 -74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2039 2051 911\n2053;56 -68 65 69 66 -73 -74 75 -76 -77 -80 -83;911 816 2049 738 762 795 757 1853 781 807 819 821 1952\n2054;-56 -78 -79 -80 -84;843 845 835 837 855 1960\n2055;-57 -50 -58 -64 70 69 67 66 72 75 -76 -77 56 -80 -83;831 899 816 752 823 1952 772 788 1853\n2056;-52 55 -50 65 69 66 75 56;816 764 1853\n2059;-32 -51 52 55 -50 -58 -64 65 59 -76 -77 56 -80 -83;831 842 468 500 524 555 453 461 517 541 567 1575 659 661 1832\n2060;-51 52 57 -50 -58 -64 65 72 75 -76 -77 56 -80 -83;790 788 819 816 2059 472 2047 548 550 628 455 512 1625 659 459 461 1575\n2061;5 40 -30 -29 41 44 32 52 -50 72 75;453 472 628 790 550 548 788 32 128 104 72 148 150 2045 268 348 1345 15 55 1105 1185 1016\n2062;-36 -7 -4 -2 -46 -39 -71;141 85 61 1184\n2063;32 51 52 57 -50 69 72 75 -76 56;790 819 816 528 504 472 2033 2047 548 453 512 659 2061 68 100 28 7 53 15 1016\n2065;-40 -49 -46 -43 -76 -77 -80 -83;659 661 1832\n2066;-58 -64 68 70 69 67 66 72 75 -76 -77 56 -80 -83;899 816 758 842 831 2055 819 2056 2060 2063 500 524 555 517 541 567 2065 652 654 1653\n2067;51 32 57 55 65 69 66 72 75 -76 56;816 764 1849 2063\n2069;-31 40 -30 57 55 65 69 66 72 75 -76 56;654 652 816 1653 2067 732 1853 463 472 455 788 790 1575 628 630 548 1625\n2070;31 57 55 65 69 66 72 75 -76 56;816 524 2067 732 1853 459 788 790 472 476 478 550 1625\n2071;-40 -46 -83 -43 -76 -77 -80;2065 695\n2072;-40 -76 -77 -80 -83;667 669 2071\n2073;-64 68 70 69 67 66 72 75 -76 -77 56 -80 -83;899 2072 2066 827 849 2070 492 2069\n2074;-73 -74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2072 2016 2054 2052 917 919 941 943 899 2053 2073 853 819 2070 492 2069\n2075;-74 -76 -77 -78 -79 -80 -81 -82 -83 -84;2072 2016 2054 2074 925 927 949 951 961 907 929 953 2073 853 819 2070 492 2069\n2076;-76 -77 -78 -79 -80 -81 -82 -83 -84;2054 2016 2072 2075 933 935 957 965 899 915 939 2073 853 819 2070 492 2069\n2077;53 29 74 33 34 38 49 54 64;1641 488\n2079;51 65 70 67 72 69 32 -31 -30 40 75 76;493 822 660 509 654 652 772 1857 764 460 455 472 2061 68 100 28 7 53 15 1016\n2080;65 70 67 66 72 69 -31 62 -30 47 40 75 76 56;493 822 660 509 662 1661 816 654 652 1653 2079 732 1853 463 455 1861 472 1741 1575 1625\n2081;-5 37 -65 32 -31 -30 44 41 40 -77;573 450 493 735 733 909 907 575 68 100 124 28 7 15 23 1055 1015 1023 387 389 315 1472\n2083;72 69 -31 -30 40 76 -77 56 -78 -81;493 822 660 509 662 1661 969 816 654 652 1653 1930 1810 917 919 943 2080 573 575 907 909 733 735 450 580 748 740 2081 32 128 104 72 148 150 2045 268 348 1345 52 15 1105 21 19 1055 1015 1023 387 389 315 1472\n2084;-65 -29 37 -68 33 32 -31 62 -30 47 40 75 -77;911 493 654 652 573 575 733 735 2081 32 128 104 148 150 2045 268 52 15 1105 7 21 19 1055 1015 1023 387 389 315 1472\n2085;65 -72 69 76 -78 -81;969 892 900 902 1970\n2086;69 -31 -30 40 76 -77 -78 -79 -80 -81 -84;493 822 660 509 662 1661 969 2054 816 654 652 1653 1930 1810 2083 963 965 2039 629 2085 573 2084 450\n2087;-31 -30 40 76 -77 -78 -79 -80 -81 -84;969 493 660 509 2054 816 822 1930 654 652 662 1810 1653 1661 2086 894 605 607 907 2084 458\n2088;29 33 32 -30 40 76 56 -78 -81;969 493 660 509 816 822 1930 654 652 662 1810 450 452 573 581 894 2085 2056 788 472 480 1625\n2089;65 36 51 53 -29 32 -30 40 76 -78 -81;467 465 493 822 660 509 969 654 652 892 894 900 902 2085 1857 1729 2061 68 100 28 7 53 15 1016\n2090;-14 -65 -77;909 907 315 317 291 293 343 1472\n2092;3 23 44 41 40 75 20;2045 100\n2094;1 33 32 62 47;28 30 36 38 150 1105\n2095;-30 40 76 -77 -78 -79 -80 -81 -84;969 654 660 652 662 1810 2054 816 493 509 822 1930 2087 524 530 2088 475 459 457 2089 573 733 2090 2094 5 3 13 11 1015\n2096;-29 -2 -1 -55 31 30 -77;829 827 451 459 5 758 734 782 1868 483 485 203 205 43 1048\n2097;50 29 35 -58 30 41 -78 -79 -80 -84;578 2054 500 758 738 935 927 1577 915 917 2000\n2098;14 -3 30 40 75 -77 -78 -79 -80 -84;12 2054 500 2047 829 827 490 654 652 55 50 570 578 2096 2097 741 729 753 896 1729 907 909 1872\n2099;35 65 40 76;902 900 662 660 570 586 1737\n2100;-68 -2 -35 -14 -3;315 317 81 595 597 1160\n2101;52 38 37 29 72 33 32 47;790 788 1625\n2102;-9 -22 -55 -77;391 829 827 211 213 235 1392\n2103;9 -2 -35 -50 -14 -3 30;451 12 169 1014\n2104;-9 -55 -77;827 237 2102\n2105;37 38 47 72 6 16 2 26 5;1185 78\n2106;-36 5 2 72 65 47 40 75 76;150 148 2099 902 900 894 892 662 660 654 652 1733 1741 70 2105\n2107;-3 40 76 -77 -78 -79 -80 -81 -84;2054 969 2095 500 2047 2104 222 220 654 660 652 662 1810 12 2098 2090 894 902 2085 734 2099 2103 1061 148 150 2106 604 612 70 2105\n2108;40 76 -77 -78 -79 -80 -81 -84;2054 969 816 652 654 2095 500 2047 2104 220 222 248 2107 2092\n2109;37 38 72 2 5;632 150 76 70 2105\n2110;-37 -35 -50 30 56;451 741 502 500 470 1579\n2111;-14 -50 3 30 76 -77 56 -78 -81;969 741 896 502 100 56 49 2090 2085 2110 628 2109\n2113;-37 -50 30 56;451 741 502 500 470 578 1579\n2114;-72 -50 30 76 -77 -78 -79 -80 -81 -84;2108 667 687 2054 2113 638 967 969 741 896 518 753 494 729 829 2039 2085 911 1872\n2115;-50 3 30 76 -77 -78 -79 -80 -81 -84;2054 502 100 2108 494 2104 222 829 667 518 729 753 2111 298 2113 2114 350 630 628 146 2105 51 574 598 909 1872\n2116;3 30 76 -77 -78 -79 -80 -81 -84;2054 2108 494 2104 222 220 829 667 518 502 500 669 100 1057 2115 456 2097 3 2096 537 21 19 45 43 261 1104\n2117;-3 -40 -77;669 667 91 93 115 117 141 1232\n2118;-55 -30 -40 -77;667 513 489 669 827 829 1672\n2119;32 62 1;548 550 2094\n2120;-66 -68 -74 -73 -78 -79 -80 -84;915 917 2000\n2121;35 66 41 50 -32 -30 56;452 738 578 1581\n2125;35 50 -32 -30 -43 -78 -79 -80 -84;2054 598 935 927 2120 582 2121\n2126;-65 -35 -40 -77;667 593 569 669 907 909 1752\n2127;50 -32 -30 -40 75 -77 -78 -79 -80 -84;2118 667 2054 816 738 730 2125 2126 892 894 1849\n2128;8 52 72 62;788 188 190 196 198 270 1345\n2129;-77 -78 -79 -80 -81 -82 -83 -84;2054 2076 969 816 2108 2117 2116 11 2118 820 822 1930 2119 2127 741 733 455 896 2085 51 2056 468 2128 171 173 1012\n2130;-78 -79 -84 -80 -81 -82 -83;2129 977 985 2012\n2131;3 -8 -50 -30;173 171 455 11 51 6 1012\n2133;12 1 64 -3 -9 56 -30 78 -79;838 2119 836 225 34 284 286 109 233 42 680 117 683 1677 566 564 1121\n2134;41 -33 -32 56 -30 78;838 836 676 678 1677\n2135;-41 -3 -79;99 101 683 685 403 405 115 1248\n2137;-1 -29 -8 -50 -30;2131 173 171 455 1 1016\n2138;-32 64 52 -50 56 -30 78 -79;838 741 918 2128 2131 2135 171 468 2134 2137 2133 38\n2139;55 52 -50 56 -30 77 76 75 78 -79 -80 -82 -83;838 741 918 2128 786 896 836 824 816 828 830 733 1946 757 1938 910 802 1978 2138 558 556 472 2119 488 2137 1633\n2140;52 -50 56 -30 77 76 75 78 -79 -80 -82 -83;836 749 904 741 918 838 786 2128 171 173 2131 2139 493 491 729 211 213 91 181 1056 1296 2119 908 910 1986 2138 806\n2141;-8 -52 -50 56 -79 -80 -81 -82 -83 -84;2130 973 741 896 764 816 171 173 187 189 179 181 1303 1327 403 405 427 419 421 415 1568\n2142;65 -74 67 77 76 -80 -83;904 908 910 1986\n2143;29 1 8 53;196 34 2 198 478 476 1033\n2145;-44 -81 -82 -83 -84;707 709 699 701 719 1848\n2146;-29 -31 -52 69 59 44;764 463 467 469 1607\n2147;-65 -1 -31 -50 -30;13 175 19 21 11 455 573 733 293 1056\n2148;-31 8 53 -52 72 67 -50 62 56 -30 76 75 44;904 741 896 816 2146 478 2143 632 13 11 21 19 2147 2056 213 1056 2080\n2149;-50 56 -30 77 -79 -80 -81 -82 -83 -84;2130 838 836 975 973 2145 741 455 749 896 918 2140 1877 2141 2148 489 491 573 2056\n2150;65 51 55 50 56 75;738 816 892 894 1849\n2151;66 50 56 78;836 746 738 838 916 918 1873\n2152;-14 -66 -79;925 923 301 299 317 315 357 1488\n2153;-1 35 -8 14 50 -30;452 13 11 3 1015\n2154;55 -64 57 77 76 -80 -83;824 828 830 1946\n2155;-36 -71 -4 -7 -2;621 619 2062\n2156;69 -4 -7 37 -2 -32 -66 -29 52 59 77 75 -79 44 -82;524 892 925 923 1982 2155 463 1605\n2157;-69 -74 -73 -81 -82 -83 -84;947 939 941 2008\n2158;-3 -9 1 35 69 -66 -29 52 56 -30 77 76 75 78 -79 -80 44 -82 -83;816 838 2119 524 925 923 892 1982 2152 836 2135 50 578 2134 38 2133 2154 493 91 2156 83 485 619 779 1605\n2159;37 -4 -2 -32 69 -66 -29 52 59 77 75 -79 44 -82;524 925 923 892 1982 2156 83 485 619 779 1605\n2160;-4 -2 -32 69 -66 -29 52 59 77 75 -79 44 -82;925 923 892 1982 2159 604 635 2155 83\n2161;-2 -32 -8 69 -66 -29 52 59 77 75 -79 44 -82;524 2160 57 59 181 604 1605\n2162;9 56 78;838 836 220 222 228 230 270 1393\n2163;-35 69 -66 75 44;892 573 571 581 579 1735\n2164;-8 69 50 56 -30 77 76 75 78 -79 -80 44 -82 -83;2151 2163 2162 2152 452 738 816 838 2153 2119 2158 2161 1011\n2165;56 -30 77 -79 -80 -81 -82 -83 -84;2130 975 973 2145 2149 2151 923 925 935 2157 2162 2164 172\n2166;-30 77 -79 -80 -81 -82 -83 -84;2130 973 2145 2165 812 499 501 493 491 527 1655\n2167;-29 -71 69 50 -32 -61 59 -56 75 -79 44;742 925 843 758 812 734 524 541 845 555 2146 1851 1884 461 485 1624\n2168;-1 -32 -63;557 555 29 27 45 43 277 1120\n2169;50 -32 59 -56 77 -79 -80 -81 -82 -83 -84;845 2168 2166 503 2135 16 2130 973 843 812 1942 2145 742 456 734 758 176 925 935 2157 1982 2167 6 2 1009\n2170;35 -50 -40 -41 59 -56 75;737 767 812 729 574 582 1855\n2171;14 66 78;918 916 300 302 308 310 350 1473\n2172;-32 59 -56 77 -79 -80 -81 -82 -83 -84;845 2166 2130 973 2145 524 503 490 2135 16 2168 2169 737 451 171 767 4 2170 2163 2171 1010\n2173;-1 -31 -61;539 541 21 19 45 43 261 1104\n2174;1 -14 -35 30;449 456 12 14 6 4 1010\n2175;-40 3 2 31 -35 32 59 -56 30 75 78 44;456 737 767 2163 918 812 729 449 1651 569 678 100 1603 626 2109\n2176;3 2 31 -35 32 59 -56 30 76 75 78 44;2175 660 662 94 92 108 110 134 1217\n2177;26 6 5 2 72 38 47 37;2105 70\n2178;4 65 40 45 47 2 70 72 69 76 75 44;124 132 2106 150 604 612 2177\n2179;40 45 47 41 2 70 72 69 -35 76 75 44;2163 573 2178 60 1733 2106 68\n2180;2 31 -35 32 59 -56 30 76 75 78 -79 44;456 737 767 2163 916 904 918 812 729 449 2176 2135 676 678 664 2179 569 1603 68 628 2109\n2181;-11 -9 -58 -79 -13 -20 -22 -56 -63;1408 277\n2182;-9 -56 -79;845 843 219 221 235 237 2181\n2183;-35 -2 9 30;456 51 53 2103\n2184;66 41 35 78;678 578 626 676 916 918 1753\n2185;-50 -66 -56 -79;925 923 845 843 737 753 1888\n2186;-29 50 69 -66 31 32 59 -56 75;892 812 467 459 1851\n2187;-52 -8 -71 69 -10 -13 -61 -63;263 764 793 181 207 1344\n2188;-3 -2 -11 -13 59 -56 77 -79 -80 -81 -82 -83 -84;2166 2182 2183 2130 973 845 843 812 1942 2172 30 2173 244 263 2135 2184 892 923 925 2152 935 2157 1982 2185 2186 1013 2187 1851 1884 183 207 1344\n2189;3 31 -20 -19 32 59 -56 30 75 44;812 94 102 1651\n2190;-11 -20 -13 59 -56 77 -79 -80 -81 -82 -83 -84;2182 234 388 2172 2130 973 845 843 812 1942 2166 975 2145 30 2173 2189 2188 52 2180\n2191;2 -3 31 32 59 -56 30 76 75 78 -79 44;52 2180\n2192;-1 -20 -13 59 -56 77 -79 -80 -81 -82 -83 -84;2130 973 812 2182 234 388 2190 248 1371 845 843 1942 263 279 2172 2166 975 2145 2173 2189 2135 2191 2183 2184 892 923 925 2152 2185 935 2157 1982 2186 1013 187 185 1851 1884 1451 1484 1344\n2193;1 -20 -56 3 5 9 30 11 32;1058 102\n2194;-20 -13 59 -56 77 -79 -80 -81 -82 -83 -84;2172 2182 2166 2190 2192 12 28 2193\n2195;41 6 5 3 20 78;398 396 676 678 1233\n2196;-2 -41 -49 -48 -40 -43 6 5 9 30 77 75 -79 -81 -82 -83 -84;2145 2183 67 75 598 574 582 638 646 1764 2157 83 1731 1982 59 2155\n2197;37 -71 69 -74 38 35 2 -41 -48 -40 -43 -34 5 32 -61 59 -56 30 75 -79 44 -84;598 927 2170 582 574 812 1651 543 845 843 2109 1764 1731 2050 1884 1578 1851 1624\n2199;-35 1 -56 30 78 -79;456 2174 2185 2171\n2200;-37 50 35 2 1 11 32 9 30;54 12 472 465 187 1009\n2201;1 -13 59 -56 77 -79 -80 -81 -82 -83 -84;2182 2130 2194 396 226 223 234 388 845 279 2172 973 843 812 1942 855 2166 2145 12 28 46 34 118 94 158 567 543 2195 1651 2196 2199 598 574 582 2170 935 927 2157 1982 2200 1764 1731 2197 628 2050 1884 1578 1851 1624\n2202;-41 31 32 59 -56 30 75 44;812 650 1651\n2203;3 41 20 78;396 100 106 2195\n2205;-13 59 -56 77 -79 -80 -81 -82 -83 -84;2172 2130 973 845 843 812 1942 2182 2166 975 2145 263 2194 223 2201 2173 2202 2203 2191 2183 2184 923 925 301 2185 935 2157 2186 1013 187 892 1982 1884 2033 207 181 179 1344\n2206;-8 -66 13 -56 -79;2185 925 923 845 275 843 187 203 1884\n2207;3 41 78;102 2203\n2208;8 50 -1 -2 9 -3 14 30 35;1013 5\n2209;-2 41 13 -56 30 78 -79;2207 12 2182 2183 2184 2152 2185 2206 2208\n2210;41 13 32 -61 59 -56 30 76 75 78 -79 44;2207 12 2209 52 2173 2180\n2211;59 -56 77 -79 -80 -81 -82 -83 -84;2182 843 855 845 2130 973 812 2166 975 2145 1942 2172 2205 275 283 2210 650 683 685 2135 2202 695 1684 1822 2173 28 34 2199 2196 54 582 2170 574 598 925 2206 2200 935 1009 1764 2157 467 1982 1731 1884 1851 1624\n2212;-56 77 -79 -80 -81 -82 -83 -84;843 845 855 2211 867 859 861 1968\n2213;77 -79 -80 -81 -82 -83 -84;2130 2166 2212 836 838 500 502 508 510 550 1673\n2214;30 55 56 75;500 2047\n2215;-58 -3 -1 -30 -9;515 517 235 237 43 1080\n2216;2 45 47 41 -77 76 75 78 -79 44;2207 2117 50 52 2090 2152 894 902 918 2179\n2217;-35 40 32 55 56 75 78;838 2119 550 548 504 2214 581 573 896 918 2151 2056 472 2128 788 626 2137 1625\n2218;32 56 -77 76 75 78 -79 44;2162 2104 2214 836 824 838 504 548 550 2119 2207 536 2117 2216 2217 455 450 2184 172 1015 2152\n2219;41 -32 56 -77 75 78 44;816 524 2162 2104 2214 2207 1653 2117\n2220;37 69 -2 -71 35 -41 75 -79 44;582 925 683 598 650 574 685 1764 1731 83 59 2155\n2221;35 23 56 -79 -80 -81 -82 -83 -84;2130 973 2213 2162 2104 2214 2145 975 2218 2219 2135 11 683 650 455 450 582 574 598 56 172 925 909 935 1011 2157 2220 604 67 69 61 59 1167\n2224;-23 -81 -82 -83 -84;427 429 419 421 439 1568\n2225;56 -79 -80 -81 -82 -83 -84;2213 2130 975 973 2224 2145 838 2162 2104 2214 2218 2219 650 2135 2221 569 2126 605 892 918 2151 2131 2056 2128\n2226;-59 -64 -61 -63 -81 -82 -83 -84;859 861 1968\n2227;3 -35 59 -56 -77 75 78 -79 44;812 829 845 2207 51 650 2118 2199 2168 2173 2175\n2228;-35 59 -56 -77 76 75 78 -79 44;2182 2227 15 2117 2135 2183 662 678 2216\n2230;52 69 -8 -71 -68 -66 -13 -65 59 -61 -56 75 -79;2185 925 263 845 843 812 1884 1851 205 181 179 1344\n2231;-3 -79 -80 -81 -82 -83 -84;2145 2130 973 975 2213 2225 845 812 829 843 855 2226 2228 2182 15 12 2117 2135 52 2168 2099 2210 2184 907 909 2090 925 2185 935 2208 2157 2230 764 2187 179\n2232;-2 69 -71 -41 35 75 -79 44;582 925 2220 604 635 59 2155 83\n2233;32 -37 2 30 -41 3 35 59 -61 9 -56 75 44;650 2170 56 2202 465 2173 8 1009\n2234;-32 2 69 -71 30 50 3 35 59 -61 -56 75 -79 44;56 2182 845 2168 2167 8 1009\n2235;-36 -51 -29 -54 -34 -31 -71 -46 -61;619 1624\n2236;-79 -80 -81 -82 -83 -84;2145 2130 973 975 2213 2225 812 843 845 2182 829 855 2226 2228 2231 2207 650 683 685 582 2170 669 2118 574 598 925 909 935 2157 2232 2234 2202 1684 2233 68 2197 628 2050 1884 1578 1851 2235 1731\n2237;-29 -31 32 -61 -36 -71 69 -65 50 -66 59 -56 75;539 621 812 467 1851 779 2235\n2238;32 -61 30 -43 -36 -71 69 -41 59 35 -56 75 79 44;619 650 574 2170 582 2202 2173 12 14 28 30 56 2193 404 119 83 2237 8 1009\n2239;-61 -63 30 -43 37 -71 69 -41 59 35 -56 75 79 44;650 574 582 1731 621 2170 812 2238 524 555 471 466 1851 779 2235\n2240;51 69 -65 50 -66 59 -56 75;812 764 1851\n2241;-30 -41 59 -56 75 44;650 812 499 491 1655\n2242;37 -71 69 -41 59 35 -56 75 79 44;582 650 2170 574 2240 781 866 2241 1731 2239 621 665\n2243;-71 69 -41 59 35 -56 75 79 44;582 650 2170 574 2240 2241 946 781 779 866 2242 604 635 621 594 2238 524 555 2168 1624 12 14 4 8 56 1009\n2245;67 1 3 30 50 35;56 16 590 750 310 506 108 228 1065\n2246;-67 71 -65 77 -80 -83;955 985 931 933 1990\n2247;-1 -8 -29 -31 -51;181 463 21 19 3 1024\n2248;1 67 30 50 35;12 2245\n2249;-8 -51 -29 -1;2247 459\n2250;69 -41 59 35 -56 77 75 79 -80 44 -83;2241 650 574 2170 582 2240 2243 2246 590 588 750 748 506 2248 1585 5 2249\n2251;-69 -81 -82 -83 -84;947 949 2157 959\n2252;51 -66 59 -56 75 69;892 812 764 729 1851\n2253;-8 -71 -51;779 781 179 181 205 203 261 1344\n2254;50 8 -3 30 35;52 12 172 174 2208\n2255;-50 -66 59 -56 75 69;2252 892 812 737 1855\n2256;59 35 -56 77 75 79 -80 69 44 -83;993 2250 501 676 2207 2184 506 586 12 892 2252 2255 2254 2249 2253 2246 750 748 1585\n2257;-59 -61 -84 -63 -81 -82 -83;2226 879\n2258;-59 -81 -82 -83 -84;867 869 2257\n2259;-8 -51 -52 59 69 23;179 181 189 187 1327\n2260;41 9 -17 -16 66 -35 -56 78;918 916 501 676 678 2183 70 78 1757\n2261;-41 -61 -14 -35 -56 75 59 44;866 2241 2174 2173 2168 2202\n2262;-10 41 -61 74 66 -35 -56 78 77 75 79 59 23 -83;926 812 215 261 392 426 439 404 358 366 2260 219 1375\n2263;-61 74 -35 -56 76 78 77 75 79 59 69 23 44 -83;2163 916 904 2171 918 812 2261 501 676 678 2207 2174 664 2262 2173 211 2183 2179 93 91 1054\n2264;10 -40 9 -1 -3 30 -55;91 93 21 1054\n2265;37 2 72;628 68 2109\n2266;2 49 41 74 66 -35 78 79;686 684 678 676 926 924 918 916 2265 1757 1765 78 76 86 84 366 1201\n2267;-9 -56 75 59 23;812 219 221 211 213 1375\n2268;38 2 74;646 644 78 76 86 84 366 1201\n2271;-57 61 -55 77 -80 -83;875 985 851 853 1950\n2272;30 57 9 74 -50 67 -35;449 2183 2268 478 508 510 1587\n2273;-56 77 75 79 -80 59 69 23 44 -83 -84;985 993 812 2256 2163 916 918 742 924 926 1994 2263 2267 2271 2272 499 501 493 491 1655\n2274;29 -38 -32 66 56 78;2151 918 916 838 836 468 478 1877\n2275;2 -41 -32 -30 -55 74 -35 56 78 75 59 69 23 44;493 569 491 2163 2151 729 2162 211 183 213 2171 918 838 2268 2274 2146 3 2128 1012 1020 99 101 1215\n2276;-41 -32 -30 -55 74 -35 56 78 75 59 69 23 44;493 2163 2151 729 2162 211 183 213 577 2275 51 57 67 101 1215\n2277;-32 -30 -55 74 -35 64 56 78 75 59 69 23 44;491 493 2162 213 211 2276 2134 2207 566 564 89 1056 36 38 44 46 166 1121\n2278;-30 -55 74 -35 64 56 78 75 59 69 23 44;2162 213 211 838 493 491 2277 504 2119 2207 17 1056\n2279;30 56 79;846 844 500 502 516 518 558 1681\n2280;32 52 -50 72 -30 62;786 2128 550 2119 548 472 2137 480 2101\n2281;33 1 64;566 564 36 38 44 46 166 1121\n2282;-35 56 75 79 -80 59 69 23 44 -84;2279 993 844 846 836 838 1954 2163 916 918 2151 924 926 1994 2278 733 2056 2128 2131 2280 468 2137 2281 2134 650 99 101 93 91 1215\n2283;67 -33 35 -30 57;455 746 450 590 588 1589\n2284;2 1 35 -30 -9;455 172 450 52 54 1011\n2285;-37 -73 -71 -2 69;604 635 59 2155 83\n2286;72 -2 -67 -33 -32 -65 53 -66 52 -29 62 77 79 -80 69 -81 -83 -84;933 931 985 993 943 1990 1998 2285 630 628 1629\n2287;1 35 56 77 75 79 -80 69 44 -81 -83 -84;993 2279 455 2151 892 836 746 738 450 844 846 838 1954 2162 2119 2281 2134 650 2283 2284 2286 2246 963 2285 1731 619 59 83 2155\n2288;-80 -81 -82 -83 -84;2258 2251 2224 2145 2236 981 983 993 2273 2162 2279 2282 455 2151 172 892 2287 2153 299 301 291 293 1455\n2289;35 56 -1 -30 75 78 69 23;11 13 455 450 52 2151 172 1015 892 299 301 291 293 1455\n2290;-1 -30 75 78 80 59 69 23 44;13 11 2267 2215 838 856 2289 2163 916 918 2151 934 2278 733 2056 2128 2280 2137 468\n2291;56 -35 -30 75 79 78 80 59 69 23 44;2163 916 934 918 2290 844 838 2151 856 2119 2281 2278 2134 733 2056 650 2128 2131 99 101 93 91 1215\n2292;-56 -30 75 59 44;501 2241\n2293;-3 -41 75 23 44;650 99 101 93 91 1215\n2295;37 72 53 52 -33 -29 -32 62;630 628 1629\n2296;-36 -16 44 69 -4 23 -2 -5 -37;1167 61\n2297;-37 -5 -4 -2 69 23 44;604 69 2296\n2298;-16 -72 -84;965 963 347 349 355 357 365 1528\n2299;71 -72 -81 -82 -83 -84;965 963 2251 955 2004\n2300;37 -4 -30 -81 -82 -83 -84;2145 2288 997 2258 989 971 2292 2224 2251 2290 838 2119 999 844 856 2281 2134 650 2291 455 2151 892 836 746 738 2162 2284 450 1731 2295 2299 621 2155 139\n2301;-4 -30 -81 -82 -83 -84;2288 997 2145 2258 989 971 2292 2162 2224 2251 2290 999 2291 2284 2300 67 2297\n2302;-30 -81 -82 -83 -84;2288 989 971 999 997 2258 2251 2224 2145 2290 2292 844 838 2162 2291 856 2119 455 2284 2281 2151 2134 892 650 2301 124 59 67 1731\n2303;-32 36 37 59 69 44;524 471 466 463 1605\n2306;2 37 -81 -82 -83 -84;2288 999 2302 2279 989 971 997 2258 2251 2145 2265 918 2299 2163 2243 52 2207\n2307;41 37 -81 -82 -83 -84;2224 2258 2288 989 971 999 2302 2279 2267 2306 2183 997 2251 503 676 678 2207 2184 506 586 12 2252 2255 2254 2259 2253 2249 2299 2101\n2309;49 6 3 80 7 21 22 43 42;1249 166\n2310;42 3 80;692 694 108 110 116 118 2309\n2311;37 -81 -82 -83 -84;2224 2258 2288 989 971 999 2302 2279 2267 997 2251 2145 2306 2183 2307 582 2243 2293 2299 630 628 2310 590 1755\n2312;-2 -37 69 23 44;604 69 67 59 2296\n2314;29 1 50 35 3 2 9 30;56 6 1009\n2316;52 72 -67 50 -66 -57 -56 78;788 790 1875\n2317;-29 -52 -51 59 69 44;2146 459\n2318;31 -41 -56 30 75 59 44;524 2202\n2319;62 32 -42 -41 -56 30 78;510 550 548 1675\n2320;-62 61 -81 -82 -83 -84;875 2258 883 885 1964\n2322;-1 -41 -81 -82 -83 -84;2145 2258 2288 989 971 2302 999 2279 2318 2224 2293 2310 997 2173 2320 2319 27 19 23 31 1087\n2323;50 62 -41 -81 -82 -83 -84;2322 2145 2258 2288 989 971 2302 999 2279 2318 2224 2293 2310 510 2251 2311 2312 2267 997 742 456 750 2314 2243 2146 2299 788 1875\n2324;-50 1 -40 -41 -56 30 75 78 59 69;2170 2255 2174 2171\n2325;-41 -81 -82 -83 -84;2145 2224 2251 2311 2312 2258 2288 989 971 999 2302 2279 2267 997 650 2293 2318 2322 2324 456 2314 2323 2243 2146 2299 790\n2326;-81 -82 -84 -83;2145 2224 2251 2288 997 999 2311 2312 2325 676 578 583 589 694 934 2266\n2327;79 -35 44 78 41 81 -82 -84;581 918 2207 55 676 589 700 678 981 924 926 972 1809 896 904 569 91 93 1969 63 1136 2265 1757 2268 934 1994\n2329;56 -19 77 -65 -40 76 75 -37 -79 -14 67 66 44 78 -82 -83;291 994 918 836 838 2162 2151 209 2113 733 731 489 2140 1296 2148 1877\n2330;75 2 69 -79 -35 44 78 41 81 -82 -83;581 918 2265 604 940 2207 55 676 589 700 678 972 1809 1969 2216 93 2329 812 843 845 2182 501 742 729 10 449 1572 2173 1942 525\n2331;-56 -75 -36 69 -79 -35 44 41 -82;979 581 891 651 815 843 845 501 742 867 525 766 1944 449 1571\n2332;31 60 -30 -9 62 56 -75 -79 44 -3 47 81 -82;811 979 700 522 530 1697 2119 867 869 2215 1940\n2334;51 59 60 62 69 72 81;940 764 770 1897\n2335;-19 -75 -79 -82;979 387 389 373 371 407 1544\n2336;-31 19 55 56 65 40 2 69 67 66 -35 44 -3 78 81;918 2265 2151 2113 2162 838 836 604 700 525 533 2334 1575 470 8 1877 2143 19 21 1055\n2337;2 69 -79 -35 44 78 41 81 -82 -83;581 918 676 589 2207 678 2265 604 2330 651 891 2331 836 838 2162 2151 811 2113 2335 2336 2332 822 858 1931\n2338;31 55 57 56 -30 -79 -35 44 -3 47 78 81 -82;838 15 489 522 2217 2332 822 858 1931\n2339;40 -36 65 -2 -79 -35 44 78 41 81 -82;61 59 2207 55 700 678 676 1135 2335 972 1809\n2340;55 -30 -2 69 -79 -35 44 78 41 81 -82;581 501 2151 838 676 509 940 918 589 700 2207 678 733 2338 525 533 2334 463 2339 659 653 1969\n2341;-30 -2 69 -79 -35 44 78 41 81 -82;940 581 918 2207 55 676 589 501 509 15 2151 2340 811 819 211 213 493 729 1969 183 89 569 1136\n2342;69 -79 -35 44 78 41 81 -82 -83;678 676 2337 2341 498 506 2183 2182 836 838 1673\n2343;-35 44 78 41 -82 -83 -84;2207 2326 581 55 918 2327 2342 896 607 889 947 949 979 2265 1980 2100\n2344;4 44 47 81;700 124 126 132 134 150 1257\n2345;65 36 14 -4 35 -3;52 574 294 292 1133\n2346;-75 -65 -69 -79 -66 -82;947 925 923 979 1984\n2347;-69 -79 35 44 78 41 81 -82;2184 2152 925 678 2344 2207 52 700 676 605 947 2345 2346 972 1809 93 1134 325 323 339 341 429 1512\n2348;-79 35 44 78 41 81 -82;678 2344 676 586 2184 578 2207 52 700 923 925 2347 940 942 890 895 1777 575 2117 1982 621 2155 139\n2349;30 23 -80 69 -40 77 75 79 44 -3 -83 -84;2279 12 494 2273 245 211 2264\n2350;23 -80 67 69 -40 77 75 79 35 44 78 41 -83 -84;684 2207 676 2349 501 509 2283 517 846 838 2289 1954 2281\n2351;-30 -6 67 -40 75 -4 35 78 41 81;2207 93 972 676 501 509 15 489 2283 838 816 824 209 36 1929 1056\n2352;-9 -58 -59 -56 -23 -19 -82;869 867 429 427 209 219 235 1432\n2354;-80 -36 44 78 41 -82 -83 -84;2326 2343 2348 981 972 605 942 2184 892 700 613 1973 2207 676 678 1809 93 686 684 983 2344 1834 2350 427 429 439 166 2351 2279 12 494 2256 867 869 832 2352 2264 243 257 1432\n2355;-36 44 78 41 -82 -83 -84;2343 2326 2348 684 594 2184 981 892 972 676 586 700 605 613 942 1973 2354 694 932 934 1769\n2356;-59 -10 -82;867 869 245 243 261 259 429 1432\n2359;-30 36 -40 75 35 78 41 81;2184 892 972 676 501 509 455 450 489 838 816 824 461 1929 1574\n2360;59 -1 33 32 -56 36 75 -66 -2 44 47 81 -82;2344 700 860 862 1697 21 458 463 7 2252 1023 947 949 325 323 339 341 429 1512\n2361;44 78 41 -82 -83 -84;2207 678 676 2326 700 2343 52 2184 2348 981 972 1809 2355 2359 2279 498 506 12 494 2360 2356 211 2264\n2362;-56 -39 65 -73 -68 -66 35 -34 -61 -63 -59 -58 32 30 -7 40 -75 -3 -82;52 85 570 12 45 490 981 979 2185 1944 732 2254 1569 467 1048 1884\n2363;56 30 78 41;676 506 498 678 836 838 1673\n2364;35 30 -44 78 41 -82;2363 709 498 558 707 649 490 542 528 1708 656 981 979 1820 518 2207 115 578 2184 570 598 608 638 622 2346 1788 2362\n2365;-70 -69 65 67 66 -75 78 81;918 902 1971\n2366;36 38 2 65 67 66 4 -75 78 81;76 78 918 2265 604 64 2365 614 334 1169\n2367;30 -44 78 41 81 -82;656 981 979 709 649 707 1820 2335 2207 678 676 498 12 490 518 528 558 542 2356 2363 2182 1944 1053 2364 581 589 573 456 449 2183 918 2265 1757 2366 464 1571\n2368;-1 4 55 56 -30 -75 -44 -3 -82;15 981 979 707 2215 19 526 542 869 1940\n2369;31 1 4 69 -36 67 66 57 56 -44 78;2151 918 838 526 464 457 24 768 179 1877 2143\n2370;4 2 -36 -35 -44 78 41 81 -82;676 589 581 918 678 601 1757 609 656 649 573 1734 2367 501 2151 838 493 509 2207 2368 2119 2369 533 1654 2334 1575 8 470 2143 1877\n2371;-4 -25 -27 -7 -44 -82;709 707 125 123 1272\n2372;-36 -35 -44 78 41 81 -82;2207 656 981 979 709 649 707 1820 115 117 407 391 2371 59 2370\n2373;-35 -44 78 41 81 -82;2207 656 2367 501 649 493 981 979 709 707 1820 115 117 407 391 2371 2368 838 2119 2134 36 676 581 589 55 573 2372 606 622 64 949 2365 1980 332 334 614 612 2100 1169\n2374;78 41 -82 -83 -84;2326 676 678 2207 2361 656 649 707 709 979 981 2335 1820 117 115 407 391 2367 501 509 15 493 838 2371 2368 2119 2134 36 40 2373 2284 578 2184 570 455 450 57 2 608 2152 730 2346 1293 1573 2099 526 1811 1931 134 1089\n2375;35 -43 -48 -44 -75 -78 41 -84;651 997 995 578 570 598 608 638 935 2120 891 1730\n2376;-2 -68 -35;51 53 2100\n2379;30 31 55 -75 32 40 41 -44 56;1650 528\n2380;30 -44 56 -75 41;811 651 498 490 2379\n2382;-8 59 -32 -31 1 51 52 23 5 37 2 36 4 81;862 860 458 422 420 72 64 1019 1027 250 1417\n2383;-31 1 52 5 37 2 -68 36 4 65 -44 19 56 -75 41 81;606 763 72 64 1162 2380 811 651 521 1654 2029 2382 172 174 180 1289\n2385;-1 -58 -30;13 11 2215\n2386;8 51 -18 -9 -58 31 -68 36 4 -34 -30 -35;2385 24 2376 64 172 206 1017 2034\n2387;-50 -8 -13 -18 -9 -14 -22 -58 -68;755 1320\n2388;51 -13 -18 -9 -14 -22 -58 -59 31 -68 -69 36 4 -34 -30 65 66 -35 56 -75;811 2386 2387 738 1850\n2389;-51 -59 -69 65 66 56 -75;811 763 730 1854\n2390;-50 -9 -58 -59 31 -68 -69 36 4 -34 -30 65 66 -35 56 -75;237 235 2389 755 175 207 2388\n2391;50 -59 -69 65 66 56 -75;2389 811 738 1850\n2392;31 36 4 -34 -30 65 66 -35 -44 56 -79 -75 -82;979 606 949 707 622 1980 2376 64 811 526 542 24 869 1940 2385 2389 2391 755 2390 2034 171 1017\n2393;10 26 81 59 12 23 11 60 62;1417 254\n2394;9 57 59 19 56 81;862 860 220 210 228 248 270 2393\n2395;36 4 -35 -44 56 -79 -76 -75 41 81 -82;979 709 651 707 1820 2380 513 573 581 811 2335 606 622 64 949 1980 2376 2392 19 458 463 521 1654 762 860 862 2029 823 2394 172 1019 244 246 252 270 2393\n2396;-31 -36 4 -35 -44 56 -75 41 81;581 651 601 573 1734 942 940 59 2380 811 19 521 1654 860 862 2334 730 1575 8 470 2143 1901\n2397;4 -35 -44 56 -79 -76 -75 41 81 -82;2380 651 573 581 707 811 979 2395 601 1734 59 940 942 2396 526 542 464 457 24 869 1940 8 2385 1018 324 326 334 332 350 1497\n2398;-44 -78 41 81 -82 -84;974 979 651 997 995 2054 976 707 709 1820 2375 2397 125 123 139 141 429 1272\n2399;31 -30 -43 41 -82 -83 -84;2374 995 2326 974 2335 2398 702 2344 90 15 976 700 663 509 687 651 666 997 2054 811 979 522 20 542 558 2215 879 1956 1948 2332\n2400;-36 -31 -30 -35 44 55 19 40 81;702 2344 90 15 23 1055 525 862 700 533 55 573 605 63 613 942 2334 1135 730 1575 2265 1295 470 2143 1901\n2402;59 62 31 33 32 44 81;702 700 860 1697\n2403;36 72 -74 68 -73 37 -46 67 65 66 44 -80 -79 -76 -75 81 -82 -83;702 626 700 979 622 1980 1988 1777\n2405;-36 30 -35 55 40;449 456 490 573 464 1571\n2406;30 -43 -35 41 -82 -83 -84;2374 995 687 2326 974 651 666 2335 2398 702 2344 90 55 976 700 663 589 573 581 997 2054 811 456 2113 638 967 2405 60 2100 1996 2403\n2407;-43 -35 41 -82 -83 -84;2374 995 2326 974 2335 2398 702 2344 90 55 976 700 663 589 651 573 581 997 2054 811 666 687 2406 2399 2400 602 622 60 638 959 2100 1996 2403\n2408;-69 -73 68 65 66 -79 -75 -82;979 947 1980\n2410;-73 36 68 67 65 66 44 -78 81 -82 -84;700 610 602 702 997 995 974 967 1996 2408 940 1777\n2411;36 68 67 65 66 44 -78 81 -82 -84;702 700 602 610 2410 949 963 940 1777\n2412;-30 -36 43 -35 44 40 56 -79 -75 81 -82;605 942 573 2335 702 2344 90 55 63 1135 2265 811 979 517 2400 522 464 457 470 1603 867 869 1940\n2413;-35 41 -82 -83 -84;2326 2374 976 2398 700 663 974 997 995 2054 811 651 581 573 589 2407 597 2411 2412 2405\n2414;68 66 65 36 44 -78 81 -82 -84;997 931 2411\n2415;69 38 36 37 44 81;702 700 940 942 1777\n2416;-51 66 65 -69 56 -75;811 763 765 730 1854\n2417;-59 30 -68 65 -69 35 -4 40 56 -79 -75 -82;490 2335 90 12 570 2345 2152 2416 315 317 52 811 979 867 869 2356 2391 1940 1053 184 453 755 235 1320 1021\n2418;30 -68 65 35 42 44 56 -79 -75 41 81 -82;578 651 570 586 2415 702 2344 700 498 506 490 2417 860 862 1697\n2419;59 32 47 81 60 44 45 31 62;1697 546\n2420;65 35 -78 41 81 -82 -84;2398 578 974 651 570 976 700 663 586 2415 995 2335 702 2344 90 997 2054 811 2345 2152 2414 2416 2418 455 450 2121 2391 1573 860 862 2419\n2421;41 -82 -83 -84;2326 2374 974 976 995 651 2398 700 663 2413 578 570 586 2415 2420 891 2346\n2422;-78 -41 -84;995 997 675 677 683 685 693 1840\n2423;56 -31 59 51 50 -40 75 -65 36 78 -41 81;458 862 860 972 571 836 502 1929 1574\n2424;59 52 75 -65 36 -46 -45 -44 -79 78 -41 81;606 763 889 739 654 972 685 683 860 862 526 528 536 537 2423 812 843 845 1688 1933 508\n2425;-31 -59 -44 -48 -82;869 867 707 537 521 1712\n2426;19 75 78 81;972 372 374 380 382 398 1529\n2427;4 -13 -8 -29 31 -54 9 10 -55 15 -39 -19 -40 -65 36 3;205 483 489 571 56 1050 1130 43 1048\n2428;37 -65 -74 36 -47 -79 -41 81 -82 -84;2422 702 606 889 2346 2426 654 2135 571 56 707 622 905 949 704 685 630 1788 2298 2050 323 739 763 2424 814 816 867 869 2356 843 2182 1884 2425 489 1570 1290 2206 279 263 2427 139 2371\n2429;31 72 -37 -65 36 -45 -44 -42 -79 78 -41 -82 -83;685 633 606 889 2346 654 614 897 571 957 949 707 622 489 526 496 534 502 510 869 877 2185 2036 2316 1570 795 465 483 1640\n2430;-65 36 -47 -42 -79 -82 -83 -84;2326 704 614 957 702 606 949 707 2421 2422 994 683 695 685 889 2346 2428 633 625 1808 2429 2425 767 2424\n2431;-31 19 40 -44 3 -48 78 81 -82;92 490 495 2425 19 810 860 862 2162 1051 244 246 252 270 2393\n2432;56 62 55 -60 -59 -76 -75 78 81;836 1931\n2433;-30 55 -64 -63 -60 -59 -76 -75 -47 -42 -79 -41 81 -84;2422 994 683 695 685 513 497 505 1728 2432 843 1688\n2434;-33 -34 -1 -64 -49;45 287 43 35 37 1128\n2436;66 65 -70 -69 78 81;902 894 916 918 1971\n2437;36 -47 -42 -79 -82 -83 -84;2326 702 707 704 2421 2135 685 683 2422 606 614 622 949 957 2430 894 576 902 2335 92 64 2431 526 534 24 869 877 2036 736 2433 518 502 16 1049 2168 1684 45 43 2436 923 2152 2185 456 1569 1289 1129 465 467 1788 1884 87 1048\n2438;-75 65 30 -56 31 -36 -44 -79 -41 -82;464 732 572 843 526 869 707 542 457 685 683 979 1944 1824 1571\n2439;65 30 -34 -56 -64 31 -36 -45 -44 -79 78 -41 81 -82;534 464 769 526 761 869 457 609 601 994 683 695 572 732 2199 2185 2168 2434 916 918 1604 1612 2438 972 1969\n2440;-50 -65 30 -56 31 -36 -79 -41;464 735 575 457 2185 1572 582\n2441;69 75 72 -67 -66 -65 78 81;972 940 1973\n2442;-69 -73 -36 -44 -48 -82;707 617 601 947 1792\n2443;30 -34 -56 -64 31 -36 -47 -42 -79 -41 81 -82 -84;702 707 542 464 777 617 704 609 601 2422 994 683 695 685 510 2439 2440 742 756 750 925 935 1808 2442 895 2441\n2444;-34 -56 -64 31 -36 -47 -42 -79 -41 81 -82 -84;843 702 526 869 685 683 2443 497 1688\n2445;34 31 -46 -45 -49 -83;534 877 542 561 1716\n2446;57 -60 81 55 -59 62 -75 56 78;1931 824\n2447;31 -47 -42 -79 -82 -83 -84;2437 2326 702 707 704 2421 2422 994 683 695 526 534 877 2445 2444 836 838 816 809 2446\n2448;-75 -31 -44 -79 78 -41 81 -82;707 2135 685 683 979 2335 1824 2431\n2449;-4 -44 -48 -82;707 125 123 139 141 429 1272\n2450;-9 -30 -55 4 -19 -40 -31 3;19 209 1052\n2451;-30 -55 4 -19 -40 -32 -34 -31 -79 78 -41;2135 685 683 2450 2162 843 845 1688\n2452;-55 4 -40 75 59 -32 -34 -31 -42 -79 78 -41 81;2426 972 862 860 2451 502 510 1933\n2453;55 75 81 76 60 62 59 56 78;1929 820\n2454;-47 -42 -79 -82 -83 -84;2421 685 2422 2326 702 707 2447 537 521 2425 860 862 2448 972 654 2449 2452 812 2453\n2455;75 55 78 81;972 814 812 822 862 2453\n2456;56 -60 -59 55 78 81;2455 836 838 2446\n2457;-30 -56 -34 -63 -79 -41;843 685 683 497 1688\n2458;-36 30 40 55;570 2405\n2459;-35 -70 -69 30 -56 40 -79 78 81;573 456 2436 2185\n2460;-11 -62 -13 -64 -63 -84;279 287 269 267 1448\n2461;55 -42 -79 -82 -83 -84;2421 2422 994 683 695 2135 685 2326 2455 655 979 2335 2448 707 2449 1824 526 542 24 658 869 879 534 2445 2456 843 2182 2457 1049 2168 45 43 2319 2458 606 614 622 64 949 957 2036 2459 582 598 56 2346 2185 1289 1129 1569 2460 187 465 1884 1788 205 1048\n2462;65 -59 -71 -69 -56 -55 -79 -82;867 845 843 894 910 1944\n2464;-51 -59 -71 -69 -63 -82;867 949 761 777 1912\n2465;-59 36 -44 -34 -56 -55 -79 78 -41 81 -82;606 949 685 2449 64 707 622 845 2457 2182 843 2135 2356 2425 2462 571 889 905 291 2346 2185 652 2426 1050 1130 2168 45 43 2464 1570 1290 465 467 1788 1884 87 1048\n2466;59 -57 -56 -55 78 81;860 862 815 823 1933\n2467;-65 69 75 72 -36 31 -57 30 -56 -79 78 -41 81;2440 742 750 2441\n2468;75 72 -36 31 4 -44 10 -57 30 -56 -55 -79 78 -41 81;457 601 470 464 2466 2182 845 2135 972 652 2426 1050 2168 1604 940 2467 892 900 1969\n2469;-75 -59 -56 -55 -79 -82;867 845 843 979 1944\n2470;-44 -57 -34 -56 -55 47 -79 78 -41 81 -82;2466 2469 2356 845 2457 685 2449 2425 2465 601 2468 629\n2471;-34 -56 -55 47 -42 -79 78 -41 81 -82;845 2457 510 2466 2469 972 652 2470 700 1813\n2472;-56 -55 47 -42 -79 78 -41 81 -82;685 683 843 845 2471 513 553 1684\n2473;-42 -79 -82 -83 -84;2421 2135 685 2422 2326 2454 2461 2472 836 2162 502 811 819 9 211 213 491 493 1052 2449 700 1813\n2474;-52 -37 70 -36 44 -31 60 59 1 -32 62 81;605 942 2334 1607 1901 6 2143\n2475;52 72 69 44 77 76 75 -30 56 -79 78 -82 -83;838 994 2140 2128 2164\n2476;-36 44 45 -31 77 76 60 75 59 1 -32 -30 56 -79 78 81 -82 -83;838 605 613 942 2475 471 2474\n2477;-55 -32 -30 56 42 3 -48 -79 78 81 -82 -83;2162 9 836 809 811 817 819 2104 211 213 491 493 664 1052 2449 2476 569 576 458 463 455 1574\n2478;56 42 -79 78 -41 81 -82 -83;2135 108 685 2162 502 504 9 2477 2455 655 2448 2449 526 24 2456 534 532 254 252 1089\n2479;-30 -56 -79 -41;845 843 685 683 513 497 1688\n2480;50 -34 40 -46 31 -44 -75 55 30 -56 3 -48 -79 -82;2182 212 214 90 1049 43 45 845 2458 606 810 622 2464 949 64 2168 843 742 456 758 176 2346 1569 1129 1289 465 467 1788 1884 87 1048\n2481;60 70 29 51 36 31 33;534 770 610 1609\n2482;70 29 33 51 36 31;2481 774\n2483;55 33 -56 -79 78 -41 81 -82;2479 2182 845 843 2135 685 683 2455 810 828 212 214 655 2448 671 1824 90 1049 2458 2168 606 622 1684 2464 2480 2185 733 451 2436 2482\n2484;-75 -55 -56 -79 -82;813 2469\n2485;34 -56 -79 -41;2479 845 843 685 683 553 1684\n2486;-59 -29 51 36 -55 -56 47 -79 78 -41 81 -82;729 742 925 2182 176 843 758 736 571 2485 2484 2426 845 685 683 867 2356 184 1290 2206 263 2465 2344 527 602 18 60 137 467 1764 1884 87 1048\n2487;59 31 75 30 -56 -41;526 2318\n2488;36 31 -55 -56 47 -79 78 -41 81 -82;2479 2484 2487 2485 538 652 845 569 576 2465 622 582 602 2185 1731 2464 1570 2486\n2489;50 38 2 69 72 75 -55 30 9 -56 42 3 78 81;108 80 110 742 456 734 176 2441 1145\n2490;44 -36 10 31 75 -55 -56 42 -79 78 -41 81;972 664 613 944 464 179 457 2479 2182 680 2135 2344 605 18 63 1022 2265 1781 2489 2185 2440 916 1969\n2491;-50 69 57 70 -36 31 75 -56 -79 78 -41 81;944 972 2479 2185 2440 749 1969\n2492;31 -56 42 -79 78 -41 81 -82;2485 2479 506 2483 2484 972 664 2426 652 2182 845 680 2135 685 2487 2356 2488 464 457 613 761 944 2490 2449 2470 601 1050 59 2168 1604 2491 456 2489 586\n2493;-44 -56 42 -79 78 -41 81 -82;2492 2485 2479 506 2483 2135 110 2182 226 108 680 685 2449 2470 19 1065\n2494;-79 -82 -83 -84;2421 2422 2326 2135 2473 108 110 2478 843 845 2182 226 2479 506 2483 2484 2492 2493 525 2466 1065 2173 829 1942\n2495;-36 -80 9 59 44 30 -56 42 -82 -83 -84;2326 2421 2422 2494 981 2455 2466 972 664 983 613 605 944 2256 589 456 2163 2272 924 926 1994\n2496;-80 9 -1 -31 44 30 -56 42 -82 -83 -84;2326 2421 2422 680 2344 23 525 2494 981 652 983 2495 458 463 569 60 5 2256 1023 947 949 325 323 341 339 429 1512\n2497;80 57 30 42;506 692 694 852 854 514 1689\n2498;36 -23 -1 -80 -31 -4 44 -56 -40 79 -82 -83;429 427 23 525 983 981 458 463 569 60 5 2256 1023 947 949 323 337 1512\n2499;-1 -31 44 30 -56 42 -82 -83 -84;2326 2421 2422 2494 981 2455 525 2466 2497 680 2344 972 664 2426 652 983 2496 16 2267 2498 613 605 63 944 2256 577 589 55 2163 1781 1969 1136 2268 924 926 1994\n2500;-31 44 30 -56 42 -82 -83 -84;506 2326 2421 2422 2494 981 2455 525 2466 2499 12 36 14 38 110 1065\n2501;36 -59 31 -4 44 30 45 -55 -40 81 -82;869 867 20 569 576 610 602 60 2415 947 949 2464 729 1570 469 5 1908 203 485 205 483 41 1048\n2502;67 -50 38 2 -15 -36 3 10 31 30 42 -55 -19 -40 76 77 -83;78 2268 464 179 457 110 108 2310 211 2142 1292 1572 1145\n2503;44 30 -56 42 -82 -83 -84;2326 2494 981 972 664 2421 2422 680 2455 2426 652 983 2344 2500 2487 20 2356 211 2264 2501 464 457 613 605 63 179 944 1022 2265 1781 2489 2502 898 914 2441\n2504;-65 -50 38 69 2 -36 31 6 3 30 42 75 78 -41 81;78 972 664 613 944 457 464 110 2455 652 1572 582 56 2441 1145\n2505;38 69 2 -36 31 -80 6 3 30 -56 42 77 75 78 -41 81 -83;972 664 613 944 16 2455 2268 2489 2504 900 2142\n2506;-36 32 31 -80 4 -44 30 -56 42 77 75 78 -41 81 -83;2487 972 664 132 652 91 2455 464 457 613 601 59 761 944 1604 2505 586 591 456 1572 1580 1969\n2507;31 -44 30 -56 42 77 75 78 -41 81 -82 -83;652 709 2449 91 16 707 672 692 2455 2426 2487 542 24 869 1050 2168 1708 43 45 2506 569 576 606 622 64 56 949 2464 1130 729 1570 1290 465 467 1788 1908 87 1048\n2508;30 -56 42 -82 -83 -84;2326 2494 981 972 664 2421 2422 2455 652 983 506 2503 709 2449 91 132 110 16 40 2507 2425 19 2466 1065\n2509;36 -30 -55 -40;489 458 463 569 576 453 1574\n2510;-69 -44 -36 -82;707 617 601 709 947 949 1792\n2511;-66 69 9 21 59 4 72 -36 -31 57 -30 -56 75 78 81;833 2455 817 2334 59 226 19 890 2441 2255 748 176 452 200 1305 181 179 1020\n2512;-44 -30 -56 42 75 78 -41 81 -82;972 664 652 2455 2509 613 944 489 509 2426 709 2449 2425 91 110 2450 59 2510 2511 582 916 2171 1969 291 1132\n2513;-56 42 -82 -83 -84;2494 981 2421 2422 2326 2508 497 2512 2241 527\n2516;-64 56 79 78 -84;838 836 846 844 856 1954\n2517;-1 -30 -9 -55 -19 -40;489 209 11 19 1056\n2518;42 -82 -83 -84;2326 2421 2422 2494 981 2455 2426 652 972 680 664 2513 836 838 2162 2279 504 816 817 209 489 2516 2517 2281 1701 709 2449 91 1052\n2519;4 -30 -9 -55 -19 -40;2517 489 209 91 1052\n2520;-44 -4 -82;709 2449\n2521;44 -42 75 78 -41 81;652 972 700 702 1813\n2522;-30 45 -42 75 78 -41 81 -82;972 652 2521 2520 132 2426 91 134 1219 709 2455 505 489 2509 2519 535 1663 2425 2510 59 613 2162 942 2511 582 916 2171 1969 291 1132\n2523;-14 -65 -36 4 -19 -40;59 91 56 291 1132\n2524;-65 -53 69 -36 31 30 4 -42 -40 75 78 81;942 457 464 2455 2426 2523 2171 2441 590 748 1572\n2525;-36 31 30 45 -44 -42 -40 75 78 81 -82;972 510 2455 530 1659 2520 464 2510 613 769 942 2524 892 900 1969\n2526;45 -49 -42 79 78 -41 81 -82;981 652 2521 2520 91 983 707 672 709 2455 2426 972 132 134 1219 2522 2279 510 16 2466 867 869 2356 2425 1050 2168 1708 43 45 167 414 2525 569 576 610 606 622 64 56 590 598 646 949 2464 1130 1772 729 1570 7 85 1048 467 1908\n2527;36 -45 -44 -42 -40 79 78 81 -82 -83;2520 91 707 719 709 981 2455 2426 569 576 606 622 64 2509 614 56 959 2279 510 16 1130 2466 867 869 2356 2425 879 2464 1050 534 2445 729 1570 2434 43 45 1290 473 475 1796 1916 85 1048\n2528;30 -65 -36 -44 -42 -40 79 78 81 -82;2510 981 942 2426 2520 2523 2171 2441 709 2455 2279 510 2466 752 2425 2524\n2530;65 69 75 78 81;942 940 972 892 900 1969\n2531;-82 -83 -84;2326 2421 2422 2494 981 652 2426 2455 2518 2521 707 709 2520 719 2526 2527 2510 942 2530 2523 2528 2171 489 2519 2441 2425 2162 310 2466 2511\n2532;14 67 74 80;932 310 308 318 316 414 1489\n2533;50 57 67 74 80;854 852 932 746 754 1889\n2544;30 -4 -14 -35 -42 -65 -36 79 -55 -40 78 -44 81;125 123 2279 510 456 449 2174 2466 731 1572 521 23 31 1088\n2546;-45 -4 -83;715 717 131 133 139 141 165 1280\n2547;67 74 -42 -65 -36 80 79 -55 -19 -40 76 78 -44 81 -83;590 932 2532 2523 2544 505 489 2546 535 1663 852 854 2533 731 2147 1576 476 6 4 1893 204 206 484 486 42 1041\n2548;69 -42 -65 -36 -40 75 78 -44 -83 -84;2531 1001 980 972 982 2010 2455 2426 940 942 948 950 2002 2547 914 2441\n2549;9 57 28 80;854 852 228 236 230 238 1409\n2551;-35 47 72 -67 -66 -42 -37 -41 78;585 1759\n2552;58 7 1 30;14 12 516 518 236 238 1073\n2553;50 2 -33 1 60 -31 -38 35 -59 -57 -56 30 47 72 70 -67 -66 -69 -65 -36 -55 76 78 -44;14 12 521 549 601 2316 2314 1608 1631 1859\n2554;-68 64 -50 -58 -57 74 -67 80;745 755 1895\n2555;-50 60 -57 70 -67 -65 -55 76;731 745 1863\n2556;2 1 60 -31 -38 35 -59 -57 -56 30 47 72 70 -67 -66 -69 -65 -36 -55 76 78 -44;14 12 2555 2553 2314 473\n2557;-2 -38 47 26 72 -37;69 67 75 77 1191\n2558;-31 2 -38 35 -59 -57 -56 30 45 72 70 -67 -66 -69 -65 -36 -55 76 78 -44;697 521 533 2556 19 27 29 21 125 1088\n2560;-2 -69 -36 -44;601 59 61 69 67 125 1168\n2563;57 9 80;854 2549 228 286\n2564;35 -59 -57 -56 -30 -67 -55 -65 -69 -36 72 70 78 -44;575 489 649 497 889 901 601 455 450 2316 1608 772 774 1859\n2565;-49 -48 -84 -47 -7 -5 -6 -26 -27;1288 445\n2566;-47 -5 -84;723 725 149 147 157 155 2565\n2569;-70 -36 -69 -44 81 -38 -37 47;629 613 1783\n2570;-31 -38 1 -36 -57 -56 30 -44 81 75 72 35 -67 78 47;601 916 892 2441 2569 2560 2455 2466 970 521 2558 2556 549 529 1703\n2571;31 1 3 30 -40 -55 -19;16 20 24 1050\n2572;1 -36 -57 -56 30 -44 81 75 72 35 -67 78 47;916 892 2441 2560 52 16 601 2455 2466 654 2426 970 2571 521 2570 609 611 533 2555 2314 2316 477 1608 1859\n2573;-31 -1 -44 -59;521 19 21 27 29 125 1088\n2574;38 63 62 31 29 3 2 82 -40 -36 81 -57 30 -55 75 72 78;982 980 836 2466 970 609 611 2268 474 958 966 2010 2310 1659 875 877 1966\n2575;-60 -83 63 62 82 -59 81;1006 875 877 1966\n2576;60 -42 31 -40 -57 30 -55 76;534 532 1659\n2577;68 2 35;54 52 596 598 318 316 84 1153\n2578;-36 81 -57 30 -55 75 72 35 -67 78 47;836 2466 916 892 2441 970 570 603 605 2510 2560 2572 980 52 3 462 470 2573 1604 549 2168 2574 591 2569 2576 2575 956 958 2577 990 1989\n2579;22 21 76 83 19 24 25 77 80;1545 416\n2580;19 76 83;990 988 388 390 380 382 2579\n2581;2 14 -65 35 -19 36;60 62 52 96 1130\n2582;70 15 17 24 28 25 83;362 956 958 1513\n2588;54 50 -68 80 -58 -57 -67 53 74;1891 808\n2590;-81 -44 -45 -70 38 36;606 701 941 625 1780\n2598;72 37 78 -66 -41 35 -42;590 630 628 1755\n2601;-62 54 53 -72 -84;965 963 2050 883 885 1924\n2604;-53 -33 -1 -38 -2 -6 -8 -17 -29;1040 195\n2607;-72 -37 -2 -38 -17;67 69 73 629 349 1192\n2608;-76 -69 -70 72 -66 -65 -67;941 917 970 1975\n2610;84 -68 -67 -66 72;917 964 966 996 998 1997\n2612;74 -58 53 -57 -68 50 -67;933 804 2588\n2613;-2 -52 -57 -38 -68 50 9 -84 1 -67 72;591 628 75 77 67 4 111 36 28 2566 551 2557 1631 445 409 161 361 238 2612 645 643 1208\n2615;-8 -29 5 -16 2 -52 -37 1;465 185 1028\n2616;30 5 -69 -19 -55 -36 -40 -16 2 9 -52 -37 50 1 35;607 327 123 1164 767 574 176 10 2314 2571 465 1608 2615 180 1290\n2617;5 -69 -19 -55 -36 -40 -16 2 9 -52 -41 -37 50 1 35;327 767 607 574 176 123 1164 2616 497 489 450 1608 2615 180 1290\n2618;-69 -19 76 -36 -40 -16 2 9 -57 -52 -38 50 -84 1 35 -67 -66 72;820 574 10 738 628 583 917 607 941 767 2617 28 2566 2569 2564 2314 2571 2556 1608 774\n2619;-81 -41 -84;1003 1005 2325\n2620;69 76 81 -67 -66 72;900 917 938 895 1973\n2621;-57 -52 -36 50 1 35 -55 -19 -40 70 -69 76 -37 -67 78 72;767 738 607 2560 52 900 2564 14 2314 2571 465 1608 772 774 1859\n2622;57 2 -42 1 35 80;510 2563 2284\n2623;-38 50 1 35 80 -55 -19 -40 70 -69 76 -37 -67 -66 72;607 917 591 612 2560 2622 836 2316 2621\n2624;-57 -52 38 50 1 35 -37 75 70 -69 76 -67 72;616 914 583 652 941 919 2455 2426 900 2621 1739 2509 506 12 2571 531 463 770 1859\n2625;36 57 38 1 35 -40 -55 70 76 -67;616 900 1739 2509 506 12 14 36 38 110 1065\n2626;57 38 1 35 -37 75 70 -69 76 -67 72;914 583 652 607 941 919 2455 2625 2560 2510 52 2577 2268 980 982 2610 958 2010 2310 2622\n2627;38 50 1 35 -37 75 70 -69 76 -67 72;914 919 2626 836 2316 2624\n2628;50 1 35 -37 75 70 -69 76 -67 72;914 583 652 607 941 919 2455 2426 2627 612 2623 2510 990 998 980 982 2010\n2629;1 35 -37 75 70 -69 76 -67 72;914 583 652 607 941 919 2455 2426 900 2628 741 455 451 739 749 745 2555 1879 12 2571 4 531 521 2577 551 2610 723 725 883 885 553 1728\n2630;-80 -54 -58 -64 -50 -67;749 745 933 931 1896\n2631;9 -3 -61 -84 -62 30 -56 -1 -40 -41 -55;101 99 883 2168 885 2264 1062 259 2460\n2632;-84 -62 -52 79 -59 -56 -50 -1 35 -40 -41 -37 -55 70 -69 76 -67;607 2573 455 451 900 731 883 885 848 2168 865 793 1604 612 614 1739 2630 2310 2631 237 219 233 2460\n2633;-50 35 -37 75 70 -69 76 -67 72;2629 914 583 652 941 919 2455 741 2170 2185 739 749 745 1879 978 2632 998 1004 1006 2009\n2637;37 72 84;966 964 628 630 638 636 646 1801\n2640;40 76 77 43 46 49 83 80;660 662 1825\n2641;52 -59 -55 -75 -56 50 -65 -66 -69;1852 763\n2646;-2 -35 -38 -67;591 75 77 51 53 111 1152\n2650;50 71 77 65 68;758 756 734 732 832 1865\n2654;14 18 71 77 68 65;320 344 294 292 1465\n2655;-30 -33 -60 -57 -76 -40 -42 -55 -45;1664 489\n2660;-1 -42 -57 -30;507 11 13 37 35 109 1072\n2662;78 84 83 80 -76 -77;970 975 994 1002 2013\n2663;-66 -37 -78 -72 -67 -35;587 631 589 581 1760\n2665;-41 -3 -26 -6 -78 -47 -42;111 99 101 1240\n2667;-69 56 66 -51 65;894 2416\n2671;52 1 29 5;6 4 470 190 468 188 1025\n2672;70 81 84 69 71 74 83 82 72;2001 950\n2673;81 83 84 71 69;960 940 1002 942 2672\n2674;79 -52 -54 58 68 56 66 -50;928 848 1885\n2678;-82 -84;1007 2531\n2681;52 -32 -51 40 65 -50 -30 69;493 455 768 468 524 461 1575\n2684;15 81 69;942 940 332 324 334 326 352 1497\n2685;31 -15 29 1 -51;4 62 6 20 22 1018\n2688;-65 66 -35 4 -36 -15 70 81;901 573 295 2523 976 2171\n2690;65 30 1 -15 -36;292 572 2174\n2692;-83 14 75 76 77 78 -84 82 81 69;942 2171 2620 984 950 948 940 2010 2002 2532\n2694;83 67 14 76 71;990 960 2532\n2695;14 81 75 78 82 69;942 970 980 948 2171 2620 2694 1006 2692\n2697;50 67 74 80;750 2533\n2699;1 30 -14;12 2174 56\n2700;35 67 74 80;932 590 588 596 598 694 1769\n2702;-44 -31 -56 30 -35 80 -4 -14 -55 -65 81 -36 79 78 -40;2699 2544 2573 2497 2466\n2703;30 -35 -50 80 -14 -65 81 -36 79 75 78 -40 -41;2455 729 2426 2523 502 451 1572 2702 525 2521 2466 2497\n2704;67 74 80 -83 -84 -14 81 -36 79 75 78 -40 -41 69;2426 2530 2523 2546 704 2455 942 940 932 2697 729 2700 577 2703 489 2147 1576 4 6 2268 2143 1781 2548 509 692 694 1773 852 854 482 84 86 1893 48 1041\n2705;-67 81 75 78 69;2530 942 940 970 916 1973\n2706;-83 -84 81 75 78 69;2678 2695 982 980 950 948 2705 2530 2426 2684 942 940 970 2010 2002 2700 573 571 2523 2704 676 2207 581 694 1136 2266\n2707;41 -35 74 80 -14 79 -65 -19 -15 78;571 573 2523 676 2207 581 694 1136 2266\n2708;42 29 1 -30 74 80 67;6 2143 4 2268 2700 2697 932 692 694 509 1773 517 854 482 84 86 1893 48 1041\n2709;54 29 1;6 4 486 484 206 204 84 1041\n2710;57 -53 -54 80 67;934 2697 932 852 854 1893\n2713;-56 -78 -30 -57;509 679 839 507 501 499 1680\n2714;79 56 66 58 -54 -50 68;928 2674 796\n2717;-76 -55 -40 -30 -57;507 509 661 821 2655\n2719;-9 -55 -30 -40 4;2519 213\n2725;-35 -65 -67 -76 -42 -40;903 661 587 569 1744\n2730;-3 -76 -42 -40;661 91 107 109 93 133 1224\n2731;-74 -39 -38 -7 -2 -6;85 79 645 365 1208\n2733;74 -77 -65 -67 -76;907 909 903 935 957 1991\n2734;-57 -33 38 35 -67 -30;450 477 455 509 1590\n2735;3 75 40;654 652 92 102 126 2092\n2738;59 62 64 84 81 82 83;884 868 860 1961\n2742;-59 56 55 -32 -45 52 37 -44 -69 51 36 81 78 -29;2456 1606 534\n2743;5 -10 -31 1 -9 -30 40 -44 -41;493 99 123 94 1051\n2745;3 1 30 55 40 31 10 4 9;1049 94\n2746;1 55 30;492 494 12 14 20 22 2745\n2750;84 -76 -77 81 78;998 1006 2662\n2753;-65 -70 72 -66 -69 -76;899 2608\n2755;70 50 36 -76 33 29;458 901 2482 732\n2757;83 45 4;132 134 716 718 436 438 140 1273\n2758;-83 79 -77 78 81 -84 -76;972 2678 989 2014\n2759;51 -4 8 -1 -2 36;5 458 182 180 1021\n2760;-11 -64 -62 -84;883 275 2460\n2761;11 -56 -50 -52 8 -14 -20 -16 -66;1300 217\n2762;-66 11 -14 -52 -50 8;741 301 299 2761\n2765;70 74 36 38 45 83;718 642 716 954 1793\n2768;69 36 81 38 37;608 2415\n2770;-62 -11 -84;885 2760\n2774;-66 -50 -9 -14 -8 -52;189 187 741 301 1304\n2777;53 74 38 49 29 33 64 34;2077 804\n2785;40 80 76 83 49;988 668 670 2640\n2792;66 67 68 65 -69 73 -51 63 62 -74 72;936 894 966 2416 837 845 1994\n2794;-50 -56 -75 -65 -69;815 889 739 731 733 1856\n2795;29 -75 68 35 79 -65 -69;598 596 450 482 2279 2794 756 758 1593\n2796;-52 -1 -29 -2;7 469 467 187 189 67 1032\n2797;30 -56 60 -29 -75 -2 67 35 76 -65 -69;815 453 750 590 664 889 506 2248 2796 2641 494 492 1657\n2798;-56 64 60 -29 -75 -2 67 35 76 -65 -69;453 750 588 477 7 590 889 2797 499 501 1589 2281 2153 11 13 29 27 301 1064\n2799;68 35 77 -65 -69 70 -83 -84 -74;2678 984 1003 901 976 889 936 929 596 2577 2010 590 588 2795 453 7 477 485 758 750 776 1890 2798 2279 1589 2281 2153 291 293 299 301 325 1456\n2800;-14 -75 -65 -69;889 291 293 299 301 325 1456\n2801;56 14 -75 -29 35 79 76 -69 70 -84;453 2678 1003 976 2279 836 838 2162 738 2516 746 824 172 763 2153 2284 2281 2119 532 2134 655 2560 612 614 1613\n2802;36 1 -29 71 -74;953 960 620 612 614 461 485 477 782 774 1914 2281 532 1613\n2803;1 -30 -56 -75 -29 35 -65 -69 71 -74;815 499 527 501 953 901 2802 575 457 2560 1656 2284 820 822 214 212 228 230 382 1377\n2804;-30 -56 -75 -29 35 -65 -69 71 -74;2800 453 2803 5 2153\n2805;-1 30 -56 -75 -29 35 78 -65 -69 70 -83 71 72;453 889 909 901 5 2249 3 774 2796 2797 2316 2246 510 2497\n2806;-75 -29 35 -65 71 -74 72;453 966 2678 909 984 1003 953 901 976 952 960 2002 889 2800 2801 815 2804 2805 2248 14 2746 2802 2246 2641 457 605 603 2563 467 1608 772 774 1859\n2807;1 -67 75 -29 35 76 71 -74 72;966 2678 1003 952 953 960 2002 2802 2629 603\n2808;-36 -2 -69;605 2560\n2809;-40 36 45 57 -67 80 -55 35 -65 70;612 901 2509 1739 2497\n2810;-29 35 -65 71 -74 72;966 960 953 2678 1003 952 2002 909 2799 984 901 976 453 2806 2455 2010 932 2807 5 2249 3 772 774 1859 2563 211 17 2546 704 2808 2809 652 654 658 1809\n2811;57 80 30;510 2497\n2812;-8 -51 -69;763 765 181 179 187 189 325 1328\n2813;3 80 75 44 47 45 76 81;976 2207 2735 2310 1813\n2814;75 -1 44 8 -55 -52 -59 47 45 46 30 -68 35 -66 77 76 -83 -84 72;2678 712 984 2279 1003 976 2010 932 2811 2813 2254 745 1879 2770 243 219 2264 652 666 1817\n2815;44 8 -55 -52 -59 47 45 46 31 30 -68 35 77 76 -65 -69 -83 -84 72;2678 984 2279 1003 976 889 2344 20 2814 2794 655 2254 2207\n2816;80 -40 3 36 -68 35 -65 70;614 612 901 932 2310 1739\n2817;-80 50 33 49 38 29 35 -65 -83 71;450 909 2246 693 748 750 1585\n2818;50 8 49 36 29 -68 35 -65 70 -83 71;614 458 530 612 450 2254 2817 2310 2816 658\n2819;36 35 -65 71 -74 72;966 2678 909 984 2810 450 2279 960 953 1003 952 2002 2799 901 976 889 458 622 620 612 614 1794 530 632 2482 765 763 735 2812 2815 2818 755 1856 757 1871 2010 656 654 852 932 2816 745 12 1879 2770 2631 219\n2820;-50 -52 -55 -51 -37 -56 -68 35 77 -65 -69 70 -83 -84 72;765 2678 984 1003 901 976 889 1856 2633 2010 932\n2821;80 60 31 3 -40 30 76;494 2811 2310 2576\n2822;35 -65 71 -74 72;966 2678 909 984 953 901 1003 952 960 2002 2799 2810 450 2279 2819 575 605 603 462 2808 494 470 765 2812 54 52 170 2820 1009 2573 1604 2168 883 2575 532 2821 2246 590 588 748 750 1585\n2823;30 80 -35 79 78 -66 73 -74 72;936 597 581 579 595 1767 934 589 587 1759 645 966 449 2279 456 2811 518 470 478 486 1596 1580 805 1879 1588 1887 1728\n2824;29 -57 -34 -33 -31 -68 -67 -55 -35 -65 71 -74;909 573 571 597 595 1751 953 901 587 589 1743 645 960 454 462 478 486 757 2555 805 1871 1720\n2825;-50 -29 -57 -30 -67 -35;589 505 587 747 1592\n2826;-65 71 -74 72;966 2678 1003 952 953 960 2002 901 909 889 976 984 2822 571 579 581 573 605 1736 2455 2010 934 936 587 589 597 1743 2546 2823 491 2719 497 505 513 2162 2563 2466 2824 2825 2316 1608 772 774 1859\n2827;-57 -30 -80;509 507 851 853 693 691 563 1696\n2828;-54 -36 -37 -29 -69 73 71;457 465 607 780 796 765 1608\n2829;-51 -36 -37 -29 -69;457 465 607 765 763 1608\n2830;9 -50 51 53 57 70;729 776 212 228 171 184 254 200 1329\n2831;8 51 53 70;776 182 180 198 196 334 1329\n2832;-3 -42 -80;691 693 109 107 117 115 413 1256\n2834;-10 4 40 55 3 1 -31 -30;94 212 1051\n2835;-56 -76 -77 63 -83 -84;883 2678 1003 837 845 2758\n2836;-42 -29 -30 -35 71 -74 72;2826 906 936 2827 953 898 966 2678 1003 952 960 2002 894 592 628 612 607 457 2828 800 803 776 2829 2831 2832 736 2131 2650 1857 663 2546 2835 2396 2422 2151 2758 925\n2837;78 50 56 -76 73 -83 -84;987 2678 1003 2151 2758 925\n2838;3 -78 40 -29 -30 -35 71 -74 72;917 2836 675 966 2678 1003 952 953 960 2002 2826 894 51 11 2265 2802 607 1734\n2839;-36 66 41 40 -35 65 -69;894 605 603 1734\n2840;-20 -78 -80 -84;995 395 403 397 405 413 1560\n2841;-37 20 -1 -3 41 56 -29 -30;3 15 465 67 29 1063\n2842;-32 -5 20 -1 -3 41 56 -30;15 29 1063\n2843;32 19 47 -1 46 -3 59 40 55 61 -30 -84;2678 712 15 872 1003 554 528 2344 1705 23 1055\n2844;50 -76 51 -29 -30 -35 71 -74 72;966 960 2678 782 872 987 2835 2826 906 936 2072 736 2836 1003 952 953 2002 894 2837 675 917 2391 2838 15 2839 622 612 2802 632 2840 371 2843 27 29 1063\n2845;-76 51 -29 -30 -35 71 -74 72;966 2678 782 872 953 772 2831 2826 906 936 1003 952 960 2002 987 2072 2835 2844 2137 2131 741 2802 2839 2422 2135 2758\n2846;51 -29 -30 -35 71 -74 72;2836 2826 906 936 2827 953 898 960 782 780 772 774 736 1914 2831 2845 2142 1857 664 2137 2131 2802 2281 2117 457 1661\n2847;-29 -30 -35 71 -74 72;966 2678 1003 952 953 960 2002 2846 461 603 2829\n2848;-3 76 -36 -30 -35 71 -74 72;2826 906 936 2827 966 2678 1003 976 840 824 960 953 898 2142 952 2002 2847 462 765 2808 8 603 470 605 454 15 2104 1861 2143 2573 1604 27 29 2168 66 2792 303 581 741 1064\n2849;-55 -77 -30;2118 493\n2850;76 -36 -30 -35 71 -74 72;2847 966 2678 1003 952 953 960 2002 2808 8 462 454 2826 906 936 2827 898 2142 824 2848 11 2143 1861 2849\n2851;-41 -76 -51 -30 65 -69 73 -83 -84;987 2678 1003 2422 2758 2479 925 2667\n2852;-36 -30 -35 71 -74 72;2847 2826 906 936 966 2678 1003 952 953 960 2002 603 462 2850 987 2072 2851 583 2839\n2853;41 -51 -30 -35 65 -69;894 581 501 2416\n2854;-56 -3 -32 -41 -30 -9 -1 -11 -5;1064 221\n2855;-30 -35 71 -74 72;2826 906 936 953 898 966 2678 1003 952 960 2002 2827 2847 454 2852 458 622 614 491 530 712 2482 2812 2853 2422 497 2851 685 824 1861 1994 2143 741 11 13 27 29 2854\n2856;36 45 2 70;612 60 62 76 78 134 1169\n2859;55 -36 30;494 2458\n2860;-3 -41 -35 71 -74 72;966 2678 1003 952 953 960 2002 2826 894 2855 502 815 449 577 470 655 2422 456 906 936 898 55 12 2832 101 99 2135 2573 506 297 1994 1580 1144 547 2168 2575 534 2856 2859 821 2142 827 829 1943\n2861;63 -77 -55 -56 -75 82;829 827 815 847 1943\n2862;1 -36 76 30 -35 65 70;898 2174 2690 294 308 310 334 1457\n2863;-36 -63 76 -51 -41 30 -35 65 -69 70;894 502 815 449 577 470 655 2862 2573 2168 1604\n2864;36 2 70;614 2856\n2865;76 -55 -36 -41 30 -35 -80 65 -69 70 -83 82 -74;736 502 898 894 2142 2863 2861\n2866;-55 -36 -74 -41 30 -35 -80 65 -69 70 -83 82;2865 987 819 821 827 829 853 1952\n2867;-36 -41 -74 82 30 -35 -80 65 -69 70 -83;2866 2859\n2868;-41 -35 71 -74 72;2855 2826 906 936 966 2678 1003 952 953 960 2002 2860 51 2864 2867\n2869;-35 71 -74 72;2826 906 936 953 898 966 2678 1003 952 960 2002 894 2855 449 2868 651 581 490 2839 612 2864 474 2183 2482 2416 2182 993 1994\n2870;79 -77 -76 -80 -83 -84;2678 1003 993 2758\n2871;41 30 -79 35 -80 65 -69 70 71 -84;898 590 506 906 598 514 574 490 2678 952 925 596 640 572 622 894 578 498 2184 1730 2054 2667 2482 782 453 872 2391 1705\n2872;-83 70 -74 -84 73 72 71 82 81;2002 2826 894 906 898 936 2869 572 574 596 598 590 588 622 2099 640 1745 632 2870 925 685 580 1753 1730 2871 2054 455 450 2827 493 2667 748 1589 1573 2391 2121 792 2402\n2873;71 -74 72;966 2678 1003 960 953 952 2872\n2874;-30 62 60 56 66 47 45 35 65 -69 81;2667 894 811 580 572 582 574 1730 455 450 1573 2391 2121 2419\n2875;35 65 73 70 -83 -74 72;2873 910 991 898 966 2678 948 894 1003 572 574 590 588 614 2099 632 2870 925 580 582 1753 1730 2054 2667 772 774 792 2874 490 506 498 1609 2419 453 2391\n2876;30 51 36 -35 70;612 585 569 449 490 506 2482\n2877;32 -29 33 31 -30 -8 62 56 66 65 -69 81;2667 894 811 2119 467 2137 1850 528 2402\n2878;31 -30 62 56 66 36 65 70 -69 81;2667 772 2831 774 614 612 894 530 1609 2877 524 2391 2137 22 20 36 38 254 1089\n2879;-59 -32 -31 -30 56 41 40 -75;811 525 1654\n2880;-32 33 -31 -30 62 60 56 20 41 -3 40 -75 -83 -84;2678 1003 2879 868 870 1962 2281 27 2842\n2881;-78 66 -79 36 -35 65 70 -83 -74 72;2864 51 2135 53 612 632 569 614 2873 910 991 966 2678 948 894 1003 2840 2054 371 811 2667 772 774 792 2831 169 2876 2878 458 1613 2880 521 2119 2344 21 1055\n2882;-30 78 41 66 36 -35 -80 65 70 -83 -69 -84;569 614 612 894 2678 1003 2827 501 2853 840 2151 772 774 2878 2831 458 1613 2137 2281 2119 2879 868 870 1962\n2883;-79 36 65 73 70 -83 -74 72;2875 2864 51 2873 910 991 966 2678 948 925 2135 2881 2882 2183 2363 2182\n2884;36 65 73 70 -83 -74 72;2875 2873 910 966 2678 948 894 2864 51 53 2376 2883 1979 579 581 301 299 67 1144\n2885;-51 1 55 57 76 -36 65 70 -69;824 603 898 2812 732 2829 2143 1861\n2886;-8 -56 -9 -11 -66 -50 -14 -16 -20;1304 739\n2887;-56 -14 -3 55 57 -30 76 -41 -66 -36 65 70 -69;497 99 31 299 15 101 824 898 2854 2885 772 2831 1857 2886\n2888;56 55 57 76 79 78 -66 65 70 -84 -74;824 898 2516 741 805 732 1857\n2889;-3 -56 55 57 -30 76 -66 -36 -35 65 70 -69;581 55 2887\n2890;-66 65 73 70 -83 -74 72;2884 2875 2873 910 991 898 966 2678 948 1003 917 925 581 2758 2867 2827 2849 824 2888 2889 11 2885 772 2831 1857 2131\n2891;-41 -79 66 -36 -35 -80 65 70 -83 -69 -84 -74;2678 2422 2867 2135 2479 2667 2151 772 2131 2831\n2892;65 73 70 -83 -74 72;966 2678 2873 948 894 910 991 2875 2884 2890 922 1979 2891 651 2839\n2893;-77 -65 73 -71 82;905 927 948 889 978 1983\n2894;-30 14 -75 35 41 79 76 70 -69 -84;450 501 2801\n2895;67 -56 30 -75 -2 38 42 35 -65 70 -69;2794 506 901 748 750 1585 776 2797\n2896;-75 41 -65 73 70 -74 72;966 2678 2873 948 889 583 2265 628 1003 901 976 676 2207 581 905 927 2800 2894 2363 2794 2254 2895 2253 1998 772 774 2497 818 1859\n2897;50 31 -56 33 -57 30 -67 36 -3 37 35 78 -66 70 -71 72;2254 2316 2253 469 2482\n2898;41 73 70 -83 -74 72;966 2678 2873 2892 2893 905 927 1003 901 976 948 889 581 684 686 583 2207 676 678 594 628 603 664 1802 719 2896 2455 2010 656 1809 934 2509 2809 506 2363 2466 525 2897 731 739 2815 2812\n2899;-50 80 -56 30 35 -41 -65 70 -74 72;901 2811 820 934 966 2678 1003 976 2873 948 889 905 731 2794 2633 747 739 2812 781 652 2265 603 1879 2 2816 2770 2631 219\n2900;51 50 -57 -67 -65 70;901 820 772 774 1859\n2901;80 30 35 -41 -65 73 70 -74 72;2873 905 927 2279 966 2678 1003 901 976 948 889 934 2811 820 2466 2899 2316 2900 779 2812 781 1911 174 172 2254 2310 660 2598 2816 607 2829 2808 1009 2173 2168 1604\n2902;30 35 73 70 -83 -74 72;2898 966 2678 2873 2892 2893 905 927 1003 901 976 948 889 2279 2901 2010 1998 2794 588 590 748 750 2248 506 2895 1585 3\n2903;2 14 67 35;590 310 308 588 52 76 1145\n2904;-80 -56 -30 35 -41 76 -65 73 -83 -74 72;497 450 966 2678 2873 2893 905 927 1003 976 948 889 2010 1998 2827 2800 655 815 824 2903 2798 2154 493 491 1656\n2905;-33 36 -29 70;461 774 612 477 614 532 1613\n2906;36 -67 80 -56 -29 50 -30 -41 -65 70;497 461 2900 2563 854 219 2905 505 2281 2310 27 2854\n2907;-56 35 73 70 -83 -74 72;2902 450 455 2898 966 2678 2873 2892 2893 901 948 2904 934 2906 621 603 2808 672 2829 3 692 2900 2622\n2908;2 -9 -30 35;455 172 450 54 52 3 1011\n2909;35 73 70 -83 -74 72;2898 2873 2892 905 927 966 2678 1003 901 976 948 2902 455 450 2907 2516 2162 172 2908 2808 2905 2281 2153 293 2800 2455 652 2517\n2910;-29 -57 -30 -67 -35 -65 70 -69;889 579 571 2829 2825 2900\n2911;73 70 -83 -74 72;966 2678 2873 948 1003 2892 901 905 889 976 927 2893 2898 2909 571 573 597 595 579 621 605 647 1736 2455 2010 934 2823 692 587 497 489 513 2551 505 1743 2566 2546 27 2719 2563 2910 454 460 2709 2555 781 807 1720\n2912;80 -66 78 -49 -48 -63 -64 -37 -53 9 -50 -30 -35 -74 72;2162 499 553 13 10 2207 681 788 966 934 692 2563 1879 2551 505 1728\n2913;75 -80 79 78 -83 -84;2678 1003 970 980 2010\n2914;78 -37 -53 -54 9 -50 -30 -35 70 -83 -74 72;2911 635 647 637 772 799 807 13 10 966 2678 2873 948 2162 2207 2479 841 926 2912 2827 2630 2913 2794 910 2849 2870 822 1861\n2915;9 29 -30 -35 70 -83 -74 72;454 966 2678 2873 948 1003 13 171 4 2709 2143 2265 772 2914 917 997 995 974 2054 889 2416\n2916;-78 -35 70 -83 -74 72;966 2678 2873 948 1003 917 2422 997 995 976 974 889 2881 2839 977 2072\n2917;-79 -14 -9 29 -30 78 70 -69 81;2152 2182 889 838 2667 462 460 2878\n2918;65 -51 1 -36 79 -30 70 -83 -71 -84;2678 948 910 991 2849 2870 2827 2885\n2919;45 76 70 -36 -42 -67 -40 -35 -65;1743 587\n2920;29 -30 -35 70 -83 -74 72;2916 2911 966 2678 2873 948 1003 454 2915 175 2917 926 928 739 741 597 595 2376 757 767 623 2864 2385 462 2918 901 573 733 1752 1856 2719 2010 2546 934 692 2919\n2921;-65 -29 -30 78 -35 -73 70 -83 -71 -84 -74;2678 948 1003 901 905 889 571 573 597 595 579 581 605 2126 1736 639 1768 2829 2455 2010 731 934 692 2900 2919 2563 2546 2719\n2922;-66 -9 -50 -8;173 739 2774\n2923;-50 51 -36 -77 65 -30 -35 -73 70 -83 -69 -84 -74;772 2831 991 2827 2830 2131 2117 2922 926 2839 2891\n2924;-66 -79 -37 -39 -35 -73;639 923 581 597 1768\n2925;-36 -29 -30 78 -35 -73 70 -83 -71 -84 -74;2921 910 991 2827 2849 898 2678 948 619 603 2829 772 774 2923 1857 2870 2924 742 2151\n2926;-30 -35 70 -83 -74 72;2916 2911 966 2678 2873 948 2920 2921 910 991 2925 2864 51 2376 921 928 2882 2135\n2927;36 66 -75 -79 30 -35 70 -69;889 2864 2876 2183 2416 2182\n2928;66 -80 -79 30 -35 70 -83 -69 82 -74;982 889 2927 2867 2839 651\n2929;-79 30 78 -35 70 -83 -69 82 -74;456 994 2928 741 2185\n2930;-80 -36 -41 30 78 -35 70 -83 -69 -84 -74;2678 2929 2279 456 2913 2867 2794\n2931;-35 70 -83 -74 72;2911 966 2678 2873 948 2916 2926 449 456 2929 926 928 2279 579 581 739 597 595 2376 755 757 797 1580 623 647 2864 8 783 807 1596 2168 462 2859 2143 2930 989 991 934 2811 692 2863 670 587 2919 1588 2555 1572 1720\n2932;-50 80 30 79 70 -83 -74 72;2279 966 995 2678 1003 2811 989 820 2466 2911 928 991 908 926 2931 2873 948 2899 739 731 2794 684 2207 676 678 2812 656 672 12 664 2814\n2933;80 30 79 70 -83 -74 72;2279 2911 928 966 995 926 2931 2678 2873 948 1003 989 991 934 2811 908 820 2466 2932 2900 2316 2812 797 174 172 2254 2207 2310 660 2598 2816 607 2829 2808 1009 2168 2573 1604\n2934;-1 -40 -63 -55 -41 -75 -56 30;655 815 2168 2573 1652\n2935;-42 -63 -51 -41 -65 50 -75 -56 30 78 -66 35 70 -69 72;2812 2254 172 730 2800 901 660 2598 2934 2 1009 2864 2829\n2936;1 -51 14 50 30 35 70 -69 72;2812 2254 172 2 1009 2265 2864 2829\n2937;-51 -41 -65 50 -75 30 79 35 -73 70 -74 72;966 2678 2873 948 2800 901 2279 995 926 779 2812 730 799 2254 2935 664 108 110 136 2936 2934 92 94 1217\n2938;-1 51 -44 -65 50 -75 -56 30 78 -66 35 70 -69 72;772 2831 774 901 815 2573 1 532 464 534 2482 2796 2797 2316 2641 510 494 1657\n2939;51 -44 72 -65 50 -75 -56 30 78 -66 35 70 -69;2938 2248 12 14 2900 228 230 510 508 34 1065\n2940;-41 -65 50 -75 30 79 35 -73 70 -74 72;2279 966 995 926 2678 2873 948 655 2937 2939\n2941;-65 50 -75 30 79 35 -73 70 -74 72;2279 815 966 995 926 2678 2873 948 901 2940 583 2207 676 651 503 628 2265 603 2254 664 506 2895 490 2897 2253 2482 824 467 1657 2641\n2942;65 -80 79 35 -83 -71 -84;910 574 2870 2099\n2943;30 79 70 -83 -74 72;966 995 2931 2911 2678 2873 948 2279 2933 2913 2942 2794 2941\n2944;31 1 33 45 60;36 136 38 22 20 1089\n2946;-63 -52 -54 -37 -39 -73 -29 -32 -34;1640 557\n2947;-52 -32 -29 -73;795 797 469 485 483 2946\n2949;-2 -37 -73;637 635 69 67 83 85 357 1200\n2950;57 2 55 52 14 76 -30 78 35 72;455 840 824 2128 2153 2284 212 214 228 230 254 1377\n2951;-65 -75 -30 79 35 -73 70 -74 72;450 455 966 995 926 2678 2873 948 901 2800 2801 2894 499 815 2947 1582 2641 2949 2903 2950 2316\n2952;65 79 35 -83 -71 -84;910 2942 991\n2953;79 70 -83 -74 72;2931 2911 966 2678 2873 948 1003 995 2943 450 2952 901 2951 2455 980 2010 493 934 2509 603 2808 2629 3\n2954;-40 37 36 -65 -75 35 -69;889 651 653 1732\n2955;3 40 6 42 45 76;136 112 92 94 1217\n2956;-65 -30 70 -83 -74 72;2931 455 966 2953 999 2827 746 2678 984 2849 730 2831 776 792 450 982 2911 2873 948 1003 901 2090 976 2153 2119 2947 2950 2808 2949 614 2905 505 36 2281 2944 2954 2955 15 2135 2182 2879 868 870 1962\n2957;-30 70 -83 -74 72;966 2678 2953 984 999 2931 2873 948 1003 455 450 2827 2849 746 730 792 776 2831 2956 898 572 574 2283 614 1573 2944 11 13 2153 2135 2182 2152 2121 2877\n2958;56 62 60 55 52 51 50 41 47 31 45 65 30 -75 -74 72;498 966 2678 2873 948 1003 2363 2380 917 2419 1850\n2959;-29 -1 41 65 30 -79 35 -73 70 -74 72;572 2864 2949 898 588 632 574 490 614 966 2678 982 984 999 453 461 477 7 469 2096 774 792 2958 744 843 845 2054 2209 923 1884 41 207 485 483 1048\n2960;-56 -50 41 37 67 -79 35 -84 72;588 632 590 999 2054 2185 1753\n2961;29 41 37 33 31 65 -79 35 70 -74 72;574 2099 572 898 966 2678 2873 948 2755 2482 2960 2667 741\n2962;41 65 30 -79 35 -73 70 -74 72;572 2864 2949 898 590 506 574 490 2961 453 2959 2248\n2963;65 30 -79 35 -73 70 -74 72;898 572 574 590 2864 2099 490 506 2949 2962 582 683 685 2135 502 923 2152 518 1764 16 92 94 2485 845 2185 292 83 85 24 732 734 2248 2755 47 1289 469 1048 1884\n2964;-41 78 14 -65 30 -75 -79 35 70 -69 72;889 901 2135 502 655 845 2185 2939 730 2936 2935 2934 664 108 2955\n2965;70 -83 -74 72;966 2678 2873 948 1003 2911 2931 2953 984 982 2957 2963 901 889 2090 976 2964 583 676 651 2207 2363 628 2265 603 664 506 490 12 2182 2185 2895 2897 2208 746 824 2253 1609 1657 2096\n2966;-55 -13 -63 -58 -8 -56 50 -75 -77 -65 -73 -69 -71;279 831 2253 815 889 905 2641 1868 187 189 205 1360\n2967;55 57 76 33 42 30 40 31 45;1657 822\n2968;30 50 -2 41 -75 -77 -79 78 76 -65 35 -73 -69 -71;676 664 2207 651 2363 506 490 2254 843 845 2209 2966 820 2967\n2969;50 41 -79 -65 35 -83 -74 72;966 2678 2873 948 889 2965 2753 917 676 664 583 2265 628 982 651 2152 984 999 1003 2006 2968 450 2827 501 477 7 469 840 824 2153 2119 2295 2281 2944 2879 868 870 1962\n2970;-50 -75 -65 -69;889 2794 741\n2971;40 42 3 76 45;2955 108\n2972;-2 3 -41 -75 76 -65 35 -73 -69 72;655 889 917 2808 2949 1732 2598 662 2971\n2973;40 3 76;662 660 2971\n2974;-30 2 -41 14 -77 -80 78 76 35 -73 72;450 2827 2849 497 2950 2947\n2975;-79 -65 35 -83 -74 72;966 2678 2873 948 889 917 2965 2753 1003 2006 999 984 982 2152 2970 2969 2135 2972 2265 635 2973 2974 502 16 494 2485 845 815 2641 2934 795 2314 467 2946\n2976;30 -37 2 -75 -40 3 -41 79 -65 35 -73 -69;635 2970 889 2279 16 494 815 2641 795 797 2934 2314 467 481 2946\n2977;-75 3 -41 79 76 -67 -65 35 -73 -69 72;2973 56 889 917 2970 655 2972 2265 2976 450 497 2908 489 2947 2162 2316 815 2950 1656\n2978;3 -41 -65 35 -83 -74 72;2975 966 2678 2873 948 889 917 2965 2753 897 1003 2006 56 2977 980 2426 2010 2310 2598 635 2949 623 647 2581 611 613 1800\n2979;14 -40 -19 36 -3 -41 -66 -65 35 -73 -70 -83 -71 -74;89 52 2949 99 101 1142 1134 355 333 331 341 367 1520\n2980;-14 -65 -70 -83 -71 -74;897 905 291 307 315 333 341 365 1520\n2981;-15 -18 -70 -83 -71 -74;367 343 333 331 1520\n2984;52 -56 30 -75 40 42 76 -67 -65 -69 72;815 506 490 2970 664 889 917 2316 2641 2967\n2985;30 -75 40 -16 42 -3 79 76 -67 -65 35 -73 -69 72;2970 357 355 2279 2254 185 201 2984 795 797 1360\n2986;40 -3 -41 14 79 76 -67 -65 35 -73 -74 72;52 2949 99 966 2678 2873 948 889 101 1142 355 81 917 2598 628 2566 652 2970 2985 450 15 497 7 469 477 1015 549 1582 44 2295 2516 564\n2987;-41 -65 35 -83 -74 72;2873 2965 2980 2975 966 2678 948 889 2753 897 1003 2006 2978 52 2808 2986 93 2979\n2988;-15 -70 -83 -71 -74;339 2981\n2989;75 40 47 41 42 81 45 76 78;1809 656\n2990;-30 50 37 41 14 79 78 35 -84 72;2265 628 2207 450 501 15 7 469 477 838 2516 1015 2119 2295 2281\n2991;-19 -65 35 -83 -74 72;966 2678 2873 948 889 2965 2753 917 2987 676 664 583 603 2265 2207 678 2980 2975 897 2988 1003 2006 89 1134 2989 2970 2990 371 373 1452 2985\n2992;-65 35 -83 -74 72;966 2678 2873 948 1003 2965 2006 889 897 2753 917 2975 2980 2987 583 676 2207 2991 93 2426 2970 2990 2279 2254 2985 2984 189\n2993;30 50 78 -66 -3 -79 65 35 -73;734 732 923 52 2949 2135 574 572 2363 490 12 2254 1569 843 845 2209 469 1884 41 207 485 483 1048\n2994;50 14 -3 35 -83 -74 72;966 2678 2873 948 2992 894 1003 2965 2006 52 2949 572 2952 2135 574 630 2345 2344 1730 917 902 989 2832 586 1779 732 734 2993 450 501 15 7 469 477 1573 838 1015 530 2944 526 1899\n2995;-50 -66 -79;2185 741\n2996;14 -3 35 -83 -74 72;966 2678 2873 948 1003 2965 2006 52 2949 630 2992 2952 2135 574 572 894 2345 2344 1730 2994 2995\n2997;-50 51 -4 -68 -14 -2 36 35;315 317 453 757 4 2759 171 201 2387\n2998;-3 35 -83 -74 72;2965 2992 902 989 966 2873 2952 574 572 910 2678 948 894 1003 2006 52 2135 2832 2949 586 630 2996 2152 914 2436 1730 1988 1738 2054 2344 2667 811 2997 740 748 750 790 1858 2874 2958 490\n2999;66 -44 37 65 35 -69;574 572 894 582 1730\n3000;56 50 -44 37 3 65 35 -70 -74 72;734 732 966 2678 2873 948 2999 917 2207 630 1003 572 628 1779 574 502 836 838 743 504 450 11 746 2295 1573 2944 526 1899\n3001;35 -83 -74 72;2873 2965 2988 966 2678 948 1003 2006 2992 296 572 574 2952 2998 56 90 1129 2949 630 2344 2999 917 923 2995 2207 732 734 683 685 1764 83 85 3000 2479 2485 843 845 490 2746 1569 47 7 469 1048 1884\n3002;-66 -79 -35 -73;923 579 595 2924\n3003;50 65 -83 -74 72;2965 902 989 966 2678 1003 2873 948 2006 3001 910 2870 3002 2436 2422 894 2054 914 1988 597 682 710 2380 2827 2988 2376 58 811 2667 2072 2839 454 740 748 2391 3 790 1858 526 2128 1019 254 252 246 244 424 2393\n3004;65 -83 -74 72;3001 2873 2965 2988 966 2678 948 1003 2006 894 902 910 989 2072 2870 3002 914 2436 1988 2422 2054 597 2376 2839 2667 682 58 710 2380 513 3003 755 757 2385 2034 460 8 22 1017\n3005;-83 -74 72;2873 2965 3001 3004 905 897 571 595 587 621 613 647 1800\n3006;-50 -65 -35 -74 72;573 3005 966 2678 2873 948 889 958 2753 2580 571 605 579 1003 897 587 2569 2566 123 2523 723 905 595 647 990 589 581 917 597 739 747 731 755 757 741 749 175 805 2829 1879 883 2912 1580 1588 1596 1728\n3007;8 51 9 50 14 -55 -19 -65;182 180 1290\n3008;-65 -35 -74 72;3005 958 966 2678 2873 948 1003 905 889 897 571 573 2753 2376 917 579 581 587 605 2580 990 1736 2569 2455 2566 99 123 2523 3006 456 454 489 2450 11 2829 2162 2563 2316 3007 189 2615\n3009;-52 -8 -29 5 2 -37;3 189 2615\n3010;9 14 78 -29 50 -36 65 -74 72;294 292 734 732 966 2678 2873 948 605 603 1003 3005 958 611 2569 2566 2808 894 2162 210 815 1289 3009 788 790 1899 876 878 254 252 262 260 438 1433\n3011;-56 -9 -41 -32 1 -30 5;99 221 219 1060\n3012;60 10 83;876 878 254 252 262 260 438 1433\n3013;14 78 -29 50 -36 65 -74 72;734 732 966 2678 2873 948 605 603 1003 3005 958 611 2569 2566 2808 292 294 3010 172 1293 3009 788 790 3012 858 1899\n3014;78 50 -36 -35 -74 72;454 966 2678 2873 948 605 603 1003 3005 958 611 2569 2566 2808 3008 2436 678 99 3013 301 299 1140\n3015;-78 -36 -35 -74 72;966 2678 2873 948 3008 894 917 2422 651 2839\n3016;-14 -41 -66 5 2 -37 -35;99 301 299 1140\n3017;-29 -50 -41 -66 -37 -35;741 739 451 465 1584\n3018;-30 -62 -36 -35 -74 72;3015 840 966 883 2873 619 2678 948 603 1003 3005 958 3008 2436 605 611 2569 678 3014 3017 486 807 478 2808 2566 3016 175 723 645 2912 2827\n3020;-36 -35 -74 72;3008 3005 958 966 2678 2873 948 1003 611 619 605 603 645 2569 723 3015 2436 678 3014 739 741 767 3017 462 486 478 807 773 1903 883 3018 1580 547 553 1728\n3021;-51 -32 -52 -74 72;966 2678 2873 948 767 3005 958 1003 771 773 1903 805 549 883 547 725 723 555 1728\n3022;-53 63 -52 -74 72;797 966 883 805 803 1926\n3023;-4 -5 -66 36 -35;579 71 581 103 569 60 92 53 1144\n3024;30 -50 -66 -35 -74 72;3020 579 581 3017 458 741 739 3008 3005 958 1580 3021 736 2746 27 2168 3022 478 476 3023 2757 534 1610\n3025;1 51 29 36;458 4 20 6 22 62 1017\n3026;-50 -66 -35 -74 72;581 579 3020 739 741 3017 3024 497 3021 3025 11 13 27 29 2854\n3027;-41 -37 -35 -32 -30 -29 -1;3 69 2949 2376 53 29 2168 27 5 2137 2385 754 13 11 2796 2135 101 2854 1144 1881\n3028;-72 -17 -6 -26 -37 -5 -2;69 627 629 1192\n3029;-37 61 -4 -15 69 63 -5 54 51 52 -2;766 2949 946 1905 2678 2520 968 1004 888 2312 419 421 129 329 3028 788 790 1921\n3033;19 -36 -35 -3 -2;59 61 53 93 295 1135\n3034;40 -72 -19 -78 -20 -23 56 69 -36 50 -30 51;942 397 417 395 575 493 2085 2150 1536\n3035;-40 56 41 -36 -35 -30 -29 -1;3 11 3033 59 61 53 5 2137 13 2249 651 2517 1136 2150\n3036;-36 -35 -32 -30 -29 -1;29 2168 27 5 2137 2385 754 11 2249 3 2796 2808 61 457 59 766 184 2173 3029 579 601 577 742 1087 2842 2151 3033 3035 3034 3020 914 2637 2697 2840\n3037;-31 84 -10 -4 -75 -78 56 41 55 40 -32 -30 -1;2168 888 11 27 2842 375 397 417 969 395 13 2173 2879 1055 1536 862 860 1004 1006 1961\n3038;31 66 65 36 -32 50 51 52;736 742 2150 522 526 606 1850\n3039;-84 -78 -20;997 2840\n3040;37 -35 -32 -30 -29 -1;5 2249 3036 571 736 569 27 2137 11 3 2796 579 577 742 2842 2151 2150 3038 3039 19 23 3037\n3041;-35 -32 -30 -29 -1;5 2137 11 2249 3 2796 3036 571 569 736 3040 604 3027 894 581 501 2841 3038 2151 19 23 3037 3039\n3042;41 -23 -16 37 61 59 55 77 -19 75 -14 35 63 -32 50 58 -30;376 812 2121 2152 686 684 1937 2678 427 429 2637 1000 728 385 444 913 347 412 1480 678 676 1833\n3043;-36 -32 -30 -29 -1;5 2137 3041 2153 29 2168 27 2385 754 13 11 2249 3 2796 572 570 2808 61 457 59 893 293 2090 2517 766 184 2173 812 3029 601 1031 1087 376 3042 582 2135 1937 2678 427 429 2637 888 1000 385 444 913 347 412 1480 836 838 1953\n3044;-40 -31 41 -4 -16 37 -14 35 -32 50 -30 -1;23 2173 29 2168 27 2385 13 11 651 2117 93 2517 649 814 1087 3042\n3045;75 40 -31 41 -32 -30;493 501 814 654 1653\n3046;-75 -65 -14;2800 893\n3047;-31 41 -4 37 -32 -30 -29 -1;3 2796 27 5 29 1031 3043 2137 3041 2153 2249 3044 493 1573 3045 3046\n3048;-78 -20 -66 -16 -14;917 915 395 397 347 1480\n3049;84 78 79 56 63 58;838 836 888 1000 1953\n3050;-83 -76 79 78 81 -84;2758 987\n3051;41 -4 37 -32 -30 -29 -1;3 2796 27 5 29 1031 3043 2137 3041 2153 2168 2385 11 2249 501 2121 2842 2152 686 684 1685 3047 489 522 526 491 606 656 3046 2099 3048 975 838 2134 2432 2742 3049 2516 568 874 714 1713 3050\n3052;-40 -31 -69 81 78 56 -41 37 36 35 50 -30 51 -1;13 11 574 2954 93 2517 2423 814\n3053;-31 -4 37 -32 -30 -29 -1;3 2796 27 5 29 1031 2385 2168 13 11 3051 2854 2135 2137 3041 2153 582 101 3048 3049 2566 626 3043 2678 1003 2768 327 2249 23 1023 3052 493 1055 652 1573 1456\n3054;-4 37 -32 -30 -29 -1;3 2796 27 5 29 1031 3043 2137 3041 2153 2168 2385 13 11 2249 3051 582 2135 101 2854 3048 836 838 3049 746 2678 2566 2298 1003 2516 626 2295 2768 566 564 3053 489 522 526 491 652 2446 2742 3046 874 714 2099 1713 3050\n3055;56 81 78 79 -76 -59 55 10 63 58;3049 2456 3050 3012\n3056;37 -32 -30 -29 -1;3043 5 2137 3041 2153 29 2168 27 2385 13 11 2249 3 2796 1031 3054 64 17 89 19 91 122 291 211 244 374 3038 2099 2152 301 3048 973 3055 501 1582\n3057;-40 -4 81 78 56 -20 -23 -44 -41 36 35 -5 50 -30 51 -1;11 574 489 93 1216 2423 2573\n3058;40 81 -84 78 56 79 -44 -41 36 -14 35 50 -30 51 -29;2516 838 493 652 3046 1573 2099 526 2432 3050 534 532 874 716 718 564 1713\n3059;-32 -30 -29 -1;5 2137 2385 13 11 2249 3 27 2168 29 3041 2153 3043 3056 604 580 578 607 2949 69 327 2152 301 2854 949 3048 3049 1003 3058 91 3057\n3060;-40 -35 -30 -29 -1;3059 497 499 569 3035\n3061;-36 40 -35 56 37 50 -3 -30 51 -2;493 573 2150 579 2151 2808 3033 371 373 3039 3034 2637\n3062;-31 -20 -4 -75 40 -78 32 -30 -1;969 395 383 375 3039 397 493 13 11 523 2173 23 1055 1536 862 1004 860 1006 884 886 1961\n3064;62 63 84 32;558 728 888 556 550 548 1721\n3065;-80 -62 53 -72 66 68 56 50 -30 52;2151 2827 931 1874\n3066;-67 -35 -2;587 2646\n3067;84 67 66 56 37 32 50 52;750 748 2151 2637 1874 884 3064\n3068;-31 -4 19 40 -30 -1;493 13 11 23 1055\n3069;63 31 -84 36 65 66 32 -30 -8 -29;2678 1003 499 465 558 883 723 548 626 2877 2768\n3070;-63 -79 66 68 56 50 58 52;754 798 1882\n3071;-35 -30 -29 -1;3059 499 465 5 2137 2385 13 11 2249 3 2796 2376 579 2151 3060 573 493 2150 3061 3066 3067 995 3039 371 3070 3069 19 23 1055\n3072;76 -62 55 75 -78 56;974 814 820 822 1930\n3073;-76 -40 -3;2730 659\n3074;62 84 32;884 3064\n3075;-40 -62 -78 41 56 -30 -1;13 11 651 93 2517 3073 3072\n3076;75 55 -62 -67 -78 -14 56 50 51;309 307 2150 3072 291 293 901 383 1464\n3077;81 65 -75 55 -62 -72 66 56 50 51 52;942 862 1850\n3080;-80 -74 -18 -17 -21 -67 -22 -68 -14;1496 413\n3081;-80 -68 -22 -18 -67 -14;309 307 935 3080\n3083;-59 65 -75 55 66 56 50 51 52;766 1850\n3085;80 -82 -81 -75 84 -78;981 979 969 989 2015\n3086;-80 -67 -14;309 931 411 315 3081\n3087;84 66 -30 -29 -1;3071 3059 497 2184 5 2137 2153 499 465 2249 3 2796 2637 3067 3074 3075 570 493 3076 3046 1573 3077 3083 528 3086 3085 710 870 868 708 554 1705\n3088;66 -30 -29 -1;5 2137 3071 2153 3059 497 499 2249 3 2796 2184 3087 2678 997 995 1003 2827 3086 982 2283 3046 651 811 572 1573 3083 528 862 2402\n3089;-40 81 78 41 -30 -1;13 11 651 93 2517 2455\n3090;59 31 81 62 32;548 528 2402\n3091;-30 -29 -1;5 2249 2385 2137 3059 499 497 3071 2153 3088 2152 301 299 846 3048 556 836 838 3049 548 2678 1003 2516 566 3089 570 493 2455 3046 1573 2099 3050 3090 2446 534 874 714 1713\n3092;-78 -56 -41 -32 -1;27 103 29 837 677 397 267 547 147 1112\n3094;81 75 84 78 79;978 970 998 1004 1006 2009\n3095;59 -81 75 -70 -55 -65 -72 -32 -29 -1;3091 449 498 582 29 500 451 5 2249 3 2796 2487 244 1851 19 2808 1023 333 331 323 325 423 1504\n3096;75 -40 84 -32 -29 -1;5 2249 3091 498 500 3092 998 2811 451 750 449 574 2900 494 582 3 2796 2316 2168 845 29 27 3094 3095 527 247 861 701 421 267 547 147 1112\n3097;-40 84 -32 -29 -1;3091 449 498 582 500 451 3 2796 574 494 3096 893 815 2641\n3098;55 81 40 84 78 30;490 998 2811 820 2750 670 668 830 828 538 1665\n3099;84 -32 -29 -1;3091 498 500 3092 449 582 451 5 2249 3 2796 3097 570 650 652 490 606 526 973 3098 736 2641\n3100;-80 75 -84 78 79;978 2913 992\n3101;-72 -32 -29 -1;27 3099 2566 29 3 2796 5 2298 629 1031\n3102;-57 72 78 -66 -56 50 52;750 2316\n3103;-40 -75 -66 -56 50 35 30 52;815 574 494 893 2641\n3104;-70 61 67 83 65 55 36 31 40 33 42 57 53 50 35 51;542 720 880 540 2099 586 1858 1738 1713\n3105;61 67 83 65 55 36 31 40 33 42 57 53 54 50 35 51;880 3104 956 958 774 1913\n3106;-61 83 -69 -59 72 62 81 54 51 52;786 784 876 956 1899\n3107;65 55 36 31 -69 40 -59 33 42 57 72 62 -84 78 54 79 50 35 51 52;786 2678 1003 2099 3050 3106 542 540 880 3105 720 898 1899 534 1713\n3108;-65 -44 -75 72 78 -66 -56 50 35 30 51 52;895 3103 3102 510 2939 897 2753 2984\n3109;-32 -29 -1;3091 451 449 5 2249 3 2796 498 500 2168 582 845 794 3092 3099 883 3101 3102 510 2497 508 3100 815 655 3103 895 2573 2560 3108 736 3107\n3110;72 63 33 42 62 65 55 31 36 40 -59 -69 -84 78 -56 50 35 51 52;845 794 744 3102 3107\n3112;-4 14 65 36 40 35;92 2345\n3113;63 42 62 65 55 -44 -75 -84 78 -56 -29 -1;3109 548 550 3 2796 3091 449 451 744 3103 2099 815 523 895 2808 2678 1003 5 2249 845 3050 3110 2298 299 3112 17 2757 3012 1699\n3114;83 -64 62 65 -44 36 40 -59 -69 -84 -66 32 35 51 52;786 806 548 550 523 2678 1003 878 958 1699 1899 2757 2298 3112 299\n3115;62 65 55 -41 -75 -84 78 -56 -29 -1;3 2796 3091 449 451 744 3103 2099 655 895 2808 815 2678 1003 3109 465 5 2249 2319 3113 887 798 841 921 3114 3050 685 683 2206 2485 1884 1764 41 207 1048\n3116;-54 -34 -8 -2 -13 -29 -39 -18 -1;1048 83\n3117;-54 -29 -1;5 3 485 483 203 205 3116\n3118;-62 -84 54 52;885 790 801 2601\n3119;72 42 -3 65 31 36 40 -59 -69 33 -84 78 -56 54 50 35 30 51 52;736 3118 744 3102 3110 3107 798 2993\n3120;65 -75 -84 78 -56 -29 -1;3109 815 523 3 2796 744 895 2808 3091 449 451 3103 3117 3118 548 550 2678 1003 5 2249 736 2099 3115 2207 676 3119 2298 963 323 299 2993 296 1133 3050 2344 2757 1811\n3121;-4 16 -44 -69 37 -2;323 2808 125 123 1166\n3122;83 10 4 -44 -59 62 81 32;523 548 550 2757 3012 1699\n3123;76 42 55 31 40 33 30;662 820 2967\n3124;-41 -75 -84 78 -56 -29 -1;3 2796 744 895 3091 451 815 3120 2641 3109 523 449 3103 3117 3118 548 2678 1003 465 5 2249 655 2319 3108 913 2298 963 965 944 952 921 3121 17 3122 3123 989 987 1992\n3127;-10 16 55 14 -59 -56 50 52 -8;744 212 243 221 1302\n3128;-9 16 14 -56 50 52 -8;744 221 219 1302\n3129;-75 -84 78 -56 -29 -1;3109 3 2796 3117 3118 548 550 2678 1003 744 3091 451 449 5 895 815 3103 523 3120 3046 2641 3124 2207 676 3123 899 901 2753 2298 963 965 952 921 3127 216 3128 1053 2344 3122 989 987 1992\n3130;-41 14 15 36 80 -19 -65 75 62 78 -56 32 35 30 -2;2319 652 2310 91 1134\n3131;-84 78 -56 -29 -1;3 2796 744 3117 3109 465 3091 451 449 5 2249 2678 1003 3118 550 626 3129 892 970 982 2426 3100 2811 750 2900 2316 2705 611 2298 323 299 3130 2207 676 89 664 1134 2989\n3132;-75 84 78 -56 50 35 30 51 52;744 895 815 973 3103 3098 736 2641\n3133;-53 -29 -1;5 3 477 475 197 75 2604\n3134;-59 -70 -81 -72 -62 53 51 52;766 859 1900\n3135;-15 -16 -72 -81 -17 -69 -70 -23 -24;1504 423\n3136;-15 -69 -70 -81 -72;333 331 323 325 3135\n3137;-31 15 36 -29 -1;5 2249 3 19 23 1023\n3138;78 -56 -29 -1;3 2796 744 3133 3109 465 3091 451 449 5 2249 3131 998 3074 2637 996 2811 913 3132 812 892 3094 2900 3134 1851 2808 3136 3137 2487 678 676 686 684 726 1833\n3139;-56 -29 -1;3133 3091 451 3 2796 744 3138 917 915 835 837 1876\n3140;-66 -84 -78 -79;997 925 923 967 2120\n3141;-84 56 54 37 32 50 30 51 52;502 2363 2279 2678 1003 3118 982 550 811 2380 651 626 2458 492 2415 3090 3140 891 1850\n3142;81 4 44;702 2344\n3143;47 5 84;724 726 148 150 156 158 166 1281\n3144;57 -47 -62 56 32 30;502 2363 510 508 1674\n3145;-80 -57 -67 -68 53 54 50;935 851 853 1892\n3146;4 -75 -66 84 56 53 54 32 50 30;502 2380 2363 915 2279 923 3074 124 126 3142 3143 3144 3145 3085 710 708 428 430 156 1265\n3147;-75 -66 -72 84 56 53 54 32 50 35 30;502 2363 915 2279 2152 811 969 2380 651 895 2458 903 3146 3112 1976 2346 1006 702 700 710 708 718 1841\n3149;9 -5 -3 -29 -1;3091 3139 502 3109 222 220 1061\n3150;-9 15 -55 -65 14 50 51 -8;213 211 1294\n3151;-76 -57 -70 -55 -65 -67 53 50 51;821 1860\n3153;-5 9 -29 -1;3091 3139 502 100 3149\n3154;-60 -83 -74 -71 -70 53 54 51;877 875 1916\n3155;-69 -66 -29 -1;3091 3139 502 449 451 3109 3117 3133 3 2796 5 2249 465 3141 2637 3147 656 2279 982 2363 974 816 2214 892 915 923 2152 925 3074 2808 939 945 3136 3137 2096 3150 3153 3143 3144 3145 3151 1999 2011 3154 534 532 1698\n3156;-80 -71 -15 77 -70 -68;992 935 2988\n3157;-9 -70 69 -55 75 -66 -72 84 -78 -79 53 50 30 51 -8;982 974 892 915 923 2152 925 2104 3150 1982 3156 2811 1999 3151 2988 2011\n3158;-70 -66 -29 -1;3155 3091 3139 502 449 451 3109 3117 3133 3 2796 5 2249 465 3141 2637 3147 656 2279 982 2363 974 816 2214 892 915 923 925 3074 3157 3153 3143 3144 3145 3151 1999 986 953 2011 2988 3154 61 3137 534 532 1698\n3159;70 -81 59 52 -72 53 -62 69 51;1898 774\n3160;-66 -29 -1;3109 465 3 2796 5 2249 3091 451 3117 3139 3141 2637 3074 502 2363 3133 449 3147 816 974 3155 3158 3159\n3161;47 59 -81 31 36 65 40 44 -75 -67 84 -78 32 35;724 3143 554 706 124 3112 3086 3085 870 868 1705\n3162;82 59 31 44 32;710 708 870 868 554 1705\n3163;-80 -57 -67 50 53 54;3145 931\n3164;-75 -67 66 -72 84 56 53 54 32 50 35 30 51 52;3074 502 2363 811 2380 651 891 2458 492 3077 3083 3161 3144 3162 3085 3163\n3165;14 -5 66 41 37 35 -2;100 300 302 1141\n3166;-5 -29 -1;5 2249 3160 3 2796 3091 449 451 3109 3117 3133 3139 465 3141 2637 3067 3164 896 3074 816 502 2363 974 3159 2214 736 2279 982 3153 2104 213 3165 307 309 291 3086 335 1464 2011 955 957 2988\n3167;-29 -1;3 5 2796 2249 3091 449 451 3109 465 3117 3133 3139 2279 502 2363 3141 3074 2637 3160 3067 3164 2214 896 816 974 982 656 736 3159 3166 3143 3144 3151 3163 986 2011 955 957 3154 2988 61 3137 534 532 1698\n3168;65 51 31 50 30 29;462 456 574 736 1569\n3169;55 76 31 30;494 820 662 660 508 2967\n3170;-80 -67 -68 72 79 73 78 -66 -84;933 1998\n3171;51 31 -44 -75 72 73 78 63 50 -66 30 -56 -84 29;895 845 456 2678 462 3168 2795 2939 897 2753 3169 2861 1570 668 3170 696 2785 3005 957\n3172;-70 -51 -69 -59 72 62 -52 81;771 773 1903\n3173;-75 -32 50 -66 30 -56 -84 -1;27 3167 466 71 2298 2168 883 845 468 797 498 3092 456 2678 1003 815 895 655 2573 3171 2812 732 730 3021 2254 2795 2861 935 930 2310 2811 3172 903 954 2973 1989 2576 2575\n3174;-32 50 -66 30 -56 -84 -1;456 2678 1003 3167 498 466 468 27 2168 3092 71 2566 845 883 2298 3173 812 892 970 3100 652 2811 750 2466 2578 2705 458 1570 2812 3172 2254 612 614 2310 1739\n3175;52 72 32 29;470 788 790 630 628 476 1625\n3176;-76 72 -65 -69 -66;901 2753\n3177;-83 -70 72;3005 957\n3178;72 51 31 -69 50 -66 30 29;3168 462 456 3176 3169 1570 662 530 2482 3177 990 2785 718\n3179;-3 -4 55 40 52 16 14 31 -59 50 30 -56 -1;456 2254 3128 3127 214 1053\n3180;-4 55 -1 40 52 16 14 31 -59 50 30 -56;3179 92\n3181;51 -75 50 -66 30 -56 -84 -1;3174 815 523 895 456 2678 1003 3167 462 3168 3046 3178 2298 963 965 2050 470 1602 3103 2641 3142 3180\n3182;72 3 -55 -65 -75 32 -66 30 -56;815 523 895 917 3176 2207 2973 655 1652\n3183;-75 50 -66 30 -56 -84 -1;3174 456 895 3181 763 2812 732 730 2254 3182 963 965 2050\n3184;40 75 81;972 974 652 662 660 678 2989\n3185;51 -40 31 -65 -55 50 30 29;456 462 1570\n3186;-37 11 -44 14 -51 -69 -59 -19 -65 32 35 -1;2812 763 523 3167 1604 2581 69 67 1030\n3187;50 -66 30 -56 -84 -1;2678 1003 3167 456 3174 3183 812 892 974 982 2426 3100 2811 750 2466 2705 523 3184 3185 763 2812 174 2254 2207 2310 2521 2319 2770 3186 2598 963 965 2050\n3188;-8 -50 -66;171 2922\n3189;-4 51 8 -1;3167 462 60 2759\n3190;57 -45 -60 40 55 31 30;3169 510 508 1658\n3191;35 67 -45 -70 -76 36 65;576 588 590 1738\n3192;-80 -57 63 79 -56 -84;883 995 851 853 1958\n3194;-77 2 42 80 74 67 4 -70 83 -76 15 36 65;692 694 930 2757 3191 2268 1773 86 84 576 1987 1827 342 1177\n3195;77 46 31 55 30 34 43 61 40;1665 828\n3196;42 80 74 67 4 -70 83 15 55 36 31 -5 -37 -41 65 -66 30;2532 3169 2757 3191 576 71 103 2310 692 1144 514 3194 830 670 3195\n3197;-25 80 74 67 -70 83 -76 15 65;930 296 390 342 1987\n3199;71 2 25 4 15 36;338 138 622 620 1177\n3200;51 31 63 -5 -37 -41 65 -66 30 -56 -84 -1;2566 629 883 3187 3188 2995 995 739 2678 1003 3167 462 729 182 180 576 3169 3050 3012 774 3189 2757 3190 745 1879 3022 930 3192 3196 592 3197 432 443 2557 3199 912 1987\n3201;55 70 74 31 79 30 -84;954 995 2678 1003 494 2458 3169 612 614 622 620 3050 646 1793\n3202;36 40 77 68 71 70 -5 -37 -41 65 -66;670 668 71 103 2864 620 1745 51 53 1144\n3203;57 -38 -35 67 -50 30 29;478 510 508 1587\n3204;-76 -57 -55 62 -75 78 -56 81;815 821 1935\n3205;40 77 -55 70 74 62 -5 -37 -41 -75 78 -50 -66 30 -56 81 29;895 2794 898 930 954 3202 572 2808 2268 3203 3204 662 660 1741\n3206;-32 -75 -66 30 -56 -84 -1;3187 895 2794 815 2995 995 739 2678 1003 3167 498 466 27 2168 527 2566 883 2573 629 3200 3021 3172 898 954 930 3201 2861 3205 574 576 2808 2268 478 3203 3192 3204 1985 2575 534 532 1611\n3207;-35 32 -50 -66 30 -56 29;739 579 581 1580\n3208;37 72 -70 -45 -44 36 -69 81;630 628 1779\n3209;-5 -37 14 11 4 15 36 35 32 65 8 -52 30 -56 -1;578 219 296 576 3167 103 71 1062 1030 1129\n3210;-37 14 11 4 15 36 35 32 65 8 -52 30 -56 -1;296 576 578 3209 67 99 1129\n3211;-72 -52 -84;963 965 2050\n3212;51 -75 -66 30 -56 -84 -1;3187 2995 995 2678 1003 895 2794 3167 3206 3207 574 2099 3050 572 815 739 3211 3188 182 180 3189 3012 3142 2757 774 3122 3208 2770 3210 2762\n3213;-70 -75 -66 30 -56 -84 -1;3212 3187 2995 995 2678 1003 895 2794 3167 3206 3207 574 2099 3050 572 815 739 3211 3188 3172 2770 2762 3112 292 3210 3142 2757 3208\n3214;-75 -66 30 -56 -84 -1;3187 2995 995 2678 1003 3167 895 2794 3206 3207 572 574 2099 3050 3213 958 612 614 2765\n3215;-32 -66 30 -56 -84 -1;3187 2995 995 2678 1003 3214 812 3100 2811 2466 745 729 3184 892 739 3211 3167 2168 527 3021 883 2573 1879 2700 569 1572\n3216;11 -69 32 80 75 72 78 -50 -66 30 -56 81 -1;3167 3207 812 2811 2466 729 3184 2426 892 3188 739 243 2762 219 2264 2207 2310 2521 2598 3186\n3217;67 35 80;2700 934\n3218;-66 30 -56 -84 -1;2678 1003 3167 3187 739 2995 995 3211 3214 3100 2811 745 3215 3207 3217 2705 1879 3216 2770\n3219;51 -75 78 -35 67 -52 66 30 81 29;891 764 462 2365 2876\n3220;-9 -55 -75 -20 -11 -56;375 815 213 211 1376\n3221;70 74 -51 31 65 -75 68 -20 78 -35 -11 63 67 -50 30 -56 -84 29;815 883 845 2678 1003 954 3201 2861 3220 2272 2183 745 3192 3204 2268 2864 1985 2575 534 532 1611\n3222;-75 -32 30 -56 -84 -1;3218 744 2168 797 922 498 27 103 3092 582 29 3211 914 742 2678 1003 3167 815 891 655 2573 3219 3021 3221 938 2436\n3223;-32 30 -56 -84 -1;3218 742 2678 1003 3167 498 466 2168 582 3092 845 2171 3222 896 2530 3100 3184 604 2703\n3224;35 66 -56 -84;744 3211 914 742 3217 580 582 2184 2960 993\n3225;-78 -56 -84;997 995 2054\n3226;36 -69 31 -75 66 30 -56 -84;2678 1003 891 3225 744 3211 914 2365 3224 2927 2864 2183 221 219 3220 3169 3201 3050 958\n3227;-69 -75 32 66 30 -56 -84 29;815 523 2678 1003 744 3211 914 3224 3225 3219 3226 603 605 1604\n3228;36 69 81;940 604 612 2768\n3229;-9 -55 -75 -56;221 219 3220\n3230;62 -37 -38 -53 32 72 -52 29;550 548 1627\n3231;-4 -44 11 -59 32 -1;243 523 125 123 1086\n3232;-41 -44 11 -36 -15 65 -75 -14 -35 32 30 -56 -1;815 3231 2859 3229 2183 523 1652 96 1131 101 99 1062\n3233;41 -37 -38 -35 72 66 78;914 678 676 1757\n3234;-75 30 -56 -84 -1;3218 3225 2171 3224 3223 744 3211 914 742 2678 1003 3167 891 3227 2684 948 2873 3228 2859 3229 2272 2183 745 2268 2265 3230 2770 3233 655 3232\n3235;30 -56 -84 -1;3225 2678 1003 3218 742 744 3211 3224 2171 3234 896 2530 982 2426 3100 3184 2684 3228 3008 2707 2703\n3236;-9 -32 -1 -3 -5 -41 -56 -30;2854 219\n3237;-56 -84 -1;3235 11 13 501 499 99 3236\n3238;-52 -8 -50 66 20 56;171 173 187 189 1303\n3239;30 -84 -1;3237 2678 1003 3167 2279 502 2363 500 999 982 651 3039 3140 811 2380 891 490 2458 710 3142 3162 3228 682 60 2391 2389 2759 173 3086 3238 3175 963 965 1996 597 2997\n3240;-78 -32 -84 -1;29 27 3239 13 11 3237 3039 2422 1063\n3241;-69 -75 33 78 67 66 56 81 29;891 2667 2365 462 460 2482\n3242;74 53 38 29;474 646 806 562 2777\n3243;-32 -84 -1;3237 3167 3239 452 741 450 2678 1003 468 2168 3211 883 914 834 3240 2274 1877 3242 2873 3008 3005 948 956 896 2365\n3244;78 67 -69 -75 32 66 56 81 29;838 3241 548\n3245;62 4 10 -59 72 31 36 -69 65 32 66 -30 56 81;3142 2878 3122 3177\n3246;72 -69 -75 -84 -1;3167 3237 3239 452 741 891 2667 460 3243 497 450 651 2839 2385 2678 1003 914 3175 767 3244 997 995 3039 2827 3238 180 3189 3245 885 883 1956\n3247;-72 66 68 -84;918 963 965 997 995 2039\n3248;53 74 29;478 3242\n3249;78 -53 -52 72 -50 56;741 914 836 838 1877\n3250;-75 -84 -1;3167 3243 3239 452 2385 757 3237 741 3247 3175 11 450 2678 1003 3246 948 3228 2873 3248 3249 997 995 3039 2827 371 3033 2268 2265 3230 885 883 1956\n3251;-84 -1;2678 1003 3239 3243 497 3250 974 3184 3089\n3252;50 31 -75 72 -66 74 80 79 30 -1;895 3251 3167 456 2697 3178 2610 732 2795\n3253;40 49 62 -75 78 -56 30 84;973 1006 998 2811 3098 2785 3204\n3254;62 -75 72 -66 -32 -56 30 -1;895 2168 845 3251 498 3092 998 3167 468 797 968 815 655 2573 3252 2794 973 1006 3248 2811 888 1925 1879 1957 486 755 518 648 3253 494 667 736 3204 910 3172 1985\n3255;-62 -32 -1;29 27 549 547 269 267 147 1112\n3256;-66 -32 -56 30 -1;3251 498 3092 2168 845 888 998 2811 3255 1957 518 3167 468 789 797 968 3248 1925 484 486 3254 3094 941 861 2255 456 2697 1593 2610\n3257;72 78 73 74 79 67 84 80 66;1993 922\n3258;-32 -56 30 -1;3251 3167 498 468 2168 3092 797 845 998 968 3255 789 3256 914 3257\n3259;-75 72 -66 -56 30 -1;3251 917 996 998 2637 583 3167 3258 3175 966 815 973 895 523 3252 1580 2794 3217 572 574 2099 2610 2750 596 598 912 670 1745\n3260;50 72 -66 30 -1;3251 917 998 966 3167 456 2697 2610 756 758 596 598 484 1593\n3261;72 -66 -56 30 -1;3251 3258 3074 3167 2637 917 3175 583 998 996 3259 3094 941 764 604 3260 3188 1580 2255 3217 523 859 2610 2577 59 69 67 61 1022 1030 245 251 253 269 1424\n3262;52 50 -69 -75 78 -56 30 84;456 763 3132\n3263;65 50 31 30 29;732 3168\n3264;8 9 40 51 14 -65 50 81 78 30 -1;3251 3098 456 2254 3007 3189 2973 2750 668 670 390 388 116 1225\n3265;-8 -52 -72 -62;785 189 187 197 195 349 1352\n3266;51 8 14 50 31 81 78 30 -1;172 3167 3263 3264 494 3185\n3267;50 -69 -75 78 -72 -56 30 -1;3258 815 523 973 3251 3074 3167 456 3262 3263 3046 3265 2254 2207 655 3266 730 1652 2973 94 92 2750 668 670 390 388 116 1225\n3268;-75 78 -66 -56 30 -1;3261 913 3258 3251 3167 973 895 3267 2794 3207 900 572 574 2750 908 910 668 670 596 1745\n3269;41 78 84;996 998 678 676 686 684 726 1833\n3270;52 50 -41 -66 32 -56 30 29;456 470 1578\n3271;-69 -52 50 -40 -81 -65 -55 -72 -62 32 30 29;785 939 767 775 523 1904 3185\n3272;36 69 35 -41 75 -66;652 892 604 606 1731\n3273;68 50 30 29;456 756 758 596 598 484 1593\n3274;-11 37 -59 -36 69 8 -52 -81 32 -1;601 859 523 764 3251 3074 3167 32 191 269 267 247 68 124 324 417 1424 1022\n3276;-2 10 31 -36 -51 8 -1;3167 59 61 1022\n3277;21 26 20 84 80 22 27 78 79;1553 414\n3278;20 78 84;996 998 396 398 406 404 3277\n3279;2 37 14 3 35 -20 -41 -66;68 70 1138\n3280;-59 -2 37 -36 69 8 -52 -81 32 -1;61 59 764 3167 523 3274 1022 243\n3281;-70 -6 -12 -31 -15 -4 -36 -53 -1;23 775 613 333 531 1096\n3285;-70 -6 -31 -15 -4 -36 -53 -1;23 775 3281 251\n3286;-6 -31 59 -15 -4 -36 69 -52 -81 -72 -62 -1;23 764 785 3285 1902 533 531 251 253 1096\n3287;37 50 78 -66 -56 30 -1;3268 3251 3269 456 3167 3258 3074 3261 812 892 996 3094 652 3270 3271 3272 764 3265 174 2254 785 3278 3279 59 61 3280 2487 23 3286 75 129 611 253 1902\n3290;-71 83 31 -59 -33 -36 -51 69 -81 -62 -1;859 3251 3167 948 779 781 619 621 869 1620 1967 567 2434\n3292;82 71 -65 77 79 -66 69 -68 75;1981 950\n3294;-64 -33 -1;563 565 2434\n3295;-59 -33 -68 -36 -51 69 -81 75 79 -66 32 -1;3294 978 892 3251 3074 523 859 877 3290 3292 867 869 1967\n3296;-31 -6 -1 59 -4 -36 69 -52 -81 -72 -62;3286 63\n3297;50 78 -66 -56 30 -1;3268 3251 3269 652 996 3094 892 812 3261 3258 3074 3167 456 3270 785 3271 764 3272 3273 3287 629 627 1628 35 3295 2487 19 3296\n3298;-69 -59 -53 -51 -52 -81 -72 -62;859 939 1904\n3299;37 -36 69 -59 35 -52 -50 -20 -41 -81 -66 32 -1;3188 3274 3280 2762 52 3279\n3300;78 -66 -56 30 -1;3261 3251 3258 3074 833 3167 996 3268 892 3094 3269 652 3278 3297 737 731 745 3207 2170 3298 3272 3299 629 627 1628 35 3295 79 2577 2607\n3301;44 81 84;1006 1004 702 700 710 708 726 1841\n3302;52 51 32 31 -69 -59 -44 29 37;1602 462\n3303;52 -44 -69 -59 32 29;523 763 470 3302\n3304;77 40 3;92 94 668 670 390 388 116 1225\n3306;-41 33 -78 -62 32 -56 30;833 675 677 1676\n3307;23 81 84;1006 1004 420 422 428 430 438 1561\n3308;40 50 -75 -66 -56 30 -1;3251 895 3300 3261 913 937 969 3167 3258 815 523 3263 1976 3307 456 3074 3301 3303 3265 2254 785 94 92 3304 2733 805 3294 3306 100 102 1210\n3309;50 -75 -66 -56 30 -1;3261 895 937 3258 815 523 3300 969 913 3251 3167 3263 1976 3301 3308 651 494 1652\n3310;-50 -78 -72 -66 -62 -56;913 833 737 745 1880\n3311;83 -54 -82 -59 -8 -60 -53 -69 -81 -72 -62 84;205 203 947 949 869 867 195 197 937 1967 2007 285 1368\n3312;-82 -59 -8 -53 52 -69 -81 -72 -62 84;937 197 335 195 763 770 867 869 949 947 1908 203 205 3311 957 877 437 1368\n3313;82 40 41 75;656 982 980 710 708 684 1817\n3314;64 -82 -60 -53 -69 -81 -72 84;947 949 937 805 877 2007\n3315;52 -69 -66 -56 30 -1;3261 937 3300 3251 3258 3074 3310 3309 974 892 812 456 913 833 3167 763 1876 3270 460 3185 770 2735 2254 197 195 3313 949 947 3314 801 285 283 205 1368 957 2007\n3316;-69 -66 -56 30 -1;3300 3251 3258 3074 3261 3310 3309 974 892 812 456 3167 3315 3265 3271 2254 2735\n3317;-70 -8 -51 -53;195 197 179 181 775 333 1336\n3318;70 69 75 -78 -72 -66;974 892 913 903 1974\n3319;79 3 41;102 100 686 684 406 404 156 1241\n3320;64 -79 -78 -62 -56 84;845 843 833 855 1959\n3321;74 -73 84 -67 -72 -68 -78 -66 -79;1999 933\n3322;-76 31 33 -40 -60 -55 -57 30;661 659 1660\n3323;31 83 33 -79 -40 -60 44 59 -55 75 -78 -57 32 30 84;974 3162 3322 990 986 2011\n3324;52 -66 -56 30 -1;3261 3300 3251 3258 3074 3310 3309 3316 3318 812 3167 3273 456 913 833 470 1876 3270 768 608 2033 775 3317 2254 2735 3319 925 3320 873 3294 3321 953 2036 3323 2173\n3325;-41 -66 -56 30 -1;3316 3324 764 3300 3251 3258 3074 3261 3310 3309 974 3167 3273 456 3306 3272 35 3294 3320 3295 2487 19 3296\n3326;-66 -56 30 -1;3251 3258 3074 833 3167 3261 913 3300 3310 456 3273 3309 812 974 3316 3318 3324 785 3265 764 775 2254 2735 3325 3319 982 925 3320 3321 873 3294 953 2173 2036 3322 990 986 2011\n3327;78 66 84;998 996 916 918 934 926 3257\n3328;51 2 80 -69 -76 65 -35 67 72 30 -1;3167 8 3251 941 1006 964 949 966 462 2876 182 3189 2005 3197 3199\n3329;-41 -69 -75 72 -56 30 -1;3251 941 1006 964 949 2637 607 3258 815 523 3326 3327 969 891 580 914 966 744 3074 833 3167 675 677 3306 592 35 3294 151 2665 853 51 3328 1604 612 60 62 2005 3197 3199\n3330;51 36 -69 31 -35 72 30 -1;3251 941 1006 964 949 966 3167 2876 2005 782 780 620 622 540 1617\n3331;-4 36 -44 -59 -35 -56 30 -1;3251 3326 3327 3258 3074 833 60 3231 2183 223 269 267 229 1400\n3332;-69 -75 72 -56 30 -1;3258 815 523 3326 891 3251 2637 580 964 966 3327 744 3074 833 3167 941 607 949 1006 3329 651 2839 3330 2812 3331 64 2757 614 2005 342 3199 69 2183 67 1030 227 229 269 1400 51 53 1143\n3333;-75 72 -56 30 -1;3251 964 2637 966 3326 3327 3258 3074 833 815 969 857 3332 938 604 946 2859 1936 1004 1006 2672\n3334;-59 -41 72 -56 30 -1;3333 3251 3258 3074 3326 3327 3306 3294 3320 978 652 964 896 946 2637 604 742 812 729 974 580 966 914 930 3167 523 857 1572 877 1977 867 869 1967\n3335;-76 -31 -33 -42 -55 -1;19 23 35 111 37 821 663 383 1096\n3336;-41 72 -56 30 -1;3251 3326 3327 3333 974 812 3258 3074 833 675 677 3306 652 35 37 3334 528 2487 19 23 3335 1934 1814 255 1096\n3337;40 41 75 -37 66;656 896 604 580 573 1733\n3338;79 65 -59 -40 41 -55 75 68 73 66 30 -1;896 946 3319 978 93 1977 2356 209 2264\n3339;83 76 -79 75 -78 84;982 974 990 988 2011\n3340;16 72 84;964 966 348 350 358 356 366 1521\n3341;-59 72 -56 30 -1;3251 3340 3326 2637 3333 3336 3337 896 604 742 812 729 580 966 914 930 964 3258 3167 523 1572 3338 2182 982 2183 2356 2264 100 102 298 1139\n3343;-79 61 59 75 -56;812 829 843 845 982 1942\n3344;72 -56 30 -1;3251 3326 3327 744 742 3258 3074 833 3167 2637 3333 812 896 974 729 604 3336 656 3337 3341 1603 2173 19 23 3343 3319 3073 1934 533 531 251 253 131 1096\n3345;51 71 4 2 8 29;462 182 342 3199\n3346;40 -69 2 79 3 -44 -37 -59 -75 8 -52 66 32 29;981 924 926 523 891 92 3304 1979 3345 1604 62 342 3199\n3347;-40 -41 -75 32 -56 30;655 815 523 494 1652\n3348;-41 -75 -56 30 -1;3251 3258 3074 815 857 3326 3327 969 744 3344 3265 833 3167 584 675 677 3306 655 627 35 3294 151 79 2665 3320 2607 3347 3346 942 604 1936 2859\n3349;-71 79 -69 -75 66;981 924 926 891 912 1979\n3350;51 71 34 39 36 31 29;622 782 780 1617\n3351;-9 -78 -62 -56;833 221 219 227 229 397 1400\n3352;37 79 -69 -75 -56 30 -1;3258 3348 686 554 3326 3349 924 684 926 815 523 3251 3074 3327 3351 3344 833 742 745 744 3167 603 636 1761 3350 2183 3298 68 70 60 62 3301 3307 1162\n3353;79 -69 -75 -56 30 -1;3348 651 3326 891 815 3251 3258 3074 3327 3351 3349 3352 580 607 2839 2183 3331 622 62 3199 142\n3355;2 73 37;636 638 68 70 84 86 158 1193\n3357;23 27 5 82 4 44 48 46 7;1265 428\n3358;44 -64 -58 -79 -69 -59 -75 -72 -53 -52 -50 66 -62 -1;753 977 937 3251 3327 969 891 3265 3301 1972 3298 2630 3189 989 2015 124 126 710 708 156 158 3357\n3359;37 -69 -75 -56 30 -1;3251 3258 3074 3326 742 744 833 745 3344 815 3353 843 3327 3320 3358 3294 857 523 891 3351 603 2999 3331 2183 64 68 70 3143 1162 697 3307 1700\n3360;-69 -75 -56 30 -1;3344 3251 3326 3327 3258 3074 833 742 745 744 3167 3353 3320 3294 3359 629 627 1628\n3361;79 37 41 9 66 30;926 686 684 924 636 3355 1761 2183\n3362;-5 44 55 40 41 31 9 30 -1;214 212 100 124 1053\n3363;73 35 -47 -79 36 69 41 -75 -72 66 84;606 604 942 3327 927 638 636 946 598 706 1785 3085 931 691 588 1754\n3364;35 -47 -64 -58 -79 36 69 41 -75 -72 -50 66 84;753 604 942 3327 3363 950 3085 2630 588 590 1754\n3365;-75 -56 30 -1;3251 3258 3074 3326 3327 3351 3344 742 833 815 969 523 857 3348 651 3360 942 1936 2458 604 606 3361 843 3320 3362 72 3143 128 3364 2183 60 62 1161\n3366;-14 10 -65 -55 9 8 -50;729 291 293 1292\n3367;67 -47 35 37 -72 -78 66;584 588 590 1754\n3368;-76 -67 -60 -65 -55 -50 -57;729 745 901 1864\n3369;-59 -65 40 35 -82 37 -55 75 9 8 -72 -50 66 -57 -62 84;2735 52 896 608 584 3327 974 857 2356 3366 3165 3143 3367 3368 660 662 1810\n3370;67 -10 77 -61 59 -65 35 -64 75 -78 -62 -56;259 287 261 974 812 833 3217 899 992 1934 251 253 1440\n3371;60 59 -51 -81 69 -72 -53 -52 -62;773 1902\n3372;-14 -60 59 -65 40 35 -79 44 41 75 8 -78 -50 -62 -56 84;3343 843 753 3320 982 812 3351 833 745 2090 3366 668 670 259 261 1818 287 728 3370 2630 309 307 1308 253 3368 1440 2785\n3373;40 35 36 -79 37 75 -72 66 -62 -56 84;982 896 608 584 742 812 729 3327 974 3351 744 3265 833 745 2735 1729 52 3369 3371 3372 3165 3143 3367 3368 660 662 1810\n3374;70 -47 36 37 -81 69 -72;608 612 614 1778\n3375;-59 -40 36 37 -56 30 -1;3167 458 3251 3258 3074 3326 3327 3351 584 3361 3320 3294 3365 982 742 812 729 974 896 3344 833 857 2356 3322 2264 3339 100 3143 3374 957 955 2036\n3376;-10 -83 -60 -61 -64;259 261 251 253 287 1440\n3377;-40 36 37 -56 30 -1;3167 458 3251 3258 3074 3326 3327 3351 584 3361 3320 3294 3365 896 608 742 812 729 974 3344 833 745 744 3375 3343 3371 3323 3376 2264 100 3143 3374 957 955 2036\n3378;36 37 -56 30 -1;3326 3251 3258 3074 3327 3351 584 3361 3365 896 608 3344 3377 3373 2183 68 70 60 62 128 1161\n3379;-5 -40 37 -56 30 -1;3378 3251 3258 3074 3326 3327 3351 584 3361 3320 3365 982 845 843 974 896 812 744 3344 3265 833 100 68 3073 2117 2264 3280 1934 3339 1942 3376\n3380;-59 35 37 -56 30 -1;3326 584 3378 570 3379 104 72 572 3365 3251 3258 3074 3327 3351 3361 982 974 896 812 744 3344 3265 742 2356 3280 2264 3366 1137\n3381;35 37 -56 30 -1;3378 3251 3258 3074 3326 3327 3351 584 3361 3320 3294 3365 896 608 742 812 729 974 744 3344 3265 833 745 572 570 3379 72 104 3380 3343 3371 2173 3323 3376 3276 2264 3366 1137\n3382;-70 -60 31 -36 33 -51 -53 29;611 613 1612\n3383;83 71 -81 69 -82 70 84 -72 -73;2003 958\n3384;83 70 -73 -82 -81 69 -72 84;956 3383\n3385;-83 -77 -64 -58 -55 -57 -61 -76 -60;1952 989\n3386;40 37 -56 30 -1;3251 3258 3074 3326 3327 3351 3381 2183 3355 3378 584 3361 3320 3294 3365 982 843 742 812 729 974 896 3344 833 745 3167 490 575 2085 821 873 3382 3384 987 3385\n3387;60 -51 -81 69 -72 -53 -52 -62;859 773 1902\n3388;37 -56 30 -1;3251 3258 3074 3326 744 833 742 745 3344 3365 896 3327 974 812 729 3387 3351 3167 584 3361 3320 3294 3378 3381 3386 531 3322 1572 2085\n3389;-59 -40 -56 30 -1;3326 3365 896 3251 3258 3074 3327 3344 3388 629 744 3167 833 742 745 627 1628 3294 3320 926 946 978 924 974 812 729 3387 877 604 580 523 1572 1977 869 867 1967\n3390;-41 -56 30 -1;3344 3388 629 3258 3326 744 3251 3074 3167 833 742 745 627 1628 35 3365 896 604 3327 974 652 3389 2487 19 3296\n3391;-56 30 -1;3251 3167 3258 3074 833 3326 742 744 745 3327 3344 3365 812 896 974 729 3388 629 627 604 1628 35 3294 3320 3390 656 3337 3319 3389 91 1603 3296\n3392;-75 -65 -66 -69 56 30 84;502 2363 917 937 915 969 2380 1976 3301\n3393;60 -47 44 -81 59 31 -62 32;534 532 1698\n3394;53 -47 -72 37 52 -62 32 29;478 476 1626\n3395;-66 -69 30 -1;3251 3391 500 3074 502 2363 2279 3167 741 743 925 2152 923 581 583 917 915 763 937 3321 460 3168 3392 2214 974 3185 3136 2735 2254 3150 222 220 1061 3143 3394 803 805 197 195 203 205 365 1368\n3396;4 7 5 48 82 44 23 46;3357 160\n3397;-9 -67 -50 51 44 -75 -78 -1;747 749 3251 3301 175 227 229 3086 307 3085 1312 710 708 3189 140 124 126 3396\n3398;82 46 5 48 4 44 23;3396 156\n3399;82 4 5 44;128 710 708 3398\n3400;-69 30 -1;3391 502 2363 2279 3251 3167 3395 896 889 811 969 2380 651 2416 492 607 3301 3168 2637 939 1972 749 747 818 3397 171 3362 3189 3399 3085 949 2408 3314 851 755 2630\n3401;51 69 32 29;764 766 2033\n3402;-8 19 -9 -50 65 55 -51;175 181 179 1295\n3403;52 8 -5 37 32 -1;68 3167 190 188 1029\n3404;-52 57 -72 -50 66 -62 -78 56;749 785 1878\n3406;82 36 44 69;604 950 710 708 948 636 1785\n3407;-57 -9 -80;227 229 851 853 413 411 235 1416\n3408;-9 -75 30 -1;3391 502 2363 3251 2380 3301 3400 651 811 2458 3406 3085 2279 2335 604 2637 3167 895 891 492 3263 500 3401 3074 3402 3407 3144 3404 3143 3403\n3409;-75 30 -1;3400 3251 3391 500 3074 502 2363 2279 3167 811 895 891 2380 651 2458 492 3301 604 3263 2637 3406 3085 3408 3362 72 3143 128 3144 851 853 3364 2183 60 62 1161\n3410;-66 30 -1;3391 502 3409 656 816 2214 3167 500 3400 3401 2363 2279 3251 741 925 923 581 917 915 3318 3321 773 771 953 803 805 817 3317 781 1920 3294 2254 2173 3323 2735\n3411;50 37 66 56 30 29;500 502 456 738 1577\n3412;-76 -9 -55;213 211 819 821 381 379 227 1384\n3413;-60 -83 -10;877 875 3376\n3414;-9 31 37 30 -1;3167 3391 3410 3411 3251 2637 502 3409 656 2363 974 816 2214 500 3400 3401 3074 2279 175 211 213 17 183 3412 2085 3339 1296 2546 530 3413 1698 3143 3403 785 3387\n3415;-5 9 30 -1;3391 220 222 500 502 100 1061\n3416;36 40 65 5 23 9 37 66 75 69 41 30;72 656 1729 2183 60 62 1161\n3417;67 80 -78 66 -79 -73 84 -72 74;1995 932\n3418;61 68 -73 65 66 -55 75 -51 69 -79;982 829 781 1978\n3419;68 -70 64 -73 -53 -76 65 66 -55 75 -51 69 -79;821 877 805 819 853 982 3418 777 825 1951 1919 1978\n3420;64 -73 65 -50 -72 66 -55 75 -51 69 -78 -79 84;974 2085 819 745 821 982 853 805 877 3384 3417 3419 757 2554\n3421;-36 65 31 37 30 -1;3167 3391 3410 3411 3409 2214 502 2363 974 3251 2637 3400 2085 819 745 821 3414 2279 982 500 3401 572 2183 3355 3420 849 3294 873 3382 3384 987 3385\n3422;65 31 37 30 -1;3414 3415 3409 3391 222 376 3410 3400 502 3421 576 3416\n3423;40 76 -47 75 -78 41;656 974 660 662 1810\n3424;35 31 37 30 -1;3167 3391 3410 3411 500 3251 3074 3414 3415 3143 3144 745 3409 816 502 2363 974 656 3393 3422 72 222 171 2637 2214 3400 3401 2279 3367 3368 3339 3413 877 875 3366 801 3423 2264 1137 3276 3374 957 955 1920\n3425;31 37 30 -1;3167 3391 3410 3411 3409 2214 500 3400 3401 3422 3424 571 573 1572\n3426;-52 60 -72 -81 -51 69 -62;785 3387\n3427;-9 37 30 -1;3425 490 19 95 3167 458 63 3391 500 3400 3401 2173 781 23 3410 3411 3251 2637 502 2363 3409 974 2214 3074 2279 175 16 3412 2085 3339 1296 3413 955 3426 3403 3143 3144 3394 3407 1863 934 3217 3417 1136 3355\n3428;-76 -40 -31 -55 -1;821 659 531 3335\n3429;37 30 -1;3410 3391 502 2363 3409 974 2214 3167 500 3400 3401 3251 3074 2279 2637 3411 3425 490 2173 19 23 829 781 3427 3415 3143 3144 745 3428 2085 3339 3413 955 2271 1863 934 3217 3417 2183 3355\n3430;30 -1;3391 500 3429 472 2113 738\n3431;-57 -1;3430 509 2660\n3432;-69 37 -1;3430 3167 466 499 3251 450 579 3327 3074 452 2637 3431 3404 584 3075 573 749 896 937 969 1972 862 3301 3303\n3433;31 -75 37 -1;3251 3167 3430 450 579 3327 466 499 3074 584 3075 573 2637 3432 942 2085 452 3431 3404 768 608 3401 493 749 2385 13 11 3162 979 981 2335 3085 3402 3403 3143 3393 3394 1862 3374 3033 3355 3384 877 875 1948\n3434;-75 37 -1;3430 3167 466 499 3251 3074 450 579 3327 584 3075 3433 19 3068 3062 371\n3436;-83 -19 -76;379 381 987 989 437 435 387 1552\n3437;73 52 37 29;466 638 636 796 798 554 1633\n3438;-8 37 -1;3167 3430 466 499 3251 450 579 3327 3074 452 2637 3431 3404 3437 584 3075 3434 3313 573 3432 942 2085 3401 493 749 13 2253 3402 3436 960 3384 3248 773 1862\n3439;-60 37 -1;3167 466 3251 3074 3430 499 450 579 3327 452 2637 3431 3404 3438 3403 3143 3394 3437 584 3075 3434 3313 573 3432 942 2085 3401 493 749 2385 1862 3384 987 989 877 875 1948\n3440;37 -1;3431 3167 3430 452 450 3251 466 579 584 2637 499 3074 3327 3075 573 3404 3432 3401 608 942 768 2085 3434 3313 3437 3438 3403 3143 3439 773 3393 3384 19 3436 3068\n3441;-56 -32 -1;27 3430 13 11 501 3236\n3442;-32 -69 -1;3440 607 3430 3167 470 767 2573 489 654 450 573 491 452 3251 2168 3255 797 888 869 789 861 968 1008 3248 1925 486 484 3441 741 1854 462 772 3350 2005\n3443;-69 -1;3167 3440 470 3431 3430 452 450 3251 607 767 2573 489 491 573 654 3442 499 497 3074 741 1854 3269 2839 785 857 3404 772 969 1932 966 964 3177 1004 2005 780 782 620 622 484 1617\n3444;81 71 -1;3443 3251 1006 2673\n3445;-75 -32 -1;3255 3443 3167 3440 470 2168 797 946 3444 861 524 19 29 244 3251 3430 452 3441 741 3327 13 11 811 969 3073 1055 371 373 381 379 397 1536\n3446;-55 -40 -30 -1 -9;2517 213\n3447;-55 -1;3430 13 493 3446\n3448;-32 -1;3447 3443 3167 3440 470 3430 452 2168 3255 3441 797 741 946 3444 861 524 3445 2147 2056\n3449;59 31 -1;3448 3167 3440 470 3443 764 604 528 1603\n3450;-59 -1;3443 3251 3430 3448 499 497 3269 3074 3167 3440 470 452 3431 3447 733 890 3404 964 946 3444 2056 969 857 1932\n3451;-4 -1 -75 -31 40 -78 32 -30;3062 3068 371\n3452;-1;3167 3251 3430 452 3440 470 3443 3447 3448 733 499 497 3074 890 2056 3269 3075 3450 3449 19 3451\n3453;-66 50 -75 -59 -56 -69 52 -55;2641 734\n3454;37 -75 -69 30 -32;3452 500 815 498 2746 466 471 584 451 3453\n3455;72 51 78 31 50 -44 -75 -69 -56 30;3452 2746 734 742 456 12 3176 2939 2973 3177 2571 2580\n3456;-29 78 31 50 -75 -69 30 -32;3452 2746 500 815 742 3453 3454 498 655 459 3455 789 629 627 787 547 1632\n3457;29 35 30 9 50 3;3452 2314 4\n3458;-78 -29 -52 -66 -37 30 -32;500 498 837 917 677 547 785 627 1632\n3459;58 30;3452 14 12 2552 238 114\n3460;60 83 80 76 30;3452 986 2811 3459 2746 876 878 1949\n3461;83 62 80 -84 76 -31 81 -75 30 -32;3452 490 498 655 500 815 12 2580 371 373 3460 531 533 1703 2566 123 1212\n3462;70 -57 72 50 -69 30;3452 456 2248 2746 734 2699 2900 2936\n3463;72 50 -75 -69 30 -32;3452 12 14 456 3457 3454 500 742 2746 815 3453 3458 3456 973 3459 758 2947 927 2248 734 3176 2610 3170 2811 3462 3177 3460 3461 531 549 885 883 725 723 563 1728\n3464;50 -75 -69 30 -32;3452 3454 500 815 14 12 2746 456 742 3457 3453 3463 789 629 627 787 547 1632\n3465;70 74 78 81 79 65 14;294 292 898 954 332 334 2532 310 342 366 1457 2582 998 3050\n3466;-84 -62 -32;547 549 885 883 725 723 563 1728\n3467;72 82 79 -66 65 -52 -51 -59 -69 14 -32;292 941 917 3021 962 3465 3177 902 3172 3466 998 2005 2662 2532 1997 340 2654\n3468;77 65 14;292 910 908 2654 340\n3469;-66 72 65 -52 -51 -50 -59 -69 14 -32;3021 962 949 2995 3467\n3470;72 -75 -69 30 -32;3452 500 3464 2794 737 2746 729 815 498 2699 3469 300 2171 3340 2422\n3471;-75 -69 30 -32;3452 500 2699 14 2746 815 3464 451 729 171 737 2794 2143 292 294 3468 3470 3211 789 937 3298 3307 902 2750 3310 300 302 1450\n3472;72 50 -69 30 -32;3452 12 14 456 3457 3459 758 2248 3471 2735 894 896 500 498 2699 2746 941 3176 917 2610 2426 2678 3466 2571 982 3100 2811 2310 2316 3462 2466 2521 2598 3177 3172 3460 3007 531 533 189 187 1703 632 2566 2613 1028\n3473;37 -44 -59 -31 52 -29 -69 -32;763 603 1606\n3474;-47 -37 -84 -72;963 635 627 965 725 723 1808\n3475;-37 -84 -72;3474 629\n3476;-84 78 52 50 -69 30 -32;3452 3472 12 14 456 3457 3471 2735 500 498 2746 2678 1003 982 2426 3100 2571 2811 2310 2466 2521 3473 3475\n3477;-59 -31 -81 -32;527 861 859 699 701 547 1704\n3478;62 -57 84 78 -58 -56;996 998 884 886 1957\n3479;82 59 77 79 75 -58 -56 -55;870 868 1941\n3480;74 -82 -81 84 -72 -69;947 949 937 957 2007\n3481;-38 -6 -74 -39 -2;2731 83\n3482;-44 -2 37 -74 -82 -81 -70 -69;603 947 949 699 709 707 2590 1788 75 3481\n3483;38 37 -62 52 -72 -29 -32;547 549 479 1630\n3484;37 -74 -62 -20 52 -72 -29 35 -66 30 -32;3452 498 2699 12 3279 3483 75 643 3481\n3485;78 52 50 -69 30 -32;3452 3472 12 14 456 3457 3471 2735 894 896 3459 500 2699 2746 970 3476 998 996 3278 2811 986 3094 372 2571 3477 3478 3479 949 3480 3484 607 2949 2510 2581\n3486;-82 -59 -53 -33 -81 84 52 -72 -29 -69 -32;763 770 477 949 947 869 867 3480 3314 555 1908 643 645 1648\n3487;-59 52 50 -69 30 -32;3452 500 3485 835 456 2248 3471 896 3472 837 1876 547 974 498 2422 12 14 3457 2735 2746 3477 2571 374 372 3486 982 980 428 430 404 1537\n3488;-82 -60 -53 -33 -81 84 -72 -29 -69;477 3480 3314 803 643 645 563 1648\n3489;52 50 -69 30 -32;3452 3472 12 14 456 3457 2248 3471 896 3459 500 498 2746 763 3485 835 837 2422 974 547 1876 770 3487 3488 982 980 870 868 1941\n3490;50 -69 30 -32;3452 14 12 456 3457 3472 3489 469 789 787 629 627 547 1632\n3491;72 -69 30 -32;3452 3490 451 14 171 2143 3471 896 2995 500 737 2746 729 2699 941 917 3021 3094 3466 3100 2811 2532 1879\n3492;-69 30 -32;3452 500 14 2746 3471 896 3490 451 729 171 737 2995 765 2143 3491 937 913 3211 789 773 749 1880 3094 1904\n3493;72 -68 -67 -65 -66 69 -41;895 917 2441 2610 2619\n3494;37 52 78 50 30 -32;3452 500 3459 498 3492 742 2746 734 456 2248 758 3493 942 2619 998 2811 3478 547 549 895 970 986 3278 996 12 14 3457 3272 457 3477 2252 2699 601 3279 3484 2243 2 59 2612 179 3317 1989 2546 3413 1702\n3495;-71 -46 -34 -51 -36 -29;457 779 781 2235\n3496;-8 4 2 -51 -36 -29;3452 457 181 179 1020\n3497;8 52 -20 50 -56 14 9;742 190 188 1298\n3498;53 52 78 50 30 -32;3452 14 2699 500 498 3492 742 2746 734 456 2248 3459 758 3493 942 2619 3278 3497 3494 998 2811 3478 547 549 895 996 12 3457 3272 457 3477 970 986 3479 2252 769 2612 3460 968 2949 3496 2520 2546 1702\n3499;83 70 -65 -67 77 76 71 80 -68;1989 958\n3500;52 78 50 30 -32;3452 500 3459 498 3492 742 2746 734 456 2248 758 3493 942 2619 998 2811 3478 549 895 996 12 14 3457 3272 457 3477 970 986 3479 3278 2252 2699 3494 627 3497 2253 3498 3317 197 2607 3496 2520 1782 2546 3499\n3501;78 50 30 -32;3452 498 3492 500 742 2746 734 456 2248 3459 758 3493 942 2619 12 14 3457 998 2811 3478 549 547 3500 469 787 627 1632\n3502;50 30 -32;3452 3492 3459 500 498 14 12 2746 456 742 734 2248 758 3457 895 3272 457 3493 942 3477 2252 3501 837 3318 547 773 771 613 611 1616\n3503;-84 78 69 14;2171 895 2678 1003 2695\n3504;78 30 -32;3452 3492 3502 451 466 604 500 2699 12 2746 2171 890 895 2995 2255 575 3503 3094 3278 3477 372 2571\n3505;-75 -78 69 -56 14 -55;837 835 815 893 969 857 292 1936 2684\n3506;31 -78 -36 -50 69 -56 -41 30;3452 12 2746 2699 3505 2735 2422 837 729 451 2685 2571 324 326 372 3340 3310 582 1449 1572\n3507;65 66 75 69 14;300 328 302 292 294 1449\n3508;73 79 16 22 14 27 20 66 68;1481 356\n3509;79 66 14;302 300 926 924 406 404 3508\n3510;30 -32;3452 2746 14 2699 498 500 3492 3502 451 729 171 737 466 2143 604 3504 835 837 2422 547 3505 974 3506 3477 2255 300 3340 3387 533 3507 3509 2485 3320 3343 565 541 1720 3339 901 899 1864\n3511;37 52 -56 50 -32;742 3510 501 452 577 1582\n3512;-60 52 72 62 51 -59 81 -69;788 776 1899\n3513;60 31;3452 534 532 2944\n3514;57 -61 -77 80 83 -60 55;822 854 852 1947\n3515;-67 47 -8 -14 83 -60 15 19 10 72 -84 55 -66 -56 78 -32;3452 301 299 3466 3510 501 3086 307 309 1479 193 330 445 38 433 390 262 3514 509 1679\n3516;-14 31 72 -84 55 -56 -75 50 78 -32;3452 730 3513 774 3177 822 22 184 20 3510 489 96 742 501 176 174 3046 3011 2566 3515 748 750 1858\n3518;-80 -67 73 -84 79 72 78 -66;3170 931\n3519;61 31;3452 22 20 540 542 262 260 44 1097\n3520;35 -61 65 14 73 -37 -70 -60 15 36 4 40 72 -84 55 -66 -56 78 -32;3468 3177 2757 822 96 3466 3510 501 2479 3191 3518 3514 509 507 1679 2566 99 67 1129\n3521;67 65 -60 55 50;822 730 774 748 750 1858\n3522;31 72 -84 55 -56 -75 50 78 -69 -32;3452 3466 730 815 742 3510 501 2479 973 452 489 20 22 457 96 184 3513 774 822 3512 3177 469 2947 3516 2753 3468 3519 3520 53 3521 587 3518 589 473 3514 1679 2566 3011 3009 1289\n3523;36 -14 -35 -20 -5 -10 65 -31 51 55 -66 -41 -29 -30;3452 577 71 180 576 3023 2834 64 1144 1019\n3524;-36 47 -69 -70 81 -44 -37;2569 611\n3525;-70 67 60 65 -31 72 -84 55 -44 -56 81 50 -69 -32;3452 818 730 742 3510 501 452 3177 3012 878 180 212 2281 3011 221 2283 2566 577 3524 576 3023 3523 96 64 1293\n3526;67 60 65 -31 72 -84 55 -44 -56 81 50 78 -69 -32;730 770 818 3510 501 2479 3525 1857 3050 876 878 958 956 778 1913\n3527;35 65 -31 55 50 -30;730 452 572 574 1573\n3528;60 65 -31 72 -84 55 -44 -56 81 50 78 -69 -32;3452 3510 501 3527 577 742 3526 898 3177 3012 212 3011 2566 589 2551\n3529;65 -31 72 -84 55 -44 -59 -56 81 50 78 -69 -32;3452 3466 730 742 3510 501 452 3527 577 3528 531 533 3512 3521 1703 3066 2566 3016 3011 3009 292 294 212 1289\n3530;35 67 53 60 76 -65 72 -56 -75 -29 -69;3046 3217 2903 990 2798 3005 806\n3531;-35 -65 -66 -41 -75 -69;655 577 571 573 1736\n3532;83 76 55;820 822 988 876 990 878 828 1945\n3533;72 -84 55 -56 -75 50 78 -69 -32;730 3510 501 655 815 742 973 452 3522 3529 3176 822 820 770 3531 3530 3532 3005 3177 933 2906 2563 2808 2908\n3534;-84 55 -32 -56 -75 50 78 -69;3533 3211 3475 3511\n3535;72 77 -76 84 -66 79 50 78 -69;998 966 964 3176 2697 1997 910 2650\n3536;65 77 50;910 908 2650\n3537;60 35 14 -72 83 80 55 -56 81 50 -32;730 3510 864 818 3012 789 2563 180 3511 3128 2908 627 347 2607\n3538;57 -60 35 14 -72 -33 -31 80 -44 -59 -56 81 50 -32;533 3510 746 833 2563 787 1703 172 2908 3511 3128 625 347 2607\n3539;37 -31 51 -44 -59 -29 -69 -32;471 603 1606\n3540;-2 -37 -38 -72;77 2607\n3541;19 9 77 55;828 236 238 212 830 390 1385\n3542;9 55 77;3541 214\n3543;55 -56 -75 50 78 -69 -32;3452 3510 501 655 815 742 2479 973 452 730 3534 998 1006 3532 2750 830 880 3519 2281 3535 920 3536 3046 3531 3537 3538 2734 3539 3540 2908 3542\n3544;-56 -75 50 78 -69 -32;3510 501 815 655 3543 493 491 1656\n3545;31 56 -75 78 -32;811 838 836 973 524 3513 2446\n3546;-2 -14 -35 -66;301 299 581 579 49 65 1144\n3547;-14 83 60 -35 65 72 -84 -31 51 53 55 -66 81 -29 -69 -30;876 778 878 3012 579 607 581 301 3546 3016 2566 3523 3524 3020 956 1913\n3548;83 60 65 72 -84 -31 51 53 55 -66 -9 81 50 -69 -30;3527 172 452 3012 3547 292 294 1293\n3549;60 65 72 -84 -31 55 56 81 50 78 -69 -30;738 763 836 746 2151 2162 3548 3005 3177 962 898 2837 1857\n3550;-60 55 56 81 78;838 858 2456\n3551;65 -84 -31 55 56 81 50 78 -69 -30;3550 2151 3527 3549 579 3475\n3552;72 -65 -84 53 -66 56 -75 -29 78 -69 -32;3452 3046 811 3510 3176 3532 3005 3177 962 806 925 2281 2801 2134 3531\n3553;-10 4 -44 -41 40 16 37 14 -31 55 -66 -9 -30;3452 579 2908 2743 2834 103 1142\n3554;-41 40 16 37 14 60 -31 51 55 -66 -9 62 81 -75 -29 -69 -32;3510 579 2908 655 3539 3121 3553 244 246 252 270 2393\n3555;-84 -75 50 78 -69 -32;3452 973 3544 811 3550 3545 738 763 836 746 2151 2162 838 3510 452 2678 3551 3046 3552 3475 2298 603 579 2954 3554 2134 2879 2281 870 868 880 1962\n3556;-75 50 -32 78 -69;3544 836 838 3555 998 996 884 886 852 1953\n3557;35 -84 -56 75 50 78 -69 -30;3452 501 652 812 2509 605 2510 1003 2426 603 3475 2479 3100 452 2829 2808 970 894 896 3217 2908 54 2629 2563 3007 611 2316 189 2618\n3558;-84 -56 50 78 -69 -32;3452 3510 3556 501 652 812 2509 605 2510 452 603 2829 2808 2479 894 896 1003 3100 3475 2426 3557 3008 2697 589 2551 2566 3016 3011 2563 3007 2316 3009\n3559;-56 50 78 -69 -32;3556 3510 501 2479 812 652 2509 603 605 3558 3094 941 939 701 699 627 1784\n3560;84 56 78;838 836 998 996 884 886 852 1953\n3561;50 78 -69 -32;3452 3510 3556 896 894 3559 2162 816 3560 2678 982 980 870 868 1003 844 3100 2516 1937 3184 2281 2509 2719 2134 2808 603 605 123 2908 3475 2566 3008 2697 589 2551\n3562;51 29;3452 462 3025\n3563;31 70 74 29 -84 81 55 79 78;3452 954 3562 3513 822 3050 2685 332 334 340 342 366 1513\n3564;60 70 -51 -53 -54 74 -84 81 55 79 -50 78;954 733 898 818 1861 3050 876 878 1917\n3565;-66 -84 55 -56 78 -69 -32;3452 3561 737 3211 3466 3510 501 2479 812 981 973 733 455 577 607 767 1584 3188 3026 4 2709 2143 3562 3172 3467 3016 2566 3563 3564 531 533 1703\n3566;31 74 70 -84 81 55 79 78;3513 3563 774 459\n3567;-40 -23 -5 -20 -3 -75 -44 -41;93 91 1216\n3568;51 -84 55 -56 78 -69 -32;3452 3561 737 3211 3510 501 2479 812 3565 3349 2873 916 733 973 2436 455 577 607 3562 780 772 774 782 808 745 2831 1913 2281 2830 2131 189 3050 2905 221 3011 327 2808 2268 3567 660 662 1741\n3569;-84 55 -56 78 -69 -32;3452 812 973 3561 733 3510 455 501 577 607 737 767 2479 3466 3211 3565 2171 2436 3349 2873 3566 3568 2812 463 2829 2709 3248 3564 531 533 822 1703 3050 2566 3011 212 214 1291 332 334 340 342 366 1513\n3570;55 -56 78 -69 -32;3452 3510 3561 455 501 577 737 733 812 973 3569 3327 1006 1584 3532 2709 3562 2750 830 828 910 908 1869\n3572;42 -38 74 80 29 -30;3452 591 2708\n3573;-67 72 62 -66 -53 -56 -50 78;737 749 1879\n3574;-56 78 -69 -32;3452 3510 3561 455 501 2479 737 577 767 607 3570 493 2509 491 729 2808 2829 1656 3477 2812 2709 2143 896 894 3094 3466 3100 3211 3008 2268 3572 505 3573 2532 2710 3016 1679 2566\n3575;37 53 60 -29 -31 81 72 -75 -84 62 66 56 -32;3452 2678 3510 471 584 2295 651 2879 2281 870 868 878 1962\n3576;-41 -44 -31 56 -50 78 -69 -30;3452 741 889 896 973 916 2365 2416 772 2831 2131 811 3550 918 3560 836 101 99 2135 375 844 924 3349 2516 3567 2714 2873 782 2281 1913 3050 660 662 1661\n3577;78 -69 -32;3452 3510 3561 3574 741 838 3560 896 889 2416 918 916 2678 973 811 3545 3562 2365 3550 772 3575 607 3576 2134 651 2879 2281 870 868 878 1962\n3578;-56 -78 -30;835 2713\n3579;-2 -37 -35 66 20 41;53 51 67 69 1143\n3580;72 -8 36 60 -31 -35 53 66 20 41 -84 -75 51 -29 56 -32;3452 2678 1003 3466 3575 3579 62 60 1019 2864 3012 3177\n3581;-84 -75 55 50 -69 -32;3452 730 3510 3577 3578 738 452 2678 2422 997 995 3039 3466 1003 651 2827 3140 371 786 889 1850 2121 524 860 2394 2839 172 3580 3475 2298 3247 323 2376 2041 58 2383 3399\n3582;72 81 84 -75 55 50 56 -78 -69;1006 1004 730 738 917 966 788 790 889 1850 806 2738\n3583;62 -61 -60 -59 81 84;1006 1004 884 886 1965\n3584;79 -61 -59 -77 82 -75 55 56;846 844 1939\n3585;-39 -38 -2 -74;3481 75\n3587;37 65 -66 81 -75 55 50 -69 -32;3452 3536 3577 915 3510 3578 3581 3582 3307 1004 3301 738 452 603 579 3527 524 20 3513 3519 64 3583 3584 923 925 3321 3483 643 3585 68 70 1162\n3588;65 -66 81 -75 55 50 -69 -32;3577 915 3510 3578 3581 3582 3587 627 2663 3540 572 574 2908 62 60 54 52 214 1129\n3589;31 37 -66 81 -75 55 50 -69 -32;3452 603 3588 3577 915 3510 3578 3581 3582 3307 3301 969 738 452 524 20 3513 3519 64 830 3583 2733 3483 643 3585 68 70 1162\n3590;59 62 81 83 84 82;2738 886\n3591;59 81 84;1006 1004 862 3590\n3592;37 -66 81 -75 55 50 -69 -32;3581 3591 3301 3510 3577 3578 738 452 3589 3473\n3593;9 -59 -23 -75 55 56;222 220 212 214 1370\n3594;-66 81 -75 55 50 -69 -32;3510 3577 3578 3581 3307 3591 3593 3582 915 3592 627 2663 3540 2908\n3595;81 -75 55 50 -69 -32;3581 730 3510 3577 3578 738 3591 3594 889 1850\n3596;37 -66 -75 55 50 -69 -32;3577 3595 939 941 915 969 1976 3536 3581 730 3510 3578 738 452 603 579 3527 522 524 3513 3519 701 699 861 3134 545 1780 3488 3584 923 925 3321 645 643 803 805 561 1648\n3597;-66 -75 55 50 -69 -32;3595 941 939 3136 3577 969 915 1976 296 3596 627 2663 3540 572 574 54 52 58 1129\n3601;-8 23 82 36 37 2 59 15 51 52 -29 -32;3452 430 428 868 870 70 68 58 524 1027 1019 276 1425\n3602;8 65 15 55 50;296 730 174 172 180 1289\n3603;37 -8 -35 66 -81 84 -75 51 50 -69 -32;3452 3577 969 939 941 889 1972 3066 589 587 3510 3578 2391 3136 738 452 603 68 70 3355 926 1027 248 3601 3085 2408 3480 693 691 595 1776\n3604;82 10 59;246 244 870 868 428 430 276 1425\n3605;-75 55 50 -69 -32;3452 730 3510 452 3577 3578 969 3581 3595 941 939 3136 3597 889 2391 1972 524 3527 587 589 3066 631 615 58 3602 3603 607 1784 1019 3604 981 3085 949 2408 3480 693 691 635 1776\n3606;-84 -66 -78;995 3140\n3607;82 75 55 56;814 982 980 870 868 844 1937\n3608;42 -76 44 75 55 -78 -32;814 524 3510 3578 675 659 1653\n3609;-76 38 44 36 37 -70 -65 -66 75 55 -78 -32;579 814 524 915 917 3510 3608 679 663 1740 1756 3045\n3614;11 62 84;886 884 270 268 276 278 446 1441\n3615;42 -4 -11 76 -33 60 57 -2 35 36 15 -31 -65 55 -78 -32;3452 18 212 3532 2546 291 3510 3578 675 1661 95 1134 100 102 1059\n3616;-4 -11 76 -33 60 57 38 -2 36 37 15 -31 -65 -66 55 -78 -32;3452 579 291 915 917 3510 3578 18 212 3615 679 660 1756 95 1134 100 102 1059\n3617;38 44 -2 36 37 15 -70 -65 -66 75 55 50 -78 -32;3452 3606 814 524 917 974 3510 3578 738 452 3483 834 886 863 2281 3609 3614 3616 244 124 126 1083\n3618;-38 -2 -74;3585 643\n3619;-2 37 55 50 -69 -32;603 3577 3605 896 917 3606 974 3510 3578 3607 3480 939 3136 894 3482 3617 3618\n3620;37 55 50 -69 -32;3605 894 3577 896 917 974 939 3136 291 814 3510 3578 603 579 3619 2908 2581 222 220 212 374 1369\n3621;55 50 -69 -32;3510 3577 3578 3605 896 894 974 814 917 915 939 3136 291 3607 949 3620 637 2949 607 2663 2442 2908 2581 222 220 212 374 1369\n3622;-55 -78 -69 -30;3578 811 493 2509 896 974 603 605 917 939 629 627 699 1784\n3623;-70 -60 81 72 52 51 -69 53 62;1899 858\n3624;72 37 81 -69 -32;3452 471 3510 3577 3578 3622 3621 733 741 896 2416 3562 788 790 2295 2281 806 3005 958 878 3623\n3625;-2 -38 -62 -71 -77 83 -70 68 41 -69 -32;547 549 3577 3510 3578 3622 3621 741 896 969 733 455 2646 51 3618 1987 2827 2832 1678\n3626;37 81 -69 -32;3452 3510 3577 3578 3622 3621 733 741 896 2416 3562 471 584 603 2029 3624 937 3247 3301 1006 3307 3591 3473 20 3513 3519 64 830 782 3583 3483 3625 68 70 1162\n3627;-84 -2 -37 66 -35 -78;2422 3039 3579\n3628;-41 -5 -3 -78;675 677 107 2665 149\n3629;-2 72 81 -69 -32;3626 3510 3577 3578 3622 3621 733 741 896 2416 3562 455 2808 51 67 576 3627 3628 3591 2879 1583 3513 790 3512\n3630;-84 -59 72 81 -69 -32;3626 607 3510 3577 3578 3622 3621 733 741 896 2416 3562 455 2422 3466 651 1583 1654 3512 3513\n3631;4 36 71 15 2;3199 342\n3632;36 84 2 72 81 -69;964 966 1006 1004 2864 60 62 2005 3631\n3633;-3 -36 65 66 -35 -78 -69;896 969 3073 2839 99 3628\n3634;71 8 51;180 182 780 782 204 206 342 1337\n3635;84 2 72 81 -50 -78 -69 -30;3578 3622 733 741 896 2416 455 1004 1006 966 964 3632 3633 2131 180 3012 3634 774 2005\n3636;72 81 -69 -32;3626 3510 3577 3578 3622 3621 733 741 896 2416 3562 455 3629 3635 2422 3039 3466 3630 651 1583 524 860 2839 788 2128 3580\n3637;52 8 10 15 -59 -23 51 -69;190 188 1322\n3638;-52 -62 -72 -37 -29 -32;629 545 627 787 1632\n3639;42 41 -72 -37 66 -35 -78;627 629 591 1758\n3640;31 74 36 81 -69 -32;3452 3510 3577 3578 3622 3621 741 896 3636 3626 627 3540 62 60 3631 3349 733 910 629 545 3475 3591 3307 1006 937 2416 3562 969 455 22 3513 3519 3583 3638 2029 3637 2131 2135 3639 2832 3514 1987 745 1592\n3641;-52 -72 -37 -29 -32;629 545 627 787 789 1632\n3642;31 36 81 -69 -32;3452 3510 3577 3578 3622 3621 741 896 3636 3626 627 3540 62 60 3631 3349 733 2416 3562 3641 2029 629 545 3475 3591 3307 22 3513 3519 3640 3637 3583 929 934 2131 2827 2832 2135 1678\n3643;36 81 -69 -32;3452 3510 3577 3578 3622 3621 733 741 896 2416 3562 3626 3636 3641 627 3540 3475 3591 3307 607 576 60 62 3631 3349 3642 1654 2135 2131 2834 3637\n3644;81 -69 -32;3510 3577 3578 3622 3621 733 741 896 2416 3562 455 3626 3636 3475 3307 3591 3641 3643 3633 2131 182 180 3637\n3645;-69 -32;3510 3577 3578 3622 3621 455 741 733 896 2416 969 3562 3644 941 939 1972 749 2825\n3646;79 -66 50 81 69;890 895 942 917 2441 940 3094 2706 3100 958 2697\n3647;-66 50 81 -32;3645 942 3510 895 917 2455 2849 3646 996 984 2678\n3648;50 81 -32;3645 942 3647 742 740 2151 768 790 974 860 813 2334 730\n3649;-66 81 -32;3452 3645 3228 942 3510 3648 455 3020 741 890 895 2995 917 3188 739 2441 581 579 3094 2 1584 3466 3503 3100 3016 2709 2143 2708 2566 2710 505 1679\n3650;-2 -31 55 65 -75 -51 -37 -41 -50 -36 -30;3452 655 455 4 59 51 67 1575 125 101 3567\n3651;-3 55 -75 -56 81 -32;3452 3510 3578 501 2479 3649 3327 3645 940 3228 942 3648 455 3020 3566 655 815 893 3466 737 764 99 101 127 2566 3567 1575 2709 6 2143 3564 531 533 1703\n3652;53 8 74;806 804 196 198 204 206 286 1361\n3653;9 8 55 65 -14 -51 -50 -15;212 214 1291\n3654;-29 47 -53 -38 62 -37 -52 72 -32;473 1631\n3655;55 -75 -56 81 -32;3452 3510 501 655 815 3645 893 3649 3578 3327 3466 2171 3648 737 764 2479 584 3228 942 455 3020 940 2684 3566 3650 2268 3651 2131 3652 3653 3011 2566 3654 2709 3564 531 533 1703\n3656;-75 -56 81 -32;3510 501 815 655 3655 493 491 1656\n3657;-56 81 -32;3452 3645 942 3649 914 3228 3510 3648 455 3020 940 2684 501 737 3578 2479 764 3327 3466 3656 2530 2455 3184 3100 2688 491 1576 2708 2709 6 2143 505 2521 2710 123 1679 2566\n3658;51 60 62 81 69;942 766 2334\n3661;8 78 62 56 66 74 -50 72;834 914 2128 3652 1877\n3662;78 62 -75 81 -32;3452 3657 811 3645 893 3649 3228 942 3510 3648 455 3020 2162 3545 3550 3658 3661 6 2131 3402 1575 91 371 373 651 653 123 3567\n3663;51 62 81 69;940 942 766 774 2334\n3664;-84 -75 81 -32;3452 3645 893 3657 3649 3228 942 3510 3648 455 3020 940 2684 3466 3662 2422 3039 651 3663 2681 471 3238 1583 3652 2685 2879 860 1901\n3665;84 71 81 69;1006 2673\n3666;81 -32;3452 3645 3510 942 940 3228 3648 455 3020 962 954 3649 922 3657 3665 2678 3466 3664 982 3663 974 2455 3184 844 2714 2530 491 1576 2709\n3667;-84 -81;2678 1003\n3668;72 52 84;966 964 788 790 796 798 806 1921\n3669;36 59 -32;3645 604 606 2303\n3670;3 40 -30 55 -10 -31;3452 2834 92\n3671;-41 -10 -9 -31 -75 -32;3452 3510 3666 973 3578 811 971 675 677 655 663 1816 2743 3628 3670\n3672;37 -3 40 -11 -36 -35 51 52 50 56 -32;3452 188 3510 452 3061 68 70 1027\n3673;62 50 -75 -32;3645 893 895 732 3510 3666 973 3578 811 740 3083 3669 3667 3668 524 3527 884 3614 866 794 220 244 3671 651 3670 3672 3639 2832 3085 950 948 1905\n3674;-3 -41 -78;3628 99\n3675;-41 50 -75 -32;3673 549 3645 893 895 732 3510 3666 973 3578 811 740 3083 3669 3667 3668 524 3527 971 584 675 655 627 663 1816 3674 3670 3604 981 3085 707 683 2827 693 617 746 1874 3065 933 1776\n3676;-80 -3 41 -62 -78 -32;547 549 3510 3578 2827 2832 1678\n3677;82 59 51 52 69;950 948 870 868 796 1905\n3678;50 -75 -32;3510 3666 973 3578 811 3645 893 895 3667 740 732 3083 524 3527 3668 3673 549 547 3675 3677 3085 2827 746 1678 1874 3065 585 693 691 933 595 1776\n3679;51 62 -75 -32;3452 3666 861 524 3667 3614 244 3510 973 3578 811 220 3671 651 3670 3669 3678 455 3645 895 764 3562 3677 180 3668 981 3085 2335 2832 3033 3639 68 70 1027\n3680;62 -75 -32;3452 3510 3678 455 3666 973 3578 811 3645 893 3667 861 884 886 3614 524 3669 866 220 244 3671 651 3679 2681 1575 781 789 797 2709 6 2143 2873 1925\n3681;51 8 69;764 766 180 182 188 190 246 1321\n3682;-59 -41 -75 -32;3452 3645 3510 3678 3666 973 3674 2131 3681 971 3680 549 655 675 663 1816 92 455 51 895 584 604 3578 811 3667 3477 859 1932 22 457 2827 1018 3085 324 326 950 948 428 430 356 1505\n3683;-41 -75 -32;3680 549 3678 3510 3666 973 3578 811 971 3645 893 895 3667 675 655 3674 663 2131 1816 3681 2681 3682 524 3670 244 246 3604 3085 2827 3404 3340 324 1323\n3684;51 -75 -32;3683 3680 3678 3666 973 3667 3645 3510 764 766 3677 3681 3085 2131 3676\n3685;-59 -75 -32;3452 3683 3645 3510 893 651 3678 3684 2681 471 455 3666 973 3578 895 1583 3680 811 971 3667 3477 859 1932 2685 2827 324 326 3085 428 430 950 948 338 1505\n3686;82 59 -54 -52 -51 69;950 948 870 868 1909\n3687;-75 -32;3452 3666 3667 3645 3510 895 893 973 3578 811 3678 455 3680 3683 651 3684 2681 471 1583 2709 6 3685 524 3686 3085 2827 3676 3404 3670 3340 244 246 324 1323\n3688;-4 -44 -81;699 701 125 123 131 133 421 1264\n3690;78 -32;3687 3666 3667 3645 3510 3327 3560 998 3278 3269 890 812 372 652 2509 491 3477 2252 2292 2255 608 452 3688 2719 2523 2563 750 59 3496 3497 3641 3493 756 758 318 316 204 1313\n3691;-80 -38 -66 -9 -32;3690 915 3666 3667 3510 1000 933 925 3618 3002 2908\n3692;-2 -70 -36;611 613 59 61 75 77 133 1176\n3693;-66 62 -41 -72 -32;3452 3510 3690 3578 3666 3667 3614 220 834 677 675 3687 816 3669 3645 915 3318 611 3691 3692 2622 579 1760\n3694;-4 70 -83 -37 -47 -82 -72 -32;625 3687 3510 3690 3578 816 3669 3666 3645 2520 2546 1782\n3695;14 66 -11 -8 50 56;220 738 300 302 1301\n3696;-80 44 -4 77 -41 -32;3687 652 3690 677 675 3666 985 992 1814 2546\n3697;-70 -4 -65 55 -35 -40 -42 -36;897 613 2725 2546 3532\n3698;55 62 -41 51 50 -32;3510 3690 3578 3645 3681 3666 3667 3614 738 3668 3693 3695 582 584 3687 652 677 675 816 3677 3669 1849 293 2523 3697 901 3694 3532\n3699;62 -41 51 50 -32;3687 652 3690 677 675 3645 3510 3578 738 816 3677 3666 3667 3668 834 884 886 3614 850 794 220 3693 3698 819 2719 2520 1814 2546 3339 926 924 1881\n3700;55 2 -67 -65 -62 -40 -42 -32;3687 3510 3690 3578 816 3072 2725 2908 222 220 212 214 376 1369\n3701;79 9 56;220 222 846 844 406 404 276 1401\n3702;35 -55 -66 -40 -82 -72 -32;3510 2849 3687 3690 3578 816 3669 3645 3318 3692 611 613 915 890 3666 3667 2908 2577 3701 925 1982 3321 619 621 645 1800 992 2011 2563 2717\n3703;-66 -62 -41 -82 -72 -32;3687 652 3690 677 675 3510 3578 816 3669 3645 890 915 3318 611 3692 3700 3702 579 1760\n3704;55 -41 51 50 -32;3666 3667 3510 3690 3578 738 3668 677 3645 3687 816 3677 3699 3703 584 625 3540 652 675 1849 3072 3700 899\n3705;79 66 50 56;738 846 844 926 924 794 1881\n3706;-70 -39 -79 -65 -38 -35 -40 -42 -32;3687 3510 3690 3578 816 3669 3666 3667 897 613 2725 3339 717 955 957 715 1800\n3707;70 -62 51 52 59 -72 -81 69;3159 772\n3708;-41 51 50 -32;3645 3510 3690 3578 738 3687 816 3677 3666 3667 3668 675 677 652 3699 3703 584 582 625 3704 734 3705 685 633 3706 3707\n3709;-66 41 -82 -72 -32;3510 3687 3690 3578 816 524 3045 3669 3666 3667 3645 890 915 3318 581 613 3692 2908 3702 657 220 3700 3614\n3710;-2 -65 -14 -35 -40 -36;293 2523 291 51 1136\n3711;37 2 -11 -8 50 -32;3452 3510 3690 3578 738 452 70 68 1027\n3712;55 -11 51 50 -32;3510 3690 3578 3645 3681 3666 3667 738 3668 3687 816 3677 3708 3709 3695 2121 524 3045 3669 1849 293 2523 3710 3711 629 3639 3697 901 3694 3532\n3713;45 -37 44 -81 -47 -36 69 -38 -72;1782 615\n3714;62 51 50 -32;3510 3690 3578 3708 3666 3667 738 3668 3645 3687 816 3677 3709 2121 3705 524 3045 656 3681 3669 834 3614 220 3695 3712 734 819 2719 3710 3339 3711 2546 629 625 3713\n3715;55 51 50 -32;3510 3687 3690 3578 816 524 3708 3045 3669 3645 3666 3667 738 3668 3714 3707 613 657 3692 3677 3709 1849 3700 897\n3716;51 50 -32;3666 3667 3510 3690 3578 738 3668 3687 816 3669 524 3645 3677 3708 3045 3709 3705 2121 3714 3707 613 611 657 3715 734 897 3706 2725 641 3339 717\n3717;-70 50 -32;3716 3510 452 3687 3690 3578 816 3669 524 773 771 613 611 531 1616\n3718;-41 -4 50 -32;3666 3667 3690 3687 3510 3578 3645 738 3668 3717 3318 3705 3716 732 901 3339 2546 730 2849 984 2520 816 3669 575 675 677 1814\n3719;-11 50 -32;3510 3716 730 2849 3690 3578 3645 3687 3666 3667 738 3668 3717 3318 3705 984 732 901 3339 816 3669 575 220 188 3695 2719 2520 2546 3718 2121 3710 3711 629 625 3713\n3720;-41 50 -32;3510 3690 3578 738 3719 192 224 3645 3687 3666 3667 3668 3717 3318 816 3669 3716 732 575 730 452 3674 582 3718 51 2719 3496 176 1297\n3721;-2 -35 -65 -36;575 53 3710\n3723;45 50 -32;3687 3720 656 3666 3667 3719 3614 547 31 3143 3510 3690 3578 816 524 535 1702\n3724;50 -32;3687 3510 3690 3578 816 3669 3666 3667 3645 452 738 3668 3716 732 730 575 3717 3318 901 3705 3339 3719 224 192 3720 2121 3721 3723 2546 2719 3496 176 1297\n3725;51 -32;3724 3687 3510 3690 3578 816 524 3666 3667 3645 764 731 3681 3668 2085 2131 3674 3073 3045\n3726;-70 -45 -29 -42 -32;3510 3724 455 585 505 3725 3687 3690 3578 816 3669 524 773 771 1616\n3727;73 52 8;190 188 796 798 356 358 204 1353\n3728;-83 -76 -40 -77;2072 989\n3729;-76 52 -41 -32;3645 3510 3724 3690 3674 2131 3727 950 3666 3667 3668 3578 741 584 470 3687 652 675 663 3726 3384 987 3728\n3730;52 -41 -32;3510 3724 3690 3674 2131 3578 741 584 3687 652 3725 455 816 3669 524 3666 3667 3645 470 3668 188 3614 3729 2085 3072 1576\n3731;62 -55 72 -41 -32;3452 3510 3724 3690 3674 2131 3666 3667 966 3652 964 3730 3687 652 3725 3578 816 3645 884 886 3614 1925 220 2709 2719 2317 3688\n3732;-76 -55 -40 -30;2717 819\n3733;45 -62 -41 -32;3510 3690 675 505 677 3687 3578 816 524 3666 697 535 1702\n3734;-4 65 72 -41 -32;3687 3510 3690 3578 3724 741 3730 3645 2056 3731 3733 652 3732 2849 938 3666 3667 966 954 914 930 3688 2546 3696 1985\n3735;9 -16 -41 -32;3510 3690 3578 3724 741 300 3730 3674 2131 222 220 1299\n3736;65 72 -41 -32;3666 3667 3340 3735 3730 3687 652 3510 3690 3578 3724 741 3645 2056 3734 2719\n3737;72 -41 -32;3452 3687 652 3725 3510 3690 3578 3724 741 455 816 3669 524 3666 3667 3645 938 966 3340 914 930 3735 3736 733 901 1576 3731 2719 2709 3733 2546 3339 844 2714\n3738;65 -41 -32;3737 3730 3687 652 3510 3690 3578 3724 741 3666 3645 2056 2085 3732\n3739;79 -54 -32;3510 3690 3578 3724 741 844 924 2714\n3740;-41 -32;3452 3725 3510 3690 3578 3724 741 3687 816 524 3666 3667 3645 675 677 652 584 505 3730 3737 789 3641 3404 3426 3733 2709 2827 3738 733 3732 3739 685 683 3339 553 1839 715 877 875 1720\n3741;55 52 -32;3666 3667 3668 468 3510 3687 3690 3578 816 524 3740 3045 656 3725 3724 3645 735 3607 2085 661 3608 3073 3726 2131 3727 3384 987 3728\n3742;52 -32;3510 3687 3690 3578 816 524 3740 3045 3725 3724 455 3669 3666 3667 3645 468 3668 3741 1576 3732 2085\n3743;55 -32;3742 3725 3510 3690 3578 3724 741 3687 816 3645 735 1853\n3744;62 72 -32;3452 3666 3667 964 966 3740 3742 471 3724 3510 455 3690 3578 741 1583 6 2143 2709 884 886 1925\n3745;45 -62 -32;547 549 3687 3740 656 3510 3690 3578 816 524 3666 533 1702\n3746;72 -32;3452 3666 3667 3690 3687 3740 3742 471 3724 3510 455 3578 741 1583 2709 3739 816 524 3045 3743 3732 3339 4 656 3669 3645 3340 324 3744 3745 2546 126 124 1163\n3747;-32;3452 3510 3645 3666 3667 3687 3690 3578 816 524 3724 455 741 3725 3740 3045 3742 471 1583 2709 6 2143 3739 3743 3732 3339 3746 789 3387 547 3745 877 875 715 717 563 1720\n3748;62;3747 3452 2119\n3749;-5;3747 3452 28\n3750;-11;3747 3452 30\n3751;50 -52;3750 3747 3452 467 4 187 452 454 174 172 12 1009\n3752;-56 -75 72;3748 3750 3749 3452 3747 790 187 467 4 2265 1026 3340 3667 3562 862 523 2685 2684 864 348 194 251 18 3142 1604 3751 2970 576 1082 373 499 3225 12 2699 3227 2207 1129 1580\n3753;-75 72;3452 3747 3750 3749 3748 790 3751 187 467 4 2265 1026 3340 3667 3562 862 523 2685 2684 2970 3752 743 2416\n3754;72;3749 3750 3748 3747 3452 790 467 187 4 3562 2265 1026 3340 348 3667 194 864 862 251 523 18 2685 3142 2684 1604 3753 974 2455 3184 2426 2509 91 2571\n3755;-56 -75 -69 50;3747 3452 3751 499 742 815 2746 3453\n3756;81 4 31 84;3748 3750 3747 3452 3749 22 862 3301 3307 1082\n3758;-59 4 -8 -77 31 -66 56 -75 -69 52;3748 3750 3747 3452 3749 3754 838 3606 3756 3519 22 913 811 763 937 192 323 3134 3312 197 3399 3584 1082 923 925 428 3321 338 363\n3759;65 -66 -75 -69 50;3452 3749 3750 3747 3751 472 579 192 299 3755 504 651 811 2746 603 323 3527 3536 3602 3112 22 3758 528 248 1081\n3760;-66 -75 -69 50;3754 3748 3750 3747 3452 3749 3755 838 969 937 913 3606 3759 1976 862 3301 3307 523 243 123 1082\n3761;-4 -67 65 55 36 50;3452 2746 20 60 3527 3066\n3762;31 4 59;3452 3749 3750 3747 248 528 22 1081\n3763;-75 -69 50;3452 3748 3747 3749 3754 3751 472 603 763 937 3755 811 838 2746 969 3760 889 1850 3077 528 3667 1972 3761 3399 3085 3480 931 3762 3527 589 587 595 597 693 1776\n3764;78 20 35 14 -65 75 36 52;3452 3748 3749 376 2671 3278 970 396 398 2678 3118 3667 384 1529 430 485 2581 154 83\n3765;-56 -69 50;3750 3749 3748 3754 3747 3452 3751 472 3763 896 579 192 299 913 894 603 937 2671 499 812 833 219 12 3459 2735 2193 376 3764 974 3225 1876 475 775 3488 428 430 982 980 402 3479 1537 523 2571\n3766;30 56;3452 3750 3749 3747 224 504 12 14 1057\n3767;63 34 7 27 48;3750 3747 3452 3749 1113 276\n3768;83 60 45 -82 84 59;3748 3747 3749 3143 862 528 718 716 878 876 1843 1963 554 156 158 3767\n3769;-83 -68 -74 -71 -76 -67 -65 -70;987 989 1992\n3770;45 -31 83 -82 84 59;533 3768\n3772;63;3747 3750 3749 558 556 278 156 3767\n3773;31 59;3452 3749 3750 3747 248 528 20 22 1081\n3776;60 83 -82 84 59;3772 3748 862 878 876 1963\n3777;-69 50;3747 3452 3749 3748 3754 3750 3751 192 2671 472 937 763 603 3763 896 894 913 299 579 3765 816 838 224 862 248 3606 3766 3622 3607 3072 949 947 3480 921 3769 3773 3770 529 3776 3488 1614 3618 2908 2581 212 1369\n3778;-56 50;3747 3750 3452 3749 3748 3754 3751 3777 768 3773 942 3667 2671 499 742 815 833 219 12 913 2252 2193 461 3278 3318 1876 773 613 611 475 1616\n3779;-75 50;3772 3754 3748 3747 3778 3766 838 3751 3777 768 3773 942 3667 798 950 472 895 893 813 3085 3067 3527 931 933 589 587 595 597 693 1776\n3780;38 36 -45 -60 51 -70 50;3452 3749 3751 3777 768 3773 531 2671 477 1614\n3781;36 55 -66 50;3750 3747 3748 3772 3754 3749 3751 3777 768 942 3667 798 950 3773 3778 838 3779 3318 890 913 921 846 3321 953 3072 3769 3770 3776 735 472 608 192 328 3780 3618 60 62 1161\n3782;55 -66 50;3747 3754 3748 3750 3777 3778 838 3779 3318 3751 472 579 3766 224 768 192 328 3781 3692 2908 212 214 1369\n3783;-66 50;3748 3772 3754 3779 3778 846 3766 838 3777 942 3667 3751 798 913 921 3318 3321 953 3782 493 3732 2509 3339 613 611 619 621 717 1800\n3784;45 55 50;3772 3747 3754 3748 3777 942 3751 768 730 3707 3778 838 3779 3072 2150 3667 472 3783 3067 3766 3773 798 950 533 3770 770 989 955 957 3065 3769\n3785;77 55 50;3772 3779 3778 846 3777 3751 798 950 768 830 828 1938\n3786;36 55 50;3750 3747 3748 3772 3754 3749 3751 3777 768 942 3667 798 950 730 3707 3779 3778 2150 472 3783 3067 838 3072 3785 909 2733 907 3769 3776 3784 3076 224 504 192 571 3780 3618 50 1137\n3787;55 50;3750 3747 3754 3748 3749 3751 3778 3777 942 3667 472 3783 3067 3779 224 504 838 768 192 730 2150 3072 3707 3076 3785 3786 575 3692 3073 2126 1137\n3788;-70 50;3772 3748 3754 3777 942 3667 3778 838 3779 846 3766 3787 493 3732 3339 2509 613 611 955 957 715 717 643 1800\n3789;53 74 50;3754 3748 3772 3777 942 3667 3751 798 804 806 1923\n3790;45 -53 50;3748 3754 3452 3749 3751 2671 475 477 3777 942 768 3788 3707 3787 3778 3766 493 2509 3773 533 1615\n3791;4 50;3452 3749 3748 3754 3750 3777 942 3751 768 3788 3707 3787 3778 3766 493 2509 3783 224 192 2671 59 2719 3496 176 1297\n3793;33 80 -30;3452 507 2281 854\n3794;80 38 50;3754 3747 3772 3748 3751 3778 3777 942 3667 472 3783 3067 587 846 3766 838 3793 2734 854 852 1955\n3795;-71 50;3452 3749 3748 3754 3777 942 3751 768 3788 3707 3787 3778 3766 493 2509 2671 619 621 481 3495\n3796;50;3754 3748 3772 3747 3452 3751 472 3777 942 768 3667 3773 3778 838 3766 846 3779 3783 3067 3787 2849 493 734 3732 2509 3339 3788 3791 18 2546 3413 3790 3789 3795 2246 3793 3794 591 3618 2919 1663 2622\n3797;-84 -30;3754 3796 3747 499 741 497 3247 3211 755 2048\n3798;81 84;3748 3750 3747 3452 3749 862 3301 3307 523 243 123 1082\n3799;-69 67 -75 55;3796 3452 3747 3748 3754 2746 499 838 969 3797 3798 741 733 937 1972\n3800;83 42 -82 59 -75 55;3747 3748 3452 2746 499 838 3797 3798 3085 2827 3773 497 651 969 3776 3770 531 1662\n3801;-68 52 -30;3796 3747 497 755 2048\n3802;-83 -70 -80 67 68 -77 -76 65;957 955 1988\n3803;-51 -31 -29 40 55;3452 3796 2746 455 733 461 1575\n3804;67 52 -75 55;3747 3749 3772 3452 3754 3748 3796 2746 3801 798 2671 499 846 977 497 651 838 969 3797 3798 733 3799 768 950 3773 3085 3803 3681 3707 2131 3802 2832 3800\n3805;52 -75 55;3749 3452 3796 2746 455 2671 3804 749 2825\n3806;-75 55;3754 3748 3796 3772 3749 3750 3747 3452 2746 3797 3798 499 741 838 733 3805 467 187 3404 4 3562 2827 2416 3085 948 870 950 523 3355 2685 1026 340 342 326 358 1505\n3807;-80 83 -3 55;3748 3747 3452 3806 814 3773 2746 3797 499 3607 3776 531 3770 838 3072 3073 2827 2832 1662\n3808;80 67 55;3748 3772 3747 3796 3452 3754 2746 499 741 733 3806 896 2056 3801 798 3797 846 838 936 3417\n3809;51 67 55;3452 3747 3754 3748 3796 2746 499 838 3806 3072 3808 985 741 733 896 2056 3801 814 3797 3798 3681 3707 2131 3802 3807\n3810;-70 57 -76 -60 -51 65 67 55;3796 1862 771\n3811;67 55;3748 3749 3452 3747 3796 3772 3754 2746 499 741 733 3806 896 2056 798 2671 814 3773 838 3072 3607 3797 3798 3808 2827 985 3809 3803 3728 3384 3776 3810\n3812;55;3747 3749 3452 3796 2746 733 499 455 741 3806 896 2056 2671 3811 749 2825\n3813;51;3812 3796 729\n3814;-75 30;3796 3749 3750 3747 3452 3812 3748 3754 3813 14 3766 12 2193 737 3211 3278 3798 171 451 2143 2699 813 3505 3298\n3815;67 30;3749 3750 3747 3452 3748 3754 3796 3813 3812 3766 737 3211 14 12 2193 3278 2699 3310 3509 3320 3798 171 451 2143 3814 896 3387 873 2735 3507 4 2903 899 571 1572 533 531 3339 715 717 563 1720\n3816;-70 30;3812 3748 3749 3750 3747 3452 3796 3754 3813 3766 737 3211 14 12 2193 3278 3814 2699 3310 3509 896 3507 3798 171 451 2143 3387 833 3815 3368 3339 3320 957 955 2036\n3817;31 30;3750 3747 3748 3754 3452 3796 3813 3812 3749 451 4 3816 2864 12 3814 2735 2699 3766 14 2193 737 3211 3278 3310 896 3507 3509 298 2440 1572 580 1137\n3818;30;3747 3750 3749 3452 3748 3754 3813 3796 3812 12 14 2699 3766 451 2193 171 833 737 2143 3211 3798 3278 3310 3509 3320 3814 896 3507 3387 873 3815 3368 3339 3817 533 531 539 541 717 1720\n3819;-56;3818 3747 499\n3821;35;3818 3796 455\n3822;-84;3818 3797\n3824;40;3818 3812 493\n3825;31;3818 3812 491\n3826;78;3819 3748 838\n3830;79;3819 3772 846\n3831;-75;3819 3812 811\n3833;36;3821 3824 569\n3835;81;3822 3798\n3837;-76;3824 3812 3818 3732\n3838;-69;3826 3812 3818 3622\n3840;83;3837 3830 3831 3826 3822 3339\n3841;65;3838 3835 3754 3837 3826 2085\n3842;-29;3841 3821 3818 3813 3824 3825 3833 3796 3812 1576\n3845;-8;3842 3452 6\n3846;53;3842 3452 3845 2143\n3847;52;3842 3452 3749 2671\n3848;60;3846 3813 3838 3754 3835 3748 3847 3387\n3850;64;3848 3840 877\n3851;61;3848 3850 873\n3852;45;3848 3825 533\n3853;33;3848 3825 531\n3858;34;3851 3825 539\n3859;46;3851 3825 541\n3860;49;3852 3840 717\n3863;;3859 3853 3851 3840 3850 3825 3858 3852 3848 3860 1720"

/- ## Geometric realization of the orientation certificate -/

/-- Three betweenness constraints characterize the allowed sign packets. -/
private lemma packet_of_between (a b c d : Bool)
    (h02 : a = c → a = b) (h13 : b = d → b = c) (h03 : a = d → a = b) :
    Packet a b c d := by
  revert a b c d
  unfold Packet
  decide +kernel

/-- A positive linear combination lies between its two summands in sign. -/
private lemma sign_between {u v w A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (he : A * v = B * u + C * w) (huw : (0 < u ↔ 0 < w)) :
    (0 < u ↔ 0 < v) := by
  by_cases hu : 0 < u
  · have hw := huw.mp hu
    have hv : 0 < v := (mul_pos_iff_of_pos_left hA).mp
      (he.symm ▸ add_pos (mul_pos hB hu) (mul_pos hC hw))
    exact iff_of_true hu hv
  · have hw : w ≤ 0 := le_of_not_gt (fun h => hu (huw.mpr h))
    have hav : A * v ≤ 0 :=
      (he.symm ▸ add_nonpos (mul_nonpos_of_nonneg_of_nonpos hB.le (le_of_not_gt hu))
        (mul_nonpos_of_nonneg_of_nonpos hC.le hw))
    have hv : v ≤ 0 := by nlinarith
    exact iff_of_false hu (not_lt.mpr hv)

/-- The determinant identities give the complete packet axiom. -/
private lemma turn_packet (x y : ℝ² → ℝ) {a b c d : ℝ²}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d) :
    Packet (decide (0 < turn x y a b c)) (decide (0 < turn x y a b d))
      (decide (0 < turn x y a c d)) (decide (0 < turn x y b c d)) := by
  classical
  apply packet_of_between
  · simp only [decide_eq_decide]
    apply sign_between (A := x c - x a) (B := x d - x a) (C := x b - x a)
      (by linarith) (by linarith) (by linarith)
    unfold turn
    ring
  · simp only [decide_eq_decide]
    apply sign_between (A := x d - x b) (B := x d - x c) (C := x d - x a)
      (by linarith) (by linarith) (by linarith)
    unfold turn
    ring
  · simp only [decide_eq_decide]
    apply sign_between (A := x c - x b) (B := x d - x b) (C := x b - x a)
      (by linarith) (by linarith) (by linarith)
    unfold turn
    ring

/-- In the plane, convex independence is determined by subsets of size at most four. -/
private lemma convexIndep_of_small_subsets {S : Set ℝ²}
    (h : ∀ T : Finset ℝ², (T : Set ℝ²) ⊆ S → T.card ≤ 4 → ConvexIndep (T : Set ℝ²)) :
    ConvexIndep S := by
  classical
  intro a ha ham
  rw [convexHull_eq_union] at ham
  simp only [Set.mem_iUnion, exists_prop] at ham
  obtain ⟨T, hTsub, hTI, ham⟩ := ham
  have hTcard : T.card ≤ 3 := by
    have hh := hTI.card_le_finrank_succ
    have hf := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T → ℝ²)))
    rw [finrank_euclideanSpace_fin] at hf
    simpa only [Fintype.card_coe] using hh.trans (Nat.add_le_add_right hf 1)
  have hconv := h (insert a T) (by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha
    · exact (hTsub hb).1) ((Finset.card_insert_le a T).trans (by omega))
  apply hconv a (by simp)
  apply convexHull_mono ?_ ham
  intro b hb
  exact ⟨Finset.mem_insert_of_mem hb, (hTsub hb).2⟩

/-- Equal signs for triples with the same middle point force a convex quadrilateral. -/
private lemma convexIndep_quad_of_middle (x y : ℝ² → ℝ)
    (hx : IsLinearMap ℝ x) (hy : IsLinearMap ℝ y) {a b c d : ℝ²}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d)
    (h₁ : turn x y a b c ≠ 0) (h₂ : turn x y b c d ≠ 0)
    (h₃ : turn x y a b d ≠ 0) (h₄ : turn x y a c d ≠ 0)
    (hl : (0 < turn x y a b c) ↔ (0 < turn x y a b d))
    (hr : (0 < turn x y a c d) ↔ (0 < turn x y b c d)) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  by_contra hbad
  obtain ⟨hopp, heq⟩ := turn_signs_of_not_convexIndep_quad x y hx hy
    hab hbc hcd h₁ h₂ h₃ h₄ hbad
  have hs := hl.trans (heq.trans hr)
  tauto

/-- Five points are convex-independent if each of their four-point subsets is. -/
private lemma convexIndep_five_of_quads (a b c d e : ℝ²)
    (hcard : ({a, b, c, d, e} : Finset ℝ²).card = 5)
    (hbcde : ConvexIndep ({b, c, d, e} : Set ℝ²))
    (hacde : ConvexIndep ({a, c, d, e} : Set ℝ²))
    (habde : ConvexIndep ({a, b, d, e} : Set ℝ²))
    (habce : ConvexIndep ({a, b, c, e} : Set ℝ²))
    (habcd : ConvexIndep ({a, b, c, d} : Set ℝ²)) :
    ConvexIndep ({a, b, c, d, e} : Set ℝ²) := by
  classical
  apply convexIndep_of_small_subsets
  intro T hT hTcard
  obtain ⟨z, hz, hzT⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show T.card < ({a, b, c, d, e} : Finset ℝ²).card by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with hz | hz | hz | hz | hz <;> subst z
  · apply convexIndep_subset (T := ({b, c, d, e} : Set ℝ²)) ?_ hbcde
    intro z hz
    have hne : z ≠ a := by rintro rfl; exact hzT hz
    simpa [hne] using hT hz
  · apply convexIndep_subset (T := ({a, c, d, e} : Set ℝ²)) ?_ hacde
    intro z hz
    have hne : z ≠ b := by rintro rfl; exact hzT hz
    simpa [hne] using hT hz
  · apply convexIndep_subset (T := ({a, b, d, e} : Set ℝ²)) ?_ habde
    intro z hz
    have hne : z ≠ c := by rintro rfl; exact hzT hz
    simpa [hne] using hT hz
  · apply convexIndep_subset (T := ({a, b, c, e} : Set ℝ²)) ?_ habce
    intro z hz
    have hne : z ≠ d := by rintro rfl; exact hzT hz
    simpa [hne] using hT hz
  · apply convexIndep_subset (T := ({a, b, c, d} : Set ℝ²)) ?_ habcd
    intro z hz
    have hne : z ≠ e := by rintro rfl; exact hzT hz
    simpa [hne] using hT hz

/-- The nine-point theorem for a configuration ordered by a linear projection. -/
lemma hasConvexNGon_five_of_ordered (p : Fin 9 → ℝ²) (x y : ℝ² → ℝ)
    (hx : IsLinearMap ℝ x) (hy : IsLinearMap ℝ y)
    (hmono : StrictMono (fun i => x (p i)))
    (hne : ∀ i j k, i < j → j < k → turn x y (p i) (p j) (p k) ≠ 0) :
    HasConvexNGon 5 (Set.range p) := by
  classical
  let s : Fin 9 → Fin 9 → Fin 9 → Bool := fun i j k =>
    decide (0 < turn x y (p i) (p j) (p k))
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hM⟩ := nine_signotope s (by
    intro i j k l hij hjk hkl
    exact turn_packet x y (hmono hij) (hmono hjk) (hmono hkl))
  have hp : Function.Injective p := by
    intro i j h
    exact hmono.injective (congrArg x h)
  have hquad (i j k l : Fin 9) (hij : i < j) (hjk : j < k) (hkl : k < l)
      (hl : s i j k = s i j l) (hr : s i k l = s j k l) :
      ConvexIndep ({p i, p j, p k, p l} : Set ℝ²) := by
    apply convexIndep_quad_of_middle x y hx hy (hmono hij) (hmono hjk) (hmono hkl)
      (hne i j k hij hjk) (hne j k l hjk hkl)
      (hne i j l hij (hjk.trans hkl)) (hne i k l (hij.trans hjk) hkl)
    · simpa only [s, decide_eq_decide] using hl
    · simpa only [s, decide_eq_decide] using hr
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hM
  have hcard : ({p a, p b, p c, p d, p e} : Finset ℝ²).card = 5 := by
    simp [hp.eq_iff, hab.ne, hbc.ne, hcd.ne, hde.ne,
      (hab.trans hbc).ne, (hbc.trans hcd).ne, (hcd.trans hde).ne,
      ((hab.trans hbc).trans hcd).ne, ((hbc.trans hcd).trans hde).ne,
      (((hab.trans hbc).trans hcd).trans hde).ne]
  refine ⟨{p a, p b, p c, p d, p e}, hcard, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton]
    exact convexIndep_five_of_quads _ _ _ _ _ hcard
      (hquad b c d e hbc hcd hde h₅ h₇)
      (hquad a c d e (hab.trans hbc) hcd hde h₃ (h₆.trans h₇))
      (hquad a b d e hab (hbc.trans hcd) hde h₂ h₆)
      (hquad a b c e hab hbc (hcd.trans hde) (h₁.trans h₂) (h₄.trans h₅))
      (hquad a b c d hab hbc hcd h₁ (h₃.trans h₄))

/-- Every nine planar points with no three collinear contain a convex pentagon. -/
theorem convex_ngon_five_of_card_nine (pts : Finset ℝ²) (hcard : pts.card = 9)
    (hgen : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon 5 (pts : Set ℝ²) := by
  classical
  obtain ⟨t, ht⟩ := exists_projection pts
  let : LinearOrder pts := LinearOrder.lift' (fun a : pts => proj t a)
    (fun a b h => Subtype.ext (ht a.property b.property h))
  let e : Fin 9 ≃o pts := Fintype.orderIsoFinOfCardEq pts (by simpa using hcard)
  let p : Fin 9 → ℝ² := fun i => e i
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have hmem (i : Fin 9) : p i ∈ pts := (e i).property
  have hmono : StrictMono (fun i => proj t (p i)) := by
    intro i j hij
    exact e.strictMono hij
  have hy : IsLinearMap ℝ (fun p : ℝ² => p 1) := by
    constructor <;> intros <;> rfl
  have hne (i j k : Fin 9) (hij : i < j) (hjk : j < k) :
      turn (proj t) (fun p => p 1) (p i) (p j) (p k) ≠ 0 := by
    intro hz
    rw [turn_projection] at hz
    exact hgen (hmem i) (hmem j) (hmem k) (hp.ne hij.ne) (hp.ne hjk.ne)
      (hp.ne (hij.trans hjk).ne) (collinear_of_turn_zero (hp.ne hij.ne) hz)
  obtain ⟨S, hScard, hSsub, hSconv⟩ :=
    hasConvexNGon_five_of_ordered p (proj t) (fun p => p 1) (proj_linear t) hy hmono hne
  refine ⟨S, hScard, ?_, hSconv⟩
  intro z hz
  obtain ⟨i, rfl⟩ := hSsub hz
  exact hmem i

end ESExistence
