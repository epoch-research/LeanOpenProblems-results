import Submission.BlockTrees

/-! The double-star lift. The first base of a local address is either the group's
root or an interior on one of its three spread paths. The three optional coordinates
are successive private tree extensions. All finite checks use kernel reduction. -/
namespace E713.Block
namespace Template
open Function Capture

inductive Start where
  | root | via (i : Fin 3) (second : Bool)
  deriving DecidableEq, Fintype

def startSide (spread : Bool) : Start → Bool
  | .root => spread | .via _ t => t

def startArc : Start → Start → Bool
  | .root, .via _ false => true
  | .via i false, .via j true => i == j
  | _, _ => false

def startLink (a b : Start) := startArc a b || startArc b a

/-- Keep the group in the core address. Dummy `via` addresses on the point side
are never occupied. -/
def startAt : GroupId → Start → Core
  | .inl p,.root => .point p | .inr l,.root => .line l
  | .inl _,.via i t => .via 0 i t | .inr l,.via i t => .via l i t

def add8 (a : Fin 3) (offset : Fin 6) : Fin 8 := ⟨a.val+offset.val,by omega⟩
def page8 (j : Fin 6) : Fin 8 := ⟨j.val,by omega⟩

def keep {A : Type*} (a : A) : Tree A := (((a,none),none),none)

def port (s : Fin 4) : Start := Fin.cases .root (fun i => .via i true) s

def witness (m : Bool) (i : Fin 3) : Bud Start :=
  if m then (.via i false, none) else (.root,some (add8 i 0))

def spine (m : Bool) (i : Fin 3) : Bud (Bud Start) := (witness m i,some 7)

def endV (m : Bool) (i : Fin 3) : Bud (Bud Start) := (witness m i,none)

def slotsV (m : Bool) (d : Fin 4) := if m then 3+d.val else 3-d.val

/-- The six page labels first exhaust available witness seats and then use spine
seats. On a spread switch seats 0 and 1 of the witness are already occupied. -/
def pos (m : Bool) (d : Fin 4) : Tag → Tree Start × ℕ
  | .term s => if m then (keep (port s),0) else (keep .root,s.val)
  | .v i => ((endV m i,none),0)
  | .w i => if m then ((endV m i,none),1) else ((((.root,some (add8 i 3)),none),none),0)
  | .z i => ((spine m i,none),0)
  | .a i j => if j.val < slotsV m d then ((endV m i,some (page8 j)),0)
      else ((spine m i,none),1+(j.val-slotsV m d))
  | .b i j => if j.val < slotsV m d then ((endV m i,none),(if m then 2 else 1)+j.val)
      else ((spine m i,some (page8 j)),0)

private instance : DecidableRel localRel := by
  intro a b; cases a <;> cases b <;> unfold localRel <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pos_injective : ∀ m d, Injective (pos m d) := by
  intro m d; cases m <;> fin_cases d <;> decide

set_option maxRecDepth 10000 in
private theorem pos_fits : ∀ m d t, (pos m d t).2 <
    (if treeSide (startSide m) (pos m d t).1 then 4-d.val else 5+d.val) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pos_local : ∀ m d s t, localRel s t →
    treeLink startLink (pos m d s).1 (pos m d t).1 = true ∧
    ((pos m d s).2 = 0 ∨ (pos m d t).2 = 0) := by decide

private theorem block_root : ∀ d t, (pos false d t).1.1.1.1 = .root := by decide

/-- Lift a base map level by level. -/
def budMap {A B : Type*} (f : A → B) (x : Bud A) : Bud B := (f x.1,x.2)
abbrev treeMap {A B : Type*} (f : A → B) := budMap (budMap (budMap f))

private lemma map_inj {A B : Type*} {f : A → B} (inj : Injective f) : Injective (budMap f) := by
  intro a b e; exact Prod.ext (inj (congrArg Prod.fst e)) (congrArg (fun x : Bud B => x.2) e)
private lemma map_side {A B : Type*} {f : A → B} {s : A → Bool} {t : B → Bool}
    (h : ∀ a, t (f a) = s a) (a : Bud A) : budSide t (budMap f a) = budSide s a := by
  rcases a with ⟨a,_|j⟩ <;> simp [budSide,budMap,h]
private lemma map_link {A B : Type*} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    {f : A → B} {r : A → A → Bool} {s : B → B → Bool}
    (h : ∀ a b, r a b = true → s (f a) (f b) = true) (a b : Bud A)
    (e : budLink r a b = true) : budLink s (budMap f a) (budMap f b) = true := by
  rcases a with ⟨a,_|i⟩ <;> rcases b with ⟨b,_|j⟩ <;> simp_all [budMap,budLink]

private lemma at_inj (g : GroupId) : Injective (startAt g) := by
  intro a b e; cases g <;> cases a <;> cases b <;> simp_all [startAt]
private lemma at_side (g : GroupId) (a : Start) : coreSide (startAt g a) = startSide g.isRight a := by
  cases g <;> cases a <;> rfl
private lemma at_link (l : Ln) (a b : Start) (h : startLink a b = true) :
    coreLink (startAt (.inr l) a) (startAt (.inr l) b) = true := by
  rcases a with _ | ⟨i,_|_⟩ <;> rcases b with _ | ⟨j,_|_⟩ <;> simp_all [startLink,coreLink,startArc,coreArc,startAt]

-- No local edge on a point actually needs an edge between two distinct core bases.
private def emptyLink (_ _ : Start) := false
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem point_local : ∀ d s t, localRel s t →
    treeLink emptyLink (pos false d s).1 (pos false d t).1 = true := by decide

private def owner : Core → GroupId
  | .line l | .via l _ _ => .inr l | .point p => .inl p

def address (d : Fin 4) (x : HV) : Tree Core × ℕ :=
  let a := pos x.1.isRight d x.2
  (treeMap (startAt x.1) a.1,a.2)

private lemma owns (d : Fin 4) (x : HV) : owner (address d x).1.1.1.1 = x.1 := by
  obtain ⟨p|l,t⟩ := x
  · change owner (startAt (.inl p) (pos false d t).1.1.1.1) = _; rw [block_root]; rfl
  · change owner (startAt (.inr l) (pos true d t).1.1.1.1) = _
    cases (pos true d t).1.1.1.1 <;> rfl

theorem address_injective (d : Fin 4) : Injective (address d) := by
  rintro ⟨g,s⟩ ⟨k,t⟩ e
  have same : g = k := (owns d (g,s)).symm.trans ((congrArg (fun a : Tree Core × ℕ => owner a.1.1.1.1) e).trans (owns d (k,t)))
  subst k
  have h := (map_inj (map_inj (map_inj (at_inj g)))) (congrArg Prod.fst e)
  exact Prod.ext rfl (pos_injective g.isRight d (Prod.ext h (congrArg (fun a : Tree Core × ℕ => a.2) e)))

theorem fits (d : Fin 4) (x : HV) : (address d x).2 <
    (if treeSide coreSide (address d x).1 then 4-d.val else 5+d.val) := by
  have h := map_side (map_side (map_side (at_side x.1))) (pos x.1.isRight d x.2).1
  change treeSide coreSide (address d x).1 = treeSide (startSide x.1.isRight) _ at h
  rw [h]; exact pos_fits ..

private lemma within (g : GroupId) (d : Fin 4) (s t : Tag) (h : localRel s t) :
    treeLink coreLink (address d (g,s)).1 (address d (g,t)).1 = true ∧
    ((address d (g,s)).2 = 0 ∨ (address d (g,t)).2 = 0) := by
  refine ⟨?_,(pos_local g.isRight d s t h).2⟩
  cases g with
  | inl p => exact map_link (map_link (map_link (f := startAt (.inl p)) (r := emptyLink) (s := coreLink) (fun _ _ h => by cases h))) _ _ (point_local d s t h)
  | inr l => exact map_link (map_link (map_link (at_link l))) _ _ (pos_local true d s t h).1

private lemma outside (d : Fin 4) {p : Pt} {l : Ln} (h : (p,l) ∈ flags) :
    treeLink coreLink (address d (.inl p,.term (pslot p l))).1 (address d (.inr l,.term (lslot p l))).1 = true ∧
    ((address d (.inl p,.term (pslot p l))).2 = 0 ∨ (address d (.inr l,.term (lslot p l))).2 = 0) := by
  obtain ⟨i,hi,hs⟩ := slot_routing p l h
  rw [hs]; refine ⟨?_,Or.inr rfl⟩
  change (false || (stage l i == p)) = true; simp [hi]

/-- Every generating relation of the actual 735-vertex obstruction goes across a
shadow/tree edge, and at least one of the two colors is the center color. -/
theorem realizes (d : Fin 4) {a b : HV} (h : (a.1 = b.1 ∧ localRel a.2 b.2) ∨ outerRel a b) :
    treeLink coreLink (address d a).1 (address d b).1 = true ∧
    ((address d a).2 = 0 ∨ (address d b).2 = 0) := by
  obtain ⟨g,s⟩ := a; obtain ⟨k,t⟩ := b
  rcases h with ⟨rfl,h⟩ | h
  · exact within _ d s t h
  · cases g <;> cases k <;> cases s <;> cases t <;> try exact False.elim h
    obtain ⟨e,rfl,rfl⟩ := h; exact outside d e

end Template
end E713.Block
