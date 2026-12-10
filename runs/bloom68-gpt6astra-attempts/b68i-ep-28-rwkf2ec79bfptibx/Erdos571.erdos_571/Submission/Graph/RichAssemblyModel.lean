import Submission.Graph.RichAssemblyCopy

/-! Fixed finite models for the second-hub tails, the first star, and the
reservoir.  A complete tree is used as a supermodel for the sparse tail gadget;
its unused vertices are included in the protected finite budget. -/
namespace Erdos571Proof
namespace RichAssembly

open Function Finset SimpleGraph

/-- Depth in the explicitly indexed complete tree. -/
def depth (m : ℕ) : (h : ℕ) → TreeNode m h → ℕ
  | 0, _ => 0
  | _ + 1, .inl _ => 0
  | h + 1, .inr p => depth m h p.2 + 1

/-- A ray with first label `a`, and a fixed repeated label `z` afterwards. -/
def ray {m : ℕ} (z a : Fin m) : (h : ℕ) → Fin (h + 1) → TreeNode m h
  | 0, _ => ()
  | h + 1, r => Fin.cases (.inl ()) (fun r => .inr (a, ray z z h r)) r

@[simp] lemma ray_zero {m : ℕ} (z a : Fin m) (h : ℕ) :
    ray z a h 0 = treeRoot m h := by
  cases h <;> rfl

@[simp] lemma ray_succ {m h : ℕ} (z a : Fin m) (r : Fin (h + 1)) :
    ray z a (h + 1) r.succ = .inr (a, ray z z h r) := by
  change (Fin.cases (.inl ()) (fun r => .inr (a, ray z z h r)) r.succ :
    Unit ⊕ (Fin m × TreeNode m h)) = _
  simp only [Fin.cases_succ]

lemma depth_ray {m : ℕ} (z a : Fin m) (h : ℕ) (r : Fin (h + 1)) :
    depth m h (ray z a h r) = r.val := by
  induction h generalizing a with
  | zero => have := r.isLt; simp only [ray, depth]; omega
  | succ h ih =>
    induction r using Fin.cases with
    | zero => rfl
    | succ r => simp only [ray_succ, depth, ih, Fin.val_succ]

lemma ray_eq_iff {m h : ℕ} (z a b : Fin m) (r u : Fin (h + 1)) :
    ray z a h r = ray z b h u ↔ r = u ∧ (r = 0 ∨ a = b) := by
  constructor
  · intro he
    have hr : r = u := Fin.ext (by
      simpa only [depth_ray] using congrArg (depth m h) he)
    refine ⟨hr, ?_⟩
    subst u
    cases h with
    | zero => exact Or.inl (Fin.ext (by have := r.isLt; omega))
    | succ h =>
      induction r using Fin.cases with
      | zero => exact Or.inl rfl
      | succ r =>
        apply Or.inr
        simpa only [ray_succ] using congrArg Prod.fst (Sum.inr.inj he)
  · rintro ⟨rfl, hr | rfl⟩
    · subst r; simp
    · rfl

lemma ray_child {m h : ℕ} (z a : Fin m) (r : Fin h) :
    TreeChild m h (ray z a h r.castSucc) (ray z a h r.succ) := by
  induction h generalizing a with
  | zero => exact Fin.elim0 r
  | succ h ih =>
    induction r using Fin.cases with
    | zero =>
      change ray z z h 0 = treeRoot m h
      exact ray_zero _ _ _
    | succ r =>
      rw [← Fin.succ_castSucc, ray_succ, ray_succ]
      exact ⟨rfl, ih z r⟩

def rayLeaf {m : ℕ} (z a : Fin m) : (h : ℕ) → TreeLeaf m h
  | 0 => ()
  | h + 1 => (a, rayLeaf z z h)

lemma ray_last {m : ℕ} (z a : Fin m) (h : ℕ) :
    ray z a h (Fin.last h) = treeLeafNode m h (rayLeaf z a h) := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    change ray z a (h + 1) (Fin.last h).succ = _
    rw [ray_succ, ih]
    rfl

abbrev Connector (s t q : ℕ) := Fin s × Fin t × Fin (q + 1)
abbrev Chosen (s t q : ℕ) := Fin s ⊕ Connector s t q
abbrev Links (s t q : ℕ) := Fin s × Fin t × Fin q

def width (s t : ℕ) := s + t + 1

def firstLabel {s t : ℕ} (a : Fin s) : Fin (width s t) :=
  ⟨a.val, by have := a.isLt; dsimp [width]; omega⟩

def secondLabel {s t : ℕ} (b : Fin t) : Fin (width s t) :=
  ⟨b.val, by have := b.isLt; dsimp [width]; omega⟩

def zeroLabel (s t : ℕ) : Fin (width s t) := ⟨0, by dsimp [width]; omega⟩

lemma firstLabel_injective {s t : ℕ} : Injective (@firstLabel s t) := by
  intro a b h
  have hh := congrArg (fun x : Fin (width s t) => x.val) h
  exact Fin.ext hh

lemma secondLabel_injective {s t : ℕ} : Injective (@secondLabel s t) := by
  intro a b h
  have hh := congrArg (fun x : Fin (width s t) => x.val) h
  exact Fin.ext hh

/-- The `t` branches of the second hub. -/
def secondBranch {s t : ℕ} (i : ℕ) (b : Fin t) : TreeNode (width s t) (i + 1) :=
  .inr (secondLabel b, treeRoot (width s t) i)

/-- Private length-`i` tails from a second branch, parametrized by their depth
from that branch. At depth zero the `s` tails deliberately share the branch. -/
def tailNode {s t : ℕ} (i : ℕ) (a : Fin s) (b : Fin t) (r : Fin (i + 1)) :
    TreeNode (width s t) (i + 1) :=
  .inr (secondLabel b, ray (zeroLabel s t) (firstLabel a) i r)

@[simp] lemma tailNode_zero {s t : ℕ} (i : ℕ) (a : Fin s) (b : Fin t) :
    tailNode i a b 0 = secondBranch i b := by
  unfold tailNode secondBranch
  rw [ray_zero]

lemma tailNode_eq_iff {s t i : ℕ} (a a' : Fin s) (b b' : Fin t) (r u : Fin (i + 1)) :
    tailNode i a b r = tailNode i a' b' u ↔ b = b' ∧ r = u ∧ (r = 0 ∨ a = a') := by
  constructor
  · intro he
    have hp := Sum.inr.inj he
    have hb := secondLabel_injective (congrArg Prod.fst hp)
    have hh := (ray_eq_iff (zeroLabel s t) (firstLabel a) (firstLabel a') r u).mp
      (congrArg Prod.snd hp)
    exact ⟨hb, hh.1, hh.2.imp id (fun he => (@firstLabel_injective s t) he)⟩
  · rintro ⟨rfl, rfl, hr | rfl⟩
    · subst r; rw [tailNode_zero, tailNode_zero]
    · rfl

lemma tailNode_child {s t i : ℕ} (a : Fin s) (b : Fin t) (r : Fin i) :
    TreeChild (width s t) (i + 1) (tailNode i a b r.castSucc) (tailNode i a b r.succ) :=
  ⟨rfl, ray_child _ _ _⟩

lemma secondBranch_child {s t : ℕ} (i : ℕ) (b : Fin t) :
    TreeChild (width s t) (i + 1) (treeRoot (width s t) (i + 1)) (secondBranch i b) := rfl

def tailLeaf {s t : ℕ} (i : ℕ) (a : Fin s) (b : Fin t) : TreeLeaf (width s t) (i + 1) :=
  (secondLabel b, rayLeaf (zeroLabel s t) (firstLabel a) i)

lemma tailNode_last {s t : ℕ} (i : ℕ) (a : Fin s) (b : Fin t) :
    tailNode i a b (Fin.last i) = treeLeafNode (width s t) (i + 1) (tailLeaf i a b) := by
  unfold tailNode
  rw [ray_last]
  rfl

def starLeaf {m : ℕ} (a : Fin m) : TreeNode m 1 := .inr (a, ())

@[simp] lemma starLeaf_inj {m : ℕ} {a b : Fin m} : starLeaf a = starLeaf b ↔ a = b := by
  constructor
  · intro he; exact congrArg Prod.fst (Sum.inr.inj he)
  · intro he; subst b; rfl

lemma star_child {m : ℕ} (a : Fin m) : TreeChild m 1 (treeRoot m 1) (starLeaf a) := rfl

/-- All vertices retained by the extraction stage, including unused vertices.
The final `chosen` summand is filled only after all three restrictions. -/
inductive Scaffold (s t q i : ℕ)
  | origin
  | second (v : TreeNode (width s t) (i + 1))
  | first (v : TreeNode s 1)
  | reserve (v : TreeNode (Fintype.card (Connector s t q)) 1)
  | chosen (v : Chosen s t q)
  deriving Fintype

noncomputable def reservoirLeaf {s t q : ℕ} (p : Connector s t q) :
    TreeNode (Fintype.card (Connector s t q)) 1 := starLeaf (Fintype.equivFin _ p)

lemma reservoirLeaf_injective {s t q : ℕ} : Injective (@reservoirLeaf s t q) := by
  intro a b h
  exact (Fintype.equivFin _).injective (starLeaf_inj.mp h)

/-- Alternating preassigned endpoints. Position zero is a first branch;
position `q` is a tail leaf, which for `i=0` is the second branch itself. -/
noncomputable def endpoint {s t q : ℕ} (i : ℕ) (a : Fin s) (b : Fin t)
    (r : Fin (q + 1)) : Scaffold s t q i :=
  if r.val = q then .second (tailNode i a b (Fin.last i))
  else if r.val = 0 then
    if q % 2 = 0 then .first (starLeaf a) else .chosen (.inl a)
  else if r.val % 2 = q % 2 then .reserve (reservoirLeaf (a, b, r))
  else .chosen (.inr (a, b, r))

noncomputable def firstBranch {s t q : ℕ} (i : ℕ) (a : Fin s) : Scaffold s t q i :=
  if q % 2 = 0 then .first (starLeaf a) else .chosen (.inl a)

noncomputable def firstHub (s t q i : ℕ) : Scaffold s t q i :=
  if q % 2 = 0 then .first (treeRoot s 1) else .origin

def secondHub (s t q i : ℕ) : Scaffold s t q i :=
  .second (treeRoot (width s t) (i + 1))

@[simp] lemma endpoint_last {s t q : ℕ} (i : ℕ) (a : Fin s) (b : Fin t) :
    endpoint i a b (Fin.last q) = .second (tailNode i a b (Fin.last i)) := by
  simp [endpoint]

lemma endpoint_zero {s t q : ℕ} (hq : 1 ≤ q) (i : ℕ) (a : Fin s) (b : Fin t) :
    endpoint (q := q) i a b 0 = firstBranch i a := by
  simp [endpoint, firstBranch, show (0 : ℕ) ≠ q by omega]

lemma endpoint_before_ne_second {s t q i : ℕ} (a : Fin s) (b : Fin t)
    (r : Fin (q + 1)) (hr : r.val < q) (u : TreeNode (width s t) (i + 1)) :
    endpoint i a b r ≠ .second u := by
  simp only [endpoint, Nat.ne_of_lt hr, ↓reduceIte]
  split_ifs <;> simp

lemma endpoint_before_eq {s t q i : ℕ} (a a' : Fin s) (b b' : Fin t)
    (r u : Fin (q + 1)) (hr : r.val < q) (hu : u.val < q)
    (he : endpoint i a b r = endpoint i a' b' u) :
    r = u ∧ a = a' ∧ (r.val = 0 ∨ b = b') := by
  simp only [endpoint, Nat.ne_of_lt hr, Nat.ne_of_lt hu, ↓reduceIte] at he
  split_ifs at he with hr0 hq hu0 hupar hupar hu0 hrpar hupar hupar
  all_goals try contradiction
  all_goals try { cases he }
  all_goals try {
    have haa : a = a' := starLeaf_inj.mp (Scaffold.first.inj he)
    exact ⟨Fin.ext (by omega), haa, Or.inl hr0⟩ }
  all_goals try {
    have haa : a = a' := Sum.inl.inj (Scaffold.chosen.inj he)
    exact ⟨Fin.ext (by omega), haa, Or.inl hr0⟩ }
  all_goals try {
    have hh := reservoirLeaf_injective (Scaffold.reserve.inj he)
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg (fun p : Connector s t q => p.2.1) hh
    have h3 := congrArg (fun p : Connector s t q => p.2.2) hh
    exact ⟨h3, h1, Or.inr h2⟩ }
  all_goals try {
    have hh := Sum.inr.inj (Scaffold.chosen.inj he)
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg (fun p : Connector s t q => p.2.1) hh
    have h3 := congrArg (fun p : Connector s t q => p.2.2) hh
    exact ⟨h3, h1, Or.inr h2⟩ }

end RichAssembly
end Erdos571Proof
