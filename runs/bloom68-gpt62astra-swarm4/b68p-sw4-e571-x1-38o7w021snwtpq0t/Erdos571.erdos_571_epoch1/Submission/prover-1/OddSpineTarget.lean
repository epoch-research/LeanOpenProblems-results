import Submission.OddSpineRoutes

/-! # Restriction to the named, anchored caterpillar power

For a spine `Fin (n+1)`, a terminal-parent map and **any** bijective naming
of the shadow edges, we return precisely the `Pattern.LinkVertex` label type,
`Fin t × E` incidences, tooth adjacencies and oriented endpoint functions.
No leaves are assumed distinct merely by layer: a terminal and a tooth are
shared by *all* layers. Extra uniform rows and leaves are dropped.
-/

namespace Erdos571.OddSpine
open Function Finset SimpleGraph OddStep
noncomputable section
namespace Cat
variable {X E : Type*} {n b q t : ℕ}

/-- Definitionally the `Pattern.LinkVertex X (Fin (n+1)) t` of `AnchorLinks`. -/
abbrev Node (X : Type*) (n t : ℕ) := (X ⊕ Fin (n+1)) ⊕ (Fin t × Fin (n+1))

/-- These two definitions deliberately keep the same composition order as
`Pattern.linkEnd`: the final endpoint functions agree by *definitional*
equality, even with a variable edge name and orientation bit. -/
def shadow (l : Fin t) : X ⊕ Fin (n+1) → Node X n t
  | .inl x => .inl (.inl x)
  | .inr u => .inr (l,u)

def endpoint (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) (a : Fin t × E) (z : Bool) : Node X n t :=
  shadow a.1 (match lab.symm a.2 with
  | .inl i => .inr (if z then i.succ else i.castSucc)
  | .inr x => if z then .inl x else .inr (parent x))

/-- True when the standard false→true orientation must be reversed. Both
sorts of link are oriented R→L. -/
def flip (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) (a : Fin t × E) : Bool :=
  match lab.symm a.2 with
  | .inl i => decide (i.val % 2 = 0)
  | .inr x => decide ((parent x).val % 2 = 0)

abbrev fromEnd (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) (a : Fin t × E) := endpoint lab parent a (flip lab parent a)
abbrev toEnd (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) (a : Fin t × E) := endpoint lab parent a (!(flip lab parent a))

private def rowFn (h : n ≤ 2*b) (u : Fin (n+1)) : Row b :=
  if _e : u.val % 2 = 0 then .inl ⟨u.val/2,by omega⟩ else .inr ⟨u.val/2,by omega⟩

private def rowNum : Row b → ℕ
  | .inl i => 2*i.val
  | .inr i => 2*i.val+1

private theorem num_row (h : n ≤ 2*b) (u : Fin (n+1)) : rowNum (rowFn h u) = u.val := by
  unfold rowFn; split <;> simp only [rowNum] <;> omega

/-- Interleave the chosen initial `n+1` rows of the `2*b+1` uniform mains. -/
def row (h : n ≤ 2*b) : Fin (n+1) ↪ Row b := ⟨rowFn h,fun i j eq => Fin.ext <|
  (num_row h i).symm.trans ((congrArg rowNum eq).trans (num_row h j))⟩

private theorem row_apply (h : n ≤ 2*b) (u : Fin (n+1)) : row h u = rowFn h u := rfl

private def halfEdge (h : n ≤ 2*b) (i : Fin n) : Fin b := ⟨i.val/2,by omega⟩
private theorem row_cast (h : n ≤ 2*b) (i : Fin n) :
    row h i.castSucc = if i.val % 2 = 0 then .inl (halfEdge h i).castSucc else .inr (halfEdge h i) := by
  by_cases he : i.val % 2 = 0 <;> simp [row_apply,rowFn,he,halfEdge]

private theorem row_succ (h : n ≤ 2*b) (i : Fin n) :
    row h i.succ = if i.val % 2 = 0 then .inr (halfEdge h i) else .inl (halfEdge h i).succ := by
  by_cases he : i.val % 2 = 0
  · have ho : (i.val+1)%2 ≠ 0 := by omega
    simp [row_apply,rowFn,he,ho,halfEdge,Fin.ext_iff]; omega
  · have ho : (i.val+1)%2 = 0 := by omega
    simp [row_apply,rowFn,he,ho,halfEdge,Fin.ext_iff]; omega

def nodes (h : n ≤ 2*b) (a : X ↪ Fin q) (parent : X → Fin (n+1)) : Node X n t ↪ Original b q t where
  toFun
    | .inl (.inl x) => (row h (parent x),.inr (a x))
    | .inl (.inr i) => (row h i,.inl 0)
    | .inr (l,i) => (row h i,.inl l.succ)
  inj' := by
    rintro ((x|i)|⟨l,i⟩) ((y|j)|⟨m,j⟩) eq <;> simp_all
    exact m.succ_ne_zero eq.2.symm

private theorem node_leaf (h : n ≤ 2*b) (a : X ↪ Fin q) (p : X → Fin (n+1)) (x) :
    nodes (t:=t) h a p (.inl (.inl x)) = (row h (p x),.inr (a x)) := rfl
private theorem node_rep (h : n ≤ 2*b) (a : X ↪ Fin q) (p : X → Fin (n+1)) (l : Fin t) (u) :
    nodes h a p (.inr (l,u)) = (row h u,.inl l.succ) := rfl

private def backbone (h : n ≤ 2*b) (i : Fin n) : ShadowEdge b q :=
  if i.val%2 = 0 then .inl (halfEdge h i,.inl ()) else .inl (halfEdge h i,.inr (.inl ()))
private def branch (u : Row b) (a : Fin q) : ShadowEdge b q := match u with
  | .inl k => .inr (k,a)
  | .inr k => .inl (k,.inr (.inr a))
private def address : ShadowEdge b q → ℕ ⊕ Fin q
  | .inl (k,.inl _) => .inl (2*k.val)
  | .inl (k,.inr (.inl _)) => .inl (2*k.val+1)
  | .inl (_,.inr (.inr a)) | .inr (_,a) => .inr a
private theorem addr_back (h : n ≤ 2*b) (i : Fin n) : address (q:=q) (backbone h i) = .inl i.val := by
  unfold backbone; split <;> simp only [address,halfEdge,Sum.inl.injEq] <;> omega
private theorem addr_branch (u : Row b) (a : Fin q) : address (branch u a) = .inr a := by cases u <;> rfl

private def edgeBase (h : n ≤ 2*b) (a : X ↪ Fin q) (parent : X → Fin (n+1)) : Fin n ⊕ X ↪ ShadowEdge b q where
  toFun := Sum.elim (backbone h) (fun x => branch (row h (parent x)) (a x))
  inj' := by
    intro e f eq; have he := congrArg address eq
    rcases e with i|x <;> rcases f with j|y <;>
      simp only [Sum.elim_inl, Sum.elim_inr,addr_back,addr_branch,Sum.inl.injEq,Sum.inr.injEq,
        reduceCtorEq, EmbeddingLike.apply_eq_iff_eq, Fin.val_inj] at he ⊢ <;> exact he

def edges (h : n ≤ 2*b) (a : X ↪ Fin q) (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) :
    Fin t × E ↪ Edge b q t := (Function.Embedding.refl _).prodMap (lab.symm.toEmbedding.trans (edgeBase h a parent))

private theorem edge_back (h : n ≤ 2*b) (a : X ↪ Fin q) (lab : Fin n ⊕ X ≃ E) (p : X → Fin (n+1))
    (l : Fin t) (i : Fin n) : edges h a lab p (l,lab (.inl i)) = (l,backbone h i) := by
  change (l,edgeBase h a p (lab.symm (lab (.inl i)))) = _; rw [lab.symm_apply_apply]; rfl
private theorem edge_arm (h : n ≤ 2*b) (a : X ↪ Fin q) (lab : Fin n ⊕ X ≃ E) (p : X → Fin (n+1))
    (l : Fin t) (x : X) : edges h a lab p (l,lab (.inr x)) = (l,branch (row h (p x)) (a x)) := by
  change (l,edgeBase h a p (lab.symm (lab (.inr x)))) = _; rw [lab.symm_apply_apply]; rfl

private theorem ends (h : n ≤ 2*b) (a : X ↪ Fin q) (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1))
    (e : Fin t × E) :
    nodes h a parent (fromEnd lab parent e) = src (edges h a lab parent e) ∧
    nodes h a parent (toEnd lab parent e) = dst (edges h a lab parent e) := by
  obtain ⟨l,e⟩ := e
  obtain ⟨i|x,rfl⟩ := lab.surjective e
  · by_cases he : i.val%2=0 <;>
      simp [fromEnd,toEnd,endpoint,shadow,flip,he,node_rep,edge_back,backbone,row_cast,row_succ,src,dst]
  · by_cases he : (parent x).val%2=0 <;>
      simp [fromEnd,toEnd,endpoint,shadow,flip,he,node_rep,node_leaf,edge_arm,branch,row_apply,rowFn,src,dst]

theorem ne (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) (e : Fin t × E) :
    fromEnd lab parent e ≠ toEnd lab parent e := by
  obtain ⟨l,e⟩ := e
  obtain ⟨i|x,rfl⟩ := lab.surjective e
  · cases ho : flip lab parent (l,lab (.inl i)) <;> simp [fromEnd,toEnd,ho,endpoint,shadow,Fin.ext_iff]
  · cases ho : flip lab parent (l,lab (.inr x)) <;> simp [fromEnd,toEnd,ho,endpoint,shadow]

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {R : V → V → Prop} {r : ℕ}

/-- Direct, incidence-preserving restriction, without any whole-target embedding
hypothesis. The path-length parameter is the *prefix* length (usually `k-j`). -/
theorem of_uniform (P : Stubs G R (src (b:=b) (q:=q) (t:=t)) dst r)
    (adj : ∀ u : Row b, ∀ l : Fin t, G.Adj (P.orig (u,.inl 0)) (P.orig (u,.inl l.succ)))
    (h : n ≤ 2*b) (a : X ↪ Fin q) (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) :
    ∃ D : Stubs G R (fromEnd lab parent (t:=t)) (toEnd lab parent) r,
      ∀ l u, G.Adj (D.orig (.inl (.inr u))) (D.orig (.inr (l,u))) := by
  let D := P.pull (nodes h a parent) (edges h a lab parent) (fun e => (ends h a lab parent e).1)
    (fun e => (ends h a lab parent e).2)
  exact ⟨D,fun l u => adj (row h u) l⟩
end Cat

variable {V X E : Type*} {G : SimpleGraph V} {S : Finset V} {R : V → V → Prop} {b q t r n : ℕ}

/-- End-to-end top-down assembly, on the actual labels of an arbitrary named
caterpillar with `n+1` spine vertices. Only `q ≥ #X` and `2*b ≥ n` are needed.
The returned `tail/start/fresh/sep` feed `SP.PrefixSystem` directly; `red`
promises at the prescribed other ends, and `Cat.ne` proves no loop. -/
theorem Needs.caterpillar [Fintype X] (need : Needs S R q r b q t G) (h : n ≤ 2*b)
    (hX : Fintype.card X ≤ q) (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) :
    ∃ D : Stubs G R (Cat.fromEnd lab parent (t:=t)) (Cat.toEnd lab parent) r,
      ∀ l u, G.Adj (D.orig (.inl (.inr u))) (D.orig (.inr (l,u))) := by
  obtain ⟨P,adj⟩ := need.uniform
  obtain ⟨a⟩ : Nonempty (X ↪ Fin q) := Function.Embedding.nonempty_of_card_le (by simpa using hX)
  exact Cat.of_uniform P adj h a lab parent

end
end Erdos571.OddSpine
