import Submission.OddSpineLayout

/-! # Appending a fresh tile to a partial odd spine -/

namespace Erdos571.OddSpine
open Function Finset SimpleGraph OddStep
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S W : Finset V} {R : V → V → Prop} {b d q t r : ℕ}

namespace Table

def addN (T : Table b d q t r V) (f : NakedSlot t r → V) : Table b (d+1) q t r V where
  seed := T.seed
  past := T.past
  pair := T.pair
  here := Fin.snoc T.here f

def addP (T : Table b q q t r V) (f : PairSlot q t r → V) : Table (b+1) 0 q t r V where
  seed := T.seed
  past := Fin.snoc T.past T.here
  pair := Fin.snoc T.pair f
  here := Fin.elim0

private def splitN : Slot b (d+1) q t r → Slot b d q t r ⊕ NakedSlot t r
  | .inl i => .inl (.inl i)
  | .inr (.inl z) => .inl (.inr (.inl z))
  | .inr (.inr (a,z)) => Fin.lastCases (.inr z) (fun a' => .inl (.inr (.inr (a',z)))) a

private def mergeN : Slot b d q t r ⊕ NakedSlot t r → Slot b (d+1) q t r
  | .inl (.inl i) => .inl i
  | .inl (.inr (.inl z)) => .inr (.inl z)
  | .inl (.inr (.inr (a,z))) => .inr (.inr (a.castSucc,z))
  | .inr z => .inr (.inr (Fin.last d,z))

private theorem undoN : LeftInverse (mergeN (b:=b) (d:=d) (q:=q) (t:=t) (r:=r)) splitN := by
  rintro (i|z|⟨a,z⟩) <;> try rfl
  cases a using Fin.lastCases <;> simp [splitN,mergeN]

theorem inj_addN (T : Table b d q t r V) (inj : Injective T.read) (f : NakedSlot t r ↪ V)
    (fresh : ∀ z x, T.read z ≠ f x) : Injective (T.addN f).read := by
  have eq : (T.addN f).read = Sum.elim T.read f ∘ splitN := by
    funext s; rcases s with i|z|⟨a,z⟩
    · rfl
    · rcases z with ⟨_,⟨_,_⟩|_⟩ <;> rfl
    · cases a using Fin.lastCases <;> simp [read,addN,splitN]
  rw [eq]; exact (inj.sumElim f.injective fresh).comp undoN.injective

private def splitP : Slot (b+1) 0 q t r → Slot b q q t r ⊕ PairSlot q t r
  | .inl i => .inl (.inl i)
  | .inr (.inr (a,_)) => a.elim0
  | .inr (.inl (k,z)) => Fin.lastCases (match z with
      | .inl (a,u) => .inl (.inr (.inr (a,u)))
      | .inr v => .inr v) (fun i => .inl (.inr (.inl (i,z)))) k

private def mergeP : Slot b q q t r ⊕ PairSlot q t r → Slot (b+1) 0 q t r
  | .inl (.inl i) => .inl i
  | .inl (.inr (.inl (k,z))) => .inr (.inl (k.castSucc,z))
  | .inl (.inr (.inr (a,z))) => .inr (.inl (Fin.last b,.inl (a,z)))
  | .inr z => .inr (.inl (Fin.last b,.inr z))

private theorem undoP : LeftInverse (mergeP (b:=b) (q:=q) (t:=t) (r:=r)) splitP := by
  rintro (i|⟨k,z⟩|⟨a,y⟩)
  · rfl
  · cases k using Fin.lastCases <;> rcases z with ⟨a,u⟩|v <;> simp [splitP,mergeP]
  · exact a.elim0

theorem inj_addP (T : Table b q q t r V) (inj : Injective T.read) (f : PairSlot q t r ↪ V)
    (fresh : ∀ z x, T.read z ≠ f x) : Injective (T.addP f).read := by
  have eq : (T.addP f).read = Sum.elim T.read f ∘ splitP := by
    funext s; rcases s with i|⟨k,z⟩|⟨a,y⟩
    · rfl
    · cases k using Fin.lastCases <;> rcases z with ⟨a,u⟩|v <;> simp [read,addP,splitP]
    · exact a.elim0
  rw [eq]; exact (inj.sumElim f.injective fresh).comp undoP.injective

@[simp] theorem left_addN (T : Table b d q t r V) (f : NakedSlot t r → V) (k) :
    (T.addN f).left k = T.left k := rfl

@[simp] theorem left_addP_cast (T : Table b q q t r V) (f : PairSlot q t r → V) (k : Fin (b+1)) :
    (T.addP f).left k.castSucc = T.left k := by
  cases k using Fin.cases with
  | zero => rfl
  | succ k => funext z; simp only [Fin.castSucc_succ, left_succ, addP, Fin.snoc_castSucc]

end Table

namespace Partial
variable {W : Finset V}

/-- Add one naked child without confusing its single shared start with any
of the `t*r` positive path positions. -/
def extendN (P : Partial G S R b d q t r) (old : P.used ⊆ W)
    (N : Naked G W (fun i : Fin t => P.tab.left (Fin.last b) i.succ) R r) :
    Partial G S R b (d+1) q t r := by
  let f := pack (singletonLab N.child) N.trails
  have fresh (z x) : P.tab.read z ≠ f x := fun e =>
    pack_fresh (singletonLab N.child) (fun _ => N.fresh) N.trails x (e ▸ old (P.mem_used z))
  refine ⟨P.tab.addN f,P.tab.inj_addN P.inj f fresh,P.seed,P.past,P.pair,?_⟩
  intro a; rw [Table.left_addN]; cases a using Fin.lastCases with
  | last =>
    simp only [Table.addN,Fin.snoc_last]
    exact fun i => ⟨N.trails.path i,N.trails.start i,fun _ => rfl,N.red i⟩
  | cast a => simpa only [Table.addN,Fin.snoc_castSucc] using P.here a

/-- Close the current block and start the next L state. Its true tooth and
private copies come from `Pair.left`, not from a new input hypothesis. -/
def extendP (P : Partial G S R b q q t r) (old : P.used ⊆ W)
    (N : Pair G S W (fun i : Fin t => P.tab.left (Fin.last b) i.succ) R r q) :
    Partial G S R (b+1) 0 q t r := by
  let f := pack N.lab N.trails
  have fresh (z x) : P.tab.read z ≠ f x := fun e =>
    pack_fresh _ N.fresh N.trails x (e ▸ old (P.mem_used z))
  refine ⟨P.tab.addP f,P.tab.inj_addP P.inj f fresh,P.seed,?_,?_,fun a => a.elim0⟩
  · intro k a; rw [Table.left_addP_cast]; cases k using Fin.lastCases with
    | last => simpa only [Table.addP, Fin.snoc_last] using P.here a
    | cast i => simpa only [Table.addP, Fin.snoc_castSucc] using P.past i a
  · intro k; rw [Table.left_addP_cast]; cases k using Fin.lastCases with
    | last =>
      simp only [Table.addP, Fin.snoc_last]
      exact ⟨N.right,⟨N.left,N.phase⟩,fun e => ⟨N.trails.path e,N.trails.start e,fun _ => rfl,N.red e⟩⟩
    | cast i => simpa only [Table.addP, Fin.snoc_castSucc] using P.pair i
end Partial
end
end Erdos571.OddSpine
