import Submission.WedgeBase

/-! Addresses for an iterative gate embedding. We use a convenient finite supergraph:
a batch supplies all eight test-line ports (whether or not the test contacts the line),
and even reserves a redundant test and seven extra ports for each padding port. -/
namespace E713.Wedge
open Gate Finset SimpleGraph
open scoped Classical
noncomputable section

abbrev Batch (k : ℕ) := Test k ⊕ (Fin 2 × Fin (padding k))
abbrev Head := Bool ⊕ Fin 8
abbrev Tail (k : ℕ) := Fin 8 × (Fin (u k) ⊕ Fin (v k))
abbrev Slot (k : ℕ) := Head ⊕ Tail k
abbrev Addr (k : ℕ) := (Fin 8 × Bool) ⊕ (Batch k × Slot k)

def batch {k} : Port k → Batch k := Sum.elim (fun p => .inl p.1) Sum.inr
def readPort {k} (j : Batch k) (l : Fin 8) : Port k := j.elim (fun t => .inl (t,l)) Sum.inr
@[simp] theorem read_batch {k} (z : Port k) : readPort (batch z) (line z) = z := by rcases z with ⟨_,_⟩|_; all_goals rfl

def addrFlag {k} (b : Bool) : Flag k → Addr k
  | .inl l => .inl (l,b)
  | .inr t => .inr (.inl t,.inl (.inl b))
def addrPort {k} (z : Port k) : Addr k := .inr (batch z,.inl (.inr (line z)))
def addrPrivate {k} : Private k → Addr k
  | ⟨.inl _,⟨z,_⟩,i⟩ => .inr (batch z,.inr (line z,.inl i))
  | ⟨.inr _,⟨z,_⟩,i⟩ => .inr (batch z,.inr (line z,.inr i))
def address {k} : Vertex k → Addr k
  | .inl (.inl f) => addrFlag false f
  | .inr (.inl f) => addrFlag true f
  | .inl (.inr z) => addrPort z
  | .inr (.inr w) => addrPrivate w

private def readAddr {k} : Addr k → Option (Vertex k)
  | .inl (l,b) => some (if b then center (.inl l) else anchor (.inl l))
  | .inr (.inl t,.inl (.inl b)) => some (if b then center (.inr t) else anchor (.inr t))
  | .inr (.inr _,.inl (.inl _)) => none
  | .inr (j,.inl (.inr l)) => some (port (readPort j l))
  | .inr (j,.inr (l,.inl i)) => some (witness (.inl (line (readPort j l))) (readPort j l) rfl i)
  | .inr (.inr _,.inr (_,.inr _)) => none
  | .inr (.inl t,.inr (l,.inr i)) => if h : attached (.inr t) (readPort (.inl t) l) then some (witness (.inr t) _ h i) else none

private theorem read_address {k} (x : Vertex k) : readAddr (address x) = some x := by
  rcases x with (f|z)|(f|⟨f,⟨z,h⟩,i⟩)
  · cases f <;> rfl
  · simp [address,addrPort,readAddr,port]
  · cases f <;> rfl
  · cases f with
    | inl l =>
      change line z = l at h; subst l
      rcases z with ⟨t,l⟩|z <;> rfl
    | inr t =>
      rcases z with ⟨t',l⟩|z
      · obtain ⟨rfl,hl⟩ := h
        simp [address,addrPrivate,readAddr,readPort,line,batch,attached,hl,witness]
      · contradiction

def gateAddr (k) : Vertex k ↪ Addr k where
  toFun := address
  inj' := fun x y he => Option.some.inj ((read_address x).symm.trans ((congrArg readAddr he).trans (read_address y)))

/-- Required local edges of a supergraph batch, with eight roots shared by all batches. -/
structure Local {X : Type*} (G : SimpleGraph X) (k : ℕ) (r : Fin 8 × Bool → X) (e : Slot k → X) : Prop where
  edge : G.Adj (e (.inl (.inl false))) (e (.inl (.inl true)))
  linePort : ∀ l, G.Adj (e (.inl (.inr l))) (r (l,true))
  testPort : ∀ l, G.Adj (e (.inl (.inr l))) (e (.inl (.inl true)))
  linePrivate : ∀ l i, G.Adj (r (l,false)) (e (.inr (l,.inl i))) ∧ G.Adj (e (.inl (.inr l))) (e (.inr (l,.inl i)))
  testPrivate : ∀ l i, G.Adj (e (.inl (.inl false))) (e (.inr (l,.inr i))) ∧ G.Adj (e (.inl (.inr l))) (e (.inr (l,.inr i)))

theorem copy_of_address {X : Type*} {G : SimpleGraph X} {k} (e : Addr k ↪ X)
    (root : ∀ l, G.Adj (e (.inl (l,false))) (e (.inl (l,true))))
    (h : ∀ j, Local G k (fun x => e (.inl x)) (fun x => e (.inr (j,x)))) : graph k ⊑ G := by
  apply haveCopy ((gateAddr k).trans e)
  rintro (a|z) (b|⟨f,⟨w,ha⟩,i⟩) hh
  · obtain rfl : a = b := hh; rcases a with l|t
    · exact root l
    · exact (h _).edge
  · obtain rfl : a = f := hh; cases a with
    | inl l => change line w = l at ha; subst l; exact ((h _).linePrivate _ i).1
    | inr t => rcases w with ⟨t',l⟩|w
               · obtain ⟨rfl,_⟩ := ha; exact ((h _).testPrivate _ i).1
               · contradiction
  · cases b with
    | inl l => change line z = l at hh; subst l; exact (h _).linePort _
    | inr t => rcases z with ⟨t',l⟩|z
               · obtain ⟨rfl,_⟩ := hh; exact (h _).testPort _
               · contradiction
  · obtain rfl : z = w := hh; cases f with
    | inl l => exact ((h _).linePrivate _ i).2
    | inr t => exact ((h _).testPrivate _ i).2

/-- The entire fresh batch fits below the witness allowance, even with all the redundant
private addresses. For `k=1` the additive slack suffices. -/
theorem slot_bound (k : ℕ) : Fintype.card (Slot k) ≤ extra k := by
  unfold Slot Head Tail
  simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin]
  unfold extra u v; by_cases h : k ≤ 1
  · interval_cases k <;> decide
  have h₂ : 4 ≤ k^2 := by nlinarith only [Nat.pow_le_pow_left (show 2 ≤ k by omega) 2]
  nlinarith only [Nat.mul_le_mul_right (k^2) h₂]

end
end E713.Wedge
