import Submission.Pattern
import Submission.PortModel

/-! # Two-colored rooted frames and the anchored subdivision -/
namespace Erdos571
open SimpleGraph Function Fintype
structure Frame (R U E : Type) where
  src : E → R ⊕ U
  dst : E → R ⊕ U
  side : R ⊕ U → Bool
namespace Frame
variable {R U E : Type}

structure Good (P : Frame R U E) : Prop where
  loopless : ∀ e, P.src e ≠ P.dst e
  simple : Injective (fun e ↦ s(P.src e,P.dst e))
  nonroot_edge : ∀ e, (P.src e).isRight ∨ (P.dst e).isRight
  noiso : ∀ v, ∃ e, P.src e = v ∨ P.dst e = v
  roots : Nonempty R
  proper : ∀ e, P.side (P.src e) ≠ P.side (P.dst e)
  both : Surjective (fun u ↦ P.side (.inr u))
  conn : ∀ c : R ⊕ U → Bool, (∀ e, c (P.src e) = c (P.dst e)) → ∀ x y, c x = c y

abbrev Sites (R U I : Type) := R ⊕ I × U

def lift {I : Type} (i : I) : R ⊕ U ↪ Sites R U I :=
  (Function.Embedding.refl _).sumMap ⟨fun u ↦ (i,u), fun _ _ h ↦ congrArg Prod.snd h⟩

@[simp] theorem lift_root {I : Type} (i:I) (r:R) : (lift (U := U) i) (.inl r) = .inl r := rfl
@[simp] theorem lift_inner {I : Type} (i:I) (u:U) : (lift (R := R) i) (.inr u) = .inr (i,u) := rfl

def forget {I : Type} : Sites R U I → R ⊕ U := Sum.map id Prod.snd
@[simp] theorem forget_lift {I : Type} (i:I) (v:R ⊕ U) : forget (lift i v) = v := by cases v <;> rfl

def power (P : Frame R U E) (I : Type) : SimpleGraph (Sites R U I) :=
  fromEdgeSet (Set.range (fun ie : I × E ↦ s(lift ie.1 (P.src ie.2),lift ie.1 (P.dst ie.2))))

theorem lift_adj {I : Type} (P : Frame R U E) (hP : Good P) (i : I) (e:E) :
    (P.power I).Adj (lift i (P.src e)) (lift i (P.dst e)) :=
  ⟨⟨(i,e),rfl⟩,(lift i).injective.ne (hP.loopless e)⟩

def copyPower {I : Type} {V : Type*} {G : SimpleGraph V} (P : Frame R U E) (f : Sites R U I ↪ V)
    (h : ∀ i e, G.Adj (f (lift i (P.src e))) (f (lift i (P.dst e)))) : (P.power I).Copy G :=
  ⟨⟨f,fun {v w} hvw ↦ by
    obtain ⟨⟨⟨i,e⟩,he⟩,_⟩ := (fromEdgeSet_adj ..).mp hvw
    rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · simpa only [←hx,←hy] using h i e
    · simpa only [←hx,←hy] using (h i e).symm⟩,f.injective⟩

abbrev NewR (R : Type) := Bool ⊕ R
abbrev NewU (U E : Type) (l : ℕ) := U ⊕ E × Fin l
abbrev NewE (U E : Type) (l : ℕ) := U ⊕ E × Fin (l+1)

/-- Place a vertex of the old frame in the subdivided frame. -/
def old (E : Type) (l : ℕ) : R ⊕ U → NewR R ⊕ NewU U E l := Sum.map .inr .inl

def chain (P : Frame R U E) (l : ℕ) (e : E) : Fin (l+2) → NewR R ⊕ NewU U E l :=
  stretched (old E l (P.src e)) (fun j ↦ .inr (.inr (e,j))) (old E l (P.dst e))

/-- For odd path lengths keep the old colors; for even lengths all old vertices are on the left. -/
def endpointColor (l : ℕ) (b : Bool) : Bool := if l % 2 = 0 then b else false

def subdiv (P : Frame R U E) (l : ℕ) : Frame (NewR R) (NewU U E l) (NewE U E l) where
  src
    | .inl u => .inl (.inl (P.side (.inr u)))
    | .inr (e,j) => P.chain l e j.castSucc
  dst
    | .inl u => old E l (.inr u)
    | .inr (e,j) => P.chain l e j.succ
  side
    | .inl (.inl b) => !(endpointColor l b)
    | .inl (.inr r) => endpointColor l (P.side (.inl r))
    | .inr (.inl u) => endpointColor l (P.side (.inr u))
    | .inr (.inr (e,j)) => (endpointColor l (P.side (P.src e))) ^^ (decide (j.val % 2 = 0))

end Frame
end Erdos571
