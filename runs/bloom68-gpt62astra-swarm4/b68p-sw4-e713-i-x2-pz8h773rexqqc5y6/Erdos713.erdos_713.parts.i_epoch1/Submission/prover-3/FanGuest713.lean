import Submission.NonFano713
import Submission.Wire713
import FormalConjecturesUtil

/-! A two-level fan and book on the split Fano configuration. -/

namespace Erdos713.FanGuest
open SimpleGraph Function
open Erdos713.NonFano Erdos713.Wire
set_option linter.constructorNameAsVariable false

/-- One private alias per specified flag. -/
abbrev Flag := {p : Point × Line // flag p.1 p.2 = true}
abbrev BP := Point ⊕ Flag
abbrev BL := Line ⊕ (Flag × Bool)

def bareInc : BP → BL → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr (f,_) => x = f.val.1
  | .inr f, .inl j => f.val.2 = j
  | .inr f, .inr (f',_) => f = f'

/-- Bipartite generator without extraneous choices of a decidability instance. -/
def ofInc {A B : Type*} (inc : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => inc p l
    | _, _ => False
  symm.symm := by rintro (_|_) (_|_) h <;> exact h
  loopless.irrefl := by rintro (_|_) h <;> exact h

abbrev BareV := BP ⊕ BL
def bare : SimpleGraph BareV := ofInc bareInc

/-- `k` private fans at each of two different corners. `m` is the number
of nonhead point slots per fan; each fan is a `K_{2,m+1}`. -/
abbrev FanIx (k : ℕ) := Bool × Fin k
def corner : Bool → Point | false => .A | true => .B
abbrev AP (k m : ℕ) := BP ⊕ (FanIx k × Fin m)
abbrev ML (k : ℕ) := BL ⊕ (FanIx k × Bool)

def coreInc {k m : ℕ} : AP k m → ML k → Prop
  | .inl p, .inl l => bareInc p l
  | .inl p, .inr (j,_) => p = Sum.inl (corner j.1)
  | .inr _, .inl _ => False
  | .inr (i,_), .inr (j,_) => i = j

abbrev CoreV (k m : ℕ) := AP k m ⊕ ML k
def core (k m : ℕ) : SimpleGraph (CoreV k m) := ofInc coreInc
abbrev WV (k m t : ℕ) := AP k m ⊕ (ML k × BookV (Fin t))

/-- Every vertex on the `ML` side, including the auxiliary double-diamond
and fan lines, is the center `.a` of its own book with `t` private pages. -/
def W (k m t : ℕ) : SimpleGraph (WV k m t) where
  Adj
    | .inl _, .inl _ => False
    | .inl p, .inr (l,b) | .inr (l,b), .inl p => coreInc p l ∧ b = .a
    | .inr (l,b), .inr (j,c) => l = j ∧ (book (Fin t)).Adj b c
  symm.symm := by
    rintro (_ | ⟨l,b⟩) (_ | ⟨j,c⟩) h <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := by
    rintro (_ | ⟨l,b⟩) h
    · exact h
    · exact h.2.ne rfl

abbrev fiberSize (k : ℕ) := 4*k^2
abbrev extra (k : ℕ) := 2*k+1
abbrev pages (k : ℕ) := 6*k^2
def guest (k : ℕ) := W k (extra k) (pages k)

def bookCopy {k m t} (l : ML k) : (book (Fin t)).Copy (W k m t) where
  toHom := ⟨fun b => .inr (l,b), fun h => ⟨rfl,h⟩⟩
  injective' _ _ h := (Prod.mk.inj (Sum.inr.inj h)).2

def coreCopy {k m t} : (core k m).Copy (W k m t) where
  toHom := ⟨fun v => v.elim Sum.inl (fun l => .inr (l,.a)), by
    rintro (_|_) (_|_) h <;> first | contradiction | exact ⟨h,rfl⟩⟩
  injective' := by
    rintro (_|_) (_|_) h <;> simp_all

/-- Construct a guest copy with independently chosen book drawings at each mark. -/
def copyOf {k m t : ℕ} {V : Type*} {G : SimpleGraph V}
    (pts : AP k m → V) (books : ML k → BookV (Fin t) → V)
    (hinj : Injective (Sum.elim pts (Function.uncurry books)))
    (hinc : ∀ p l, coreInc p l → G.Adj (pts p) (books l .a))
    (hpages : ∀ l {b c}, (book (Fin t)).Adj b c → G.Adj (books l b) (books l c)) :
    (W k m t).Copy G where
  toHom := ⟨Sum.elim pts (Function.uncurry books), by
    rintro (p | ⟨l,b⟩) (p' | ⟨j,c⟩) h
    · exact h.elim
    · obtain ⟨hi,rfl⟩ := h; exact hinc _ _ hi
    · obtain ⟨hi,rfl⟩ := h; exact (hinc _ _ hi).symm
    · obtain ⟨rfl,hh⟩ := h; exact hpages _ hh⟩
  injective' := hinj

def bookColor {I} : BookV I → Fin 2 | .a | .right _ => 1 | .b | .left _ => 0

theorem bookColor_ne {I} {b c : BookV I} (h : (book I).Adj b c) : bookColor b ≠ bookColor c := by
  cases b <;> cases c <;> simp_all [bookColor, book, bookArc]

theorem w_isBipartite (k m t : ℕ) : (W k m t).IsBipartite := by
  refine ⟨⟨Sum.elim (fun _ => (0 : Fin 2)) (fun p => bookColor p.2), ?_⟩⟩
  rintro (p | ⟨l,b⟩) (p' | ⟨j,c⟩) h
  · exact h.elim
  · obtain ⟨_, rfl⟩ := h; exact (by decide : (0 : Fin 2) ≠ 1)
  · obtain ⟨_, rfl⟩ := h; exact (by decide : (1 : Fin 2) ≠ 0)
  · exact bookColor_ne h.2

@[simp] theorem card_flag : Fintype.card Flag = 22 := by decide
@[simp] theorem card_BP : Fintype.card BP = 29 := by decide
@[simp] theorem card_BL : Fintype.card BL = 52 := by decide
@[simp] theorem card_AP (k m : ℕ) : Fintype.card (AP k m) = 29 + 2*k*m := by
  simp only [AP,Fintype.card_sum,card_flag,show Fintype.card Point = 7 by decide,Fintype.card_prod,FanIx,Fintype.card_bool,Fintype.card_fin]
@[simp] theorem card_ML (k : ℕ) : Fintype.card (ML k) = 52+ 2*k*2 := by
  simp only [ML,Fintype.card_sum,card_flag,show Fintype.card Line = 8 by decide,Fintype.card_prod,FanIx,Fintype.card_bool,Fintype.card_fin]

end Erdos713.FanGuest
