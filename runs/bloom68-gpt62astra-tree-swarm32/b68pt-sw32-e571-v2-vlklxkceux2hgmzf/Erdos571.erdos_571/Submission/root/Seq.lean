import FormalConjecturesUtil

/-! Counting ordered paths using finite sequences. -/
namespace Erdos571.Seq
open Finset Function
variable {V : Type*} {l k i j : ℕ}
abbrev Word (V : Type*) (len : ℕ) := Fin (len + 1) → V

def fst (p : Word V l) : V := p 0
def lst (p : Word V l) : V := p (Fin.last l)
def sub (p : Word V l) (off len : ℕ) (h : off + len ≤ l) : Word V len :=
  fun i ↦ p ⟨off + i.1, by have := i.2; omega⟩

theorem sub_sub {p : Word V l} {s k t j : ℕ} (h : s+k≤l) (h' : t+j≤k) :
    sub (sub p s k h) t j h' = sub p (s+t) j (by omega) := by
  funext u; simp [sub, Nat.add_assoc]

theorem sub_whole (p : Word V l) : sub p 0 l (by omega) = p := by ext i; simp [sub]

def Walks (G : SimpleGraph V) (p : Word V l) : Prop :=
  ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

def Valid (G : SimpleGraph V) (p : Word V l) : Prop := Walks G p ∧ Injective p

theorem Walks.sub {G : SimpleGraph V} {p : Word V l} (hp : Walks G p) (off len : ℕ)
    (h : off+len≤l) : Walks G (sub p off len h) := by
  intro u
  exact hp ⟨off+u, by have := u.isLt; omega⟩

theorem Valid.sub {G : SimpleGraph V} {p : Word V l} (hp : Valid G p) (off len : ℕ)
    (h : off+len≤l) : Valid G (sub p off len h) := by
  refine ⟨hp.1.sub off len h, ?_⟩
  intro i j hij; apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val (hp.2 hij))

def reverse (p : Word V l) : Word V l := p ∘ Fin.rev
@[simp] theorem reverse_reverse (p : Word V l) : reverse (reverse p) = p := by
  ext; simp [reverse]
@[simp] theorem fst_reverse (p : Word V l) : fst (reverse p) = lst p := by simp [fst,lst,reverse]
@[simp] theorem lst_reverse (p : Word V l) : lst (reverse p) = fst p := by simp [fst,lst,reverse]

theorem Walks.reverse {G : SimpleGraph V} {p : Word V l} (hp : Walks G p) : Walks G (reverse p) := by
  intro i
  change G.Adj (p i.castSucc.rev) (p i.succ.rev)
  simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hp i.rev).symm

theorem Valid.reverse {G : SimpleGraph V} {p : Word V l} (hp : Valid G p) : Valid G (reverse p) :=
  ⟨hp.1.reverse, hp.2.comp Fin.rev_injective⟩

theorem sub_pair_injective (l i : ℕ) (h : i ≤ l) : Injective (fun p : Word V l =>
    (sub p 0 i (by omega), sub p i (l-i) (by omega))) := by
  intro x y he; ext z
  by_cases hz : z.1 ≤ i
  · have := congrFun (congrArg Prod.fst he) (⟨z.1,by omega⟩ : Fin (i+1))
    simpa [sub] using this
  · have h' : i+(z.1-i) = z.1 := by omega
    have := congrFun (congrArg Prod.snd he) (⟨z.1-i,by have := z.2; omega⟩ : Fin (l-i+1))
    simpa [sub,h'] using this

noncomputable def paths [Fintype V] (G : SimpleGraph V) (l : ℕ) : Finset (Word V l) := by
  classical exact univ.filter (Valid G)

@[simp] theorem mem_paths [Fintype V] {G : SimpleGraph V} {p : Word V l} : p ∈ paths G l ↔ Valid G p := by
  classical simp [paths]

noncomputable def fibers (s : Finset (Word V l)) (x y : V) : Finset (Word V l) := by
  classical exact s.filter (fun p => fst p=x ∧ lst p=y)

@[simp] theorem mem_fibers {s : Finset (Word V l)} {x y : V} {p : Word V l} : p ∈ fibers s x y ↔
    p∈s ∧ fst p=x ∧ lst p=y := by classical simp [fibers]

theorem fibers_le {s : Finset (Word V l)} {x y : V} : fibers s x y ⊆ s := by
  intro p hp; exact (mem_fibers.mp hp).1

theorem split_bound (s : Finset (Word V l)) (i : ℕ) (h : i≤l)
    (A : Finset (Word V i)) (B : Finset (Word V (l-i)))
    (ha : ∀ p ∈ s, sub p 0 i (by omega) ∈ A)
    (hb : ∀ p ∈ s, sub p i (l-i) (by omega) ∈ B) : s.card ≤ A.card * B.card := by
  classical
  rw [← card_product]
  exact card_le_card_of_injOn _ (fun p hp => mem_product.mpr ⟨ha p hp, hb p hp⟩)
    (sub_pair_injective (V:=V) l i h).injOn
end Erdos571.Seq
