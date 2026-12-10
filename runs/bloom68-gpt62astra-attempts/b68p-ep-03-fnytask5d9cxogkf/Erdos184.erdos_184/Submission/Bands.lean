import Submission.Port
import Submission.Fans

/-! The data retained by splitting at original-degree scales. -/
namespace EG
open Finset

/-- Sum the costs of partitions of a disjoint family. -/
theorem Pay.biUnion {V ι : Type*} [DecidableEq V] {I : Finset ι} {L : ι → Ed V} {k : ι → ℕ}
    (hd : (I : Set ι).PairwiseDisjoint L) (h : ∀ i ∈ I, Pay (L i) (k i)) :
    Pay (I.biUnion L) (∑ i ∈ I, k i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Pay.empty (V := V))
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have hh := Set.pairwiseDisjoint_insert.mp (by simpa only [Finset.coe_insert] using hd)
    apply (h i (mem_insert_self ..)).add (ih hh.1 (fun j hj => h j (mem_insert_of_mem hj)))
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hy
    have hne : j ≠ i := fun he => hi (he ▸ hj)
    exact Finset.disjoint_left.mp (hd (mem_insert_self ..) (mem_insert_of_mem hj) hne.symm) hx hxj

namespace Bands
/-- `t` is the 512th root of the lower end of band `i`. -/
def t (i : ℕ) : ℕ := 1024 ^ (2 ^ i)
def D (i : ℕ) : ℕ := t i ^ 16
def K (i : ℕ) : ℕ := t i ^ 1024

def arcEdges {V : Type*} [DecidableEq V] (T : Finset (V × V)) : Ed V := T.image (fun e => s(e.1,e.2))

def farH {V : Type*} [DecidableEq V] {m : ℕ} (H : Fin m → Finset V) (i : Fin m) : Finset V :=
  (univ.filter (fun j : Fin m => (i:ℕ)+7 ≤ (j:ℕ))).biUnion H

variable {V : Type*} [DecidableEq V] [Fintype V]
/-- `comp` is the local graph for a band. `far` records oriented edges to far, sparse receivers.
`c`, `f` are disjoint reservations for the two types of calls. -/
structure Setup (E : Ed V) (m : ℕ) where
  W : Fin m → Finset V
  H : Fin m → Finset V
  A : Fin m → Finset V
  c : V → Finset V
  f : V → Finset V
  comp : Fin m → Ed V
  far : Fin m → Finset (V × V)
  disjW : Pairwise fun i j => Disjoint (W i) (W j)
  orderSum : ∑ i, (A i).card ≤ 8 * Fintype.card V
  smallH : ∀ i, (H i).card * D i ^ 8 ≤ 2 * Fintype.card V
  fans : Fans E (fun v => c v ∪ f v)
  split : ∀ v, Disjoint (c v) (f v)
  off : ∀ v, (∀ i, v ∉ W i) → c v ∪ f v = ∅
  ports : ∀ i v, v ∈ W i → c v ∪ f v ⊆ H i ∧ (c v).card = D i ∧ (f v).card = 7 * D i
  own : ∀ i, W i ⊆ A i
  compactOn : ∀ i, On (comp i) (A i)
  compactHits : ∀ i, Port.Hits (comp i) (W i)
  compactSize : ∀ i, (comp i).card ≤ (A i).card * K i
  farEnds : ∀ i e, e ∈ far i → e.1 ∈ W i ∧ ∃ j : Fin m, (i:ℕ)+7 ≤ j ∧ e.2 ∈ W j
  farOut : ∀ i v, ((far i).filter (fun e => e.1 = v)).card ≤ K i
  farIn : ∀ i v, ((far i).filter (fun e => e.2 = v)).card ≤ K i
  splitPrimary : ∀ i, Disjoint (comp i) (arcEdges (far i))
  primaryDisj : Pairwise fun i j => Disjoint (comp i ∪ arcEdges (far i)) (comp j ∪ arcEdges (far j))
  primarySub : ∀ i, comp i ∪ arcEdges (far i) ⊆ E \ Port.fanPool univ (fun v => c v ∪ f v)
  otherSmall : (E \ ((univ.biUnion (fun i => comp i ∪ arcEdges (far i))) ∪
      Port.fanPool univ (fun v => c v ∪ f v))).card ≤ t 0 ^ 512 * Fintype.card V

end Bands
end EG
