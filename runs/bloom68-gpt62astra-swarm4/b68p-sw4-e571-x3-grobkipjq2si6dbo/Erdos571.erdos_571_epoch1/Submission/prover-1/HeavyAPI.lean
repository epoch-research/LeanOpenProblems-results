import FormalConjecturesUtil

/-! Sequence-based interface for short-path lightness and double-hub subdivisions. -/

namespace Erdos571.Heavy
open SimpleGraph Finset
abbrev Seq (V : Type*) (j : ℕ) := Fin (j+1) → V

def Follows {V : Type*} (G : SimpleGraph V) {j : ℕ} (p : Seq V j) : Prop :=
  ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

def segment {V : Type*} {j : ℕ} (p : Seq V j) (o l : ℕ) (ho : o+l ≤ j) : Seq V l :=
  fun i ↦ p ⟨o+i.val, by omega⟩

def Rich {V : Type*} (G : SimpleGraph V) (j L : ℕ) (a b : V) : Prop :=
  ∀ S : Finset V, S.card ≤ L → ∃ p : Seq V j,
    Follows G p ∧ Function.Injective p ∧ p 0 = a ∧ p (Fin.last j) = b ∧
      ∀ i : Fin (j+1), i.val ≠ 0 → i.val ≠ j → p i ∉ S

structure DoubleHub {V : Type*} (G : SimpleGraph V) (k s : ℕ) where
  hub : Bool → V
  branch : Bool × Fin s → V
  route : Fin s → Fin s → Seq V k
  adj_hub : ∀ b i, G.Adj (hub b) (branch (b,i))
  follows : ∀ i j, Follows G (route i j)
  start : ∀ i j, route i j 0 = branch (false,i)
  finish : ∀ i j, route i j (Fin.last k) = branch (true,j)
  inj : Function.Injective (Sum.elim hub (Sum.elim branch (fun (p : (Fin s × Fin s) × Fin (k-1)) ↦
    route p.1.1 p.1.2 ⟨p.2.val+1, by have := p.2.isLt; omega⟩)))

open scoped Classical in
def LightFamilies {V : Type*} [Fintype V] (G : SimpleGraph V) (k D B K : ℕ) : Prop :=
  ∃ light : (j : ℕ) → Finset (Seq V j),
    (∀ {j}, 1 ≤ j → j ≤ k → ∀ a b : V,
      ((light j).filter fun p ↦ p 0 = a ∧ p (Fin.last j) = b).card ≤ B) ∧
    (∀ {j}, 1 ≤ j → j ≤ k →
      K * ((Finset.univ.filter (fun p : Seq V j ↦
        Follows G p ∧ Function.Injective p ∧ p ∉ light j))).card ≤ Fintype.card V * D^j)
end Erdos571.Heavy
