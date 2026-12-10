import Submission.SplitApexForcingConnectors

/-! # One dense physical relation with packed whole-envelope connectors -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta Rich
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

 theorem SafePacking.mono {ell Λ : ℕ} {x y : V} {Z U : Finset V}
    (h : SafePacking (G := G) ell Λ x y Z) (hU : U ⊆ Z) :
    SafePacking (G := G) ell Λ x y U := by
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,fun i => ⟨(hp i).1,(hp i).2.1,(hp i).2.2.mono_right hU⟩,hd⟩

variable {F : ℕ → ℕ} {a K R S A d M r : ℕ}
variable {H : RichFamily G F a (K*d) R S A d}

/-- Each used tip sees a fixed positive fraction of the SAME right reservoir. -/
theorem Fan.tip_density (Z : Fan H M r) (hA : 0 < A) (hK : 0 < K)
    (hmax : ∀ v, G.degree v ≤ K*d) (hd : 2*A ≤ d)
    (y : V) (hy : y ∈ H.Y) :
    Z.right.card ≤ (2*A*K)*(rightNeighbors G H.paths y ∩ Z.right).card := by
  have hright : Z.right.card ≤ K*d := (card_le_card Z.right_subset_X).trans (H.X_card hmax)
  have hydeg := Z.right_degree y hy
  have hne : 0 < (rightNeighbors G H.paths y ∩ Z.right).card := by nlinarith
  have hd' : d ≤ 2*A*(rightNeighbors G H.paths y ∩ Z.right).card := by nlinarith
  exact hright.trans (by nlinarith [Nat.mul_le_mul_left K hd'])

/-- The relation is on actual child and right vertices. Subtypes are merely
finite indexing; all connector certificates live in the original host. -/
structure FanRelation (Z : Fan H M r) (ell Λ B : ℕ) where
  neighbors : Z.children → Finset V
  subset_right : ∀ p, neighbors p ⊆ Z.right
  dense : ∀ p, Z.right.card ≤ B*(neighbors p).card
  packing : ∀ p x, x ∈ neighbors p →
    SafePacking (G := G) ell Λ p.val x (Z.ledger ∪ Z.right)

/-- A popular-tip relation for each reserved child, including the terminal
branch `h=0` without any fictitious suffix. -/
theorem child_relation {h N Λ : ℕ} (Z : Fan H M (fanDepth a h))
    (ha : 0 < a) (hA : 0 < A) (hK : 0 < K) (hΛ : 0 < Λ) (hRS : R ≤ S)
    (hmax : ∀ v, G.degree v ≤ K*d) (hd : 2*A ≤ d)
    (hN : 2*(2*A*K)*Λ ≤ N)
    (hR : (a+1)+1+M+N*h+h+1 < R)
    (hS : (a+1)+1+M+N*(h+1)+Λ*a < S)
    (p : Z.children) :
    ∃ X ⊆ Z.right, Z.right.card ≤ (2*(2*A*K))*X.card ∧
      ∀ x ∈ X, SafePacking (G := G) (h+(a+1)) Λ p.val x (Z.ledger ∪ Z.right) := by
  have hZ : Z.ledger.card ≤ (a+1)+1+M := Z.ledger_card.trans (by have := Z.depth_le; omega)
  by_cases hzero : h = 0
  · have hpY : p.val ∈ H.Y := by
      have hh := Z.child_tailStart p.val p.property
      simpa [RichFamily.TailStart,hzero] using hh
    let X := rightNeighbors G H.paths p.val ∩ Z.right
    refine ⟨X,inter_subset_right,?_,?_⟩
    · have hh := Z.tip_density hA hK hmax hd p.val hpY
      change Z.right.card ≤ 2*(2*A*K)*X.card
      nlinarith
    · intro x hx
      have hcert := H.terminal_connectors (Λ := Λ) x p.val (mem_inter.mp hx).1 Z.ledger (by omega)
      have hsub : Z.ledger ∪ Z.right ⊆ Z.ledger ∪ H.X := union_subset_union Subset.rfl Z.right_subset_X
      simpa only [hzero,Nat.zero_add] using hcert.mono hsub
  · have hh : 0 < h := by omega
    obtain ⟨P⟩ := tail_pack H ha hRS h N p.val (Z.child_tailStart p.val p.property)
      (Z.child_nonzero p.val p.property) Z.ledger (by omega)
    let rel (i : Fin N) (x : V) := x ∈ rightNeighbors G H.paths (P.path i).last
    let X := Z.right.filter (fun x => Λ ≤ (univ.filter (fun i => rel i x)).card)
    have hrow (i : Fin N) (_hi : i ∈ (univ : Finset (Fin N))) :
        Z.right.card ≤ (2*A*K)*(Z.right.filter (rel i)).card := by
      have heq : Z.right.filter (rel i) = rightNeighbors G H.paths (P.path i).last ∩ Z.right := by
        ext x; simp [rel,and_comm]
      rw [heq]
      exact Z.tip_density hA hK hmax hd _ (P.tip i)
    refine ⟨X,filter_subset _ _,?_,?_⟩
    · convert high_right_density univ Z.right rel (2*A*K) Λ (by positivity) hΛ
        (by simpa using hN) (by
          intro i hi
          convert hrow i hi using 1
          congr 2
          ext x
          simp) using 1
      congr 2
      ext x
      simp only [X,mem_filter]
      constructor <;> rintro ⟨hx,hpop⟩ <;> refine ⟨hx,?_⟩ <;>
        convert hpop using 1 <;> congr 1 <;> ext i <;> simp only [mem_filter]
    · intro x hx
      have hxR := (mem_filter.mp hx).1
      have hxpop := (mem_filter.mp hx).2
      exact (H.tail_connectors hh P (Z.right_subset_X hxR) hxpop (by omega)).mono
        (union_subset_union Subset.rfl Z.right_subset_X)

/-- One single relation, one common-prefix apex, and one reference apex work
for every relation edge. The per-edge packed certificates may overlap. -/
theorem fan_relation {h N Λ : ℕ} (Z : Fan H M (fanDepth a h))
    (ha : 0 < a) (hA : 0 < A) (hK : 0 < K) (hΛ : 0 < Λ) (hRS : R ≤ S)
    (hmax : ∀ v, G.degree v ≤ K*d) (hd : 2*A ≤ d)
    (hN : 2*(2*A*K)*Λ ≤ N)
    (hR : (a+1)+1+M+N*h+h+1 < R)
    (hS : (a+1)+1+M+N*(h+1)+Λ*a < S) :
    Nonempty (FanRelation Z (h+(a+1)) Λ (2*(2*A*K))) := by
  have hc := child_relation Z ha hA hK hΛ hRS hmax hd hN hR hS
  choose X hX hdense hpack using hc
  exact ⟨⟨X,hX,hdense,hpack⟩⟩

end Erdos571.SplitApex.Forcing
