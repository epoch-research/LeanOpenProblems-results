import Submission.BranchSpine
import Submission.FlagGraph
import Submission.Nested
import Submission.EdgeUnion

/-! # Realizing the flag configuration as a triangle in the split graph -/

namespace Erdos595Aux.FlagLift
open SimpleGraph FlagGraph
universe u

/-- Convert a coarse flag-arrow into an ordinary edge-arrow while excluding tetrahedra. -/
theorem positive_of_flagArrow (J : Type u) [LinearOrder J] [WellFoundedLT J] (H : SimpleGraph J)
    (hH : H.CliqueFree 3) (ha : FlagArrow J H) :
    ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧ EdgeUnion.Arrow G := by
  classical
  let D := J → Set J → Set J → ℕ
  obtain ⟨K,ord,wfK,er⟩ := FiniteER.exists_pair3 D
  let _ : LinearOrder K := ord
  let _ : WellFoundedLT K := wfK
  let I := J ×ₗ K
  let site (t : I) := (ofLex t).1
  let clock (t : I) := (ofLex t).2
  let Pack := K → K → Set J → Set J → ℕ
  obtain ⟨A,orda,nonemp,big⟩ := BranchSpine.exists_digits (I := I) Pack
  let _ : ∀ i, LinearOrder (A i) := orda
  let X := (i : I) → A i
  let _ : Nonempty X := ⟨fun i ↦ (nonemp i).some⟩
  let V := X × Set J × K
  let word (x : V) := x.1
  let flag (x : V) := x.2.1
  let idx (x : V) := x.2.2
  let G := graph H site clock word flag idx
  refine ⟨V,G,graph_cliqueFree_four hH,fun q ↦ ?_⟩
  let tab (r l : X) (i k : K) (P Q : Set J) := q (l,P,i) (r,Q,k)
  have huge : ∀ i (g : A i → BranchSpine.PairProbe Pack i), ∃ a b, a < b ∧
      (⊤ : SimpleGraph (A i)).Adj a b ∧ g a = g b := by
    intro i g
    obtain ⟨a,b,h,e⟩ := big i g
    exact ⟨a,b,h,h.ne,e⟩
  obtain ⟨b,hb⟩ := BranchSpine.pair_spine Pack A (fun _ ↦ ⊤) huge (X := X) (fun x ↦ x) tab
  obtain ⟨y,hg,ht⟩ := hb b rfl
  let F (i k : K) : D := fun j P Q ↦ q (b,P,i) (y (toLex (j,k)),Q,k)
  obtain ⟨k₀,k₁,k₂,k01,k12,E01,E02⟩ := er F
  obtain ⟨j,h,P,Q,S,jh,jP,hP,jS,gPQ,gPS,gSQ,dh₁,dh₂⟩ := ha (F k₀ k₂)
  let i : I := toLex (j,k₂)
  let v : I := toLex (h,k₁)
  have iv : i < v := Prod.Lex.lt_iff.mpr (Or.inl jh)
  let x : V := (b,P,k₀)
  let m : V := (y v,S,k₁)
  let z : V := (y i,Q,k₂)
  have gap (w : I) : Gap b (y w) w := ⟨fun t ht ↦ ((hg w).1 t ht).symm, (hg w).2.1⟩
  have gap' : Gap (y v) (y i) i := ⟨fun t ht ↦ ((gap v).1 t (ht.trans iv)).symm.trans ((gap i).1 t ht),
    ((gap v).1 i iv).symm.trans_lt (gap i).2⟩
  have xm : At H site clock word flag idx x m v := ⟨gap v,k01,rfl,hP,fun t _ ↦ gPS (site t)⟩
  have xz : At H site clock word flag idx x z i := ⟨gap i,k01.trans k12,rfl,jP,fun t _ ↦ gPQ (site t)⟩
  have mz : At H site clock word flag idx m z i := ⟨gap',k12,rfl,jS,fun t _ ↦ gSQ (site t)⟩
  refine ⟨x,m,z,xm.adj,xz.adj,mz.adj,?_,?_⟩
  · exact (congrFun (congrFun (congrFun E01 h) P) S).trans dh₁.symm
  · have mh := congrFun (congrFun (congrFun (congrFun (ht i v iv) k₁) k₂) S) Q
    exact (dh₁.trans dh₂).trans ((congrFun (congrFun (congrFun E02 j) S) Q).trans mh.symm)

/-- The actual witness graph. -/
theorem exists_witness : ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧ EdgeUnion.Arrow G := by
  obtain ⟨J,o,wo,H,hH,hA⟩ := Nested.exists_flag_arrow.{u}
  let _ : LinearOrder J := o
  let _ : WellFoundedLT J := wo
  exact positive_of_flagArrow J H hH hA

end Erdos595Aux.FlagLift
