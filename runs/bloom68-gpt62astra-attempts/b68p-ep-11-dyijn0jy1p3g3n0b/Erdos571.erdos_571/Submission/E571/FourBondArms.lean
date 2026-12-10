import Submission.E571.SponsorCore

/-! Row-wise actual-edge cores and labelled two-step arms for `j=3`. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical BigOperators
namespace Erdos571.Upper.FourBond
variable {V : Type*} {G : SimpleGraph V}

/-- A slice of a packing at fixed `(a,b)`. In particular, the interior pin
on the arm from `y` to `b` is injective in the *physical* first neighbor `y`.
The ban `X` on the pins is what permits use of the residual tag-degree cap. -/
structure Fan (G : SimpleGraph V) (X : Finset V) (a b : V) where
  states : Finset V
  pin : V → V
  head : ∀ y ∈ states, G.Adj a y
  first : ∀ y ∈ states, G.Adj y (pin y)
  last : ∀ y ∈ states, G.Adj (pin y) b
  clean : ∀ y ∈ states, pin y ∉ X
  distinct : Set.InjOn pin states

def Fan.restrict {X : Finset V} {a b : V} (f : Fan G X a b) (Y : Finset V) (hY : Y ⊆ f.states) : Fan G X a b where
  states := Y
  pin := f.pin
  head y hy := f.head y (hY hy)
  first y hy := f.first y (hY hy)
  last y hy := f.last y (hY hy)
  clean y hy := f.clean y (hY hy)
  distinct := f.distinct.mono hY

def emptyFan (G : SimpleGraph V) (X : Finset V) (a b : V) : Fan G X a b where
  states := ∅
  pin := id
  head := by simp
  first := by simp
  last := by simp
  clean := by simp
  distinct := by simp

/-- Convert link avoidance to as many clean, labelled arms as requested. -/
theorem fan_of_link (X : Finset V) {a b : V} {A : ℕ} (pass : Link G 3 A a b)
    (n : ℕ) (budget : X.card + 2*n ≤ A) : ∃ f : Fan G X a b, f.states.card = n := by
  classical
  induction n with
  | zero => exact ⟨emptyFan ..,rfl⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    let S := X ∪ f.states ∪ f.states.image f.pin
    have size : S.card ≤ A := (card_union_le ..).trans ((Nat.add_le_add (card_union_le ..) card_image_le).trans (by omega))
    obtain ⟨p,p₀,p₃,hp⟩ := pass S size
    let y := p 1; let z := p 2
    have hy : y ∉ S := hp 1 (by decide) (by decide)
    have hz : z ∉ S := hp 2 (by decide) (by decide)
    have hyf : y ∉ f.states := fun h => hy (mem_union_left _ (mem_union_right _ h))
    have hzp : z ∉ f.states.image f.pin := fun h => hz (mem_union_right _ h)
    let fn := Function.update f.pin y z
    have eq (v) (hv : v ∈ f.states) : fn v = f.pin v := Function.update_of_ne (show v ≠ y from fun h => hyf (h ▸ hv)) ..
    have new : fn y = z := Function.update_self ..
    refine ⟨{ states := insert y f.states, pin := fn, head := ?_, first := ?_, last := ?_, clean := ?_, distinct := ?_ },by simp [hyf,hf]⟩
    · intro v hv; rcases mem_insert.mp hv with rfl | h
      · exact p₀ ▸ p.toHom.map_adj (show (Path 3).Adj 0 1 from pathGraph_adj.mpr (Or.inl rfl))
      · exact f.head v h
    · intro v hv; rcases mem_insert.mp hv with rfl | h
      · rw [new]; exact p.toHom.map_adj (show (Path 3).Adj 1 2 from pathGraph_adj.mpr (Or.inl rfl))
      · rw [eq v h]; exact f.first v h
    · intro v hv; rcases mem_insert.mp hv with rfl | h
      · rw [new]; exact p₃ ▸ p.toHom.map_adj (show (Path 3).Adj 2 (Fin.last 3) from pathGraph_adj.mpr (Or.inl rfl))
      · rw [eq v h]; exact f.last v h
    · intro v hv; rcases mem_insert.mp hv with rfl | h
      · rw [new]; exact fun h => hz (mem_union_left _ (mem_union_left _ h))
      · rw [eq v h]; exact f.clean v h
    · intro v hv v' hv' he
      rcases mem_insert.mp hv with rfl | h <;> rcases mem_insert.mp hv' with rfl | h'
      · rfl
      · rw [new,eq _ h'] at he; exact (hzp (he ▸ mem_image_of_mem _ h')).elim
      · rw [eq _ h,new] at he; exact (hzp (he ▸ mem_image_of_mem _ h)).elim
      · rw [eq _ h,eq _ h'] at he; exact f.distinct h h' he

/-- `B` actual first edges remain, and **each** of their state endpoints has
`B` actual neighbors in the indicated point pool (not just auxiliary tags). -/
def Bright (G : SimpleGraph V) (X U : Finset V) (B : ℕ) (a b : V) : Prop :=
  ∃ f : Fan G X a b, B ≤ f.states.card ∧ ∀ y ∈ f.states, B ≤ (U.filter (G.Adj y)).card

/-- Peel the selected actual `a--y` edges for this tag. Taking the union of
these row cores is harmless: degree back into the whole pool is all a cell
state needs for its terminal incidences. No conditioning on a row core is
used in the original path count. -/
theorem bright_row [Fintype V] [DecidableEq V] (X U : Finset V) (b : V) {A B M C : ℕ} (hB : 0 < B)
    (row : M ≤ C * (U.filter (fun u => Link G 3 A u b)).card)
    (sphere : ((G.neighborFinset b).biUnion (fun z => G.neighborFinset z)).card ≤ M)
    (budget : X.card + 2*(2*C*B+B) ≤ A) :
    M ≤ 2*C * (U.filter (fun u => Bright G X U B u b)).card := by
  classical
  let P := U.filter fun u => Link G 3 A u b
  let S := (G.neighborFinset b).biUnion (fun z => G.neighborFinset z)
  let J := 2*C*B
  have fs (u : V) : ∃ f : Fan G X u b, u ∈ P → f.states.card = J+B := by
    by_cases h : u ∈ P
    · obtain ⟨f,hf⟩ := fan_of_link X (mem_filter.mp h).2 (J+B) budget
      exact ⟨f,fun _ => hf⟩
    · exact ⟨emptyFan ..,fun hh => (h hh).elim⟩
  choose f hf using fs
  have sub (u) : (f u).states ⊆ S := by
    intro y hy
    exact mem_biUnion.mpr ⟨(f u).pin y,(G.mem_neighborFinset ..).mpr ((f u).last _ hy).symm,
      (G.mem_neighborFinset ..).mpr ((f u).first _ hy).symm⟩
  let R (u y : V) := y ∈ (f u).states
  let _dec (u y : V) : Decidable (R u y) := Classical.propDecidable _
  obtain ⟨P',hP,S',_,left,right,loss⟩ := SponsorCore.peel R P S B J (by
    intro u hu
    rw [← hf u hu]; exact card_le_card (fun y hy => mem_filter.mpr ⟨sub u hy,hy⟩))
  have lost : 2*C*(P \ P').card ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ hB
    calc
      _ = J * (P \ P').card := by dsimp [J]; ring
      _ ≤ B*S.card := loss
      _ ≤ M*B := (Nat.mul_le_mul_left _ sphere).trans_eq (Nat.mul_comm ..)
  have enough : M ≤ 2*C*P'.card := by
    have count := card_sdiff_add_card_eq_card hP
    change M ≤ C*P.card at row
    nlinarith only [lost,row,congrArg (fun n : ℕ => 2*C*n) count]
  apply enough.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro u hu
  have mem := (mem_filter.mp (hP hu)).1
  let Y := S'.filter (R u)
  let fan := (f u).restrict Y (fun _ h => (mem_filter.mp h).2)
  refine mem_filter.mpr ⟨mem,fan,left u hu,?_⟩
  intro y hy
  apply (right y (mem_filter.mp (show y ∈ Y from hy)).1).trans (card_le_card ?_)
  intro a ha; obtain ⟨ha,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨(mem_filter.mp (hP ha)).1,((f a).head _ he).symm⟩

end Erdos571.Upper.FourBond
