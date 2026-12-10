import Submission.E571.FourBondArms
import Submission.E571.FourBondPeel
import Submission.E571.LinkTools

/-! Physically fresh traversals in the peeled tag system. An outgoing arm
is obstructed by **tag ends**, not by the number of walks through a pin.
An incoming arm uses injectivity of the pins in one fixed packing. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical BigOperators
namespace Erdos571.Upper.FourBond
variable {I V : Type*} {G : SimpleGraph V}

/-- Operational interface for growing the internal cell forest. A step picks
a new cell state, not a link to a preassigned state. In contrast, all terminal
links really are available to the fixed reserved terminal labels. -/
structure Moves (I : Type*) (G : SimpleGraph V) (P : ℕ) where
  anchor : I ↪ V
  terminal : I ↪ V
  separate : ∀ x y, anchor x ≠ terminal y
  live : I → V → Prop
  spoke : ∀ x y, live x y → G.Adj y (anchor x)
  start : ∀ x (S : Finset V), S.card ≤ P → ∃ y ∉ S, live x y
  step : ∀ x x' y, live x y → ∀ S : Finset V, S.card ≤ P → ∃ p : (Path 4).Copy G,
    p 0 = y ∧ live x' (p (Fin.last 4)) ∧ ∀ i ≠ 0, p i ∉ S
  finish : ∀ x y, live x y → ∀ v, y ≠ terminal v → Link G 4 P y (terminal v)

private theorem fresh_pin (Y S : Finset V) (f : V → V) (hi : Set.InjOn f Y) (h : 2*S.card < Y.card) :
    ∃ y ∈ Y, y ∉ S ∧ f y ∉ S := by
  classical
  let Z := Y.filter (fun y => f y ∈ S)
  have hs : Z.card ≤ S.card := by
    rw [← card_image_of_injOn (hi.mono (show Z ⊆ Y from filter_subset ..))]
    exact card_le_card (by rintro _ hv; obtain ⟨y,hy,rfl⟩ := mem_image.mp hv; exact (mem_filter.mp hy).2)
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card (t := Y) (s := S ∪ Z) ((card_union_le S Z).trans_lt (by omega))
  exact ⟨y,hy,fun e => hn (mem_union_left _ e),fun e => hn (mem_union_right _ (mem_filter.mpr ⟨hy,e⟩))⟩

/-- One pin blocks at most `N` neighbor tags (or none if in `X`, since the
chosen pin is clean). Also forbid a tag from being the banned vertex itself. -/
private theorem forward_arm {X W T : Finset V} (hT : T ⊆ W) {a y : V} (F : ∀ b, Fan G X a b)
    (S : Finset V) {N : ℕ} (cap : ∀ z ∉ X, (W.filter (G.Adj z)).card ≤ N)
    [dec : DecidablePred (fun b => y ∈ (F b).states)]
    (high : (N+1)*S.card < (T.filter (fun b => y ∈ (F b).states)).card) :
    ∃ b ∈ T, y ∈ (F b).states ∧ b ∉ S ∧ (F b).pin y ∉ S := by
  classical
  let blocks (z : V) := if z ∈ X then ∅ else W.filter (G.Adj z)
  have card (z) : (blocks z).card ≤ N := by by_cases h : z ∈ X <;> simp [blocks,h,cap]
  have small : (S ∪ S.biUnion blocks).card ≤ (N+1)*S.card := (card_union_le ..).trans
    ((Nat.add_le_add_left (card_biUnion_le_card_mul S blocks N (fun z _ => card z)) _).trans_eq (by ring))
  obtain ⟨b,hb,free⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt high)
  obtain ⟨hb,inc⟩ := mem_filter.mp hb
  refine ⟨b,hb,inc,fun h => free (mem_union_left _ h),fun h => ?_⟩
  apply free (mem_union_right _ (mem_biUnion.mpr ⟨(F b).pin y,h,?_⟩))
  dsimp only [blocks]; rw [if_neg ((F b).clean _ inc)]; exact mem_filter.mpr ⟨hT hb,(F b).last _ inc⟩

private def fourPath (v z b w y : V) (h₁ : G.Adj v z) (h₂ : G.Adj z b)
    (h₃ : G.Adj b w) (h₄ : G.Adj w y) (hn : [v,z,b,w,y].Nodup) : (Path 4).Copy G :=
  (PathTools.ofSteps (fun i : Fin 5 => [v,z,b,w,y].get i) (by
    intro i; fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄)).toCopy
    (List.nodup_iff_injective_get.mp hn)

/-- Convert the surviving labelled row graphs to local routing rules. -/
theorem moves_of_fans [Fintype I] [Fintype V] {P A L B Q N : ℕ} {X U W W₀ : Finset V}
    (a r : I ↪ V) (sep : ∀ i j, a i ≠ r j) (F : ∀ i b, Fan G X (a i) b)
    (sub : W ⊆ W₀) (cap : ∀ z ∉ X, (W₀.filter (G.Adj z)).card ≤ N)
    (rich : ∀ i b, b ∈ W → Q+L ≤ (F i b).states.card)
    (actual : ∀ i b, b ∈ W → ∀ y ∈ (F i b).states, B ≤ (U.filter (G.Adj y)).card)
    (pass : ∀ u ∈ U, ∀ i, Link G 3 A u (r i))
    (mass : L*(∑ i, (G.neighborFinset (a i)).card) < Q*W.card)
    (fwd : (N+1)*(P+1) < L) (back : 2*(P+3) < L) (tail : P < B) (budget : P+1 ≤ A) : Nonempty (Moves I G P) := by
  classical
  let R (i : I) (y b : V) := y ∈ (F i b).states
  let _dec (i : I) (y b : V) : Decidable (R i y b) := Classical.propDecidable _
  obtain ⟨T,hT,hne,rev⟩ := group_peel (fun i => G.neighborFinset (a i)) W R L Q (by
    intro i b hb; apply (rich i b hb).trans (card_le_card ?_)
    intro y hy; exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr ((F i b).head _ hy),hy⟩) mass
  let live (i : I) (y : V) := G.Adj (a i) y ∧ L ≤ (T.filter (R i y)).card
  let choices (i : I) (b : V) := (G.neighborFinset (a i)).filter (fun y => R i y b ∧ L ≤ (T.filter (R i y)).card)
  have info {i b y} (hy : y ∈ choices i b) : y ∈ (F i b).states ∧ live i y :=
    ⟨(mem_filter.mp hy).2.1,(G.mem_neighborFinset ..).mp (mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩
  have deg (i b) (hb : b ∈ T) : L ≤ (choices i b).card := rev i b hb
  refine ⟨{
    anchor := a
    terminal := r
    separate := sep
    live := live
    spoke := fun _ _ h => h.1.symm
    start := ?_
    step := ?_
    finish := ?_ }⟩
  · intro i S hs; obtain ⟨b,hb⟩ := hne
    obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le (by omega : S.card < L) (deg i b hb))
    exact ⟨y,hn,(info hy).2⟩
  · intro i j y hy S hs
    let S' := insert y S
    have small : S'.card ≤ P+1 := (card_insert_le ..).trans (by omega)
    obtain ⟨b,hb,hinc,hbS,hzS⟩ := forward_arm (y := y) (dec := _dec i y) (hT.trans sub) (F i) S' cap
      (((Nat.mul_le_mul_left _ small).trans_lt fwd).trans_le hy.2)
    let z := (F i b).pin y
    let S'' := insert b (insert z S')
    have sz : S''.card ≤ P+3 := (card_insert_le ..).trans (by have := card_insert_le z S'; omega)
    obtain ⟨u,hu,huS,hpS⟩ := fresh_pin (choices j b) S'' (F j b).pin
      ((F j b).distinct.mono (fun _ h => (info h).1)) (((Nat.mul_le_mul_left 2 sz).trans_lt back).trans_le (deg j b hb))
    let v := (F j b).pin u
    have e₁ := (F i b).first y hinc
    have e₂ := (F i b).last y hinc
    have e₃ := ((F j b).last u (info hu).1).symm
    have e₄ := ((F j b).first u (info hu).1).symm
    change G.Adj y z at e₁; change G.Adj z b at e₂; change G.Adj b v at e₃; change G.Adj v u at e₄
    change z ∉ S' at hzS; change v ∉ S'' at hpS
    simp only [S'',S',mem_insert,not_or] at hbS hzS huS hpS
    have nodup : [y,z,b,v,u].Nodup := by simp_all [ne_comm,e₄.ne,e₂.ne]
    let p := fourPath y z b v u e₁ e₂ e₃ e₄ nodup
    refine ⟨p,rfl,(info hu).2,?_⟩
    intro l hl; fin_cases l
    · contradiction
    · exact hzS.2
    · exact hbS.2
    · exact hpS.2.2.2
    · exact huS.2.2.2
  · intro i y hy j hn
    obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < L) hy.2)
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    exact Link.of_neighbors hn (U.filter (G.Adj y)) (tail.trans_le (actual i b (hT hb) y he))
      (fun u hu => ⟨(mem_filter.mp hu).2,(pass u (mem_filter.mp hu).1 j).mono_threshold budget⟩)

end Erdos571.Upper.FourBond
