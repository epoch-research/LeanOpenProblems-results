import Submission.E713.PFLRaw

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Fiber bounds before the color cut. Owners remain ordered. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PFL
variable {V : Type} [Fintype V] {G : SimpleGraph V} {a : ℕ}

/-- Restricting the index set, and then imposing a stronger test, cannot increase a fiber. -/
lemma num_sub {I : Type} [Finite I] {P : I → Prop} {p : Subtype P → Prop} {q : I → Prop}
    (hp : ∀ i, p i → q i.val) : num p ≤ num q :=
  Nat.card_le_card_of_injective (fun i ↦ (⟨i.val.val,hp _ i.property⟩ : Subtype q))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Subtype q ↦ z.val) h)))

/-- A specified pair of roles identifies a reserved pair. Its two ordered
owner coordinates both lie in the common neighborhood of the roles, and
within any one owner the reserved pair can occur only once. -/
theorem rows_bound (f g : Raw G a → V) (b : ℕ)
    (uses : ∀ i, (f i,g i) ∈ i.t.foot) (bound : ∀ i, code G (f i,g i) ≤ b) (v u : V) :
    num (fun i ↦ f i = v ∧ g i = u) ≤ b^2 := by
  let I := {i : Raw G a // f i = v ∧ g i = u}
  change Nat.card I ≤ _
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr hn =>
    have hb : code G (v,u) ≤ b := by
      obtain ⟨i⟩ := hn; simpa only [i.property.1, i.property.2] using bound i.val
    have use (i : I) : (v,u) ∈ i.val.t.foot := by
      simpa only [i.property.1, i.property.2] using uses i.val
    let N := G.commonNeighbors v u
    have hs (i : I) : i.val.q.1 ∈ N ∧ i.val.q.2 ∈ N := by
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (use i)
      have h1 := i.val.adj_of_point hx
      have h2 := i.val.adj_of_point hy
      exact ⟨G.mem_commonNeighbors.mpr ⟨h1.1,h2.1⟩, G.mem_commonNeighbors.mpr ⟨h1.2,h2.2⟩⟩
    let tag (i : I) : N × N := (⟨i.val.q.1,(hs i).1⟩,⟨i.val.q.2,(hs i).2⟩)
    have inj : Function.Injective tag := by
      intro i j h
      apply Subtype.ext
      exact Raw.eq_of_pair (congrArg (fun k : N × N ↦ (k.1.val,k.2.val)) h) (use i) (use j)
    calc
      _ ≤ Nat.card (N × N) := Nat.card_le_card_of_injective tag inj
      _ = code G (v,u)^2 := by rw [Nat.card_prod, sq]
      _ ≤ _ := Nat.pow_le_pow_left hb 2

/-- With a resource and a row specified, an ordered owner is determined by
one of two orientations and a neighbor of the row. Inside that owner's full
neighborhood encode the wedge by any second row: the two rows reserve a pair. -/
theorem resource_bound (v u : V) :
    num (fun i : Raw G a ↦ (i.q.1 = v ∨ i.q.2 = v) ∧ u ∈ i.t.points) ≤ 2 * Dmax G * umax G := by
  let I := {i : Raw G a // (i.q.1 = v ∨ i.q.2 = v) ∧ u ∈ i.t.points}
  let N := G.neighborFinset u
  let U := (({v} : Finset V) ×ˢ N) ∪ (N ×ˢ ({v} : Finset V))
  let T := owners G ∩ U
  have hT : T.card ≤ 2 * Dmax G := calc
    T.card ≤ U.card := card_le_card inter_subset_right
    _ ≤ _ := card_union_le _ _
    _ = 2 * G.degree u := by simp [N,two_mul]
    _ ≤ _ := Nat.mul_le_mul_left 2 (degree_le_D G u)
  have key (i : I) : i.val.q ∈ T := by
    have adj := i.val.adj_of_point i.property.2
    refine mem_inter.mpr ⟨i.val.high,?_⟩
    rcases i.property.1 with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h,(G.mem_neighborFinset _ _).mpr adj.2⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.1,mem_singleton.mpr h⟩)
  let other (i : I) := if u = i.val.t.x then i.val.t.y else i.val.t.x
  have joined (i : I) : (u,other i) ∈ i.val.t.foot := by
    refine mem_offDiag.mpr ⟨i.property.2,?_,?_⟩
    · by_cases hx : u = i.val.t.x <;> simp [other,hx,Triple.points]
    · by_cases hx : u = i.val.t.x
      · simpa [other,hx] using i.val.wedge.ne
      · simp [other,hx]
  let Labels := Σ q : ↥T, G.commonNeighbors q.val.1 q.val.2
  let tag (i : I) : Labels := ⟨⟨i.val.q,key i⟩,⟨other i,Set.mem_toFinset.mp
    (i.val.in_hood (mem_offDiag.mp (joined i)).2.1)⟩⟩
  have inj : Function.Injective tag := by
    intro i j h
    have hq : i.val.q = j.val.q := congrArg (fun k : Labels ↦ k.1.val) h
    have ho : other i = other j := congrArg (fun k : Labels ↦ k.2.val) h
    exact Subtype.ext (Raw.eq_of_pair hq (joined i) (by rw [ho]; exact joined j))
  have hcount : Nat.card Labels ≤ T.card * umax G := calc
    Nat.card Labels = ∑ q : ↥T, code G q.val := Nat.card_sigma
    _ ≤ ∑ _ : ↥T, umax G := by
      apply sum_le_sum; intro q _
      have hq : q.val ∈ pairs V := (mem_filter.mp (mem_inter.mp q.property).1).1
      exact le_sup (f := code G) hq
    _ = _ := by simp
  exact (Nat.card_le_card_of_injective tag inj).trans (hcount.trans (Nat.mul_le_mul_right _ hT))

end Erdos713Partial.Prism.PFL
