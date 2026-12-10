import Submission.E713.PackCore

/-! # Dropping the edge condition on the pivots

At a port edge `xv`, let `a,b` be the two incoming relation degrees. The number
of joined choices at that edge is at most both `a Δ` and `b Δ`. Cauchy--Schwarz
therefore gives a lower bound on the *unrestricted* pivot mass `∑ a b`, without
rounding any incoming-degree cutoffs.
-/
namespace E713.Pack.Link
open Finset SimpleGraph Gadget

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K : ℕ}

theorem count_product {α β : Type*} (A : Finset α) (B : Finset β) (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    ((A ×ˢ B).filter fun t => p t.1 t.2).card = ∑ a ∈ A, (B.filter (p a)).card := by
  classical
  simp only [card_filter, sum_product]

open scoped Classical in
noncomputable def rectEdges (G : SimpleGraph V) (A B : Finset V) :=
  (A ×ˢ B).filter fun t => G.Adj t.1 t.2

noncomputable def arcs (G : SimpleGraph V) := rectEdges G univ univ

@[simp] theorem mem_arcs {p : V × V} : p ∈ arcs G ↔ G.Adj p.1 p.2 := by
  classical
  simp [arcs,rectEdges]

theorem rect_left (win : Window G R K) (A B : Finset V) :
    (rectEdges G A B).card ≤ A.card*(K*R) := by
  classical
  rw [rectEdges,count_product A B G.Adj]
  have pt (a : V) : (B.filter (G.Adj a)).card ≤ K*R :=
    (card_le_card (show B.filter (G.Adj a) ⊆ G.neighborFinset a from
      fun _ h => (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2)).trans (win.max_deg a)
  simpa using sum_le_sum (s := A) fun a _ => pt a

theorem rect_right (win : Window G R K) (A B : Finset V) :
    (rectEdges G A B).card ≤ B.card*(K*R) := by
  classical
  apply le_trans _ (rect_left win B A)
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨a,b⟩ h; obtain ⟨hab,adj⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hab).symm,adj.symm⟩
  · exact Prod.swap_injective.injOn

theorem arc_cap (win : Window G R K) : (arcs G).card ≤ K*R^3 := calc
  _ ≤ Fintype.card V*(K*R) := by simpa [arcs] using rect_left win univ univ
  _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (K*R) win.card_le]

open scoped Classical in
noncomputable def incoming (S : Finset (V × V)) (x : V) := univ.filter fun u => (u,x) ∈ S

@[simp] theorem mem_incoming {S : Finset (V × V)} {u x : V} : u ∈ incoming S x ↔ (u,x) ∈ S := by
  classical
  simp [incoming]

noncomputable def box (E : Bottom G) (T : TopSupply G) (e : V × V) :=
  incoming E.rel e.1 ×ˢ incoming T.rel e.2

private noncomputable def adjacent (E : Bottom G) (T : TopSupply G) (e : V × V) :=
  rectEdges G (incoming E.rel e.1) (incoming T.rel e.2)

/-- Re-index the same four labels: first by the top pair and its child, then
by the directed port edge and its adjacent pivot pair. -/
private theorem joined_eq (E : Bottom G) (T : TopSupply G) :
    (∑ q ∈ T.rel, (children G E q).card) = ∑ e ∈ arcs G, (adjacent E T e).card := by
  classical
  let P (q p : V × V) := G.Adj q.1 p.1 ∧ G.Adj q.2 p.2
  let S (e d : V × V) := (d.1,e.1) ∈ E.rel ∧ (d.2,e.2) ∈ T.rel
  have same (e : V × V) : (arcs G).filter (S e) = adjacent E T e := by
    ext d; simp only [S,adjacent,rectEdges,mem_filter,mem_product,mem_arcs,mem_incoming]; tauto
  have ch (q : V × V) : children G E q = E.rel.filter (P q) := by
    ext p; simp only [children,P,mem_filter]
  calc
    _ = ((T.rel ×ˢ E.rel).filter fun t => P t.1 t.2).card := by
      simp_rw [ch]; exact (count_product T.rel E.rel P).symm
    _ = ((arcs G ×ˢ arcs G).filter fun t => S t.1 t.2).card := by
      apply card_nbij' (fun (q,p) => ((p.2,q.2),(p.1,q.1))) (fun (e,d) => ((d.2,e.2),(d.1,e.1)))
      · rintro ⟨⟨y,v⟩,u,x⟩ h
        simp only [mem_coe,mem_filter,mem_product,P,S,mem_arcs] at h ⊢
        exact ⟨⟨h.2.2.symm,h.2.1.symm⟩,h.1.2,h.1.1⟩
      · rintro ⟨⟨x,v⟩,u,y⟩ h
        simp only [mem_coe,mem_filter,mem_product,P,S,mem_arcs] at h ⊢
        exact ⟨⟨h.2.2,h.2.1⟩,h.1.2.symm,h.1.1.symm⟩
      · intro _ _; rfl
      · intro _ _; rfl
    _ = _ := by rw [count_product (arcs G) (arcs G) S]; simp_rw [same]

theorem box_mass (win : Window G R K) {E : Bottom G} {T : TopSupply G}
    (supply : T.Loaded G E R K) (pos : 0 < R) : R^7 ≤ K^5 * ∑ e ∈ arcs G, (box E T e).card := by
  classical
  let f (e : V × V) := (adjacent E T e).card
  have pt (e : V × V) : f e ^ 2 ≤ (K*R)^2 * (box E T e).card := by
    dsimp only [box,f,adjacent]; rw [card_product]
    nlinarith only [Nat.mul_le_mul (rect_left win (incoming E.rel e.1) (incoming T.rel e.2))
      (rect_right win (incoming E.rel e.1) (incoming T.rel e.2))]
  have sm : (∑ e ∈ arcs G, f e ^ 2) ≤ (K*R)^2 * ∑ e ∈ arcs G, (box E T e).card := by
    simpa only [mul_sum] using sum_le_sum (s := arcs G) fun e _ => pt e
  have low : R^6 ≤ K * ∑ e ∈ arcs G, f e := (joined_eq E T) ▸ supply.joined
  have cs : (∑ e ∈ arcs G, f e)^2 ≤ (arcs G).card * ∑ e ∈ arcs G, f e^2 := sq_sum_le_card_mul_sum_sq
  have up := cs.trans (Nat.mul_le_mul (arc_cap win) sm)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 5)
  nlinarith only [Nat.pow_le_pow_left low 2,Nat.mul_le_mul_left (K^2) up]

end E713.Pack.Link
