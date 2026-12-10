import Submission.E713.LinkCounting

/-! # Clean supports at a fixed port edge

If the right port belongs to the bottom pin we charge the exceptional bottom
column. Otherwise each of the 21 bottom labels can be charged to an off-port
right column. No bound on the cardinality of a right shield is needed.
-/
namespace E713.Pack.Link
open Finset SimpleGraph Gadget
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K : ℕ}

omit [Fintype V] in
theorem parts_card (E : Bottom G) {p : V × V} (hp : p ∈ E.rel) : (E.parts G p).card = 21 := by
  simp only [Bottom.parts,dif_pos hp,card_map,card_univ]; decide

def Clean (E : Bottom G) (T : TopSupply G) (d e : V × V) : Prop :=
  (d.1,e.1) ∈ E.rel ∧ (d.2,e.2) ∈ T.rel ∧ Disjoint (E.parts G (d.1,e.1)) (T.shield (d.2,e.2))

open scoped Classical in
noncomputable def supports (E : Bottom G) (T : TopSupply G) (d : V × V) := (arcs G).filter (Clean E T d)

open scoped Classical in
private theorem col_bound (S : Finset (V × V)) (F : V × V → Finset V) (x z : V) :
    ((incoming S x).filter fun u => z ∈ F (u,x)).card ≤ (S.filter fun p => p.2 = x ∧ z ∈ F p).card := by
  apply card_le_card_of_injOn (fun u => (u,x))
  · intro u hu; obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_incoming.mp h₁,rfl,h₂⟩
  · intro _ _ _ _ he; exact (Prod.mk.inj he).1

open scoped Classical in
/-- For this port edge the raw product differs from the clean pivot count by
at most `22 K R³`. The port edge hypothesis is used to charge `v` at `x ≠ v`. -/
private theorem clean_at_edge (win : Window G R K) {E : Bottom G} {T : TopSupply G}
    (load : E.Loaded G R K) (supply : T.Loaded G E R K) (x v : V) (adj : G.Adj x v) :
    (box E T (x,v)).card ≤ (univ.filter fun d => Clean E T d (x,v)).card + 22*K*R^3 := by
  classical
  let A := incoming E.rel x
  let B := incoming T.rel v
  let dis (u y : V) := Disjoint (E.parts G (u,x)) (T.shield (y,v))
  let hit (u : V) := v ∈ E.parts G (u,x)
  have pt (u : V) (hu : u ∈ A) : (B.filter fun y => ¬dis u y).card ≤
      21*(K*R) + if hit u then R^2 else 0 := by
    by_cases hv : hit u
    · rw [if_pos hv]; exact ((card_le_univ _).trans win.card_le).trans (Nat.le_add_left ..)
    rw [if_neg hv,add_zero]
    let S := E.parts G (u,x)
    let U (z : V) := B.filter fun y => z ∈ T.shield (y,v)
    have sub : (B.filter fun y => ¬dis u y) ⊆ S.biUnion U := by
      intro y hy; obtain ⟨hy,hd⟩ := mem_filter.mp hy
      obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hd
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hy,hz'⟩⟩
    have cap (z : V) (hz : z ∈ S) : (U z).card ≤ K*R :=
      (col_bound T.rel T.shield v z).trans (supply.col v z (fun he => hv (show v ∈ S from he ▸ hz)))
    have cs : S.card = 21 := parts_card E (mem_incoming.mp hu)
    exact (card_le_card sub).trans (card_biUnion_le.trans (by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,cs] using sum_le_sum cap))
  have exceptional : (A.filter hit).card ≤ K*R :=
    (col_bound E.rel (E.parts G) x v).trans (load.col x v adj.ne.symm)
  have sm := sum_le_sum pt
  rw [sum_add_distrib, ← sum_filter hit (fun _ => R^2)] at sm
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sm
  have loss : (∑ u ∈ A, (B.filter fun y => ¬dis u y).card) ≤ 22*K*R^3 := by
    nlinarith only [sm,Nat.mul_le_mul_right (21*(K*R)) ((card_le_univ A).trans win.card_le),
      Nat.mul_le_mul_right (R^2) exceptional]
  have good : ((A ×ˢ B).filter fun t => dis t.1 t.2) = univ.filter fun d => Clean E T d (x,v) := by
    ext d; constructor
    · intro h; obtain ⟨h,hd⟩ := mem_filter.mp h; obtain ⟨ha,hb⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_univ _,mem_incoming.mp ha,mem_incoming.mp hb,hd⟩
    · intro h; obtain ⟨_,ha,hb,hd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_incoming.mpr ha,mem_incoming.mpr hb⟩,hd⟩
  have split := card_filter_add_card_filter_not (s := A ×ˢ B) fun t => dis t.1 t.2
  rw [good, count_product A B (fun u y => ¬dis u y)] at split
  change (A ×ˢ B).card ≤ _
  omega

theorem clean_mass (win : Window G R K) {E : Bottom G} {T : TopSupply G}
    (load : E.Loaded G R K) (supply : T.Loaded G E R K) (pos : 0 < R) :
    R^7 ≤ K^5 * ((∑ d, (supports E T d).card) + 22*K^2*R^6) := by
  classical
  have sum := sum_le_sum (s := arcs G) fun e he => clean_at_edge win load supply e.1 e.2 (mem_arcs.mp he)
  have flip : (∑ e ∈ arcs G, (univ.filter fun d => Clean E T d e).card) = ∑ d, (supports E T d).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun e d => Clean E T d e
  simp only [sum_add_distrib,flip,sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  apply (box_mass win supply pos).trans (Nat.mul_le_mul_left _ ?_)
  nlinarith only [sum,Nat.mul_le_mul_right (22*K*R^3) (arc_cap win)]

end E713.Pack.Link
