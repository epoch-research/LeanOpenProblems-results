import Submission.HeavyRouting

/-! Choosing the two disjoint apex stars, with edge-indexed arms on the right. -/

open Finset SimpleGraph

namespace Erdos571.Work.HeavyAux

variable {W : Type} {G : SimpleGraph W}

/-- A left star, all of whose children are in the start pool. -/
structure LeftStar (G : SimpleGraph W) (h : ℕ) (P R : Finset W) where
  f : (Unit ⊕ Fin h) ↪ W
  avoid : ∀ z, f z ∉ R
  attach : ∀ i, G.Adj (f (.inl ())) (f (.inr i))
  pool : ∀ i, f (.inr i) ∈ P

theorem leftStar_of_neighbors {h : ℕ} {v : W} {X R : Finset W}
    (hx : v ∉ X) (hr : v ∉ R) (hX : h + R.card ≤ X.card)
    (adj : ∀ x ∈ X, G.Adj v x) : Nonempty (LeftStar G h X R) := by
  classical
  have hc : h ≤ (X \ R).card := by have := le_card_sdiff R X; omega
  obtain ⟨g⟩ : Nonempty (Fin h ↪ ↥(X \ R)) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let c (i : Fin h) := (g i).val
  have hi (i) : c i ∈ X ∧ c i ∉ R := mem_sdiff.mp (g i).property
  let f : (Unit ⊕ Fin h) ↪ W := ⟨Sum.elim (fun _ => v) c,
    (Function.injective_of_subsingleton _).sumElim (Subtype.val_injective.comp g.injective)
      (fun _ i eq => hx (eq ▸ (hi i).1))⟩
  refine ⟨⟨f, ?_, fun i => adj _ (hi i).1, fun i => (hi i).1⟩⟩
  rintro (_|i)
  · exact hr
  · exact (hi i).2

theorem leftStar_of_broom {h : ℕ} {Y R : Finset W} (B : Broom (G:=G) h 0 Y R) :
    Nonempty (LeftStar G h Y R) := by
  let place : Unit ⊕ Fin h → BroomV h 0 := Sum.elim Sum.inl (child 0)
  have hp : Function.Injective place := Sum.inl_injective.sumElim
    (Sum.inr_injective.comp Sum.inl_injective) (fun _ _ h => by cases h)
  exact ⟨⟨⟨B.f ∘ place,B.f.injective.comp hp⟩, fun z => B.avoid (place z), B.attach,
    fun i => B.terminal i i⟩⟩

/-- Assign distinct child labels to vertices and distinct arm labels to edges.
Reverse the arms so that their terminals are the starts of the suffix words. -/
theorem scaffold_of_stars (J : Scheme) {h s : ℕ} {P Y R Z : Finset W}
    (iv : J.V ↪ Fin h) (ie : J.E ↪ Fin h) (B : Broom (G:=G) h s Y Z)
    (L : LeftStar G h P R) (hR : ∀ z, B.f z ∈ R) :
    ∃ A : Scaffold G J s, (∀ e, A.f (old J s (J.src e)) ∈ P) ∧
      ∀ e, firstV (A.suf e) ∈ Y := by
  let D := (Unit ⊕ Fin h) ⊕ BroomV h s
  let allV : D ↪ W := ⟨Sum.elim L.f B.f, L.f.injective.sumElim B.f.injective
    (fun i z eq => L.avoid i (eq ▸ hR z))⟩
  let ap : Bool → D := fun b => if b then .inr (center h s) else .inl (.inl ())
  let ov : J.V → D := fun v => if J.side v then .inr (child s (iv v)) else .inl (.inr (iv v))
  let arm : J.E × Fin s → D := fun z => .inr (.inr (.inr (iv (J.dst z.1),ie z.1,z.2.rev)))
  have ha : Function.Injective ap := by
    rintro (_|_) (_|_) eq <;> first | rfl | cases eq
  have ho : Function.Injective ov := by
    intro v w eq
    cases hv : J.side v <;> cases hw : J.side w <;> simp [D,ov,hv,hw,child] at eq <;> exact eq
  have hm : Function.Injective arm := by
    rintro ⟨e,i⟩ ⟨d,k⟩ eq
    have he := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj eq)))).2
    exact Prod.ext (ie.injective (Prod.mk.inj he).1) (Fin.rev_injective (Prod.mk.inj he).2)
  let place : AugV J s ↪ D := ⟨Sum.elim ap (Sum.elim ov arm), by
    apply ha.sumElim
    · apply ho.sumElim hm
      rintro v ⟨e,i⟩; cases hv : J.side v <;> simp [D,ov,arm,hv,child]
    · rintro b (v|⟨e,i⟩)
      · cases b <;> cases hv : J.side v <;> simp [D,ap,ov,hv,child,center]
      · cases b <;> simp [D,ap,arm,center]⟩
  let f := place.trans allV
  let q (e : J.E) : Word W s := fun i => B.f (armPt (iv (J.dst e)) (ie e) i.rev)
  let A : Scaffold G J s := {
    f := f
    attach := by
      intro v; cases hv : J.side v
      · simpa [f,place,allV,ap,ov,hv] using L.attach (iv v)
      · simpa [f,place,allV,ap,ov,hv] using B.attach (iv v)
    suf := q
    steps := by
      intro e i
      simpa [q,Fin.rev_castSucc,Fin.rev_succ] using (B.steps (iv (J.dst e)) (ie e) i.rev).symm
    mid_eq := by intro e i; simp [f,place,allV,q,arm,Fin.rev_castSucc,armPt]
    last_eq := by intro e; simp [f,place,allV,q,ov,lastV,armPt,J.dst_side]
  }
  refine ⟨A, ?_, ?_⟩
  · intro e; simpa [A,f,place,allV,ov,J.src_side] using L.pool (iv (J.src e))
  · intro e; simpa [A,q,firstV] using B.terminal (iv (J.dst e)) (ie e)

/-- The first broom avoids `v`. Its bounded image can then be excluded in one
shot when selecting either a left neighbor star or a second, depth-one broom. -/
theorem obtain_scaffold (J : Scheme) {h s r : ℕ} (hh : 0<h) (iv : J.V ↪ Fin h) (ie : J.E ↪ Fin h)
    {X Y : Finset W} {v : W} (hv : v ∉ X) (hX : Fintype.card (BroomV h s) + h + 1 ≤ X.card)
    (adj : ∀ x ∈ X, G.Adj v x)
    (trees : ∀ x ∈ X, ∀ Z : Finset W, x ∉ Z → Z.card ≤ Fintype.card (BroomV h s)+1 →
      Nonempty (Broom (G:=G) h s Y Z) ∧ Nonempty (Broom (G:=G) h 0 Y Z)) :
    ∃ A : Scaffold G J s, (∀ e, A.f (old J s (J.src e)) ∈ startPool r X Y) ∧
      ∀ e, firstV (A.suf e) ∈ Y := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨B⟩ := (trees x hx {v} (by simpa using (show x ≠ v from fun eq => hv (eq ▸ hx)))
    (by simp)).1
  let R := univ.image B.f
  have hR : R.card ≤ Fintype.card (BroomV h s) := by simpa [R] using (card_image_le (s:=univ) (f:=B.f))
  have hr (z) : B.f z ∈ R := mem_image_of_mem _ (mem_univ z)
  have hvR : v ∉ R := by
    intro hm; obtain ⟨z,_,eq⟩ := mem_image.mp hm; exact B.avoid z (mem_singleton.mpr eq)
  have left : Nonempty (LeftStar G h (startPool r X Y) R) := by
    by_cases odd : r%2=1
    · rw [startPool,if_pos odd]; exact leftStar_of_neighbors hv hvR (by omega) adj
    · rw [startPool,if_neg odd]
      have hb : (insert x R).card < X.card := by have := card_insert_le x R; omega
      obtain ⟨x',hx',hfree⟩ := exists_mem_notMem_of_card_lt_card hb
      obtain ⟨B'⟩ := (trees x' hx' R (fun hm => hfree (mem_insert_of_mem hm)) (by omega)).2
      exact leftStar_of_broom B'
  obtain ⟨L⟩ := left
  exact scaffold_of_stars J iv ie B L hr

/-- The union of the endpoint fibers from `x` to `Y`, counted fiberwise. -/
theorem broom_inputs {j T D Q : ℕ} {S : Finset (Word W j)} {x : W} {Y : Finset W}
    (hY : 0 < Y.card) (hS : ∀ p ∈ S, Route G p)
    (hrich : ∀ y ∈ Y, T < (endsAt S x y).card) (hc : Q*D^(j-1) ≤ T*Y.card) :
    ∃ A : Finset (Word W j), (∀ p ∈ A, Route G p ∧ firstV p = x ∧ lastV p ∈ Y) ∧
      Q*D^(j-1) < A.card := by
  classical
  let A := S.filter fun p => firstV p = x ∧ lastV p ∈ Y
  have hA (p) (hp : p ∈ A) : Route G p ∧ firstV p = x ∧ lastV p ∈ Y := by
    obtain ⟨hp',hf⟩ := mem_filter.mp hp; exact ⟨hS p hp',hf⟩
  have hcount : (T+1)*Y.card ≤ A.card := by
    apply mul_card_image_le_card_of_maps_to (f:=lastV) (fun p hp => (hA p hp).2.2)
    intro y hy
    apply (hrich y hy).trans_le
    apply card_le_card
    intro p hp
    obtain ⟨hp',hf,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp',hf,hl ▸ hy⟩,hl⟩
  refine ⟨A,hA,hc.trans_lt ?_⟩
  rw [Nat.succ_mul] at hcount
  omega

end Erdos571.Work.HeavyAux
