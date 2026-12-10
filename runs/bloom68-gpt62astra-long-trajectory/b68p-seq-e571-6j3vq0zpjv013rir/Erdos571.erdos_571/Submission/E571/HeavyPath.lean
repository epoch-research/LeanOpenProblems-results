import Submission.E571.Interfaces

/-! Joining fresh path segments. `After` excludes the initial vertex only;
`Inside` excludes both ends. Neither requires the ends to be outside the reservation. -/

namespace E571.Heavy
open Finset SimpleGraph Function
variable {V : Type} {G : SimpleGraph V} {a b n : ℕ}

open scoped Classical in
noncomputable def verts (p : PathN G n) : Finset V := univ.image p.v

lemma mem_verts (p : PathN G n) (j : Fin (n+1)) : p.v j ∈ verts p :=
  by classical exact mem_image_of_mem _ (mem_univ _)

lemma card_verts (p : PathN G n) : (verts p).card ≤ n+1 := by
  classical
  simpa only [verts, card_univ, Fintype.card_fin] using (card_image_le : (verts p).card ≤ (univ : Finset (Fin (n+1))).card)

def After (p : PathN G n) (Z : Finset V) := ∀ j, 0 < j.val → p.v j ∉ Z

def Inside (p : PathN G n) (Z : Finset V) := ∀ j, 0 < j.val → j.val < n → p.v j ∉ Z

def Link (G : SimpleGraph V) (n : ℕ) (x y : V) (Z : Finset V) :=
  ∃ p : PathN G n, p.Ends x y ∧ Inside p Z

lemma inside_iff (p : PathN G n) (Z : Finset V) : Inside p Z ↔ ∀ j, p.middle j ∉ Z := by
  constructor
  · intro h j; exact h _ (by simp) (by have := j.isLt; dsimp; omega)
  · intro h j hj hj'
    have he : j.val - 1 + 1 = j.val := by omega
    simpa [PathN.middle, he] using h ⟨j.val-1,by omega⟩

lemma after_of_finish {p : PathN G n} {Z : Finset V} (h : Inside p Z) (he : p.finish ∉ Z) : After p Z := by
  intro j hj
  by_cases hh : j.val < n
  · exact h j hj hh
  · have e : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
    exact e ▸ he

lemma notMem_verts_of_after {p : PathN G n} {Z : Finset V} {v : V} (h : After p Z)
    (hv : v ∈ Z) (hne : p.start ≠ v) : v ∉ verts p := by
  classical
  intro hh; obtain ⟨j,_,hj⟩ := mem_image.mp hh
  by_cases h0 : j.val = 0
  · exact hne (show p.start = v by simpa [show j = 0 from Fin.ext h0, PathN.start] using hj)
  · exact h j (by omega) (hj ▸ hv)

lemma After.mono {p : PathN G n} {Z Z' : Finset V} (h : After p Z') (hs : Z ⊆ Z') : After p Z :=
  fun t ht hh => h t ht (hs hh)

lemma Inside.mono {p : PathN G n} {Z Z' : Finset V} (h : Inside p Z') (hs : Z ⊆ Z') : Inside p Z :=
  fun t ht ht' hh => h t ht ht' (hs hh)

/-- Path with the opposite orientation. -/
def backwards (p : PathN G n) : PathN G n where
  v j := p.v j.rev
  inj := p.inj.comp Fin.rev_injective
  adj j := by
    simpa [Fin.rev_castSucc, Fin.rev_succ] using (p.adj j.rev).symm

lemma Link.flip {x y : V} {Z : Finset V} (h : Link G n x y Z) : Link G n y x Z := by
  obtain ⟨p,⟨hx,hy⟩,hi⟩ := h
  refine ⟨backwards p, ⟨by simpa [backwards, PathN.start, PathN.finish] using hy,
    by simpa [backwards, PathN.start, PathN.finish] using hx⟩, ?_⟩
  intro j hj hlt
  exact hi j.rev (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)

/-- Path splice, evaluated using the left segment up to and including the joint. -/
private def atJoin (p : PathN G a) (q : PathN G b) (j : Fin (a+b+1)) : V :=
  if h : j.val ≤ a then p.v ⟨j.val,by omega⟩ else q.v ⟨j.val-a,by omega⟩

private lemma at_left (p : PathN G a) (q : PathN G b) (j : Fin (a+b+1)) (h : j.val ≤ a) :
    atJoin p q j = p.v ⟨j.val, by omega⟩ := dif_pos h

private lemma at_right (p : PathN G a) (q : PathN G b) (hj : p.finish = q.start)
    (j : Fin (a+b+1)) (h : a ≤ j.val) : atJoin p q j = q.v ⟨j.val-a,by omega⟩ := by
  by_cases he : j.val ≤ a
  · rw [at_left _ _ _ he]; have hv : j.val = a := by omega
    simpa [hv, PathN.finish, PathN.start, Fin.last] using hj
  · exact dif_neg he

def join (p : PathN G a) (q : PathN G b) (hj : p.finish = q.start)
    (hd : After q (verts p)) : PathN G (a+b) where
  v := atJoin p q
  inj := by
    intro j t hh
    by_cases hl : j.val ≤ a <;> by_cases ht : t.val ≤ a
    · rw [at_left _ _ _ hl, at_left _ _ _ ht] at hh
      have he := congrArg Fin.val (p.inj hh); exact Fin.ext he
    · rw [at_left _ _ _ hl, at_right _ _ hj _ (by omega)] at hh
      exact False.elim (hd _ (by dsimp; omega) (hh ▸ mem_verts p _))
    · rw [at_right _ _ hj _ (by omega), at_left _ _ _ ht] at hh
      exact False.elim (hd _ (by dsimp; omega) (hh.symm ▸ mem_verts p _))
    · rw [at_right _ _ hj _ (by omega), at_right _ _ hj _ (by omega)] at hh
      have he := congrArg Fin.val (q.inj hh); dsimp at he; apply Fin.ext; omega
  adj j := by
    by_cases hl : j.val < a
    · rw [at_left _ _ _ (by simpa using hl.le), at_left _ _ _ (by simpa using hl)]
      exact p.adj ⟨j.val,hl⟩
    · rw [at_right _ _ hj _ (by simp; omega), at_right _ _ hj _ (by simp; omega)]
      have he : j.val + 1 - a = (j.val - a) + 1 := by omega
      simpa [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, he] using q.adj ⟨j.val-a,by have := j.isLt; omega⟩

@[simp] lemma start_join (p : PathN G a) (q : PathN G b) (hj hd) :
    (join p q hj hd).start = p.start := by
  change atJoin p q 0 = _; exact at_left _ _ _ (by simp)

@[simp] lemma finish_join (p : PathN G a) (q : PathN G b) (hj hd) :
    (join p q hj hd).finish = q.finish := by
  change atJoin p q (Fin.last (a+b)) = q.finish; rw [at_right _ _ hj _ (by simp)]; simp [PathN.finish, Fin.last]

lemma after_join (p : PathN G a) (q : PathN G b) (hj hd) {Z : Finset V}
    (hp : After p Z) (hq : After q Z) : After (join p q hj hd) Z := by
  intro j h0; change atJoin p q j ∉ Z
  by_cases h : j.val ≤ a
  · rw [at_left _ _ _ h]; exact hp _ h0
  · rw [at_right _ _ hj _ (by omega)]; exact hq _ (by dsimp; omega)

lemma inside_join (p : PathN G a) (q : PathN G b) (hj hd) {Z : Finset V}
    (hp : After p Z) (hq : Inside q Z) : Inside (join p q hj hd) Z := by
  intro j h0 hlt; change atJoin p q j ∉ Z
  by_cases h : j.val ≤ a
  · rw [at_left _ _ _ h]; exact hp _ h0
  · rw [at_right _ _ hj _ (by omega)]; exact hq _ (by dsimp; omega) (by dsimp; omega)

/-- Prefix with fresh vertices followed by a link whose interiors avoid the prefix. -/
lemma extendLink [DecidableEq V] {x y : V} {Z : Finset V} (p : PathN G a) (hx : p.start = x)
    (hp : After p Z) (hy : y ∈ Z) (hne : x ≠ y)
    (h : Link G b p.finish y (Z ∪ verts p)) : Link G (a+b) x y Z := by
  obtain ⟨q,⟨hqs,hqe⟩,hq⟩ := h
  have hd : After q (verts p) := after_of_finish (hq.mono subset_union_right) (hqe ▸ notMem_verts_of_after hp hy (hx ▸ hne))
  refine ⟨join p q hqs.symm hd, ⟨by simpa using hx,by simpa using hqe⟩,
    inside_join p q _ _ hp (hq.mono subset_union_left)⟩

end E571.Heavy
