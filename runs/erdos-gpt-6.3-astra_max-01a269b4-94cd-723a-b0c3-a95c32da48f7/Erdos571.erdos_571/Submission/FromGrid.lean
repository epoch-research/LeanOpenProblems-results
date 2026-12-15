import Submission.Drawing
import Submission.Rich

/-! # From rich grids to copies -/

namespace Erdos571
open SimpleGraph Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {Z k : ℕ}

/-- Use the avoidance budget to choose the paths one by one. -/
lemma choose_paths {E : Type} [Fintype E] (x y : E → V) (F : Finset V)
    (hr : ∀ d, Rich G Z k (x d) (y d)) (hZ : #F + Fintype.card E * k + k ≤ Z)
    (u : Finset E) :
    ∃ w : E → ℕ → V,
      (∀ d ∈ u, Line G k (w d) ∧ w d 0 = x d ∧ w d k = y d ∧
        ∀ i, 0 < i → i < k → w d i ∉ F) ∧
      ∀ d ∈ u, ∀ e ∈ u, ∀ i j, 0 < i → i < k → 0 < j → j < k → w d i = w e j → d = e := by
  induction u using Finset.induction_on with
  | empty => exact ⟨fun d _ => x d,by simp⟩
  | @insert e u he ih =>
    obtain ⟨w,hw,hd⟩ := ih
    let seen := u.biUnion (fun d => (range k).image (w d))
    have hc : #seen ≤ Fintype.card E * k := by
      refine (card_biUnion_le_card_mul _ _ k ?_).trans (Nat.mul_le_mul_right k u.card_le_univ)
      exact fun _ _ => card_image_le.trans (card_range k).le
    have hc' : #(F ∪ seen) + k ≤ Z := by
      have := card_union_le F seen
      omega
    obtain ⟨p,hp,hx,hy,hf⟩ := (hr e).2 (F ∪ seen) hc'
    have miss (d : E) (hu : d ∈ u) (i j : ℕ) (hi : 0 < i) (hit : i < k) (hj : j < k) :
        p i ≠ w d j := by
      intro eq
      apply hf i hi hit
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨d,hu,mem_image.mpr ⟨j,mem_range.mpr hj,eq.symm⟩⟩))
    have neq (d) (hd : d ∈ u) : d ≠ e := fun h => he (h ▸ hd)
    refine ⟨update w e p,?_,?_⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl|h
      · rw [update_self]
        exact ⟨hp,hx,hy,fun i hi hit h' => hf i hi hit (mem_union.mpr (.inl h'))⟩
      rw [update_of_ne (neq d h)]
      exact hw d h
    · intro d hdu f hfu i j hi hit hj hjt eq
      rcases mem_insert.mp hdu with rfl|h <;> rcases mem_insert.mp hfu with rfl|h'
      · rfl
      · rw [update_self,update_of_ne (neq _ h')] at eq
        exact (miss _ h' i j hi hit hjt eq).elim
      · rw [update_self,update_of_ne (neq _ h)] at eq
        exact (miss _ h j i hj hjt hit eq.symm).elim
      · rw [update_of_ne (neq _ h),update_of_ne (neq _ h')] at eq
        exact hd d h f h' i j hi hit hj hjt eq

def poles (a b : V) (x : Bool) : V := if x then b else a

lemma poles_inj {a b : V} (h : a ≠ b) : Injective (poles a b) := by
  intro x y
  cases x <;> cases y <;> simp [poles,h,h.symm]

/-- An avoidance budget large enough for all sites and internal vertices. -/
def budget (P : Tile) (p k : ℕ) :=
  2 + Fintype.card (P.Vert p) + Fintype.card (P.Edge p) * k + k

variable {P : Tile} {p l : ℕ}

lemma Sites.rich_copy {a : Bool → V} {f : P.Vert p → V} (h : Sites P p G a f)
    (hr : ∀ d : P.Edge p, Rich G (budget P p (l+1)) (l+1) (f (P.src d)) (f (P.dst d))) :
    (P.stretch l).Occurs p G := by
  let F := univ.image a ∪ univ.image f
  have hF : #F ≤ 2 + Fintype.card (P.Vert p) := by
    refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
    · simpa using (card_image_le (s := univ) (f := a))
    simpa using (card_image_le (s := univ) (f := f))
  have hZ : #F + Fintype.card (P.Edge p) * (l+1) + (l+1) ≤ budget P p (l+1) := by
    unfold budget
    omega
  obtain ⟨w,hw,nd⟩ := choose_paths _ _ F hr hZ univ
  have hw' := fun d => hw d (mem_univ _)
  apply Drawing.occurs (P := P) (a := a) (f := f) (w := w)
  refine ⟨h,fun d => (hw' d).1,fun d => (hw' d).2.1,fun d => (hw' d).2.2.1,?_,?_,?_⟩
  · intro d i hi hit b he
    apply (hw' d).2.2.2 i hi hit
    rw [he]
    exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ _)))
  · intro d i hi hit x he
    apply (hw' d).2.2.2 i hi hit
    rw [he]
    exact mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ _)))
  exact fun d e => nd d (mem_univ _) e (mem_univ _)

variable [Fintype V]

/-- Use a separate row/column for each vertex of the unstretched power. -/
theorem HasGrid.copy
    (h : HasGrid G (budget P p (l+1)) (l+1) (Fintype.card (P.Vert p))) :
    (P.stretch l).Occurs p G := by
  obtain ⟨a,b,u,v,hne,hu,hv,hbu,hav,cu,cv,H⟩ := h
  obtain ⟨r⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (P.Vert p) ≤ Fintype.card u by rw [Fintype.card_coe,cu])
  obtain ⟨s⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (P.Vert p) ≤ Fintype.card v by rw [Fintype.card_coe,cv])
  let f (x : P.Vert p) : V := if P.color x then (s x).val else (r x).val
  have hr (x y) := H _ (r x).property _ (s y).property
  have hadj (x) : G.Adj a (r x).val := (mem_ng ..).mp (hu (r x).property)
  have badj (x) : G.Adj b (s x).val := (mem_ng ..).mp (hv (s x).property)
  have hs : Sites P p G (poles a b) f := by
    refine ⟨poles_inj hne,?_,?_,?_⟩
    · intro x y he
      unfold f at he
      split at he <;> split at he
      · exact s.injective (Subtype.ext he)
      · exact ((hr y x).1 he.symm).elim
      · exact ((hr x y).1 he).elim
      exact r.injective (Subtype.ext he)
    · intro c x
      cases c
      · change a ≠ f x
        unfold f
        split
        · exact fun he => hav (he.symm ▸ (s x).property)
        exact (hadj _).ne
      · change b ≠ f x
        unfold f
        split
        · exact (badj _).ne
        exact fun he => hbu (he.symm ▸ (r x).property)
    · intro x
      unfold poles f
      split
      · exact badj _
      exact hadj _
  apply hs.rich_copy
  intro e
  unfold f
  rw [Bool.eq_not_of_ne (P.diff e)]
  cases P.color (P.dst e)
  · exact (hr _ _).symm
  exact hr _ _

end
end Erdos571
