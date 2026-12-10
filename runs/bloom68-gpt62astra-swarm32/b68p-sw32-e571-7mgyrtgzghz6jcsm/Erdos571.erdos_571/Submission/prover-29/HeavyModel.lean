import Submission.RichPacking
import Submission.SafePath
import Submission.AnchorModel

/-! Convert two anchored pools with abundant cross paths to the model of an anchored power. -/

namespace Erdos571.Anchor

open SimpleGraph Finset Function

variable {R U I V : Type} [Fintype R] [Fintype U] [Fintype I]

theorem model_of_rich (T : SimpleGraph (R ⊕ U)) [Fintype T.edgeSet] (c : R ⊕ U → Bool)
    (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v)
    (m : ℕ) (G : SimpleGraph V) (w b : V) (X Y : Finset V) {B : ℕ}
    (bw : b ≠ w) (bX : b ∉ X) (wY : w ∉ Y) (XY : Disjoint X Y)
    (Xw : ∀ x ∈ X, G.Adj w x) (Yb : ∀ y ∈ Y, G.Adj b y)
    (cx : Fintype.card (PowV R U I) ≤ X.card) (cy : Fintype.card (PowV R U I) ≤ Y.card)
    (bud : Fintype.card (PowV R U I) + 2 + Fintype.card I * Fintype.card T.edgeSet * (m+1) ≤ B)
    (hpath : ∀ x ∈ X, ∀ y ∈ Y, RichPath G (m+1) x y B) : Nonempty (Model T c m I G) := by
  classical
  obtain ⟨f, hf0⟩ := Embedding.exists_of_card_le_finset cx
  obtain ⟨g, hg0⟩ := Embedding.exists_of_card_le_finset cy
  have hf (v) : f v ∈ X := hf0 (Set.mem_range_self _)
  have hg (v) : g v ∈ Y := hg0 (Set.mem_range_self _)
  let col (v : PowV R U I) := c (forgetPetal v)
  let emb (v : PowV R U I) := if col v then g v else f v
  have emx (v) (h : col v = false) : emb v ∈ X := by simpa [emb, h] using hf v
  have emy (v) (h : col v = true) : emb v ∈ Y := by simpa [emb, h] using hg v
  have dis (v v' : PowV R U I) : f v ≠ g v' := fun h =>
    (Finset.disjoint_left.mp XY (hf v)) (h ▸ hg v')
  let branch : PowV R U I ↪ V := ⟨emb, by
    intro v z h
    change emb v = emb z at h
    cases hv : col v <;> cases hz : col z <;> simp only [emb, hv, hz, Bool.false_eq_true,
      ↓reduceIte] at h
    · exact f.injective h
    · exact False.elim (dis v z h)
    · exact False.elim (dis z v h.symm)
    · exact g.injective h⟩
  let pole : Bool ↪ V := ⟨fun v => if v then b else w,
    by rintro (_|_) (_|_) <;> simp [bw,bw.symm]⟩
  let S := (univ.map branch) ∪ (univ.map pole)
  have hS : S.card ≤ Fintype.card (PowV R U I) + 2 := by
    simpa [S] using Finset.card_union_le (univ.map branch) (univ.map pole)
  let src' (e : I × T.edgeSet) := branch (inPetal e.1 (src T c e.2))
  let dst' (e : I × T.edgeSet) := branch (inPetal e.1 (dst T c e.2))
  have hrich (e : I × T.edgeSet) : RichPath G (m+1) (src' e) (dst' e) B := by
    obtain ⟨he1,he2⟩ := color_src_dst T c hc e.2
    exact hpath _ (emx _ (by simp [col,he1])) _ (emy _ (by simp [col,he2]))
  obtain ⟨rt⟩ := RichPack.route G src' dst' S (k := m+1) (B := B) (by
    rw [Fintype.card_prod]; omega) hrich
  have hmid (i : I) (e : T.edgeSet) (s : Fin m) :
      rt.path (i,e) s.castSucc.succ ∈ RichPack.inside (rt.path (i,e)) :=
    RichPack.mem_inside _ _ (by simp) (by simpa using s.isLt)
  refine ⟨{ branch := branch, pole := pole, route := fun i e => rt.path (i,e),
            start := fun i e => rt.source (i,e), stop := fun i e => rt.target (i,e),
            walk := fun i e => rt.consecutive (i,e), attach := ?_,
            pole_branch := ?_, mid_branch := ?_, mid_pole := ?_, mid_inj := ?_ }⟩
  · intro i u
    have hh : col (.inr (i,u)) = c (.inr u) := rfl
    cases he : c (.inr u)
    · exact Xw _ (emx _ (hh.trans he))
    · exact Yb _ (emy _ (hh.trans he))
  · intro a v
    cases h : col v
    · have h' := emx v h
      cases a
      · exact (Xw _ h').ne
      · intro he
        change b = emb v at he
        exact bX (he ▸ h')
    · have h' := emy v h
      cases a
      · intro he
        change w = emb v at he
        exact wY (he ▸ h')
      · exact (Yb _ h').ne
  · intro i e s v h
    exact rt.avoids _ (hmid i e s) (mem_union_left _ (mem_map.mpr ⟨v,mem_univ _,h.symm⟩))
  · intro i e s v h
    exact rt.avoids _ (hmid i e s) (mem_union_right _ (mem_map.mpr ⟨v,mem_univ _,h.symm⟩))
  · rintro ⟨i,e,s⟩ ⟨j,f',s'⟩ h
    change rt.path (i,e) s.castSucc.succ = rt.path (j,f') s'.castSucc.succ at h
    have he : (i,e) = (j,f') := by
      by_contra! hn
      exact Finset.disjoint_left.mp (rt.disjoint hn) (hmid i e s) (h ▸ hmid j f' s')
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    have hh := rt.injective (i,e) h
    simp_all

end Erdos571.Anchor
