import Submission.TuranTheta.Cycles
import Submission.TuranTheta.Path

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Pairwise collision-free closed walks realize an ordinary copy in the graph
of original labels, not merely in the graph used for counting walks. -/
namespace TuranTheta
open SimpleGraph TuranLower
open scoped Fin.NatCast
variable {V U : Type*} {G : SimpleGraph V} {H : SimpleGraph U} {m t : ℕ} {x y : V}

private lemma pos_inj (m : ℕ) : Function.Injective (pos m) := by
  rintro (r | i) (s | j) h
  · fin_cases r <;> fin_cases s <;> simp_all [pos]
  · fin_cases r <;> simp [pos] at h
    omega
  · fin_cases s <;> simp [pos] at h
    omega
  · simpa [pos, Fin.ext_iff] using h

private lemma pos_le (v : BaseVert 2 (m+1)) : pos m v ≤ m+2 := by
  cases v with
  | inl r => simp [pos]; split <;> omega
  | inr i => simp only [pos]; omega

def realize (π : V → U) (p : Fin t → W G (m+2) x y) : PowerVert 2 (m+1) t → U
  | .inl r => if r = 0 then π x else π y
  | .inr (j,i) => π ((p j).val.getVert (i.val+1))

lemma realize_place (π : V → U) (p : Fin t → W G (m+2) x y) (j : Fin t) (v : BaseVert 2 (m+1)) :
    realize π p (place j v) = π ((p j).val.getVert (pos m v)) := by
  cases v with
  | inl r => by_cases h : r = 0 <;> simp [realize, place, pos, h, (p j).val.getVert_of_length_le (p j).prop.le]
  | inr i => rfl

theorem contains_of_good_pairs (π : V → U) (hom : ∀ ⦃u v⦄, G.Adj u v → H.Adj (π u) (π v))
    (ht : 2 ≤ t) (p : Fin t → W G (m+2) x y)
    (good : ∀ j j', j ≠ j' → Function.Injective (π ∘ pairFn (p j) (p j'))) : theta m t ⊑ H := by
  let f := realize π p
  have same (j : Fin t) {v w : BaseVert 2 (m+1)} (h : f (place j v) = f (place j w)) : v = w := by
    obtain ⟨j', hj⟩ : ∃ j' : Fin t, j ≠ j' := by
      let a : Fin t := ⟨0,by omega⟩; let b : Fin t := ⟨1,by omega⟩
      by_cases hh : j = a
      · exact ⟨b,fun e ↦ by have h₀ : a.val = b.val := congrArg Fin.val (hh.symm.trans e); contradiction⟩
      · exact ⟨a,hh⟩
    change realize π p _ = realize π p _ at h; rw [realize_place, realize_place] at h
    have e := @good j j' hj (pos m v : Idx (m+1)) (pos m w : Idx (m+1)) (by
      simpa only [Function.comp_apply, pair_front _ _ (pos_le v), pair_front _ _ (pos_le w)] using h)
    apply pos_inj m; have := congrArg Fin.val e
    rwa [idx_val (by have := pos_le v; omega), idx_val (by have := pos_le w; omega)] at this
  have cross (j j' : Fin t) (hj : j ≠ j') (i i' : Fin (m+1)) :
      f (.inr (j,i)) ≠ f (.inr (j',i')) := by
    intro he
    change π ((p j).val.getVert (i.val+1)) = π ((p j').val.getVert (i'.val+1)) at he
    have ee := @good j j' hj ((i.val+1 : ℕ) : Idx (m+1)) (-((i'.val+1 : ℕ) : Idx (m+1))) (by
      simpa only [Function.comp_apply, pair_front _ _ (by omega : i.val+1 ≤ m+2),
        pair_back _ _ (by omega : i'.val+1 ≤ m+2)] using he)
    have hv := congrArg Fin.val ee
    rw [idx_val (by omega), idx_neg_val (by omega) (by omega)] at hv
    omega
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro a b hab
    obtain ⟨j,e, hj⟩ := theta_adj_elim hab
    have ha : H.Adj (f (place j (label m e))) (f (place j (label m (e.val+1)))) := by
      dsimp only [f]; rw [realize_place, realize_place, pos_label _ _ (by omega), pos_label _ _ (by omega)]
      exact hom ((p j).val.adj_getVert_succ (by rw [(p j).prop]; exact e.isLt))
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ha
    · exact ha.symm
  · rintro (r | ⟨j,i⟩) (s | ⟨j',i'⟩) h
    · exact congrArg (place (r := 2) (a := m+1) (⟨0,by omega⟩ : Fin t))
        (same ⟨0,by omega⟩ (v := .inl r) (w := .inl s) h)
    · exact congrArg (place j') (same j' (v := .inl r) (w := .inr i') h)
    · exact congrArg (place j) (same j (v := .inr i) (w := .inl s) h)
    · by_cases hj : j = j'
      · subst j'; exact congrArg (place j) (same j (v := .inr i) (w := .inr i') h)
      · exact (cross j j' hj i i' h).elim

end TuranTheta
