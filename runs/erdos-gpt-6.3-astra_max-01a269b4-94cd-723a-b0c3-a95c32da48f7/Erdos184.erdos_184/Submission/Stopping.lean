import Submission.Links
import Submission.Tiny

/-!
## When the reserve can no longer be used

If there is no efficient cycle, all links meet a small set of vertices. We
also set aside the vertices at which too much of the reserve has been used.
This gives a small vertex cover up to a graph of at most `n` edges.
-/
namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {X U : Finset V} {E R : ES V} {q : ℕ}

lemma pack_or_hit (n : ℕ) (Q : Finset V → Prop)
    (sz : ∀ A, Q A → 2 ≤ A.card ∧ A.card ≤ 3) :
    (∃ I : Finset (Finset V), I.card = n ∧ Set.PairwiseDisjoint (I : Set (Finset V)) id ∧
       ∀ A ∈ I, Q A) ∨
    (∃ Z : Finset V, Z.card ≤ 3*n ∧ ∀ A, Q A → ¬ Disjoint A Z) := by
  induction n generalizing Q with
  | zero => exact .inl ⟨∅,by simp⟩
  | succ n ih =>
    by_cases h : ∃ A, Q A
    · obtain ⟨A,ha⟩ := h
      rcases ih (fun B => Q B ∧ Disjoint A B) (fun B h => sz B h.1) with
        ⟨I,hi,d,p⟩ | ⟨Z,c,hit⟩
      · have no : A ∉ I := by
          intro hx
          have e : A = ∅ := disjoint_self.mp (p _ hx).2
          have := (sz A ha).1; simp [e] at this
        left
        refine ⟨insert A I,by rw [card_insert_of_notMem no,hi],?_,?_⟩
        · rw [coe_insert]; exact d.insert fun B hb _ => (p B hb).2
        · intro B hb
          rcases mem_insert.mp hb with rfl|hb
          · exact ha
          · exact (p B hb).1
      · right
        refine ⟨A ∪ Z,(card_union_le ..).trans (by have := (sz A ha).2; omega),?_⟩
        intro B hb d
        obtain ⟨a,b⟩ := disjoint_union_right.mp d
        exact hit _ ⟨hb,a.symm⟩ b
    · exact .inr ⟨∅,by simp,fun A h' => (h ⟨A,h'⟩).elim⟩

lemma no_link_card (g : On E U) (cv : Covers X E) (h : ∀ A, ¬ Link E X A) : E.card ≤ U.card := by
  have d : ∀ x ∈ X, ∀ y ∈ X, s(x,y) ∉ E := by
    intro x hx y hy e
    have xy := g.ne e
    have c := card_pair xy
    exact h _ ⟨c.ge,by rw [c]; decide,x,hx,y,hy,_,singleton_subset_iff.mpr e,.one xy⟩
  have hcov : Covers (U \ X) E := by
    intro a b e
    by_cases ha : a ∈ X
    · exact .inr (mem_sdiff.mpr ⟨g.right e,fun hb => d _ ha _ hb e⟩)
    · exact .inl (mem_sdiff.mpr ⟨g.left e,ha⟩)
  have bound (y : V) (hy : y ∈ U \ X) : deg E y ≤ 1 := by
    apply card_le_one.mpr
    intro x ex z ez
    by_contra ne
    have e₁ := mem_nb.mp ex
    have e₂ := mem_nb.mp ez
    have hx := (cv e₁).resolve_left (mem_sdiff.mp hy).2
    have hz := (cv e₂).resolve_left (mem_sdiff.mp hy).2
    have zn : z ∉ ({x,y} : Finset V) := by simp [Ne.symm ne, (g.ne e₂).symm]
    have p := (Line.one (g.ne e₁).symm).snoc zn
    have c : (insert z ({x,y} : Finset V)).card = 3 := by
      rw [card_insert_of_notMem zn,card_pair (g.ne e₁).symm]
    exact h _ ⟨by rw [c]; decide,c.le,x,hx,z,hz,_,insert_subset e₂
      (singleton_subset_iff.mpr (flip e₁)),p⟩
  calc
    _ = (touch E (U \ X)).card := by rw [hcov.touch_eq]
    _ ≤ _ := card_touch_le ..
    _ ≤ ∑ _ ∈ U \ X, 1 := sum_le_sum bound
    _ ≤ _ := by rw [sum_const_nat (m := 1) fun _ _ => rfl,Nat.mul_one]; exact card_le_card sdiff_subset

lemma avoid_links {Z W : Finset V} (g : On E U) (cv : Covers X E)
    (h : ∀ A, Link E (X \ W) A → ¬ Disjoint A Z) :
    (E \ touch E (W ∪ Z)).card ≤ U.card := by
  let F := E \ touch E (W ∪ Z)
  have fs : F ⊆ E := sdiff_subset
  have f : On F U := g.sub fs
  have on : On F (U \ (W ∪ Z)) := g.sdiff_touch _
  have c : Covers (X \ W) F := by
    intro a b e
    have n := (mem_sdiff.mp (on.left e)).2
    have m := (mem_sdiff.mp (on.right e)).2
    rcases cv (fs e) with l | r
    · exact .inl (mem_sdiff.mpr ⟨l,fun i => n (mem_union_left _ i)⟩)
    · exact .inr (mem_sdiff.mpr ⟨r,fun i => m (mem_union_left _ i)⟩)
  apply no_link_card f c
  rintro A ⟨sz,sz',x,hx,y,hy,P,s,p⟩
  apply h A ⟨sz,sz',x,hx,y,hy,P,s.trans fs,p⟩
  have v : A ⊆ U \ (W ∪ Z) := by
    rw [← p.vertices sz]
    exact (on.sub s).vs_sub
  exact disjoint_sdiff_self_left.mono v subset_union_right

/-- At most `q^40` exceptional high degree vertices are allowed. -/
lemma stopping {W : Finset V} (hq : 4 ≤ q) (lo : q^399 ≤ U.card) (hi : U.card ≤ q^400)
    (g : On E U) (r : On R U) (sep : Disjoint E R) (cv : Covers X E)
    (hd : ∀ x ∈ X \ W, q^395 ≤ deg R x) (hw : W.card ≤ q^40)
    (h : ¬ Efficient E R q) : cost E ≤ 11 * U.card := by
  rcases pack_or_hit (q^40) (Link E (X \ W)) (fun _ m => ⟨m.1,m.2.1⟩) with
    ⟨I,hi',pairs,links⟩ | ⟨Z,sz,t⟩
  · exact (h (Link.efficient hq hi r sep hd hi' pairs links)).elim
  have bound : (W ∪ Z).card ≤ q^42 :=
    (card_union_le ..).trans ((show W.card + Z.card ≤ 4*q^40 by omega).trans
      (pow_pad (by omega) hq (by decide)))
  have sub := touch_sub E (W ∪ Z)
  have small := tiny (by omega) lo hi (g.sub sub) (covers_touch ..) bound
  have rest := (cost_le_card _).trans (avoid_links g cv t)
  exact (cost_split sub).trans (by omega)
end EG
