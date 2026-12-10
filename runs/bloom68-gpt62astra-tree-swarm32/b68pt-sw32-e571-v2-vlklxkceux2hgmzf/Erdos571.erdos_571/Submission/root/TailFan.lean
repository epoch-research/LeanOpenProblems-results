import FormalConjecturesUtil

/-! # Embedding a finite tree of compatible choices, with a tail-fan application -/

namespace Erdos571.Tail

open Finset
open scoped Classical

/-- A ranked parent relation embeds greedily, while respecting the admissible pool at each
node. The image may be required to avoid a fixed set, with a specified root image. -/
theorem exists_parent_embedding {I V : Type*} [Fintype I]
    (r : I) (p : I → I) (rank : I → ℕ) (hp : ∀ i ≠ r, rank (p i) < rank i)
    (pool : I → Finset V) (F : Finset V) (E : V → V → Prop)
    (w : V) (hw : w ∈ pool r) (hwF : w ∉ F)
    (hdeg : ∀ i ≠ r, ∀ x ∈ pool (p i),
      Fintype.card I + F.card ≤ ((pool i).filter (E x)).card) :
    ∃ f : I ↪ V, f r = w ∧ ∀ i, f i ∈ pool i ∧ f i ∉ F ∧ (i ≠ r → E (f (p i)) (f i)) := by
  classical
  let Good (D : Finset I) : Prop :=
    ∃ f : I → V, f r = w ∧ r ∈ D ∧ Set.InjOn f (D : Set I) ∧ ∀ i ∈ D,
      f i ∈ pool i ∧ f i ∉ F ∧ (i ≠ r → p i ∈ D ∧ E (f (p i)) (f i))
  have hr : Good {r} := by
    refine ⟨fun _ ↦ w, rfl, by simp, by simp, ?_⟩
    simpa using And.intro hw hwF
  obtain ⟨D, hD, hmax⟩ := exists_max_image (univ.filter Good) Finset.card
    ⟨{r}, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  obtain ⟨f, hfr, hrD, hInj, hf⟩ := (mem_filter.mp hD).2
  have hU : D = univ := by
    by_contra h
    have hnon : (univ \ D).Nonempty := by
      obtain ⟨i, hi⟩ : ∃ i, i ∉ D := by simpa [eq_univ_iff_forall] using h
      exact ⟨i, by simpa⟩
    obtain ⟨i, hi0, hiMin⟩ := exists_min_image (univ \ D) rank hnon
    have hi : i ∉ D := (mem_sdiff.mp hi0).2
    have hir : i ≠ r := fun H ↦ hi (H ▸ hrD)
    have hpi : p i ∈ D := by
      by_contra H
      exact (hp i hir).not_ge (hiMin (p i) (mem_sdiff.mpr ⟨mem_univ _, H⟩))
    have hDlt : D.card < Fintype.card I := by
      simpa using card_lt_card (ssubset_univ_iff.mpr h)
    have hlt : (D.image f ∪ F).card < ((pool i).filter (E (f (p i)))).card :=
      calc (D.image f ∪ F).card ≤ D.card + F.card :=
             (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
           _ < Fintype.card I + F.card := Nat.add_lt_add_right hDlt _
           _ ≤ _ := hdeg i hir _ (hf (p i) hpi).1
    obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hvi : v ∈ pool i := (mem_filter.mp hv).1
    have hvE : E (f (p i)) v := (mem_filter.mp hv).2
    have hvf : v ∉ F := fun q ↦ hv' (mem_union_right _ q)
    have hvD : ∀ j ∈ D, f j ≠ v := fun j hj hjv ↦ hv' (mem_union_left _
      (mem_image.mpr ⟨j, hj, hjv⟩))
    let g : I → V := Function.update f i v
    have hgi : g i = v := Function.update_self ..
    have hg : ∀ j ∈ D, g j = f j := fun j hj ↦ Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
    have hgD : Good (insert i D) := by
      refine ⟨g, (hg _ hrD).trans hfr, mem_insert_of_mem hrD, ?_, ?_⟩
      · intro a ha b hb heq
        change a ∈ insert i D at ha
        change b ∈ insert i D at hb
        rcases mem_insert.mp ha with e₁ | h₁ <;> rcases mem_insert.mp hb with e₂ | h₂
        · exact e₁.trans e₂.symm
        · exact by subst a; exact ((hvD _ h₂) ((hg _ h₂).symm.trans (heq.symm.trans hgi))).elim
        · exact by subst b; exact ((hvD _ h₁) ((hg _ h₁).symm.trans (heq.trans hgi))).elim
        · exact hInj h₁ h₂ ((hg _ h₁).symm.trans (heq.trans (hg _ h₂)))
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact ⟨hgi.symm ▸ hvi, hgi.symm ▸ hvf, fun _ ↦ ⟨mem_insert_of_mem hpi,
            by rwa [hg _ hpi, hgi]⟩⟩
        · rw [hg _ hj]
          obtain ⟨hja, hjF, hjE⟩ := hf j hj
          refine ⟨hja, hjF, fun hne ↦ ?_⟩
          obtain ⟨hjp, H⟩ := hjE hne
          exact ⟨mem_insert_of_mem hjp, by rwa [hg _ hjp]⟩
    have H := hmax _ (mem_filter.mpr ⟨mem_univ _, hgD⟩)
    simp [card_insert_of_notMem hi] at H
  subst D
  exact ⟨⟨f, fun a b hab ↦ hInj (mem_univ a) (mem_univ b) hab⟩, hfr, fun i ↦
    let h := hf i (mem_univ i)
    ⟨h.1, h.2.1, fun hi ↦ (h.2.2 hi).2⟩⟩

/-- `base i` is a neighbor of `root`; each pair `i,r` carries its private `l` nodes,
forming a path starting at `base i`. -/
inductive Node (t h l : ℕ) : Type
  | root
  | base (i : Fin t)
  | seg (i : Fin t) (r : Fin h) (k : Fin l)
  deriving DecidableEq, Fintype

namespace Node

variable {t h l : ℕ}

@[simp] theorem card_node (t h l : ℕ) : Fintype.card (Node t h l) = 1 + t + t * h * l := by
  let e : Node t h l ≃ Unit ⊕ Fin t ⊕ Fin t × Fin h × Fin l :=
    { toFun
        | .root => .inl ()
        | .base i => .inr (.inl i)
        | .seg i r k => .inr (.inr (i, r, k))
      invFun
        | .inl _ => .root
        | .inr (.inl i) => .base i
        | .inr (.inr (i,r,k)) => .seg i r k
      left_inv a := by cases a <;> rfl
      right_inv a := by rcases a with ⟨⟩ | (_ | ⟨_,_,_⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp [Nat.add_assoc, Nat.mul_assoc]

def depth : Node t h l → ℕ
  | .root => 0
  | .base _ => 1
  | .seg _ _ k => k.val + 2

/-- The vertex at a designated distance from the base on a chosen arm. -/
def path (i : Fin t) (r : Fin h) (k : Fin (l+1)) : Node t h l :=
  Fin.cases (.base i) (.seg i r) k

@[simp] lemma path_zero (i : Fin t) (r : Fin h) : path (l := l) i r 0 = .base i := rfl
@[simp] lemma path_succ (i : Fin t) (r : Fin h) (k : Fin l) : path i r k.succ = .seg i r k := rfl
@[simp] lemma depth_path (i : Fin t) (r : Fin h) (k : Fin (l+1)) :
    depth (path i r k) = k.val+1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> rfl

def parent : Node t h l → Node t h l
  | .root => .root
  | .base _ => .root
  | .seg i r k => path i r k.castSucc

@[simp] lemma parent_path_succ (i : Fin t) (r : Fin h) (k : Fin l) :
    parent (path i r k.succ) = path i r k.castSucc := rfl

lemma depth_parent {u : Node t h l} (hu : u ≠ .root) : depth u = depth (parent u) + 1 := by
  cases u with
  | root => contradiction
  | base i => rfl
  | seg i r k =>
    change k.val + 2 = depth (path i r k.castSucc) + 1
    rw [depth_path]
    rfl

end Node

/-- The tail fan with all terminals on side `S`. Its parent-indexed form encodes all
required disjointness by the injectivity of one map. No assumption beyond the two
minimum degrees is imposed on the bipartite relation. -/
theorem exists_fan {V : Type*} {t h l : ℕ} (G : SimpleGraph V) (S Z F : Finset V)
    (hSZ : ∀ x ∈ S, 1 + t + t*h*l + F.card ≤ (Z.filter (G.Adj x)).card)
    (hZS : ∀ x ∈ Z, 1 + t + t*h*l + F.card ≤ (S.filter (G.Adj x)).card)
    (w : V) (hw : w ∈ (if Even l then Z else S)) (hwF : w ∉ F) :
    ∃ f : Node t h l ↪ V, f .root = w ∧ (∀ u, f u ∉ F) ∧
      (∀ i, G.Adj w (f (.base i))) ∧
      (∀ i r (k : Fin l), G.Adj (f (Node.path i r k.castSucc)) (f (Node.path i r k.succ))) ∧
      (∀ i r, f (Node.path i r (Fin.last l)) ∈ S) := by
  classical
  let pool (u : Node t h l) : Finset V := if Even (l + u.depth) then Z else S
  have hroot : w ∈ pool .root := by simpa [pool, Node.depth] using hw
  have hsize : ∀ u : Node t h l, u ≠ .root → ∀ x ∈ pool u.parent,
      Fintype.card (Node t h l) + F.card ≤ ((pool u).filter (G.Adj x)).card := by
    intro u hu x hx
    have hflip : Even (l + u.depth) ↔ ¬ Even (l + u.parent.depth) := by
      rw [Node.depth_parent hu, ← Nat.add_assoc, Nat.even_add_one]
    by_cases hp : Even (l + u.parent.depth)
    · have hn : ¬ Even (l + u.depth) := fun h ↦ hflip.mp h hp
      simpa [pool, hn] using hZS x (by simpa [pool, hp] using hx)
    · have hn : Even (l + u.depth) := hflip.mpr hp
      simpa [pool, hn] using hSZ x (by simpa [pool, hp] using hx)
  obtain ⟨f, hfr, hf⟩ := exists_parent_embedding Node.root Node.parent Node.depth
    (fun _ hu ↦ by rw [Node.depth_parent hu]; omega) pool F G.Adj w hroot hwF hsize
  refine ⟨f, hfr, fun u ↦ (hf u).2.1, fun i ↦ ?_, fun i r k ↦ ?_, fun i r ↦ ?_⟩
  · rw [← hfr]
    exact (hf (.base i)).2.2 (by simp)
  · exact (hf (.seg i r k)).2.2 (by simp)
  · have he : ¬ Even (l + (Node.path i r (Fin.last l)).depth) := by
      simp [← Nat.add_assoc, Nat.even_add_one]
    simpa only [pool, if_neg he] using (hf (Node.path i r (Fin.last l))).1

end Erdos571.Tail
