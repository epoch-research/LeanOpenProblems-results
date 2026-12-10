import Submission.Lower.Power
import Submission.Upper.BatchClassify

/-! # The endpoint-rooted path

`rootedPath u` has `u` private vertices and length `u+1`. Its clean powers
are exactly the equal-length theta graphs (with the branch index retained on
all internal vertices). The embedding lemma takes ordinary `Batch.RichEnds`.
-/

namespace Erdos571.Theta
open SimpleGraph Finset Alg Batch

/-- Position along the path, numbered from the root `false` towards `true`. -/
def pos {u : ℕ} : Bool ⊕ Fin u → ℕ
  | .inl false => 0
  | .inl true => u+1
  | .inr i => i.val+1

lemma pos_le {u : ℕ} (v : Bool ⊕ Fin u) : pos v ≤ u+1 := by
  rcases v with (_ | _) | i <;> simp [pos]

lemma pos_inj {u : ℕ} : Function.Injective (pos (u := u)) := by
  rintro ((_ | _) | i) ((_ | _) | j) e <;> simp_all [pos,Fin.ext_iff] <;> omega

/-- The vertex at a given position (clamped to the last root if necessary). -/
def vertex (u i : ℕ) : Bool ⊕ Fin u :=
  if h₀ : i = 0 then .inl false else if h : i ≤ u then .inr ⟨i-1,by omega⟩ else .inl true

lemma pos_vertex {u i : ℕ} (h : i ≤ u+1) : pos (vertex u i) = i := by
  unfold vertex
  split
  · next hi => exact hi.symm
  · split <;> simp only [pos] <;> omega

/-- The path of length `u+1` with both endpoints as roots. -/
def rootedPath (u : ℕ) : SimpleGraph (Bool ⊕ Fin u) where
  Adj x y := pos x+1 = pos y ∨ pos y+1 = pos x
  symm.symm _ _ := Or.symm
  loopless.irrefl x h := by rcases h with h | h <;> omega

instance (u : ℕ) : DecidableRel (rootedPath u).Adj := by
  intro x y; dsimp [rootedPath]; infer_instance

/-- Forgetting which vertices are roots gives mathlib's path on `u+2` vertices.
The equivalence takes the `false` root to 0 and the `true` root to `u+1`. -/
def rootedPathIso (u : ℕ) : rootedPath u ≃g pathGraph (u+2) where
  toFun x := ⟨pos x, Nat.lt_succ_of_le (pos_le x)⟩
  invFun i := vertex u i
  left_inv x := pos_inj (pos_vertex (pos_le x))
  right_inv i := Fin.ext (pos_vertex (by omega))
  map_rel_iff' := pathGraph_adj

lemma rootedPath_preconnected (u : ℕ) : (rootedPath u).Preconnected :=
  (rootedPathIso u).preconnected_iff.mpr (pathGraph_preconnected _)

lemma roots_independent {u : ℕ} (hu : 0 < u) (x y : Bool) : ¬ (rootedPath u).Adj (.inl x) (.inl y) := by
  cases x <;> cases y <;> simp [rootedPath,pos] <;> omega

lemma rootedPath_bipartite (u : ℕ) : (rootedPath u).IsBipartite := by
  refine ⟨Coloring.mk (fun x ↦ (⟨pos x % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro x y h e
  have he := congrArg Fin.val e
  change pos x % 2 = pos y % 2 at he
  rcases h with h | h <;> omega

lemma rootedPath_no_isolates (u : ℕ) (x : Bool ⊕ Fin u) : ∃ y, (rootedPath u).Adj x y := by
  by_cases h : pos x = 0
  · exact ⟨vertex u 1, Or.inl (by rw [h,pos_vertex (by omega : 1 ≤ u+1)])⟩
  · exact ⟨vertex u (pos x-1),Or.inr (by rw [pos_vertex (by have := pos_le x; omega : pos x-1 ≤ u+1)]; omega)⟩

open Classical in
lemma rootedPath_edges (u : ℕ) : (rootedPath u).edgeFinset.card = u+1 := by
  classical
  let f (i : Fin (u+1)) := s(vertex u i.val,vertex u (i.val+1))
  have inj : Function.Injective f := by
    intro i j e
    rcases Sym2.eq_iff.mp e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Fin.ext (by simpa only [pos_vertex i.isLt.le,pos_vertex j.isLt.le] using congrArg pos ha)
    · have ea := congrArg pos ha; have eb := congrArg pos hb
      simp only [pos_vertex i.isLt.le,pos_vertex j.isLt.le,pos_vertex i.isLt,pos_vertex j.isLt] at ea eb
      omega
  have eq : (rootedPath u).edgeFinset = univ.image f := by
    ext e; refine Sym2.inductionOn e ?_; intro x y
    simp only [mem_edgeFinset,mem_image,mem_univ,true_and]
    constructor
    · have both {a b : Bool ⊕ Fin u} (h : pos a+1 = pos b) : ∃ i, f i = s(a,b) := by
        have hb := pos_le b
        let i : Fin (u+1) := ⟨pos a,by omega⟩
        refine ⟨i,Sym2.eq_iff.mpr (Or.inl ⟨pos_inj (pos_vertex (pos_le a)),pos_inj ?_⟩)⟩
        change pos (vertex u (pos a + 1)) = pos b
        rw [h,pos_vertex hb]
      rintro (h|h)
      · exact both h
      · simpa only [Sym2.eq_swap] using both h
    · rintro ⟨i,h⟩
      have ha : (rootedPath u).Adj (vertex u i.val) (vertex u (i.val+1)) := Or.inl (by
        rw [pos_vertex i.isLt.le,pos_vertex i.isLt])
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ha
      · exact ha.symm
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- An internally disjoint path family embeds the clean rooted power. -/
theorem contained_of_rich {V : Type*} {G : SimpleGraph V} {x y : V} {u t : ℕ}
    (hu : 0 < u) (ht : 0 < t) (h : RichEnds G (u+1) t x y) : cleanPower (rootedPath u) t ⊑ G := by
  obtain ⟨p,ends,sep⟩ := h
  let r (b : Bool) := if b then y else x
  let f : Bool ⊕ (Fin t × Fin u) → V := Sum.elim r (fun z ↦ (p z.1).get (z.2.val+1))
  have agree (i : Fin t) (v : Bool ⊕ Fin u) : f (powerCopy (rootedPath u) i v) = (p i).get (pos v) := by
    rcases v with (_ | _) | j
    · exact (ends i).1.symm
    · exact (ends i).2.symm
    · rfl
  have brinj (i : Fin t) : Function.Injective (fun v ↦ f (powerCopy (rootedPath u) i v)) := by
    intro a b he; dsimp only at he; rw [agree,agree] at he
    exact pos_inj (Segment.inj (pos_le a) (pos_le b) he)
  have brmap (i : Fin t) {a b} (hab : (rootedPath u).Adj a b) :
      G.Adj (f (powerCopy (rootedPath u) i a)) (f (powerCopy (rootedPath u) i b)) := by
    rw [agree,agree]
    rcases hab with h | h
    · rw [← h]; exact (p i).adj (by have := pos_le b; omega)
    · rw [← h]; exact ((p i).adj (by have := pos_le a; omega)).symm
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · rintro (a|⟨i,j⟩) (b|⟨l,m⟩) h
    · exact (roots_independent hu a b h.2).elim
    · exact brmap l (a := .inl a) (b := .inr m) h
    · exact brmap i (a := .inr j) (b := .inl b) h
    · obtain rfl : i = l := h.1
      exact brmap i (a := .inr j) (b := .inr m) h.2
  · rintro (a|⟨i,j⟩) (b|⟨l,m⟩) he
    · exact congrArg Sum.inl (Sum.inl.inj (brinj ⟨0,ht⟩ (a₁ := .inl a) (a₂ := .inl b) he))
    · exact nomatch brinj l (a₁ := .inl a) (a₂ := .inr m) he
    · exact nomatch brinj i (a₁ := .inr j) (a₂ := .inl b) he
    · by_cases hi : i = l
      · subst l
        obtain rfl := Sum.inr.inj (brinj i (a₁ := .inr j) (a₂ := .inr m) he); rfl
      · exact (sep i l hi (j.val+1) (Nat.succ_pos _) (by omega) (m.val+1) (Nat.succ_pos _) (by omega) he).elim

/-- Read the branches of a copy as an ordered `RichEnds` certificate. -/
theorem rich_of_contained {V : Type*} {G : SimpleGraph V} {u t : ℕ}
    (h : cleanPower (rootedPath u) t ⊑ G) : ∃ x y, RichEnds G (u+1) t x y := by
  obtain ⟨c⟩ := h
  let base : Segment (rootedPath u) (u+1) := Segment.ofSeq (vertex u)
    (fun _ ha _ hb e ↦ (pos_vertex ha).symm.trans ((congrArg pos e).trans (pos_vertex hb)))
    (fun a ha ↦ Or.inl (by rw [pos_vertex ha.le,pos_vertex ha]))
  let f (i : Fin t) := c.comp (powerCopy (rootedPath u) i)
  let p (i : Fin t) : Segment G (u+1) := base.map (f i) (f i).injective (fun _ _ e ↦ (f i).toHom.map_adj e)
  have readAt (i : Fin t) {a : ℕ} (ha : a ≤ u+1) :
      (p i).get a = c (powerCopy (rootedPath u) i (vertex u a)) := by
    change c (powerCopy (rootedPath u) i (vertex u (min a (u+1)))) = _
    rw [min_eq_left ha]
  refine ⟨c (.inl false),c (.inl true),p,fun i ↦ ?_,?_⟩
  · simp [readAt i (Nat.zero_le _),readAt i le_rfl,vertex]
  · intro i j hij a ha₀ ha b hb₀ hb he
    rw [readAt i ha.le,readAt j hb.le] at he
    simp only [vertex,dif_neg ha₀.ne',dif_neg hb₀.ne',dif_pos (by omega : a ≤ u),
      dif_pos (by omega : b ≤ u),powerCopy_inr] at he
    exact hij (congrArg Prod.fst (Sum.inr.inj (c.injective he)))

/-- For positive `u,t`, containment is *equivalent* to the ordinary
internally disjoint path criterion, even without any finiteness on the host. -/
theorem contained_iff_rich {V : Type*} {G : SimpleGraph V} {u t : ℕ} (hu : 0 < u) (ht : 0 < t) :
    cleanPower (rootedPath u) t ⊑ G ↔ ∃ x y, RichEnds G (u+1) t x y :=
  ⟨rich_of_contained, fun ⟨_,_,h⟩ ↦ contained_of_rich hu ht h⟩

end Erdos571.Theta
