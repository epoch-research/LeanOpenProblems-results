import Submission.Core
import Submission.SpokeBatch

/-! # The oriented interfaces of a shell contraction.

The pair set consists precisely of the edges from a healthy shell vertex to an
exterior vertex not prepaid in the shell-to-large-neighborhood cut. -/
namespace EGLocalEdges
open SimpleGraph Finset
open scoped Classical
variable {V : Type*}

/-- `C` is the set of healthy shell vertices, `E` the sparse exterior. -/
noncomputable def links (G : SimpleGraph V) (C E : Finset V) := G.interedges C E

@[simp] lemma mem_links {G : SimpleGraph V} {C E : Finset V} {a y : V} :
    (a,y) ∈ links G C E ↔ a ∈ C ∧ y ∈ E ∧ G.Adj a y := G.mk_mem_interedges_iff

lemma row_links {G : SimpleGraph V} {C E : Finset V} (a : V) :
    EGSpokes.rowDegree (links G C E) a = if a ∈ C then EGCore.degreeOn G E a else 0 := by
  classical
  by_cases ha : a ∈ C
  · rw [if_pos ha]
    let P : V ↪ V × V := ⟨(a,·), fun _ _ h ↦ congrArg Prod.snd h⟩
    change ((links G C E).filter (fun p ↦ p.1 = a)).card = (E.filter (G.Adj a)).card
    rw [← card_map P]
    congr 1
    ext ⟨u,v⟩
    simp only [Finset.mem_filter, mem_links, Finset.mem_map]
    change (u ∈ C ∧ v ∈ E ∧ G.Adj u v) ∧ u = a ↔ ∃ j, (j ∈ E ∧ G.Adj a j) ∧ (a,j)=(u,v)
    constructor
    · rintro ⟨⟨_, h, h'⟩, rfl⟩; exact ⟨v,⟨h,h'⟩,rfl⟩
    · rintro ⟨_,⟨h,h'⟩,he⟩; cases he; exact ⟨⟨ha,h,h'⟩,rfl⟩
  · rw [if_neg ha]
    unfold EGSpokes.rowDegree
    apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨u,v⟩ hp
    obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hp
    exact ha <| ht ▸ (mem_links.mp hu).1

lemma card_links (G : SimpleGraph V) (C E : Finset V) :
    (links G C E).card = ∑ a ∈ C, EGCore.degreeOn G E a := by
  classical
  calc _ = ∑ a ∈ C, EGSpokes.rowDegree (links G C E) a :=
          Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun ⟨a,v⟩ h ↦ (mem_links.mp h).1)
       _ = _ := Finset.sum_congr rfl (fun a ha ↦ by rw [row_links, if_pos ha])

/-- The input to the spoke scheduler on the healthy part of a shell. -/
lemma link_bounds (G : SimpleGraph V) (B E : Finset V) (D m : ℕ)
    (hm : ∑ v ∈ B, EGCore.degreeOn G E v ≤ m) :
    let C := B \ EGCore.hubs G B E D
    (links G C E).card ≤ m ∧
    (∀ v : V, EGSpokes.rowDegree (links G C E) v ≤ D) := by
  classical
  intro C
  refine ⟨?_,?_⟩
  · rw [card_links]
    exact (Finset.sum_le_sum_of_subset (s:=C) (t:=B) Finset.sdiff_subset).trans hm
  · intro v; rw [row_links]
    split_ifs with hv
    · exact EGCore.degreeOn_le_of_sdiff_hubs hv
    · exact Nat.zero_le _

/-- After pairing, name the targets neighboring the proxy and their unique ports. -/
lemma rem_function {G : SimpleGraph V} {C E : Finset V} (Q : EGSpokes.Pairing (links G C E)) :
    ∃ (J : Finset V) (port : J → V), J ⊆ E ∧
      (∀ i : J, port i ∈ C ∧ G.Adj (port i) i) ∧
      (∀ a y, (a,y) ∈ Q.rem ↔ ∃ i : J, y = i.1 ∧ a = port i) ∧
      (∀ a, ((Finset.univ : Finset J).filter (fun i ↦ port i = a)).card ≤
        EGSpokes.rowDegree (links G C E) a) := by
  classical
  let J := Q.rem.image Prod.snd
  have mk (i : J) : ∃ a, (a,i.val) ∈ Q.rem := by
    obtain ⟨⟨a,y⟩, h, rfl⟩ := Finset.mem_image.mp i.property
    exact ⟨a,h⟩
  choose f hf using mk
  have hCE (i : J) := mem_links.mp (Finset.sdiff_subset (hf i))
  refine ⟨J,f,fun y hy ↦ (hCE ⟨y,hy⟩).2.1, fun i ↦ ⟨(hCE i).1,(hCE i).2.2⟩,?_,?_⟩
  · intro a y; constructor
    · intro h
      have hy : y ∈ J := Finset.mem_image_of_mem Prod.snd h
      exact ⟨⟨y,hy⟩,rfl,Q.sparse h (hf ⟨y,hy⟩)⟩
    · rintro ⟨i,rfl,rfl⟩; exact hf i
  · intro a
    apply Finset.card_le_card_of_injOn (fun i : J ↦ (a,i.val))
    · intro i hi
      have hfa := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨hfa ▸ Finset.sdiff_subset (hf i), rfl⟩
    · intro i _ j _ h; exact Subtype.ext (congrArg Prod.snd h)

/-- End of coverage check. The three base families (inside `C\U`, inside the
surviving complement of `C`, all indexed links) miss only cleanup edges: the
cut from `C` to `X∪Z`, or edges inside `C` incident to `U`. -/
lemma cover_cleanup [Fintype V] {G H : SimpleGraph V} {B Z X U : Finset V}
    (main : ∀ {u v}, u ∈ (B \ Z) \ U → v ∈ (B \ Z) \ U → G.Adj u v → H.Adj u v)
    (outside : ∀ {u v}, u ∉ B \ Z → v ∉ B \ Z → G.Adj u v → H.Adj u v)
    (fwd : ∀ {u v}, (u,v) ∈ links G (B \ Z) ((Finset.univ \ B) \ X) → H.Adj u v) :
    ∀ {u v}, G.Adj u v → ¬ H.Adj u v →
      ((u ∈ B \ Z ∧ v ∈ X ∪ Z) ∨ (v ∈ B \ Z ∧ u ∈ X ∪ Z)) ∨
        (u ∈ B \ Z ∧ v ∈ B \ Z ∧ (u ∈ U ∨ v ∈ U)) := by
  classical
  intro u v hg hn
  by_cases hu : u ∈ B \ Z <;> by_cases hv : v ∈ B \ Z
  · right; refine ⟨hu,hv,?_⟩; by_contra! h
    exact hn (main (Finset.mem_sdiff.mpr ⟨hu,h.1⟩) (Finset.mem_sdiff.mpr ⟨hv,h.2⟩) hg)
  · left; left; refine ⟨hu,?_⟩
    by_contra! h; simp only [Finset.mem_union, not_or] at h
    have hvB : v ∉ B := fun hB ↦ hv (Finset.mem_sdiff.mpr ⟨hB,h.2⟩)
    exact hn (fwd (mem_links.mpr ⟨hu,by simp [hvB,h.1],hg⟩))
  · left; right; refine ⟨hv,?_⟩
    by_contra! h; simp only [Finset.mem_union, not_or] at h
    have huB : u ∉ B := fun hB ↦ hu (Finset.mem_sdiff.mpr ⟨hB,h.2⟩)
    exact hn (fwd (mem_links.mpr ⟨hv,by simp [huB,h.1],hg.symm⟩)).symm
  · exact (hn (outside hu hv hg)).elim

/-- Ready-to-apply coverage callback for `EGDenseClean.cleanup`. Its final
three membership formulas are definitionally `cross`, `cross`, `reservoir`. -/
lemma cov [Fintype V] {G H : SimpleGraph V} {B Z X U : Finset V}
    (main : ∀ {u v}, u ∈ (B \ Z) \ U → v ∈ (B \ Z) \ U → G.Adj u v → H.Adj u v)
    (outside : ∀ {u v}, u ∉ B \ Z → v ∉ B \ Z → G.Adj u v → H.Adj u v)
    (fwd : ∀ {u v}, (u,v) ∈ links G (B \ Z) ((Finset.univ \ B) \ X) → H.Adj u v) :
    ∀ u v, G.Adj u v → ¬((u∈B\Z ∧ v∈X) ∨ (v∈B\Z ∧ u∈X)) →
      ¬((u∈B\Z ∧ v∈Z) ∨ (v∈B\Z ∧ u∈Z)) →
      ¬(u∈B\Z ∧ v∈B\Z ∧ (u∈U ∨ v∈U)) → H.Adj u v := by
  classical
  intro u v hg hX hZ hU
  by_contra! hn
  have ht := cover_cleanup main outside fwd hg hn
  simp only [Finset.mem_union] at ht
  tauto

end EGLocalEdges
