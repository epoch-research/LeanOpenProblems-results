import Mathlib

namespace Erdos548.AverageStopping
open Finset SimpleGraph
noncomputable section
variable {W V : Type*}

/-- Splitting a tree across a specified root edge. No other edge crosses. -/
theorem tree_split (T : SimpleGraph W) (ht : T.IsTree) (c d : W) (hcd : T.Adj c d) :
    ∃ L : Set W, c ∈ L ∧ d ∉ L ∧ (T.induce L).IsTree ∧ (T.induce Lᶜ).IsTree ∧
      ∀ i j, i ∈ L → j ∉ L → T.Adj i j → i = c ∧ j = d := by
  classical
  let K := T.deleteEdges {s(c,d)}
  let C := K.connectedComponentMk c
  let D := K.connectedComponentMk d
  let L := C.supp
  let M := D.supp
  have hne : C ≠ D := fun he =>
    (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hcd)) (ConnectedComponent.exact he)
  have hc : c ∈ L := rfl
  have hd : d ∈ M := rfl
  have disj (v : W) (h1 : v ∈ L) (h2 : v ∈ M) : False := hne (h1.symm.trans h2)
  let covered (v : W) := v ∈ L ∨ v ∈ M
  have move {i j : W} (hij : T.Adj i j) : covered i → covered j := by
    intro h
    by_cases e : s(i,j) = s(c,d)
    · rcases Sym2.eq_iff.mp e with ⟨_,rfl⟩ | ⟨_,rfl⟩; exact Or.inr hd; exact Or.inl hc
    · have ij : K.Adj i j := deleteEdges_adj.mpr ⟨hij, by simpa using e⟩
      exact h.imp (C.mem_supp_congr_adj ij).mp (D.mem_supp_congr_adj ij).mp
  have walk {i j : W} (p : T.Walk i j) : covered j → covered i := by
    induction p with
    | nil => exact id
    | cons h p ih => exact (move h.symm).comp ih
  have cover (v : W) : covered v := walk (ht.connected.preconnected v c).some (Or.inl hc)
  have eM : M = Lᶜ := by
    ext v; exact ⟨fun h2 h1 => disj v h1 h2, fun h => (cover v).resolve_left h⟩
  have tree (A : K.ConnectedComponent) : (T.induce A.supp).IsTree := by
    refine ⟨A.connected_toSimpleGraph.mono ?_, ht.isAcyclic.induce _⟩
    intro i j h; exact (deleteEdges_adj.mp h).1
  refine ⟨L,hc,fun hl => disj d hl hd,tree C,eM ▸ tree D,?_⟩
  intro i j hi hj hij
  by_cases e : s(i,j) = s(c,d)
  · rcases Sym2.eq_iff.mp e with hh | ⟨h,rfl⟩; exact hh; exact (hj hc).elim
  · have ij : K.Adj i j := deleteEdges_adj.mpr ⟨hij, by simpa using e⟩
    exact (hj ((C.mem_supp_congr_adj ij).mp hi)).elim

/-- Rooted, injective, not induced. Only nonroot images are required in S. -/
def fits (G : SimpleGraph V) (T : SimpleGraph W) (c : W) (x : V) (S : Finset V) : Prop :=
  ∃ f : T.Copy G, f c = x ∧ ∀ i, i ≠ c → f i ∈ S

theorem mono_fits (G : SimpleGraph V) (T : SimpleGraph W) (c : W) (x : V) : Monotone (fits G T c x) := by
  rintro _ _ h ⟨f,hf,hm⟩; exact ⟨f,hf,fun i hi => h (hm i hi)⟩

/-- Paste copies on the two shores of the *tree* cut, meeting all injectivity
and adjacency requirements. Only the left root may lie outside `A ∪ B`. -/
theorem paste_pinned (G : SimpleGraph V) (T : SimpleGraph W) {L : Set W} {c d : W}
    (hc : c ∈ L) (hd : d ∉ L) (cut : ∀ i j, i ∈ L → j ∉ L → T.Adj i j → i = c ∧ j = d)
    {A B S : Finset V} {x y : V} (hA : A ⊆ S) (hB : B ⊆ S) (hx : x ∉ S)
    (hdis : Disjoint A B) (hy : y ∈ B) (hxy : G.Adj x y)
    (left : fits G (T.induce L) ⟨c,hc⟩ x A)
    (right : fits G (T.induce Lᶜ) ⟨d,hd⟩ y B) :
    ∃ f : T.Copy G, f c = x ∧ f d = y ∧ ∀ i, i ≠ c → f i ∈ S := by
  classical
  obtain ⟨f,fc,fmem⟩ := left
  obtain ⟨g,gd,gmem⟩ := right
  let F (i : W) := if h : i ∈ L then f ⟨i,h⟩ else g ⟨i,h⟩
  have l (i : W) (hi : i ∈ L) : F i = f ⟨i,hi⟩ := dif_pos hi
  have r (i : W) (hi : i ∉ L) : F i = g ⟨i,hi⟩ := dif_neg hi
  have lm (i : W) (hi : i ∈ L) (h : i ≠ c) : F i ∈ A :=
    l i hi ▸ fmem ⟨i,hi⟩ (fun e => h (congrArg Subtype.val e))
  have rm (i : W) (hi : i ∉ L) : F i ∈ B := by
    by_cases h : i = d
    · subst i; rwa [r d hd, gd]
    · rw [r i hi]; exact gmem ⟨i,hi⟩ (fun e => h (congrArg Subtype.val e))
  have cross {i j} (hi : i ∈ L) (hj : j ∉ L) : F i ≠ F j := by
    intro e; by_cases h : i = c
    · subst i; rw [l c hc, fc] at e; exact hx (e ▸ hB (rm j hj))
    · exact disjoint_left.mp hdis (lm i hi h) (e ▸ rm j hj)
  have inj : Function.Injective F := by
    intro i j e; by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
    · rw [l i hi, l j hj] at e; exact congrArg Subtype.val (f.injective e)
    · exact (cross hi hj e).elim
    · exact (cross hj hi e.symm).elim
    · rw [r i hi, r j hj] at e; exact congrArg Subtype.val (g.injective e)
  have bridge {i j} (hi : i ∈ L) (hj : j ∉ L) (h : T.Adj i j) : G.Adj (F i) (F j) := by
    obtain ⟨ei,ej⟩ := cut _ _ hi hj h; subst i; subst j; rwa [l c hc, fc, r d hd, gd]
  let hom : T →g G := ⟨F, by
    intro i j h; by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
    · rw [l i hi, l j hj]; exact f.toHom.map_rel (show (T.induce L).Adj ⟨i,hi⟩ ⟨j,hj⟩ from h)
    · exact bridge hi hj h
    · exact (bridge hj hi h.symm).symm
    · rw [r i hi, r j hj]; exact g.toHom.map_rel (show (T.induce Lᶜ).Adj ⟨i,hi⟩ ⟨j,hj⟩ from h)⟩
  refine ⟨⟨hom,inj⟩, (l c hc).trans fc, (r d hd).trans gd, ?_⟩
  intro i h; by_cases hi : i ∈ L
  · exact hA (lm i hi h)
  · exact hB (rm i hi)

end
end Erdos548.AverageStopping
