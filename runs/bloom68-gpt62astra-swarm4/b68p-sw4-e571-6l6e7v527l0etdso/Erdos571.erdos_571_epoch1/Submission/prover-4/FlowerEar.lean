import Mathlib

namespace Erdos571.Flower

open SimpleGraph Function Set

variable {V : Type} (G : SimpleGraph V) (c : V → Bool) {l : ℕ}

abbrev EarVert (l : ℕ) := Bool ⊕ V ⊕ (G.edgeSet × Fin l)

namespace Ear

abbrev anchor (x : Bool) : EarVert G l := .inl x
abbrev base (v : V) : EarVert G l := .inr (.inl v)
abbrev node (e : G.edgeSet) (j : Fin l) : EarVert G l := .inr (.inr ⟨e,j⟩)

noncomputable def ends (e : G.edgeSet) : V × V := if c e.1.out.1 then e.1.out.swap else e.1.out

lemma ends_spec (e : G.edgeSet) : s((ends G c e).1,(ends G c e).2) = e := by
  unfold ends
  split_ifs
  · rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]; exact e.1.out_eq
  · exact e.1.out_eq

lemma ends_ne (e : G.edgeSet) : (ends G c e).1 ≠ (ends G c e).2 := by
  apply SimpleGraph.Adj.ne (G := G)
  change s((ends G c e).1,(ends G c e).2) ∈ G.edgeSet
  rw [ends_spec]; exact e.prop

lemma ends_colors (hc : ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) (e : G.edgeSet) :
    c (ends G c e).1 = false ∧ c (ends G c e).2 = true := by
  have hn : c e.1.out.1 ≠ c e.1.out.2 := by
    apply hc
    change Quot.mk (Sym2.Rel V) e.1.out ∈ G.edgeSet
    rw [e.1.out_eq]; exact e.prop
  cases hx : c e.1.out.1 <;> cases hy : c e.1.out.2 <;> simp_all [ends]

noncomputable def route (e : G.edgeSet) : Fin (l+2) → EarVert G l :=
  Fin.cons (base G (ends G c e).1) (Fin.snoc (node G e) (base G (ends G c e).2))

@[simp] lemma route_zero (e : G.edgeSet) : route G c e (0 : Fin (l+2)) = base G (ends G c e).1 := rfl

@[simp] lemma route_last (e : G.edgeSet) : route G c e (Fin.last (l+1)) = base G (ends G c e).2 := by
  rw [← Fin.succ_last, route, Fin.cons_succ, Fin.snoc_last]

@[simp] lemma route_inner (e : G.edgeSet) (j : Fin l) :
    route G c e j.castSucc.succ = node G e j := by simp [route]

lemma route_injective (e : G.edgeSet) : Injective (route G c (l := l) e) := by
  apply Fin.cons_injective_of_injective
  · rintro ⟨i,h⟩
    cases i using Fin.lastCases with
    | last => simp [ends_ne, Ne.symm (ends_ne G c e)] at h
    | cast i => simp [base,node] at h
  · intro i j h
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp_all [base,node]

noncomputable def segment (l : ℕ) (p : G.edgeSet × Fin (l+1)) : Sym2 (EarVert G l) :=
  s(route G c p.1 p.2.castSucc, route G c p.1 p.2.succ)

def spoke (v : V) : Sym2 (EarVert G l) := s(base G v, anchor G (c v))

lemma route_not_anchor (e : G.edgeSet) (i : Fin (l+2)) (x : Bool) : route G c e i ≠ anchor G x := by
  cases i using Fin.cases with
  | zero => simp [base]
  | succ i => cases i using Fin.lastCases <;> simp [route,base,node]

lemma segment_ne_spoke (p : G.edgeSet × Fin (l+1)) (v : V) : segment G c l p ≠ spoke G c v := by
  intro h
  have hx : anchor G (c v) ∈ segment G c l p := h ▸ Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.mp hx with h|h <;> exact route_not_anchor G c _ _ _ h.symm

lemma spoke_injective (l : ℕ) : Injective (spoke G c (l := l)) := by
  intro v w h
  rcases (Sym2.rel_iff.mp (Sym2.exact h)) with h | h
  · simpa [base] using h.1
  · simp [base] at h

lemma segment_ne_diag (p : G.edgeSet × Fin (l+1)) : ¬ (segment G c l p).IsDiag := by
  apply Sym2.mk_isDiag_iff.not.mpr
  exact (route_injective G c p.1).ne (fun h ↦ by have := congrArg Fin.val h; simp at this)

private lemma node_mem_route (e e' : G.edgeSet) (j : Fin l) (i : Fin (l+2))
    (h : node G e' j = route G c e i) : e' = e := by
  cases i using Fin.cases with
  | zero => simp [base,node] at h
  | succ i => cases i using Fin.lastCases <;> simp_all [route,base,node]

lemma segment_injective (l : ℕ) : Injective (segment G c l) := by
  intro ⟨e,i⟩ ⟨f,j⟩ hh
  have hef : e = f := by
    cases l with
    | zero =>
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      subst i j
      have h : Sym2.map (base (l := 0) G) e.1 = Sym2.map (base G) f.1 := by
        rw [← ends_spec G c e, ← ends_spec G c f]
        exact hh
      exact Subtype.ext ((Sym2.map.injective (f := base (l := 0) G) (fun x y hh ↦ by simpa using hh)) h)
    | succ l =>
      have hn : ∃ k : Fin (l+1), node G e k ∈ segment G c (l+1) (e,i) := by
        cases i using Fin.lastCases with
        | last => exact ⟨Fin.last l, Sym2.mem_iff.mpr (.inl ((route_inner G c e (Fin.last l)).symm))⟩
        | cast i => exact ⟨i, Sym2.mem_iff.mpr (.inr ((route_inner G c e i).symm))⟩
      obtain ⟨k,hk⟩ := hn
      rw [hh] at hk
      rcases Sym2.mem_iff.mp hk with h|h <;> exact node_mem_route G c _ _ _ _ h
  subst f
  have hf : s(i.castSucc, i.succ) = s(j.castSucc, j.succ) :=
    (Sym2.map.injective (route_injective G c e)) hh
  rcases Sym2.rel_iff.mp (Sym2.exact hf) with h|h
  · simp_all
  · have h1 := congrArg Fin.val h.1
    have h2 := congrArg Fin.val h.2
    simp at h1 h2
    omega

end Ear
open Ear

/-- Replace each old edge by a path with `l` new vertices and join the old vertices
to the two anchors according to their original bipartition. -/
noncomputable def EarGraph (l : ℕ) : SimpleGraph (EarVert G l) :=
  fromEdgeSet (range (segment G c l) ∪ range (spoke G c))

lemma earGraph_adj_segment (e : G.edgeSet) (j : Fin (l+1)) :
    (EarGraph G c l).Adj (route G c e j.castSucc) (route G c e j.succ) :=
  ⟨.inl ⟨(e,j),rfl⟩, Sym2.mk_isDiag_iff.not.mp (segment_ne_diag G c (e,j))⟩

lemma earGraph_adj_spoke (v : V) : (EarGraph G c l).Adj (base G v) (anchor G (c v)) :=
  ⟨.inr ⟨v,rfl⟩,Sum.inr_ne_inl⟩

/-- To embed the extension, provide a jointly injective assignment whose displayed
pairs are edges. The intermediate nodes follow the false-to-true orientation. -/
lemma earGraph_contained_of_lift {W : Type} (B : SimpleGraph W) (f : EarVert G l → W) (hf : Injective f)
    (hsp : ∀ v, B.Adj (f (base G v)) (f (anchor G (c v))))
    (hed : ∀ e (j : Fin (l+1)), B.Adj (f (route G c e j.castSucc)) (f (route G c e j.succ))) :
    EarGraph G c l ⊑ B := by
  refine ⟨⟨⟨f,fun {x y} h ↦ ?_⟩, hf⟩⟩
  change s(x,y) ∈ _ ∧ _ at h
  rcases h.1 with ⟨⟨e,j⟩,he⟩ | ⟨v,hv⟩
  · rcases Sym2.rel_iff.mp (Sym2.exact he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hed e j
    · exact (hed e j).symm
  · rcases Sym2.rel_iff.mp (Sym2.exact hv) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hsp v
    · exact (hsp v).symm

end Erdos571.Flower
