import Submission.EG184.LinkSupply184
import Submission.EG184.CycleJobs184

/-! Packing normal edges and monochromatic-ended two-paths. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Pure184
variable {V : Type*}

inductive Tile (V : Type*)
| edge (x y : V)
| fork (x h y : V)
deriving DecidableEq

namespace Tile
noncomputable def verts : Tile V → Finset V
  | .edge x y => {x,y}
  | .fork x h y => {x,h,y}
noncomputable def edges : Tile V → Finset (Sym2 V)
  | .edge x y => {s(x,y)}
  | .fork x h y => {s(x,h),s(h,y)}

theorem edges_nonempty (t : Tile V) : t.edges.Nonempty := by cases t <;> simp [edges]
theorem card_edges_le (t : Tile V) : t.edges.card ≤ 2 := by
  cases t with
  | edge => simp [edges]
  | fork x h y => exact (Finset.card_insert_le ..).trans_eq (by simp)
theorem incident {v : V} {t : Tile V} (hv : v ∈ t.verts) : ∃ e ∈ t.edges, v ∈ e := by
  cases t <;> simp_all [verts,edges,Sym2.mem_iff] <;> tauto

variable {C : Type*} (f : V → C)
def key : Tile V → (C × C) ⊕ C
  | .edge x y => .inl (f x, f y)
  | .fork x _ _ => .inr (f x)

/-- Both terminals are normal. A fork has a genuinely hot middle and
its two ends are in the same private part. -/
def Good (H : Finset V) : Tile V → Prop
  | .edge x y => x ≠ y ∧ x ∉ H ∧ y ∉ H
  | .fork x h y => x ≠ y ∧ x ∉ H ∧ y ∉ H ∧ h ∈ H ∧ f x = f y
end Tile

/-- In the absence of another normal edge or another legal fork, mixed
edges inject into (hot center, normal part). -/
theorem stopped {g : ℕ} (f : V → Fin g) (H : Finset V) (E : Finset (Sym2 V))
    (hne : ∀ x y, s(x,y) ∈ E → x ≠ y)
    (stop : ∀ t : Tile V, t.Good f H → ¬ t.edges ⊆ E) : E.card ≤ H.card^2 + H.card*g := by
  classical
  let possible (h : V) (c : Fin g) := ∃ v, v ∉ H ∧ f v = c ∧ s(h,v) ∈ E
  let single (z : V × Fin g) : Sym2 V := if hp : possible z.1 z.2 then s(z.1, hp.choose) else s(z.1,z.1)
  have atCenter (h : V) (hh : h ∈ H) (v : V) (hv : v ∉ H) (he : s(h,v) ∈ E) :
      single (h,f v) = s(h,v) := by
    have hp : possible h (f v) := ⟨v,hv,rfl,he⟩
    have ch := hp.choose_spec
    have eq : hp.choose = v := by
      by_contra hn
      apply stop (.fork hp.choose h v) ⟨hn,ch.1,hv,hh,ch.2.1⟩
      simp only [Tile.edges,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Sym2.eq_swap ▸ ch.2.2,he⟩
    simp [single,hp,eq]
  let A := (H ×ˢ H).image fun z ↦ s(z.1,z.2)
  let B := (H ×ˢ (Finset.univ : Finset (Fin g))).image single
  have inB (h : V) (hh : h ∈ H) (v : V) (hv : v ∉ H) (he : s(h,v) ∈ E) : s(h,v) ∈ B :=
    Finset.mem_image.mpr ⟨(h,f v),Finset.mem_product.mpr ⟨hh,Finset.mem_univ _⟩,atCenter h hh v hv he⟩
  have sub : E ⊆ A ∪ B := by
    intro e he
    induction e using Sym2.ind with | h x y =>
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    · exact Finset.mem_union_right _ (inB _ hx _ hy he)
    · rw [Sym2.eq_swap] at he ⊢; exact Finset.mem_union_right _ (inB _ hy _ hx he)
    · exact False.elim (stop (.edge x y) ⟨hne _ _ he,hx,hy⟩ (by simpa [Tile.edges] using he))
  simpa [A,B,pow_two] using (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_image_le (s := H ×ˢ H) (f := fun z ↦ s(z.1,z.2))) (Finset.card_image_le (s := H ×ˢ Finset.univ) (f := single))))

/-- Edge-disjoint normal edges and hot-centered two-paths, leaving only a
bounded singleton inventory. -/
theorem extract_tiles {g : ℕ} (f : V → Fin g) (H : Finset V) (E : Finset (Sym2 V))
    (hne : ∀ x y, s(x,y) ∈ E → x ≠ y) :
    ∃ (T : Finset (Tile V)) (L : Finset (Sym2 V)),
      (∀ t ∈ T, t.Good f H) ∧ (T : Set (Tile V)).PairwiseDisjoint Tile.edges ∧
      T.biUnion Tile.edges ∪ L = E ∧ L.card ≤ H.card^2 + H.card*g := by
  classical
  by_cases h : ∃ t : Tile V, t.Good f H ∧ t.edges ⊆ E
  · obtain ⟨t,ht,sub⟩ := h
    let E' := E \ t.edges
    have lt : E'.card < E.card := Finset.card_lt_card (Finset.sdiff_ssubset sub t.edges_nonempty)
    obtain ⟨T,L,hT,hd,cov,hL⟩ := extract_tiles f H E' (fun x y he ↦ hne _ _ (Finset.sdiff_subset he))
    have sep {u} (hu : u ∈ T) : Disjoint t.edges u.edges := by
      apply Finset.disjoint_left.mpr
      intro e he he'
      have hm : e ∈ T.biUnion Tile.edges ∪ L := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u,hu,he'⟩)
      exact (Finset.mem_sdiff.mp (cov ▸ hm : e ∈ E')).2 he
    refine ⟨insert t T,L,fun u hu ↦ (Finset.mem_insert.mp hu).elim (fun eq ↦ eq ▸ ht) (hT _),?_,?_,hL⟩
    · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert]; exact ⟨hd,fun _ hu _ ↦ sep hu⟩
    · rw [Finset.biUnion_insert,Finset.union_assoc,cov,Finset.union_sdiff_of_subset sub]
  · exact ⟨∅,E,by simp,by simp,by simp,stopped f H E hne (fun t ht he ↦ h ⟨t,ht,he⟩)⟩
termination_by E.card

end EG184Work.Pure184
