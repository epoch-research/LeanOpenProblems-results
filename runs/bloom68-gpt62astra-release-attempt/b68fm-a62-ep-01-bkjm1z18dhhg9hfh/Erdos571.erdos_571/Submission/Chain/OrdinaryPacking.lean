import Submission.Chain.OrdinaryHost
import Submission.Chain.OrdinaryPattern

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Equivalence between a packing and an actual copy of the numbered power.
The shared root tuple is read from one row, never chosen separately for each row. -/
namespace SC
open Finset TuranLower TuranCone SimpleGraph
open scoped Classical
noncomputable section

lemma Host.graph_proper (H : Host) : Proper H.graph (fun x ↦ H.side x.val) := by
  intro x y he; rcases he with he|he <;> obtain ⟨_,_,hl,hr⟩ := H.valid _ he
  · change H.side x ≠ H.side y; rw [hl,hr]; decide
  · change H.side x ≠ H.side y; rw [hl,hr]; decide

namespace Ordinary

private lemma exists_place {r a t : ℕ} (j₀ : Fin t) (v : PowerVert r a t) :
    ∃ j u, v = place j u := by
  rcases v with z|⟨j,b⟩
  · exact ⟨j₀,.inl z,rfl⟩
  · exact ⟨j,.inr b,rfl⟩

variable {P : Form} {H : Host} {t : ℕ} {o : Bool} (L : P.Listed)

/-- Assemble a typed packing, with injectivity across rows as well as within each row. -/
theorem colored_copy_of_occurs (ht : 0<t) (occ : Occurs P H o t) :
    ∃ f : ((Form.numbered L).power t).Copy H.graph,
      ∀ v, H.side (f v).val = xor (paint P.numberedSide v) o := by
  obtain ⟨F,pack⟩ := occ
  let j₀ : Fin t := ⟨0,ht⟩
  let E : PowerVert P.roots.card P.inner.card t → ℕ := Sum.elim
    (fun r ↦ F j₀ (P.read (.inl r))) (fun b ↦ F b.1 (P.read (.inr b.2)))
  have at_place (j : Fin t) (v : P.Numbers) : E (place j v) = F j (P.read v) := by
    cases v with
    | inr a => rfl
    | inl r =>
      by_cases hj : j₀=j
      · exact congrFun (congrArg F hj) _
      · exact (pack.2 _ _ hj).1 _ (P.read_root r)
  have hv (v) : E v ∈ H.verts := by
    obtain ⟨j,u,rfl⟩ := exists_place j₀ v
    rw [at_place]; exact ((pack.1 j).2.1 _ (Form.read_mem L.valid u)).1
  have within_row (j : Fin t) {a b : P.Numbers} (h : E (place j a) = E (place j b)) : a=b := by
    rw [at_place,at_place] at h
    exact P.read_injective ((pack.1 j).1 (Form.read_mem L.valid a) (Form.read_mem L.valid b) h)
  have inj : Function.Injective E := by
    rintro (r|⟨i,a⟩) (s|⟨j,b⟩) he
    · exact congrArg (place j₀) (@within_row j₀ (.inl r) (.inl s) he)
    · exact False.elim (Sum.inl_ne_inr (@within_row j (.inl r) (.inr b) he))
    · exact False.elim (Sum.inr_ne_inl (@within_row i (.inr a) (.inl s) he))
    · by_cases h : i=j
      · subst j; exact congrArg (place i) (@within_row i (.inr a) (.inr b) he)
      · exact False.elim ((pack.2 i j h).2 _ (P.read_inner a) _ (P.read_inner b) he)
  have edge (j : Fin t) (i) : H.Adj (E (place j ((Form.numbered L).src i)))
      (E (place j ((Form.numbered L).dst i))) := by
    rw [at_place,at_place]; simpa only [Form.numbered,Form.read_src,Form.read_dst] using
      (pack.1 j).2.2 _ (P.namedEdge_mem i)
  let f : ((Form.numbered L).power t).Copy H.graph := ⟨⟨fun v ↦ ⟨E v,hv v⟩,by
    intro u v ha; obtain ⟨j,i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ordinary_power_adj_cases ha
    · exact edge j i
    · exact (edge j i).symm⟩,fun _ _ h ↦ inj (congrArg Subtype.val h)⟩
  refine ⟨f,fun v ↦ ?_⟩; obtain ⟨j,u,rfl⟩ := exists_place j₀ v
  change H.side (E (place j u)) = _
  rw [at_place,paint_place]; exact ((pack.1 j).2.1 _ (Form.read_mem L.valid u)).2

/-- Disassemble a side-compatible ordinary copy. The constructed rows are
zero outside the listed vertex set. -/
theorem occurs_of_colored_copy (f : ((Form.numbered L).power t).Copy H.graph)
    (hcol : ∀ v, H.side (f v).val = xor (paint P.numberedSide v) o) : Occurs P H o t := by
  let F (j : Fin t) (x : ℕ) := if hx : x∈P.verts then (f (place j (P.number x hx))).val else 0
  have hv (j x) (hx : x∈P.verts) : F j x = (f (place j (P.number x hx))).val := dif_pos hx
  refine ⟨F,fun j ↦ ⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hy he
    rw [hv j x hx,hv j y hy] at he
    have e := place_injective j (f.injective (Subtype.ext he))
    simpa only [Form.read_number] using congrArg P.read e
  · intro x hx; rw [hv j x hx]; refine ⟨(f _).prop,?_⟩
    simpa only [paint_place,Form.numberedSide,Function.comp_apply,Form.read_number] using hcol (place j (P.number x hx))
  · intro e he; obtain ⟨hx,hy,_⟩ := L.valid.2 _ he
    rw [hv _ _ hx,hv _ _ hy]; exact f.toHom.map_adj (Form.numbered_adj L j hx hy (.inl he))
  · intro i j hij; constructor
    · intro x hx; rw [hv _ _ (L.valid.1 hx),hv _ _ (L.valid.1 hx)]
      simp only [Form.number,dif_pos hx,place,Sum.map_inl]
    · intro x hx y hy he
      obtain ⟨hx',hxR⟩ := mem_sdiff.mp hx; obtain ⟨hy',hyR⟩ := mem_sdiff.mp hy
      rw [hv _ _ hx',hv _ _ hy'] at he
      have he' := f.injective (Subtype.ext he)
      simp only [Form.number,dif_neg hxR,dif_neg hyR,place,Sum.map_inr,Sum.inr.injEq,
        Prod.mk.injEq] at he'
      exact hij he'.1

private lemma perm_xor (e : Bool ≃ Bool) (x : Bool) : e x = xor x (e false) := by
  have h := e.injective.ne (by decide : true ≠ false)
  cases x <;> cases he : e false <;> cases he' : e true <;> simp_all

/-- For a connected listed form with a root and a positive number of rows,
forgetting the choice of orientation gives exactly ordinary containment. -/
theorem anyOcc_iff_power_contained (hc : P.Conn) (hr : P.roots.Nonempty) (ht : 0<t) :
    AnyOcc P H t ↔ (Form.numbered L).power t ⊑ H.graph := by
  constructor
  · rintro ⟨o,occ⟩; obtain ⟨f,_⟩ := colored_copy_of_occurs L ht occ; exact ⟨f⟩
  · rintro ⟨f⟩
    have hcol : Proper ((Form.numbered L).power t) (fun v ↦ H.side (f v).val) :=
      fun _ _ he ↦ H.graph_proper (f.toHom.map_adj he)
    obtain ⟨e,hperm⟩ := colors_unique _ (Form.numbered_proper L t) hcol (Form.numbered_preconnected L hc hr ht)
    exact ⟨e false,occurs_of_colored_copy L f fun v ↦ (hperm v).trans (perm_xor e _)⟩

end Ordinary
end
end SC
