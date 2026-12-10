import Submission.D713LightMarks

/-! Final-placement interface with one disjoint box per root. A box contains
its reservation, its name, and (only for a link) its second witness. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open Finset Function SimpleGraph Heavy
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Deck G} {θ : ℝ}

abbrev stateIdx (f : Gadget.Flag) (i : Fin (len+1)) : St := ⟨f.1,Fin.cases none (fun k ↦ some (f.2,k)) i⟩

structure Drawing (D : Deck G) (θ : ℝ) where
  state : St ↪ V
  root : Gadget.BookID len → V
  d : Gadget.Link len → V
  box : Gadget.BookID len → Finset V
  sr : ∀ s, HasRole D A (state s) ∨ HasRole D V₁ (state s)
  br : ∀ r, HasRole D B (root r)
  dr : ∀ j, HasRole D U (d j)
  rootMem : ∀ r, root r ∈ box r
  dMem : ∀ j, d j ∈ box (.inr j)
  res : ∀ r, D.reserve true θ (root r) ⊆ box r
  sep : ∀ r s, r ≠ s → Disjoint (box r) (box s)
  link : ∀ j : Gadget.Link len, ∀ v ∈ ({root (.inr j),d j} : Finset V),
    G.Adj (state (stateIdx j.1 j.2.castSucc)) v ∧ G.Adj (state (stateIdx j.1 j.2.succ)) v
  thin : ∀ f : Gadget.Flag, G.Adj (state (stateIdx f (Fin.last len))) (root (.inl f.2.val))

omit [Fintype V] in
theorem diff {i k z w} (ne : i ≠ k) (hz : HasRole D i z) (hw : HasRole D k w) : z ≠ w :=
  fun e ↦ ne (role_unique D (e ▸ hz) hw)

def Drawing.site (P : Drawing D θ) {c C} (reg : D.Regular c C) (hθ : 0<θ)
    (large : 1 ≤ θ*(c*Real.sqrt (Fintype.card V))) : Site D true θ := by
  have owner {r s z} (hr : z ∈ P.box r) (hs : z ∈ P.box s) : r = s := by_contra fun ne ↦ Finset.disjoint_left.mp (P.sep r s ne) hr hs
  have ri : Injective P.root := fun r s e ↦ owner (P.rootMem r) (e ▸ P.rootMem s)
  have di : Injective P.d := fun j k e ↦ Sum.inr.inj (owner (P.dMem j) (e ▸ P.dMem k))
  let v : Bare → V := Sum.elim P.state (Sum.elim P.root P.d)
  have inj : Injective v := by
    refine Sum.elim_injective.mpr ⟨P.state.injective,Sum.elim_injective.mpr ⟨ri,di,?_⟩,?_⟩
    · exact fun r j ↦ diff (by decide : B ≠ U) (P.br r) (P.dr j)
    · rintro s (r|j)
      · rcases P.sr s with h|h <;> exact diff (by decide) h (P.br r)
      · rcases P.sr s with h|h <;> exact diff (by decide) h (P.dr j)
  refine ⟨⟨v,inj⟩,?_,P.thin,?_,fun r s ne ↦ (P.sep r s ne).mono (P.res r) (P.res s),?_,?_⟩
  · intro j g hg; rcases mem_insert.mp hg with rfl|hg
    · exact P.link j _ (mem_insert_self ..)
    · obtain rfl := mem_singleton.mp hg; exact P.link j _ (mem_insert_of_mem (mem_singleton_self _))
  · intro r; obtain ⟨f,hf,e⟩ := P.br r; exact ⟨f,mem_filter.mpr ⟨hf,e⟩⟩
  · rintro r (s|t|j) hit
    · have big := large.trans (mul_le_mul_of_nonneg_left (fiber_low D reg (P.br r)) hθ.le)
      rcases P.sr s with h|h
      · exact (Light.neighbor_off D h spine.symm big hit).elim
      · exact (Light.neighbor_off D h lastEdge.symm big hit).elim
    · obtain rfl := owner (P.res r hit) (P.rootMem t); exact Or.inl rfl
    · exact Or.inr ⟨j,owner (P.res r hit) (P.dMem j),rfl⟩
  · intro j f hf; exact diff (by decide : A ≠ U) ⟨f,(mem_filter.mp hf).1,rfl⟩ (P.dr j)
end
end D713.Pack.Light
