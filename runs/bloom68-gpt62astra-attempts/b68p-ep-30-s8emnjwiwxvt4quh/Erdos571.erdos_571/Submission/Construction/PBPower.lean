import Submission.Construction.PBGraph

/-! `Packed` is ordinary non-induced containment of one disjoint power.
The conversions preserve the given values on the support; in particular no
consistency away from the support is ever required. -/
namespace PP.PB
open SimpleGraph Finset
noncomputable section
open Classical

abbrev graph (T : Page) (t : ℕ) := BC.power (base T) t

variable {T : Page} {V : Type} {G : SimpleGraph V} {t : ℕ}

theorem slot_eq (i j : Fin t) (x y : Vtx T) : BC.slot i x=BC.slot j y ↔
    x=y ∧ (i=j ∨ (pos T x).Root) := by
  constructor
  · intro h
    have eq : x=y := by simpa only [BC.fold_slot] using congrArg BC.foldVertex h
    refine ⟨eq,?_⟩; subst y
    cases x with
    | inl r => exact Or.inr (pos_root T r)
    | inr v => exact Or.inl (congrArg Prod.fst (finProdFinEquiv.injective (Sum.inr.inj h)))
  · rintro ⟨rfl,h|h⟩
    · rw [h]
    · cases x with
      | inl => rfl
      | inr v => exact (pos_nonroot T v h).elim

def lanesOfCopy (h : T.lo<T.hi) (F : Copy (graph T t) G) (i : Fin t) : Pos → V :=
  PL.read h fun x => F (BC.slot i (label T x x.prop))

theorem lanes_on (h : T.lo<T.hi) (F : Copy (graph T t) G) (i : Fin t) {x : Pos} (hx : x∈T.vertices) :
    lanesOfCopy h F i x = F (BC.slot i (label T x hx)) := dif_pos hx

theorem fitsOfCopy (h : T.lo<T.hi) (F : Copy (graph T t) G) : Fits T t G (lanesOfCopy h F) := by
  constructor
  · intro i e he; obtain ⟨hx,hy⟩ := PL.edge_ends he
    rw [lanes_on h F i hx,lanes_on h F i hy]
    exact F.toHom.map_adj ⟨i,_,_,Or.inl (by simpa only [pos_label] using he),rfl,rfl⟩
  · have inj : Function.Injective F := F.injective
    intro i j x hx y hy; rw [lanes_on h F i hx,lanes_on h F j hy,inj.eq_iff,slot_eq,pos_label]
    exact and_congr_left' ⟨fun e => by simpa using congrArg (pos T) e,fun e => by subst y; rfl⟩

/-- Choose page zero only to read the common root values. -/
def assemble (ht : 0<t) (f : Fin t → Pos → V) : BC.Vertex T.roots.card (t*T.interiors.card) → V
  | .inl r => f ⟨0,ht⟩ (pos T (.inl r))
  | .inr s => let z : Fin t × Fin T.interiors.card := finProdFinEquiv.symm s
              f z.1 (pos T (.inr z.2))

theorem assemble_slot (ht : 0<t) {f : Fin t → Pos → V} (hf : Fits T t G f) (i : Fin t) (x : Vtx T) :
    assemble (T := T) ht f (BC.slot i x)=f i (pos T x) := by
  cases x with
  | inl r => exact (hf.2 _ _ _ (pos_mem T (.inl r)) _ (pos_mem T (.inl r))).mpr ⟨rfl,Or.inr (pos_root T r)⟩
  | inr v =>
    change f (finProdFinEquiv.symm (finProdFinEquiv (i,v))).1 (pos T (.inr (finProdFinEquiv.symm (finProdFinEquiv (i,v))).2))=_
    rw [Equiv.symm_apply_apply]

def copyOfFits (ht : 0<t) {f : Fin t → Pos → V} (hf : Fits T t G f) : Copy (graph T t) G := by
  refine ⟨⟨assemble ht f,?_⟩,?_⟩
  · rintro _ _ ⟨i,x,y,h,rfl,rfl⟩; rw [assemble_slot ht hf,assemble_slot ht hf]
    rcases h with he|he; exacts [hf.1 i _ he,(hf.1 i _ he).symm]
  · have cover (u : BC.Vertex T.roots.card (t*T.interiors.card)) : ∃ i : Fin t, ∃ x : Vtx T, BC.slot i x=u := by
      cases u with
      | inl r => exact ⟨⟨0,ht⟩,.inl r,rfl⟩
      | inr s => obtain ⟨⟨i,v⟩,rfl⟩ := finProdFinEquiv.surjective s; exact ⟨i,.inr v,rfl⟩
    intro u v eq
    obtain ⟨i,x,rfl⟩ := cover u; obtain ⟨j,y,rfl⟩ := cover v
    change assemble ht f _=assemble ht f _ at eq
    rw [assemble_slot ht hf,assemble_slot ht hf] at eq
    obtain ⟨eq,h⟩ := (hf.2 i j _ (pos_mem T x) _ (pos_mem T y)).mp eq
    exact (slot_eq ..).mpr ⟨pos_injective T eq,h⟩

theorem copyOfFits_slot (ht : 0<t) {f : Fin t → Pos → V} (hf : Fits T t G f) (i : Fin t) (x : Vtx T) :
    copyOfFits ht hf (BC.slot i x) = f i (pos T x) := assemble_slot ht hf i x

/-- Positive `t` is necessary: `Packed T 0 G` is vacuous but `BC.power` at
zero still retains its labelled root set. -/
theorem packed_iff (h : T.lo<T.hi) (ht : 0<t) : Packed T t G ↔ graph T t ⊑ G :=
  ⟨fun ⟨_,hf⟩ => ⟨copyOfFits ht hf⟩,fun ⟨F⟩ => ⟨_,fitsOfCopy h F⟩⟩

theorem power_bipartite (hk : 2≤T.k) (h : T.lo<T.hi) (t : ℕ) : (graph T t).IsBipartite :=
  BC.power_bipartite (base_tree hk h).isBipartite t

end
end PP.PB
