import Submission.FlowerEar
import Submission.FlowerGraph

/-! # Extending flower configurations by ears -/

namespace Erdos571.Flower

open SimpleGraph Function Set Ear

/-- Join two families of slots in each tuple. Global injectivity is preserved if
both families are globally injective and their images are disjoint. -/
private lemma injective_uncurry_sumElim {I A B X : Type*} {f : I → A → X} {g : I → B → X}
    (hf : Injective (uncurry f)) (hg : Injective (uncurry g))
    (hfg : ∀ p q, uncurry f p ≠ uncurry g q) :
    Injective (uncurry (fun i ↦ Sum.elim (f i) (g i))) := by
  intro x y h
  apply (Equiv.prodSumDistrib I A B).injective
  apply hf.sumElim hg hfg
  rcases x with ⟨i, u | v⟩ <;> rcases y with ⟨j, w | z⟩ <;> exact h

/-- A set contains the whole route if it contains the bases of the two endpoints
and every inner node. This also applies to an ear without inner nodes. -/
private lemma route_mem {V : Type} {G : SimpleGraph V} (c : V → Bool) {l : ℕ}
    {s : Set (EarVert G l)} (e : G.edgeSet) (hb : ∀ v ∈ e.val, base G v ∈ s)
    (hn : ∀ k, node G e k ∈ s) (j : Fin (l + 2)) : route G c e j ∈ s := by
  cases j using Fin.cases with
  | zero =>
    rw [route_zero]
    apply hb
    rw [← ends_spec G c e]
    exact Sym2.mem_mk_left _ _
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, route_last]
      apply hb
      rw [← ends_spec G c e]
      exact Sym2.mem_mk_right _ _
    | cast k => simpa only [route_inner] using hn k

/-- Add both anchors to the common roots. For each tuple, keep its old petals and
add the inner nodes of its selected ears; use all segments of those ears and
the spokes from its old petals as its new edges. -/
theorem Configuration.extend {V : Type} {G : SimpleGraph V} {r a b t : ℕ}
    (cfg : Configuration G r a b t) (hpet : Injective (uncurry cfg.pet))
    (c : V → Bool) (l : ℕ) :
    ∃ cfg' : Configuration (EarGraph G c l) (r + 2) (a + l * b) ((l + 1) * b + a) t,
      Injective (uncurry cfg'.pet) := by
  let chosen (p : Fin t × Fin b) : G.edgeSet := ⟨cfg.edge p, cfg.edge_mem p⟩
  -- For either inner nodes or segments, the selected edge and position determine the slot.
  let along {n : ℕ} (i : Fin t) (p : Fin n × Fin b) : G.edgeSet × Fin n :=
    (chosen (i, p.2), p.1)
  have halong (n : ℕ) : Injective (uncurry (along (n := n))) := by
    rintro ⟨i, k, e⟩ ⟨j, m, f⟩ h
    obtain ⟨he, hk⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (cfg.edge_inj (congrArg Subtype.val he))
    cases hk
    rfl
  let root : Fin r ⊕ Bool → EarVert G l := Sum.elim (base G ∘ cfg.root) (anchor G)
  let pet (i : Fin t) : Fin a ⊕ Fin l × Fin b → EarVert G l :=
    Sum.elim (base G ∘ cfg.pet i) (uncurry (node G) ∘ along i)
  let edge (i : Fin t) : Fin (l + 1) × Fin b ⊕ Fin a → Sym2 (EarVert G l) :=
    Sum.elim (segment G c l ∘ along i) (spoke G c ∘ cfg.pet i)
  have htuples : Injective pet := by
    intro i j h
    apply cfg.pet_inj
    funext k
    exact Sum.inl.inj (Sum.inr.inj (congrFun h (.inl k)))
  have hp : Injective (uncurry pet) := by
    apply injective_uncurry_sumElim
    · exact (Sum.inr_injective.comp Sum.inl_injective).comp hpet
    · exact (Sum.inr_injective.comp Sum.inr_injective).comp (halong l)
    · exact fun _ _ h ↦ Sum.inl_ne_inr (Sum.inr.inj h)
  have he : Injective (uncurry edge) := by
    apply injective_uncurry_sumElim
    · exact (segment_injective G c l).comp (halong (l + 1))
    · exact (spoke_injective G c l).comp hpet
    · exact fun _ _ ↦ segment_ne_spoke G c _ _
  have hmem (i : Fin t) (p : Fin (l + 1) × Fin b ⊕ Fin a) :
      edge i p ∈ (EarGraph G c l).edgeSet := by
    rcases p with ⟨k, e⟩ | j
    · exact earGraph_adj_segment G c (chosen (i, e)) k
    · exact earGraph_adj_spoke G c (cfg.pet i j)
  have hvertices (i : Fin t) (p : Fin (l + 1) × Fin b ⊕ Fin a) (v : EarVert G l)
      (hv : v ∈ edge i p) : v ∈ range root ∪ range (pet i) := by
    rcases p with ⟨k, e⟩ | j
    · have hr (m : Fin (l + 2)) : route G c (chosen (i, e)) m ∈ range root ∪ range (pet i) := by
        apply route_mem
        · intro w hw
          rcases cfg.vertices (i, e) w hw with ⟨u, rfl⟩ | ⟨u, rfl⟩
          · exact .inl ⟨.inl u, rfl⟩
          · exact .inr ⟨.inl u, rfl⟩
        · intro z
          exact .inr ⟨.inr (z, e), rfl⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hr _
    · rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact .inr ⟨.inl j, rfl⟩
      · exact .inl ⟨.inr (c (cfg.pet i j)), rfl⟩
  -- Reindex the three slot types by `Fin` only after proving their properties.
  let R : Fin (r + 2) ≃ Fin r ⊕ Bool :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (.refl _) finTwoEquiv)
  let P : Fin (a + l * b) ≃ Fin a ⊕ Fin l × Fin b :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (.refl _) finProdFinEquiv.symm)
  let E : Fin ((l + 1) * b + a) ≃ Fin (l + 1) × Fin b ⊕ Fin a :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (.refl _))
  refine ⟨{
    root := root ∘ R
    pet i := pet i ∘ P
    pet_inj := P.surjective.injective_comp_right.comp htuples
    edge := fun p ↦ edge p.1 (E p.2)
    edge_inj := he.comp (injective_id.prodMap E.injective)
    edge_mem := fun p ↦ hmem p.1 (E p.2)
    vertices := ?_
  }, hp.comp (injective_id.prodMap P.injective)⟩
  intro p v hv
  rw [R.surjective.range_comp, P.surjective.range_comp]
  exact hvertices p.1 (E p.2) v hv

/-- The star has one common root, and each leaf forms a singleton petal with
one edge to that root. The construction needs no positivity assumption on `t`. -/
theorem star_configuration (t : ℕ) :
    ∃ cfg : Configuration (completeBipartiteGraph (Fin 1) (Fin t)) 1 1 1 t,
      Injective (uncurry cfg.pet) := by
  refine ⟨{
    root := Sum.inl
    pet := fun i _ ↦ Sum.inr i
    pet_inj := fun _ _ h ↦ Sum.inr.inj (congrFun h 0)
    edge := fun p ↦ s(Sum.inl (0 : Fin 1), Sum.inr p.1)
    edge_inj := ?_
    edge_mem := fun _ ↦ by simp
    vertices := ?_
  }, ?_⟩
  · rintro ⟨i, k⟩ ⟨j, m⟩ h
    apply Prod.ext _ (Subsingleton.elim _ _)
    simpa [Sym2.eq_iff] using h
  · intro p v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact .inl ⟨0, rfl⟩
    · exact .inr ⟨0, rfl⟩
  · intro x y h
    exact Prod.ext (Sum.inr.inj h) (Subsingleton.elim _ _)

end Erdos571.Flower
