import Submission.Erdos571CleanTemplate

/-!
# Relabelling an arbitrary finite rooted graph

`cleanPower G R t` is defined directly on the named vertices of the input.
`enumerate_template` shows that the auxiliary indexed edge/vertex interface
loses no graphs, does not change the edge count, and gives the same powers
up to ordinary graph isomorphism.
-/

namespace Erdos571Clean
open Finset SimpleGraph
noncomputable section
variable {V : Type*}

abbrev RootPowerVertex (R : Finset V) (t : ℕ) := R ⊕ Fin t × {v : V // v ∉ R}

theorem card_rootPowerVertex [Fintype V] [DecidableEq V] (R : Finset V) (t : ℕ) :
    Fintype.card (RootPowerVertex R t) = R.card + t * (Fintype.card V - R.card) := by
  simp [RootPowerVertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_subtype_compl]

open scoped Classical in
/-- The inclusion of one slice, retaining the actual root names. -/
def rootSlice (R : Finset V) {t : ℕ} (i : Fin t) (v : V) : RootPowerVertex R t :=
  if h : v ∈ R then .inl ⟨v,h⟩ else .inr (i,⟨v,h⟩)

/-- Forget the slice but not the original vertex. -/
def rootForget {R : Finset V} {t : ℕ} : RootPowerVertex R t → V :=
  Sum.elim Subtype.val (fun p => p.2.val)

@[simp] theorem rootForget_slice (R : Finset V) {t : ℕ} (i : Fin t) (v : V) :
    rootForget (rootSlice R i v) = v := by unfold rootSlice; split <;> rfl

private theorem rootSlice_injective (R : Finset V) {t : ℕ} (i : Fin t) :
    Function.Injective (rootSlice R i) := fun _ _ he => by
  simpa only [rootForget_slice] using congrArg rootForget he

/-- All edges come from single slices; only vertices of `R` are shared. -/
def cleanPower (G : SimpleGraph V) (R : Finset V) (t : ℕ) : SimpleGraph (RootPowerVertex R t) where
  Adj x y := ∃ (i : Fin t) (v w : V), G.Adj v w ∧ rootSlice R i v = x ∧ rootSlice R i w = y
  symm := ⟨fun _ _ ⟨i,v,w,h,hv,hw⟩ => ⟨i,w,v,h.symm,hw,hv⟩⟩
  loopless := ⟨fun _ ⟨i,_,_,h,hv,hw⟩ => h.ne (rootSlice_injective R i (hv.trans hw.symm))⟩

/-- Useful when transporting the forbidden graph to `Fin`: it still has a
proper two-colouring, regardless of the enumeration chosen in the proof. -/
theorem cleanPower_bipartite (G : SimpleGraph V) (R : Finset V) (t : ℕ) (hb : G.IsBipartite) :
    (cleanPower G R t).IsBipartite := by
  apply Colorable.of_hom (G' := G) _ hb
  refine ⟨rootForget, ?_⟩
  rintro _ _ ⟨i,v,w,h,rfl,rfl⟩
  simpa only [rootForget_slice] using h

namespace Template
variable {r a b t : ℕ} (T : Template r a b)

theorem power_adj_iff_slice {x y : PowerVertex r a t} : (T.power t).Adj x y ↔
    ∃ (i : Fin t) (v w : Vertex r a), T.graph.Adj v w ∧ slice i v = x ∧ slice i w = y := by
  constructor
  · rintro ⟨⟨i,e⟩,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨i,_,_,⟨e,Or.inl ⟨rfl,rfl⟩⟩,rfl,rfl⟩
    · exact ⟨i,_,_,⟨e,Or.inr ⟨rfl,rfl⟩⟩,rfl,rfl⟩
  · rintro ⟨i,v,w,h,rfl,rfl⟩; exact (T.sliceCopy i).toHom.map_adj h

/-- Transport an indexed power by a relabelling commuting with all slices. -/
def powerIso {G : SimpleGraph V} {R : Finset V} (e : T.graph ≃g G)
    (p : PowerVertex r a t ≃ RootPowerVertex R t)
    (hs : ∀ i v, p (slice i v) = rootSlice R i (e v)) : T.power t ≃g cleanPower G R t where
  toEquiv := p
  map_rel_iff' := by
    intro x y
    rw [T.power_adj_iff_slice]
    constructor
    · rintro ⟨i,v,w,h,hv,hw⟩
      refine ⟨i,e.symm v,e.symm w,e.symm.toHom.map_adj h,p.injective ?_,p.injective ?_⟩
      · simpa only [hs,RelIso.apply_symm_apply] using hv
      · simpa only [hs,RelIso.apply_symm_apply] using hw
    · rintro ⟨i,v,w,h,rfl,rfl⟩
      exact ⟨i,e v,e w,e.toHom.map_adj h,(hs i v).symm,(hs i w).symm⟩

end Template

private abbrev OrEdge (G : SimpleGraph V) (c : V → Bool) :=
  {p : V × V // G.Adj p.1 p.2 ∧ c p.1 = false ∧ c p.2 = true}

private theorem orient {G : SimpleGraph V} {c : V → Bool} (hp : ∀ {v w}, G.Adj v w → c v ≠ c w)
    {v w} (h : G.Adj v w) : ∃ e : OrEdge G c, e.val = (v,w) ∨ e.val = (w,v) := by
  have hb : ∀ x y : Bool, x ≠ y → (x = false ∧ y = true) ∨ (y = false ∧ x = true) := by decide
  rcases hb _ _ (hp h) with hh | hh
  · exact ⟨⟨(v,w),h,hh⟩,Or.inl rfl⟩
  · exact ⟨⟨(w,v),h.symm,hh⟩,Or.inr rfl⟩

private def edgeEquiv (G : SimpleGraph V) (c : V → Bool) (hp : ∀ {v w}, G.Adj v w → c v ≠ c w) :
    OrEdge G c ≃ G.edgeSet := by
  refine Equiv.ofBijective (fun e => ⟨s(e.val.1,e.val.2),e.property.1⟩) ⟨?_,?_⟩
  · intro e f he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with h | h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · have hh : false = true := e.property.2.1.symm.trans ((congrArg c h.1).trans f.property.2.2)
      contradiction
  · rintro ⟨z,hz⟩
    induction z using Sym2.ind with
    | _ v w =>
      obtain ⟨e,h | h⟩ := orient hp (G.mem_edgeSet.mp hz)
      · exact ⟨e,Subtype.ext (by simp only [h])⟩
      · exact ⟨e,Subtype.ext (by simp only [h]; exact Sym2.eq_swap)⟩

/-- Every ordinary finite bipartite graph with independent roots admits the
typed representation with the *actual* vertex and edge counts. -/
theorem enumerate_template [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (R : Finset V)
    (hb : G.IsBipartite) (hi : G.IsIndepSet R) :
    ∃ T : Template R.card (Fintype.card V - R.card) G.edgeFinset.card,
      Nonempty (T.graph ≃g G) ∧ ∀ t, Nonempty (T.power t ≃g cleanPower G R t) := by
  classical
  obtain ⟨coloring⟩ := hb
  let c := finTwoEquiv ∘ coloring
  have hp {v w : V} (h : G.Adj v w) : c v ≠ c w := fun he => coloring.valid h (finTwoEquiv.injective he)
  let ee : Fin G.edgeFinset.card ≃ OrEdge G c := (Fintype.equivFinOfCardEq
    ((Fintype.card_congr (edgeEquiv G c hp)).trans G.card_edgeSet)).symm
  let er : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let ea : Fin (Fintype.card V - R.card) ≃ {v : V // v ∉ R} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl (· ∈ R),Fintype.card_coe R])).symm
  let ev := (er.sumCongr ea).trans (Equiv.sumCompl (· ∈ R))
  have right {v : V} (hv : v ∉ R) : ∃ j, ev.symm v = Sum.inr j :=
    ⟨ea.symm ⟨v,hv⟩,ev.symm_apply_eq.mpr (by simp [ev])⟩
  let T : Template R.card (Fintype.card V - R.card) G.edgeFinset.card := {
    side := c ∘ ev
    left := fun i => ev.symm (ee i).val.1
    right := fun i => ev.symm (ee i).val.2
    side_left := fun i => by simp only [Function.comp_apply, ev.apply_symm_apply]; exact (ee i).property.2.1
    side_right := fun i => by simp only [Function.comp_apply, ev.apply_symm_apply]; exact (ee i).property.2.2
    simple := fun _ _ h => ee.injective (Subtype.ext (Prod.ext
      (ev.symm.injective (congrArg Prod.fst h)) (ev.symm.injective (congrArg Prod.snd h))))
    interior := fun i => by
      by_cases h : (ee i).val.1 ∈ R
      · exact Or.inr (right fun h' => hi h h' (ee i).property.1.ne (ee i).property.1)
      · exact Or.inl (right h) }
  let ebase : T.graph ≃g G := {
    toEquiv := ev
    map_rel_iff' := by
      intro v w
      constructor
      · intro h
        obtain ⟨e,he⟩ := orient hp h
        refine ⟨ee.symm e,?_⟩
        change (v = ev.symm (ee (ee.symm e)).val.1 ∧ w = ev.symm (ee (ee.symm e)).val.2) ∨ _
        rcases he with he | he
        · exact Or.inl (by simp [he])
        · apply Or.inr
          change w = ev.symm (ee (ee.symm e)).val.1 ∧ v = ev.symm (ee (ee.symm e)).val.2
          simp [he]
      · rintro ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
        · simpa only [T,ev.apply_symm_apply] using (ee e).property.1
        · simpa only [T,ev.apply_symm_apply] using (ee e).property.1.symm }
  refine ⟨T,⟨ebase⟩,fun t => ?_⟩
  let pe := er.sumCongr ((Equiv.refl (Fin t)).prodCongr ea)
  refine ⟨T.powerIso ebase pe ?_⟩
  intro i v
  cases v with
  | inl j =>
    change Sum.inl (er j) = rootSlice R i (er j).val
    simp [rootSlice,(er j).property]
  | inr j =>
    change Sum.inr (i,ea j) = rootSlice R i (ea j).val
    simp [rootSlice,(ea j).property]

end
end Erdos571Clean
