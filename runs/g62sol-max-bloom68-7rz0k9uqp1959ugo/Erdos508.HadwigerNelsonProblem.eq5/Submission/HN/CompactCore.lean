import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Zorn

/-! The entropy-free compactness, closed-list and small-shift steps of the audit.
No spectral theorem or forward ordinary-to-measurable transfer is axiomatized here. -/

namespace HNOpenAudit

open Set Filter Topology

variable {X K : Type*}

/-- Subordinate proper palettes, as a set in the product of copies of the palette. -/
def Palettes (E : X → X → Prop) (F : K → Set X) : Set (X → K) :=
  {c | (∀ x, x ∈ F (c x)) ∧ ∀ x y, E x y → c x ≠ c y}

theorem palettes_mono (E : X → X → Prop) {F F' : K → Set X} (h : F ≤ F') :
    Palettes E F ⊆ Palettes E F' := fun c hc =>
  ⟨fun x => h (c x) (hc.1 x), hc.2⟩

section Compact
variable [TopologicalSpace K] [DiscreteTopology K]

private theorem closed_at (F : K → Set X) (x : X) :
    IsClosed {c : X → K | x ∈ F (c x)} :=
  (isClosed_discrete {i : K | x ∈ F i}).preimage (continuous_apply (A := fun _ : X => K) x)

private theorem closed_edge (E : X → X → Prop) (x y : X) :
    IsClosed {c : X → K | E x y → c x ≠ c y} := by
  by_cases h : E x y
  · simp only [h, true_implies]
    exact (isClosed_discrete {z : K × K | z.1 ≠ z.2}).preimage
      ((continuous_apply (A := fun _ : X => K) x).prodMk
        (continuous_apply (A := fun _ : X => K) y))
  · simp [h]

theorem isClosed_palettes (E : X → X → Prop) (F : K → Set X) :
    IsClosed (Palettes E F) := by
  have eq : Palettes E F = ((⋂ x, {c : X → K | x ∈ F (c x)}) ∩
      (⋂ x, ⋂ y, {c : X → K | E x y → c x ≠ c y})) := by
    ext c
    simp [Palettes]
  rw [eq]
  exact (isClosed_iInter (closed_at F)).inter (isClosed_iInter fun x => isClosed_iInter (closed_edge E x))

variable [CompactSpace K]

theorem palette_of_finite (E : X → X → Prop) (F : K → Set X)
    (h : ∀ S : Finset X, ∃ c : X → K,
      (∀ x ∈ S, x ∈ F (c x)) ∧ ∀ x ∈ S, ∀ y ∈ S, E x y → c x ≠ c y) :
    (Palettes E F).Nonempty := by
  classical
  let I := X ⊕ (X × X)
  let T : I → Set (X → K)
    | .inl x => {c | x ∈ F (c x)}
    | .inr (x,y) => {c | E x y → c x ≠ c y}
  let sites : I → Finset X
    | .inl x => {x}
    | .inr (x,y) => {x,y}
  have hT : ∀ j, IsClosed (T j) := by
    rintro (x | ⟨x,y⟩)
    · exact closed_at F x
    · exact closed_edge E x y
  have hfin (U : Finset I) : ((univ : Set (X → K)) ∩ ⋂ j ∈ U, T j).Nonempty := by
    obtain ⟨c,hL,hE⟩ := h (U.biUnion sites)
    refine ⟨c, mem_univ _, mem_iInter.2 fun j => mem_iInter.2 fun hj => ?_⟩
    rcases j with x | ⟨x,y⟩
    · exact hL x (Finset.mem_biUnion.2 ⟨.inl x, hj, by simp [sites]⟩)
    · exact hE x (Finset.mem_biUnion.2 ⟨.inr (x,y), hj, by simp [sites]⟩)
        y (Finset.mem_biUnion.2 ⟨.inr (x,y), hj, by simp [sites]⟩)
  obtain ⟨c,_,hc⟩ := isCompact_univ.inter_iInter_nonempty T hT hfin
  exact ⟨c, fun x => mem_iInter.1 hc (.inl x), fun x y => mem_iInter.1 hc (.inr (x,y))⟩

/-- A finite exact witness to a color being unavoidable in a region under the lists. -/
theorem finite_omission_witness (E : X → X → Prop) (F : K → Set X) (W : Set X) (b : K)
    (h : ¬ (Palettes E (fun i => F i \ {x | x ∈ W ∧ i = b})).Nonempty) :
    ∃ S : Finset X, ∀ c : X → K,
      (∀ x ∈ S, x ∈ F (c x)) → (∀ x ∈ S, ∀ y ∈ S, E x y → c x ≠ c y) →
      ∃ x ∈ S, x ∈ W ∧ c x = b := by
  classical
  by_contra! H
  refine h (palette_of_finite E _ fun S => ?_)
  obtain ⟨c,hL,hE,hW⟩ := H S
  exact ⟨c, fun x hx => ⟨hL x hx, fun hw => hW x hx hw.1 hw.2⟩, hE⟩

/-- Minimal closed supports exist below any feasible tuple of closed lists. -/
theorem minimal_closed_lists [TopologicalSpace X] (E : X → X → Prop) (F : K → Set X)
    (hF : ∀ i, IsClosed (F i)) (h : (Palettes E F).Nonempty) :
    ∃ S : K → Set X, S ≤ F ∧ (∀ i, IsClosed (S i)) ∧ (Palettes E S).Nonempty ∧
      ∀ R : K → Set X, R ≤ S → (∀ i, IsClosed (R i)) → (Palettes E R).Nonempty → S ≤ R := by
  let good : Set ((K → Set X)ᵒᵈ) :=
    {S | OrderDual.ofDual S ≤ F ∧ (∀ i, IsClosed (OrderDual.ofDual S i)) ∧
      (Palettes E (OrderDual.ofDual S)).Nonempty}
  have hgood : OrderDual.toDual F ∈ good := ⟨le_rfl, hF, h⟩
  have Z (C : Set ((K → Set X)ᵒᵈ)) (hC : C ⊆ good) (hc : IsChain (· ≤ ·) C)
      (hCne : C.Nonempty) : ∃ ub ∈ good, ∀ S ∈ C, S ≤ ub := by
    let R : K → Set X := fun i => ⋂ S : C, OrderDual.ofDual S.1 i
    have hbelow (S : C) : R ≤ OrderDual.ofDual S.1 := fun i => iInter_subset _ S
    have hdir : Directed (· ⊇ ·) (fun S : C => Palettes E (OrderDual.ofDual S.1)) := by
      intro a b
      by_cases heq : a.1 = b.1
      · have hab : a = b := Subtype.ext heq
        subst b
        exact ⟨a, Subset.rfl, Subset.rfl⟩
      · rcases hc a.2 b.2 heq with hab | hba
        · exact ⟨b, palettes_mono E hab, Subset.rfl⟩
        · exact ⟨a, Subset.rfl, palettes_mono E hba⟩
    have hn (S : C) : (Palettes E (OrderDual.ofDual S.1)).Nonempty := (hC S.2).2.2
    have hcl (S : C) := isClosed_palettes E (OrderDual.ofDual S.1)
    obtain ⟨S₀, hS₀⟩ := hCne
    have : Nonempty C := ⟨⟨S₀,hS₀⟩⟩
    obtain ⟨c,hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      hdir hn (fun S => (hcl S).isCompact) hcl
    have hco (S : C) := mem_iInter.1 hc S
    have hr : (Palettes E R).Nonempty := ⟨c,
      (fun x => mem_iInter.2 fun S => (hco S).1 x), (hco ⟨S₀,hS₀⟩).2⟩
    exact ⟨OrderDual.toDual R, ⟨(hbelow ⟨S₀,hS₀⟩).trans (hC hS₀).1,
      fun i => isClosed_iInter fun S => (hC S.2).2.1 i, hr⟩,
      fun S hS => hbelow ⟨S,hS⟩⟩
  obtain ⟨S,_,hm⟩ := zorn_le_nonempty₀ good (fun C hC hc y hy => Z C hC hc ⟨y,hy⟩) (OrderDual.toDual F) hgood
  refine ⟨OrderDual.ofDual S, hm.prop.1, hm.prop.2.1, hm.prop.2.2, ?_⟩
  intro R hRS hR hRp
  exact hm.le_of_ge (y := OrderDual.toDual R) ⟨hRS.trans hm.prop.1, hR, hRp⟩ hRS

/-- The finite witness persists under all sufficiently small exact motions.
`act` is not applied to a topologically regular coloring. -/
theorem robust_finite_occurrence {M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [Finite K] (E : X → X → Prop) (F : K → Set X) (W : Set X) (b : K)
    (hF : ∀ i, IsClosed (F i)) (hW : IsOpen W)
    (hmin : ∀ R : K → Set X, R ≤ F → (∀ i, IsClosed (R i)) →
      (Palettes E R).Nonempty → F ≤ R)
    (hne : (F b ∩ W).Nonempty) (act : M → X → X) (one : M)
    (hact : ∀ x, Continuous (fun m => act m x)) (hOne : ∀ x, act one x = x)
    (hE : ∀ m x y, E x y → E (act m x) (act m y)) :
    ∃ S : Finset X, ∀ᶠ m in 𝓝 one, ∀ c ∈ Palettes E F,
      ∃ x ∈ S, act m x ∈ W ∧ c (act m x) = b := by
  classical
  let R : K → Set X := fun i => F i \ {x | x ∈ W ∧ i = b}
  have hR (i : K) : IsClosed (R i) := (hF i).sdiff (hW.and (isOpen_const (p := i = b)))
  have hnot : ¬ (Palettes E R).Nonempty := by
    intro h
    obtain ⟨x, hxF, hxW⟩ := hne
    exact (hmin R (fun _ => sdiff_subset) hR h b hxF).2 ⟨hxW, rfl⟩
  obtain ⟨S, hS⟩ := finite_omission_witness E F W b hnot
  refine ⟨S, ?_⟩
  have havoid : ∀ᶠ m in 𝓝 one, ∀ x ∈ S, ∀ i, x ∉ F i → act m x ∉ F i := by
    refine (eventually_all_finset S).2 fun x _ => eventually_all.2 fun i => ?_
    by_cases H : x ∈ F i
    · exact Eventually.of_forall fun _ hx => False.elim (hx H)
    · have h : ∀ᶠ m in 𝓝 one, act m x ∈ (F i)ᶜ :=
        (hact x).continuousAt.eventually_mem ((hF i).isOpen_compl.mem_nhds (by simpa [hOne x] using H))
      exact h.mono fun _ hm _ => hm
  have hstay : ∀ᶠ m in 𝓝 one, ∀ x ∈ S, x ∈ W → act m x ∈ W := by
    refine (eventually_all_finset S).2 fun x _ => ?_
    by_cases H : x ∈ W
    · exact ((hact x).continuousAt.eventually_mem (hW.mem_nhds (by simpa [hOne x] using H))).mono
        (fun _ hm _ => hm)
    · exact Eventually.of_forall fun _ hx => False.elim (H hx)
  filter_upwards [havoid, hstay] with m ha hs
  intro c hc
  obtain ⟨x,hx,hxW,hxb⟩ := hS (fun y => c (act m y))
    (fun y hy => by_contra fun h => ha y hy _ h (hc.1 (act m y)))
    (fun y _ z _ hyz => hc.2 _ _ (hE m y z hyz))
  exact ⟨x,hx,hs x hx hxW,hxb⟩

/-- Extend a dense open palette, preserving the open colors and any given closed outer lists. -/
theorem extend_dense_open [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]
    [BaireSpace X] [Nonempty K] [Finite K]
    (E : X → X → Prop) (hshift : ∀ x y t, E x y → E (x + t) (y + t))
    (U F : K → Set X) (ho : ∀ i, IsOpen (U i))
    (hpart : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hd : Dense (⋃ i, U i))
    (hI : ∀ i x y, x ∈ U i → y ∈ U i → ¬ E x y)
    (hF : ∀ i, IsClosed (F i)) (hsub : ∀ i, U i ⊆ F i) :
    ∃ c ∈ Palettes E F, ∀ i x, x ∈ U i → c x = i := by
  classical
  let F' : K → Set X := fun i => F i \ (⋃ j : {j : K // j ≠ i}, U j.1)
  have hF' (i : K) : IsClosed (F' i) := (hF i).sdiff (isOpen_iUnion fun j => ho j.1)
  have hsub' (i : K) : U i ⊆ F' i := by
    intro x hx
    refine ⟨hsub i hx, ?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.1 h
    exact Set.disjoint_left.1 (hpart i j.1 (Ne.symm j.2)) hx hj
  let pick : X → K := fun y => if h : y ∈ ⋃ i, U i then Classical.choose (mem_iUnion.1 h)
                              else Classical.choice (inferInstance : Nonempty K)
  have hpick (y : X) (hy : y ∈ ⋃ i, U i) : y ∈ U (pick y) := by
    dsimp only [pick]
    rw [dif_pos hy]
    exact Classical.choose_spec (mem_iUnion.1 hy)
  have hfin (S : Finset X) : ∃ c : X → K,
      (∀ x ∈ S, x ∈ F' (c x)) ∧ ∀ x ∈ S, ∀ y ∈ S, E x y → c x ≠ c y := by
    let A : X → Set X := fun x => (fun t => x + t) ⁻¹' (⋃ i, U i)
    have hAopen (x : X) : IsOpen (A x) := (isOpen_iUnion ho).preimage (continuous_const.add continuous_id)
    have hAdense (x : X) : Dense (A x) := hd.preimage (isOpenMap_add_left x)
    have hAd : Dense (⋂ x ∈ S, A x) := dense_biInter_of_isOpen
      (fun x _ => hAopen x) S.finite_toSet.countable (fun x _ => hAdense x)
    let W : X → K → Set X := fun x i => if x ∈ F' i then univ else (fun t => x + t) ⁻¹' (F' i)ᶜ
    have hWo (x : X) (i : K) : IsOpen (W x i) := by
      by_cases H : x ∈ F' i <;> simp only [W, H, if_true, if_false]
      · exact isOpen_univ
      · exact (hF' i).isOpen_compl.preimage (continuous_const.add continuous_id)
    have hW0 (x : X) (i : K) : (0 : X) ∈ W x i := by
      by_cases H : x ∈ F' i <;> simp [W,H]
    let V : Set X := ⋂ x ∈ S, ⋂ i, W x i
    have hVo : IsOpen V := isOpen_biInter_finset fun x _ => isOpen_iInter_of_finite (hWo x)
    have hV0 : (0 : X) ∈ V := mem_iInter.2 fun x => mem_iInter.2 fun _ => mem_iInter.2 (hW0 x)
    obtain ⟨t,htV,htA⟩ := (dense_iff_inter_open.1 hAd) V hVo ⟨0,hV0⟩
    have hin (x : X) (hx : x ∈ S) : x + t ∈ U (pick (x + t)) :=
      hpick _ (mem_iInter.1 (mem_iInter.1 htA x) hx)
    refine ⟨fun x => pick (x + t), ?_, ?_⟩
    · intro x hx
      let i := pick (x + t)
      by_contra hb
      have ht : t ∈ W x i := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 htV x) hx) i
      have hb' : x ∉ F' i := hb
      simp only [W, hb', if_false, mem_preimage, mem_compl_iff] at ht
      exact ht (hsub' i (hin x hx))
    · intro x hx y hy hxy heq
      change pick (x + t) = pick (y + t) at heq
      exact hI (pick (x + t)) (x + t) (y + t) (hin x hx) (heq.symm ▸ hin y hy) (hshift x y t hxy)
  obtain ⟨c,hc⟩ := palette_of_finite E F' hfin
  refine ⟨c, ⟨fun x => (hc.1 x).1, hc.2⟩, ?_⟩
  intro i x hx
  by_contra hne
  exact (hc.1 x).2 (mem_iUnion.2 ⟨⟨i,Ne.symm hne⟩, hx⟩)

end Compact

/-- An open label is forced by the closure lists of disjoint open pieces. -/
theorem open_label_forced [TopologicalSpace X]
    (E : X → X → Prop) (U : K → Set X) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    {c : X → K} (hc : c ∈ Palettes E (fun i => closure (U i)))
    (i : K) (x : X) (hx : x ∈ U i) : c x = i := by
  by_contra hne
  obtain ⟨y, hU, hC⟩ := mem_closure_iff.1 (hc.1 x) (U i) (ho i) hx
  exact Set.disjoint_left.1 (hd i (c x) (Ne.symm hne)) hU hC

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- An open independent phase cannot have a unit edge to its own closure. -/
theorem no_unit_edge_to_closure (U : Set Plane) (ho : IsOpen U)
    (hI : ∀ x y, x ∈ U → y ∈ U → dist x y ≠ 1)
    {x y : Plane} (hx : x ∈ U) (hy : y ∈ closure U) : dist x y ≠ 1 := by
  intro he
  let V := (fun z : Plane => x + (z - y)) ⁻¹' U
  have hVo : IsOpen V := ho.preimage (continuous_const.add (continuous_id.sub continuous_const))
  have hyV : y ∈ V := by simpa [V] using hx
  obtain ⟨z,hzV,hzU⟩ := mem_closure_iff.1 hy V hVo hyV
  have hd : dist (x + (z - y)) (y + (z - y)) = 1 := by simpa only [dist_add_right] using he
  rw [show y + (z - y) = z by abel] at hd
  exact hI _ z hzV hzU hd

/-- Regularizing an open phase retains even the closure-endpoint exclusion. -/
theorem no_unit_edge_from_interior_closure (U : Set Plane) (ho : IsOpen U)
    (hI : ∀ x y, x ∈ U → y ∈ U → dist x y ≠ 1)
    {x y : Plane} (hx : x ∈ interior (closure U)) (hy : y ∈ closure U) : dist x y ≠ 1 := by
  intro he
  let V := (fun z : Plane => x + (z - y)) ⁻¹' interior (closure U)
  have hVo : IsOpen V := isOpen_interior.preimage (continuous_const.add (continuous_id.sub continuous_const))
  have hyV : y ∈ V := by simpa [V] using hx
  obtain ⟨z,hzV,hzU⟩ := mem_closure_iff.1 hy V hVo hyV
  have hd : dist (x + (z - y)) (y + (z - y)) = 1 := by simpa only [dist_add_right] using he
  rw [show y + (z - y) = z by abel, dist_comm] at hd
  exact (no_unit_edge_to_closure U ho hI hzU (interior_subset hzV)) hd

/-- Exact Euclidean instance, including closed lists and open prescriptions. -/
theorem unit_open_palette_extends {k : ℕ} (U F : Fin (k+1) → Set Plane)
    (ho : ∀ i, IsOpen (U i)) (hpart : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hd : Dense (⋃ i, U i)) (hI : ∀ i x y, x ∈ U i → y ∈ U i → dist x y ≠ 1)
    (hF : ∀ i, IsClosed (F i)) (hsub : ∀ i, U i ⊆ F i) :
    ∃ c ∈ Palettes (fun x y => dist x y = 1) F, ∀ i x, x ∈ U i → c x = i := by
  exact extend_dense_open (fun x y => dist x y = 1)
    (fun x y t h => by simpa using h) U F ho hpart hd hI hF hsub


end HNOpenAudit
