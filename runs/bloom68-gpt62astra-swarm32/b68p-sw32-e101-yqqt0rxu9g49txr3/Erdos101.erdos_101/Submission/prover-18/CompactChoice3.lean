import FormalConjecturesUtil

/-!
# Compact measurable choice and maximization

The parameter space `X` has only a measurable structure. Constraints and objectives on a
compact metric space `T` need only be measurable at each fixed point of `T` and continuous
for each fixed parameter. Evaluation on a countable dense sequence realizes `C(T, ℝ)` as a
measurable subspace of `ℝ^ℕ`, so closed marginal events reduce to compact projection.
For selection we take the least real address of a point in a nonempty fiber under a fixed
continuous surjection from the Cantor set to `T`. Sublevels of the address are closed-hit
events. All claims are pointwise, with no measure or completion on `X`.
-/

noncomputable section

open Set TopologicalSpace MeasureTheory

namespace CompactChoice3

variable {X T : Type*}

/-- The common zero set of all constraints at a parameter. -/
def fiber (r : ℕ → X → T → ℝ) (x : X) : Set T := {t | ∀ j, r j x t = 0}

/-- The real maximum value. On an empty fiber this is zero (`Real.sSup_empty`). -/
def value (r : ℕ → X → T → ℝ) (g : X → T → ℝ) (x : X) : ℝ :=
  sSup (g x '' fiber r x)

/-- Points attaining the objective's maximum. The threshold formulation is useful for
closed-hit tests; see `mem_argmaxFiber_iff` for the equality formulation. -/
def argmaxFiber (r : ℕ → X → T → ℝ) (g : X → T → ℝ) (x : X) : Set T :=
  fiber r x ∩ {t | value r g x ≤ g x t}

variable {r : ℕ → X → T → ℝ} {g : X → T → ℝ}

lemma isClosed_fiber [TopologicalSpace T] (hc : ∀ j x, Continuous (r j x)) (x : X) :
    IsClosed (fiber r x) := by
  simp only [fiber, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_eq (hc j x) continuous_const

lemma value_of_empty {x : X} (hx : fiber r x = ∅) : value r g x = 0 := by
  simp [value, hx, Real.sSup_empty]

/-- The maximum is attained and dominates all feasible values. -/
theorem value_attained [TopologicalSpace T] [CompactSpace T]
    (hc : ∀ j x, Continuous (r j x)) (gc : ∀ x, Continuous (g x)) {x : X}
    (hx : (fiber r x).Nonempty) :
    ∃ t ∈ fiber r x, value r g x = g x t ∧ ∀ u ∈ fiber r x, g x u ≤ g x t :=
  (isClosed_fiber hc x).isCompact.exists_sSup_image_eq_and_ge hx (gc x).continuousOn

lemma le_value [TopologicalSpace T] [CompactSpace T]
    (hc : ∀ j x, Continuous (r j x)) (gc : ∀ x, Continuous (g x)) {x : X} {t : T}
    (ht : t ∈ fiber r x) : g x t ≤ value r g x := by
  obtain ⟨u, _, hu, hmax⟩ := value_attained hc gc ⟨t, ht⟩
  exact (hmax t ht).trans_eq hu.symm

lemma mem_argmaxFiber_iff [TopologicalSpace T] [CompactSpace T]
    (hc : ∀ j x, Continuous (r j x)) (gc : ∀ x, Continuous (g x)) {x : X} {t : T} :
    t ∈ argmaxFiber r g x ↔ t ∈ fiber r x ∧ g x t = value r g x := by
  constructor
  · rintro ⟨ht, hge⟩
    exact ⟨ht, le_antisymm (le_value hc gc ht) hge⟩
  · rintro ⟨ht, h⟩
    exact ⟨ht, h.ge⟩

lemma argmaxFiber_nonempty_iff [TopologicalSpace T] [CompactSpace T]
    (hc : ∀ j x, Continuous (r j x)) (gc : ∀ x, Continuous (g x)) {x : X} :
    (argmaxFiber r g x).Nonempty ↔ (fiber r x).Nonempty := by
  refine ⟨fun ⟨t, ht⟩ => ⟨t, ht.1⟩, fun hx => ?_⟩
  obtain ⟨t, ht, hv, _⟩ := value_attained hc gc hx
  exact ⟨t, ht, hv.le⟩

lemma isClosed_argmaxFiber [TopologicalSpace T] (hc : ∀ j x, Continuous (r j x))
    (gc : ∀ x, Continuous (g x)) (x : X) : IsClosed (argmaxFiber r g x) :=
  (isClosed_fiber hc x).inter (isClosed_le continuous_const (gc x))

variable [MeasurableSpace X] [MetricSpace T] [CompactSpace T] [Nonempty T]

/-- Turning a Carathéodory family into a measurable map to the space of continuous functions
(with its Borel σ-algebra for the topology of uniform convergence). -/
theorem measurable_family (gm : ∀ t, Measurable (fun x => g x t))
    (gc : ∀ x, Continuous (g x)) :
    @Measurable _ _ _ (borel C(T, ℝ)) (fun x => (⟨g x, gc x⟩ : C(T, ℝ))) := by
  let : MeasurableSpace C(T, ℝ) := borel _
  let : BorelSpace C(T, ℝ) := ⟨rfl⟩
  let e : C(T, ℝ) → (ℕ → ℝ) := fun f n => f (denseSeq T n)
  have he : Continuous e := continuous_pi fun _ => continuous_eval_const _
  have hi : Function.Injective e := fun f h eq => ContinuousMap.coe_injective <|
    (denseRange_denseSeq T).equalizer f.continuous h.continuous eq
  exact (he.measurableEmbedding hi).measurable_comp_iff.mp <|
    measurable_pi_iff.mpr fun n => gm (denseSeq T n)

/-- A closed set hits the fiber measurably. No Borel structure is required on the source `X`,
and even the codomain measurable space on `T` is not used for this event. -/
theorem measurableSet_hit_closed (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) {K : Set T} (hK : IsClosed K) :
    MeasurableSet {x | (fiber r x ∩ K).Nonempty} := by
  let : MeasurableSpace C(T, ℝ) := borel _
  let : BorelSpace C(T, ℝ) := ⟨rfl⟩
  let F : X → (ℕ → C(T, ℝ)) := fun x j => ⟨r j x, hc j x⟩
  have hF : Measurable F := measurable_pi_iff.mpr fun j => measurable_family (hm j) (hc j)
  let D : Set ((ℕ → C(T, ℝ)) × T) := {p | ∀ j, p.1 j p.2 = 0}
  have hD : IsClosed D := by
    simp only [D, ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_eq (((continuous_apply j).comp continuous_fst).eval continuous_snd) continuous_const
  have hproj := isClosedMap_fst_of_compactSpace _ (hD.inter (hK.preimage continuous_snd))
  have eq : {x | (fiber r x ∩ K).Nonempty} = F ⁻¹' (Prod.fst '' (D ∩ Prod.snd ⁻¹' K)) := by
    ext x
    constructor
    · rintro ⟨t, ht, htK⟩
      exact ⟨(F x, t), ⟨ht, htK⟩, rfl⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, htK⟩, hzx⟩
      change z = F x at hzx
      subst z
      exact ⟨t, hz, htK⟩
  rw [eq]
  exact hproj.measurableSet.preimage hF

lemma measurableSet_nonempty (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) : MeasurableSet {x | (fiber r x).Nonempty} := by
  simpa only [inter_univ] using measurableSet_hit_closed hm hc (K := univ) isClosed_univ

/-- A measurable parameter-dependent threshold can be imposed along with any fixed closed set.
There are no positivity assumptions on either the constraints or the objective. -/
theorem measurableSet_exists_ge_inter_closed (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) (gm : ∀ t, Measurable (fun x => g x t))
    (gc : ∀ x, Continuous (g x)) {a : X → ℝ} (ha : Measurable a)
    {K : Set T} (hK : IsClosed K) :
    MeasurableSet {x | ∃ t ∈ fiber r x ∩ K, a x ≤ g x t} := by
  let q : ℕ → X → T → ℝ
    | 0 => fun x t => max (a x - g x t) 0
    | j + 1 => r j
  have qm : ∀ j t, Measurable (fun x => q j x t) := by
    rintro (_ | j) t
    · exact (ha.sub (gm t)).max measurable_const
    · exact hm j t
  have qc : ∀ j x, Continuous (q j x) := by
    rintro (_ | j) x
    · exact (continuous_const.sub (gc x)).max continuous_const
    · exact hc j x
  have hq := measurableSet_hit_closed qm qc hK
  have eq : {x | ∃ t ∈ fiber r x ∩ K, a x ≤ g x t} = {x | (fiber q x ∩ K).Nonempty} := by
    ext x
    constructor
    · rintro ⟨t, ⟨ht, htK⟩, hge⟩
      refine ⟨t, ?_, htK⟩
      rintro (_ | j)
      · exact max_eq_right (sub_nonpos.mpr hge)
      · exact ht j
    · rintro ⟨t, ht, htK⟩
      have h0 : max (a x - g x t) 0 = 0 := ht 0
      exact ⟨t, ⟨fun j => ht (j + 1), htK⟩, sub_nonpos.mp (max_eq_right_iff.mp h0)⟩
  rw [eq]
  exact hq

/-- Threshold event without a closed-set restriction. Use `ha := measurable_const` for a
constant threshold. -/
theorem measurableSet_exists_ge (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) (gm : ∀ t, Measurable (fun x => g x t))
    (gc : ∀ x, Continuous (g x)) {a : X → ℝ} (ha : Measurable a) :
    MeasurableSet {x | ∃ t ∈ fiber r x, a x ≤ g x t} := by
  simpa only [inter_univ] using
    measurableSet_exists_ge_inter_closed hm hc gm gc ha (K := univ) isClosed_univ

/-- Measurability of the actual `sSup` of the objective on the fiber, as a real-valued
function, including its value `0` when the fiber is empty. -/
theorem measurable_value (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) (gm : ∀ t, Measurable (fun x => g x t))
    (gc : ∀ x, Continuous (g x)) : Measurable (value r g) := by
  apply measurable_of_Ici
  intro a
  have eq : value r g ⁻¹' Ici a = {x | ∃ t ∈ fiber r x, a ≤ g x t} ∪
      ({x | (fiber r x).Nonempty}ᶜ ∩ {x : X | a ≤ 0}) := by
    ext x
    change a ≤ value r g x ↔ (∃ t ∈ fiber r x, a ≤ g x t) ∨ (¬(fiber r x).Nonempty ∧ a ≤ 0)
    by_cases hx : (fiber r x).Nonempty
    · obtain ⟨t, ht, hv, hmax⟩ := value_attained hc gc hx
      rw [hv]
      constructor
      · exact fun h => Or.inl ⟨t, ht, h⟩
      · rintro (⟨u, hu, hau⟩ | h)
        · exact hau.trans (hmax u hu)
        · exact (h.1 hx).elim
    · have he := not_nonempty_iff_eq_empty.mp hx
      simp [value_of_empty (g := g) he, he]
  rw [eq]
  exact (measurableSet_exists_ge hm hc gm gc measurable_const).union
    ((measurableSet_nonempty hm hc).compl.inter (MeasurableSet.const _))

lemma measurableSet_hit_argmaxFiber_closed (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) (gm : ∀ t, Measurable (fun x => g x t))
    (gc : ∀ x, Continuous (g x)) {K : Set T} (hK : IsClosed K) :
    MeasurableSet {x | (argmaxFiber r g x ∩ K).Nonempty} := by
  have eq : {x | (argmaxFiber r g x ∩ K).Nonempty} =
      {x | ∃ t ∈ fiber r x ∩ K, value r g x ≤ g x t} := by
    ext x
    exact ⟨fun ⟨t, ⟨ht, hge⟩, htK⟩ => ⟨t, ⟨ht, htK⟩, hge⟩,
      fun ⟨t, ⟨ht, htK⟩, hge⟩ => ⟨t, ⟨ht, hge⟩, htK⟩⟩
  rw [eq]
  exact measurableSet_exists_ge_inter_closed hm hc gm gc (measurable_value hm hc gm gc) hK

section Borel

variable [MeasurableSpace T] [BorelSpace T]

/-- Joint measurability from separate measurability and continuity. -/
theorem measurable_joint (gm : ∀ t, Measurable (fun x => g x t)) (gc : ∀ x, Continuous (g x)) :
    Measurable (Function.uncurry g) := by
  let : MeasurableSpace C(T, ℝ) := borel _
  let : BorelSpace C(T, ℝ) := ⟨rfl⟩
  have h := measurable_family gm gc
  exact (continuous_eval (F := C(T, ℝ))).measurable.comp
    ((h.comp measurable_fst).prodMk measurable_snd)

lemma measurableSet_graph (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) : MeasurableSet {p : X × T | p.2 ∈ fiber r p.1} := by
  change MeasurableSet {p : X × T | ∀ j, r j p.1 p.2 = 0}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_joint (hm j) (hc j))
    measurable_const

lemma measurableSet_graph_argmaxFiber (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) (gm : ∀ t, Measurable (fun x => g x t))
    (gc : ∀ x, Continuous (g x)) : MeasurableSet {p : X × T | p.2 ∈ argmaxFiber r g p.1} :=
  (measurableSet_graph hm hc).inter <|
    measurableSet_le ((measurable_value hm hc gm gc).comp measurable_fst) (measurable_joint gm gc)

/-- A selection theorem for an arbitrary closed-valued correspondence with measurable closed-hit
events. The selector agrees with the prescribed `d` at *every* empty fiber. -/
theorem exists_measurable_selector_of_hit_closed (F : X → Set T) (hF : ∀ x, IsClosed (F x))
    (hhit : ∀ K : Set T, IsClosed K → MeasurableSet {x | (F x ∩ K).Nonempty}) (d : T) :
    ∃ s : X → T, Measurable s ∧ (∀ x, (F x).Nonempty → s x ∈ F x) ∧
      ∀ x, F x = ∅ → s x = d := by
  classical
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨p, hp, hps⟩ := exists_nat_bool_continuous_surjective_of_compact T
  let π : cantorSet → T := p ∘ cantorSetHomeomorphNatToBool
  have hπ : Continuous π := hp.comp cantorSetHomeomorphNatToBool.continuous
  have hπs : Function.Surjective π := hps.comp cantorSetHomeomorphNatToBool.surjective
  obtain ⟨q₀, h₀⟩ := hπs d
  have hdom : MeasurableSet {x | (F x).Nonempty} := by
    simpa only [inter_univ] using hhit univ isClosed_univ
  have hmin (x : X) (hx : (F x).Nonempty) :
      ∃ u ∈ π ⁻¹' F x, IsMinOn ((↑) : cantorSet → ℝ) (π ⁻¹' F x) u :=
    ((hF x).preimage hπ).isCompact.exists_isMinOn (hx.preimage hπs) continuous_subtype_val.continuousOn
  let q (x : X) : cantorSet := if hx : (F x).Nonempty then (hmin x hx).choose else q₀
  have hq (x : X) (hx : (F x).Nonempty) :
      q x ∈ π ⁻¹' F x ∧ IsMinOn ((↑) : cantorSet → ℝ) (π ⁻¹' F x) (q x) := by
    simpa only [q, dif_pos hx] using (hmin x hx).choose_spec
  have hreal : Measurable (fun x => (q x : ℝ)) := by
    apply measurable_of_Iic
    intro a
    let L : Set cantorSet := ((↑) : cantorSet → ℝ) ⁻¹' Iic a
    have hL : IsCompact L := (isClosed_Iic.preimage continuous_subtype_val).isCompact
    have eq : (fun x => (q x : ℝ)) ⁻¹' Iic a = {x | (F x ∩ π '' L).Nonempty} ∪
        ({x | (F x).Nonempty}ᶜ ∩ {x : X | (q₀ : ℝ) ≤ a}) := by
      ext x
      change (q x : ℝ) ≤ a ↔ (F x ∩ π '' L).Nonempty ∨ (¬(F x).Nonempty ∧ (q₀ : ℝ) ≤ a)
      by_cases hx : (F x).Nonempty
      · constructor
        · exact fun h => Or.inl ⟨π (q x), (hq x hx).1, ⟨q x, h, rfl⟩⟩
        · rintro (⟨_, ht, ⟨u, hu, rfl⟩⟩ | h)
          · exact ((isMinOn_iff.mp (hq x hx).2) u ht).trans hu
          · exact (h.1 hx).elim
      · simp [q, not_nonempty_iff_eq_empty.mp hx]
    rw [eq]
    exact (hhit _ (hL.image hπ).isClosed).union (hdom.compl.inter (MeasurableSet.const _))
  have hm : Measurable q := hreal.subtype_mk
  refine ⟨π ∘ q, hπ.measurable.comp hm, fun x hx => (hq x hx).1, ?_⟩
  intro x hx
  simpa only [Function.comp_apply, q, dif_neg (not_nonempty_iff_eq_empty.mpr hx)] using h₀

/-- A Borel selector for the equations alone. -/
theorem exists_measurable_selector (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) (d : T) :
    ∃ s : X → T, Measurable s ∧ (∀ x, (fiber r x).Nonempty → s x ∈ fiber r x) ∧
      ∀ x, fiber r x = ∅ → s x = d :=
  exists_measurable_selector_of_hit_closed _ (isClosed_fiber hc)
    (fun _ hK => measurableSet_hit_closed hm hc hK) d

/-- A Borel maximizing selector, using the specified default on empty fibers. The companion
lemma `le_value` compares the selected value against every feasible competitor. -/
theorem exists_measurable_argmax (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) (gm : ∀ t, Measurable (fun x => g x t))
    (gc : ∀ x, Continuous (g x)) (d : T) :
    ∃ s : X → T, Measurable s ∧
      (∀ x, (fiber r x).Nonempty → s x ∈ fiber r x ∧ g x (s x) = value r g x) ∧
      ∀ x, fiber r x = ∅ → s x = d := by
  obtain ⟨s, hs, hne, he⟩ := exists_measurable_selector_of_hit_closed _ (isClosed_argmaxFiber hc gc)
    (fun _ hK => measurableSet_hit_argmaxFiber_closed hm hc gm gc hK) d
  refine ⟨s, hs, fun x hx => ?_, fun x hx => he x (by simp [argmaxFiber, hx])⟩
  exact (mem_argmaxFiber_iff hc gc).mp (hne x ((argmaxFiber_nonempty_iff hc gc).mpr hx))

end Borel

/-- The maximizing-selector theorem with the Borel σ-algebra written explicitly: no
`MeasurableSpace T` instance has to be installed by the caller. -/
theorem exists_borel_argmax (hm : ∀ j t, Measurable (fun x => r j x t))
    (hc : ∀ j x, Continuous (r j x)) (gm : ∀ t, Measurable (fun x => g x t))
    (gc : ∀ x, Continuous (g x)) (d : T) :
    ∃ s : X → T, @Measurable _ _ _ (borel T) s ∧
      (∀ x, (fiber r x).Nonempty → s x ∈ fiber r x ∧ g x (s x) = value r g x) ∧
      ∀ x, fiber r x = ∅ → s x = d := by
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  exact exists_measurable_argmax hm hc gm gc d

end CompactChoice3
