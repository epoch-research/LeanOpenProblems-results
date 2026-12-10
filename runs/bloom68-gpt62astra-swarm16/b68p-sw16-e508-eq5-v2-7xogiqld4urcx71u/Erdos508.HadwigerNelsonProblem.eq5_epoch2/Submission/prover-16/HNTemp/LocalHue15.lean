import FormalConjecturesUtil
import Submission.P2Analytic.Koopman

/-!
# Local a.e. hues and unit edges

A point of `hueOpen c E i` need not itself have color `i`, or even belong
to `E`: its witness is an open neighborhood a.e. contained in the `i`-fiber
inside `E`. Unit edges are transferred by a *fixed* translation. In
particular no exceptional null set has to work for every translation at once.
All statements apply to measurable colorings; measurability of `c` is not
needed once the local hypotheses have been stated using `∀ᵐ`.
-/

namespace HN15

open Set Filter MeasureTheory
open scoped Topology

/-- Properness on every exact unit edge with both endpoints in `E`. -/
def UnitProperOn (c : ℂ → Fin 3) (E : Set ℂ) : Prop :=
  ∀ ⦃x y : ℂ⦄, x ∈ E → y ∈ E → dist x y = 1 → c x ≠ c y

/-- The open locus of the a.e. hue `i` in the ambient plane. -/
def hueOpen (c : ℂ → Fin 3) (E : Set ℂ) (i : Fin 3) : Set ℂ :=
  {y | ∃ U : Set ℂ, IsOpen U ∧ y ∈ U ∧ ∀ᵐ z ∂volume, z ∈ U → z ∈ E ∧ c z = i}

/-- A neighborhood of `p` avoids `i` a.e. on its intersection with `E`.
Unlike `hueOpen`, this does not assert that almost every nearby point lies in `E`. -/
def AvoidsHueNear (c : ℂ → Fin 3) (E : Set ℂ) (p : ℂ) (i : Fin 3) : Prop :=
  ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∀ᵐ z ∂volume, z ∈ V ∩ E → c z ≠ i

theorem isOpen_hueOpen (c : ℂ → Fin 3) (E : Set ℂ) (i : Fin 3) : IsOpen (hueOpen c E i) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro y hy
  obtain ⟨U, hU, hyU, ha⟩ := hy
  exact mem_of_superset (hU.mem_nhds hyU) fun _ hz ↦ ⟨U, hU, hz, ha⟩

/-- The neighborhood witnesses glue: `hueOpen c E i` itself is a.e. of hue `i` in `E`. -/
theorem ae_hueOpen (c : ℂ → Fin 3) (E : Set ℂ) (i : Fin 3) :
    ∀ᵐ z ∂volume, z ∈ hueOpen c E i → z ∈ E ∧ c z = i := by
  have cover (x : hueOpen c E i) : ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧
      ∀ᵐ z ∂volume, z ∈ U → z ∈ E ∧ c z = i := x.property
  choose U hU hxU ha using cover
  obtain ⟨T, hT, hsub⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have : Countable T := hT.to_subtype
  have hall : ∀ᵐ z ∂volume, ∀ x : T, z ∈ U x.val → z ∈ E ∧ c z = i :=
    ae_all_iff.mpr fun x ↦ ha x.val
  filter_upwards [hall] with z hz hzi
  have hmem : z ∈ ⋃ x, U x := mem_iUnion.mpr ⟨⟨z, hzi⟩, hxU _⟩
  rw [← hsub] at hmem
  obtain ⟨x, hx, hzU⟩ := mem_iUnion₂.mp hmem
  exact hz ⟨x, hx⟩ hzU

/-- Positive volume of a nonempty open set allows sampling any conull predicate there. -/
private theorem exists_mem_open_of_ae {U : Set ℂ} {P : ℂ → Prop} (hU : IsOpen U)
    (hne : U.Nonempty) (hP : ∀ᵐ z ∂volume, P z) : ∃ z ∈ U, P z :=
  (Measure.dense_of_ae hP).inter_open_nonempty U hU hne

theorem hueOpen_pairwise_disjoint (c : ℂ → Fin 3) (E : Set ℂ) :
    Pairwise (fun i j ↦ Disjoint (hueOpen c E i) (hueOpen c E j)) := by
  intro i j hij
  refine disjoint_left.mpr fun y hyi hyj ↦ ?_
  obtain ⟨U, hU, hyU, ha⟩ := hyi
  obtain ⟨V, hV, hyV, hb⟩ := hyj
  obtain ⟨z, ⟨hzU, hzV⟩, hza, hzb⟩ :=
    exists_mem_open_of_ae (hU.inter hV) ⟨y, hyU, hyV⟩ (ha.and hb)
  exact hij (((hza hzU).2).symm.trans (hzb hzV).2)

variable {c : ℂ → Fin 3} {E : Set ℂ} {p y : ℂ} {i : Fin 3}

/-- A unit edge from `p` into an a.e. hue rules that hue out locally at `p` in `E`.
There is no requirement `p ∈ E` and `E` need not be open here. -/
theorem avoidsHueNear_of_dist_one (hproper : UnitProperOn c E) (hy : y ∈ hueOpen c E i)
    (h : dist p y = 1) : AvoidsHueNear c E p i := by
  obtain ⟨U, hU, hyU, ha⟩ := hy
  let d := y - p
  have hpd : p + d = y := by dsimp [d]; abel
  have hd : ‖d‖ = 1 := by simpa [d, dist_eq_norm'] using h
  refine ⟨(fun z : ℂ ↦ z + d) ⁻¹' U, hU.preimage (continuous_id.add continuous_const), ?_, ?_⟩
  · change p + d ∈ U
    rwa [hpd]
  · have ht : ∀ᵐ z ∂volume, z + d ∈ U → z + d ∈ E ∧ c (z + d) = i :=
      (eventually_add_right_iff volume d (p := fun z ↦ z ∈ U → z ∈ E ∧ c z = i)).mpr ha
    filter_upwards [ht] with z hz hzVE
    obtain ⟨hzE, heq⟩ := hz hzVE.1
    rw [← heq]
    exact hproper hzVE.2 hzE (by simpa only [dist_self_add_right] using hd)

/-- Exact unit edges cannot have both endpoints in the same open a.e. hue. -/
theorem dist_ne_one_of_mem_hueOpen (hproper : UnitProperOn c E) (hp : p ∈ hueOpen c E i)
    (hy : y ∈ hueOpen c E i) : dist p y ≠ 1 := by
  intro h
  obtain ⟨V, hV, hpV, ha⟩ := avoidsHueNear_of_dist_one hproper hy h
  obtain ⟨U, hU, hpU, hb⟩ := hp
  obtain ⟨z, ⟨hzV, hzU⟩, hza, hzb⟩ :=
    exists_mem_open_of_ae (hV.inter hU) ⟨p, hpV, hpU⟩ (ha.and hb)
  exact hza ⟨hzV, (hzb hzU).1⟩ (hzb hzU).2

variable {J : Type*} [Finite J] {hues : J → Fin 3}

/-- Simultaneous local exclusion on a single open neighborhood, including an empty family. -/
theorem finite_avoidsHueNear (ha : ∀ j, AvoidsHueNear c E p (hues j)) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∀ᵐ z ∂volume, z ∈ V ∩ E → ∀ j, c z ≠ hues j := by
  choose V hV hpV hVa using ha
  refine ⟨⋂ j, V j, isOpen_iInter_of_finite hV, mem_iInter.mpr hpV, ?_⟩
  filter_upwards [ae_all_iff.mpr hVa] with z hz hzVE j
  exact hz j ⟨mem_iInter.mp hzVE.1 j, hzVE.2⟩

/-- A point of the open domain, as near to `p` as prescribed, realizes a hue outside
all the finitely many excluded hues. Closure suffices even if `p` itself is not in `E`. -/
theorem exists_near_of_finite_avoidsHueNear (hE : IsOpen E) (hp : p ∈ closure E)
    (ha : ∀ j, AvoidsHueNear c E p (hues j)) {W : Set ℂ} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ z ∈ W ∩ E, ∀ j, c z ≠ hues j := by
  obtain ⟨V, hV, hpV, hVa⟩ := finite_avoidsHueNear ha
  have hne := mem_closure_iff.mp hp (W ∩ V) (hW.inter hV) ⟨hpW, hpV⟩
  obtain ⟨z, ⟨⟨hzW, hzV⟩, hzE⟩, hz⟩ :=
    exists_mem_open_of_ae ((hW.inter hV).inter hE) hne hVa
  exact ⟨z, ⟨hzW, hzE⟩, hz ⟨hzV, hzE⟩⟩

theorem exists_color_of_finite_avoidsHueNear (hE : IsOpen E) (hp : p ∈ closure E)
    (ha : ∀ j, AvoidsHueNear c E p (hues j)) : ∃ k : Fin 3, ∀ j, k ≠ hues j := by
  obtain ⟨z, _, hz⟩ := exists_near_of_finite_avoidsHueNear hE hp ha isOpen_univ (mem_univ p)
  exact ⟨c z, hz⟩

/-- Common surviving color at a finite family of exact unit contacts, e.g. those
produced by strict crossings of approximating curves. -/
theorem exists_color_of_finite_unit_contacts (hproper : UnitProperOn c E) (hE : IsOpen E)
    (hp : p ∈ closure E) (htouch : ∀ j, ∃ y ∈ hueOpen c E (hues j), dist p y = 1) :
    ∃ k : Fin 3, ∀ j, k ≠ hues j := by
  apply exists_color_of_finite_avoidsHueNear hE hp
  intro j
  obtain ⟨y, hy, hd⟩ := htouch j
  exact avoidsHueNear_of_dist_one hproper hy hd

/-- Realize all finitely many local a.e. constraints by one common translation
in *any* prescribed neighborhood of zero. `P` need not be measurable. -/
theorem exists_common_translation {F : J → ℂ} {U : J → Set ℂ} {P : J → ℂ → Prop}
    (hU : ∀ j, IsOpen (U j)) (hF : ∀ j, F j ∈ U j)
    (ha : ∀ j, ∀ᵐ z ∂volume, z ∈ U j → P j z) {W : Set ℂ} (hW : W ∈ 𝓝 (0 : ℂ)) :
    ∃ t ∈ W, ∀ j, F j + t ∈ U j ∧ P j (F j + t) := by
  let B := ⋂ j, (fun t : ℂ ↦ F j + t) ⁻¹' U j
  have hB : IsOpen B := isOpen_iInter_of_finite fun j ↦
    (hU j).preimage (continuous_const.add continuous_id)
  have h0B : (0 : ℂ) ∈ B := mem_iInter.mpr fun j ↦ by simpa [mem_preimage] using hF j
  have hall : ∀ᵐ t ∂volume, ∀ j, F j + t ∈ U j → P j (F j + t) := ae_all_iff.mpr fun j ↦
    (eventually_add_left_iff volume (F j) (p := fun z ↦ z ∈ U j → P j z)).mpr (ha j)
  obtain ⟨D, hD, hDo, h0D⟩ := mem_nhds_iff.mp (inter_mem hW (hB.mem_nhds h0B))
  obtain ⟨t, htD, ht⟩ := exists_mem_open_of_ae hDo ⟨0, h0D⟩ hall
  obtain ⟨htW, htB⟩ := hD htD
  refine ⟨t, htW, fun j ↦ ?_⟩
  have htU : F j + t ∈ U j := mem_iInter.mp htB j
  exact ⟨htU, ht j htU⟩

/-- Transfer arbitrary a.e. vertex color constraints on an interior unit triangle
onto a single properly colored translate. `A j` is the admissible palette at vertex `j`. -/
theorem exists_triangle_palette (hproper : UnitProperOn c E) (hE : IsOpen E)
    {F : Fin 3 → ℂ} {A : Fin 3 → Fin 3 → Prop} (hF : ∀ j, F j ∈ E)
    (hd : Pairwise (fun a b ↦ dist (F a) (F b) = 1))
    (ha : ∀ j, ∃ V : Set ℂ, IsOpen V ∧ F j ∈ V ∧ ∀ᵐ z ∂volume, z ∈ V ∩ E → A j (c z)) :
    ∃ g : Fin 3 → Fin 3, Function.Injective g ∧ ∀ j, A j (g j) := by
  choose V hV hFV haV using ha
  obtain ⟨t, _, ht⟩ := exists_common_translation (F := F) (U := fun j ↦ V j ∩ E)
    (P := fun j z ↦ A j (c z)) (fun j ↦ (hV j).inter hE) (fun j ↦ ⟨hFV j, hF j⟩) haV
    (W := univ) univ_mem
  refine ⟨fun j ↦ c (F j + t), ?_, fun j ↦ (ht j).2⟩
  intro a b hab
  by_contra hne
  exact hproper (ht a).1.2 (ht b).1.2 (by simpa only [dist_add_right] using hd hne) hab

/-- An interior unit triangle cannot locally a.e. omit the same color at all its vertices. -/
theorem false_of_triangle_avoidsHueNear (hproper : UnitProperOn c E) (hE : IsOpen E)
    {F : Fin 3 → ℂ} {k : Fin 3} (hF : ∀ j, F j ∈ E)
    (hd : Pairwise (fun a b ↦ dist (F a) (F b) = 1))
    (ha : ∀ j, AvoidsHueNear c E (F j) k) : False := by
  obtain ⟨g, hinj, hg⟩ := exists_triangle_palette (A := fun _ l ↦ l ≠ k) hproper hE hF hd ha
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hinj) k
  exact hg j hj

end HN15
