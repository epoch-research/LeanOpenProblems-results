import Submission.Bound

/-!
# Cutoffs for compact sets

We use integer valued functions on the ambient plane which are locally constant
at prescribed points. In particular a cutoff can be made locally constant along
a compactum if no component connects the two closed sets to be separated.
-/

open Set Filter Topology
namespace HN.Topo

/-- Ambient (not just relative) local constancy at `x`. -/
def Steady (f : ℂ → ℤ) (x : ℂ) : Prop := ∀ᶠ y in 𝓝 x, f y = f x

lemma Steady.mul {f g : ℂ → ℤ} {x : ℂ} (hf : Steady f x) (hg : Steady g x) :
    Steady (fun z ↦ f z * g z) x := by
  filter_upwards [hf, hg] with z h k using congrArg₂ (· * ·) h k

lemma Steady.sub {f g : ℂ → ℤ} {x : ℂ} (hf : Steady f x) (hg : Steady g x) :
    Steady (fun z ↦ f z - g z) x := by
  filter_upwards [hf, hg] with z h k using congrArg₂ (· - ·) h k

lemma isOpen_steady (f : ℂ → ℤ) : IsOpen {z | Steady f z} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h : ∀ᶠ z in 𝓝 x, f z = f x := hx
  filter_upwards [h, eventually_eventually_nhds.mpr h] with z hz hz'
  exact hz'.mono fun _ hy ↦ hy.trans hz.symm

private theorem clopen_of_component {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {x : X} {U : Set X} (ho : IsOpen U) (hc : connectedComponent x ⊆ U) :
    ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  rw [connectedComponent_eq_iInter_isClopen] at hc
  let I := {s : Set X // IsClopen s ∧ x ∈ s}
  have : Nonempty I := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  have hd : Directed (· ⊇ ·) (fun s : I ↦ s.val) := by
    intro s t
    exact ⟨⟨s.val ∩ t.val, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left,
      inter_subset_right⟩
  obtain ⟨s, hs⟩ := exists_subset_nhds_of_compactSpace hd (fun s ↦ s.2.1.isClosed)
    (U := U) (fun _ hx ↦ ho.mem_nhds (hc hx))
  exact ⟨s.1, s.2.1, s.2.2, hs⟩

private theorem clopen_of_components {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {A U : Set X} (ha : IsClosed A) (ho : IsOpen U)
    (hc : ∀ x ∈ A, connectedComponent x ⊆ U) : ∃ V, IsClopen V ∧ A ⊆ V ∧ V ⊆ U := by
  refine ha.isCompact.induction_on (p := fun s ↦ ∃ V, IsClopen V ∧ s ⊆ V ∧ V ⊆ U)
    ⟨∅, isClopen_empty, Subset.rfl, empty_subset _⟩ ?_ ?_ ?_
  · rintro s t h ⟨V, hV, htV, hVU⟩
    exact ⟨V, hV, h.trans htV, hVU⟩
  · rintro s t ⟨V, hV, hsV, hVU⟩ ⟨W, hW, htW, hWU⟩
    exact ⟨V ∪ W, hV.union hW, union_subset_union hsV htW, union_subset hVU hWU⟩
  · intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := clopen_of_component ho (hc x hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.isOpen.mem_nhds hxV), V, hV, Subset.rfl, hVU⟩

/-- Separate `A` from the complement of `U`, with a transition avoiding `K`. -/
theorem cutoff {K A U : Set ℂ} (hk : IsCompact K) (ha : IsClosed A) (hu : IsOpen U)
    (hau : A ⊆ U)
    (hc : ∀ L : Set ℂ, IsPreconnected L → L ⊆ K → ∀ x ∈ L, x ∈ A → L ⊆ U) :
    ∃ f : ℂ → ℤ, (∀ x ∈ K, Steady f x) ∧ (∀ x ∈ A, f x = 1) ∧
      ∀ x ∉ U, ∀ᶠ y in 𝓝 x, f y = 0 := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let v : K → ℂ := Subtype.val
  have hv : Continuous v := continuous_subtype_val
  obtain ⟨V, hV, haV, hVU⟩ := clopen_of_components (ha.preimage hv) (hu.preimage hv) (by
    intro x hx y hy
    exact hc (v '' connectedComponent x)
      (isPreconnected_connectedComponent.image _ hv.continuousOn)
      (by rintro _ ⟨z, -, rfl⟩; exact z.2) (v x) (mem_image_of_mem _ mem_connectedComponent)
      hx (mem_image_of_mem _ hy))
  have h₁ : IsClosed (A ∪ v '' V) := ha.union (hV.isClosed.isCompact.image hv).isClosed
  have h₂ : IsClosed (Uᶜ ∪ v '' Vᶜ) :=
    hu.isClosed_compl.union (hV.compl.isClosed.isCompact.image hv).isClosed
  have hd : Disjoint (A ∪ v '' V) (Uᶜ ∪ v '' Vᶜ) := by
    rw [disjoint_left]
    rintro z (hz | ⟨x, hx, rfl⟩) (hn | ⟨y, hy, he⟩)
    · exact hn (hau hz)
    · exact hy (haV (show v y ∈ A by rwa [he]))
    · exact hn (hVU hx)
    · exact hy ((show y = x from Subtype.ext he).symm ▸ hx)
  obtain ⟨O, P, ho, hp, hO, hP, hdOP⟩ := normal_separation h₁ h₂ hd
  let f : ℂ → ℤ := fun z ↦ if z ∈ O then 1 else 0
  have onO {x : ℂ} (hx : x ∈ O) : ∀ᶠ y in 𝓝 x, f y = 1 := by
    filter_upwards [ho.mem_nhds hx] with y hy using if_pos hy
  have onP {x : ℂ} (hx : x ∈ P) : ∀ᶠ y in 𝓝 x, f y = 0 := by
    filter_upwards [hp.mem_nhds hx] with y hy using if_neg (disjoint_right.mp hdOP hy)
  refine ⟨f, ?_, fun _ hx ↦ (onO (hO (.inl hx))).self_of_nhds,
    fun _ hx ↦ onP (hP (.inl hx))⟩
  intro x hx
  by_cases h : (⟨x, hx⟩ : K) ∈ V
  · have he := onO (hO (.inr ⟨_, h, rfl⟩))
    exact he.mono fun _ hy ↦ hy.trans he.self_of_nhds.symm
  · have he := onP (hP (.inr ⟨⟨x, hx⟩, h, rfl⟩))
    exact he.mono fun _ hy ↦ hy.trans he.self_of_nhds.symm

/-- A countable nonempty compactum has an isolated point. -/
theorem isolated_in_compact {K : Set ℂ} (hk : IsCompact K) (hc : K.Countable)
    (hn : K.Nonempty) : ∃ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ K → y = x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : Countable K := hc.to_subtype
  have : Nonempty K := hn.to_subtype
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed (X := K)
    (f := fun i : K ↦ ({i} : Set K)) (fun _ ↦ isClosed_singleton) (by
      exact eq_univ_of_forall fun z ↦ mem_iUnion.mpr ⟨z, mem_singleton _⟩)
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp
    (isOpen_interior (s := ({x} : Set K)))
  have hxy : y = x := mem_singleton_iff.mp (interior_subset hy)
  subst y
  have hx : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U by rwa [he]
  refine ⟨x.val, x.2, ?_⟩
  filter_upwards [hU.mem_nhds hx] with z hz hzk
  have hz' : (⟨z, hzk⟩ : K) ∈ interior ({x} : Set K) := by rw [← he]; exact hz
  exact congrArg Subtype.val (show (⟨z, hzk⟩ : K) = x from mem_singleton_iff.mp (interior_subset hz'))

end HN.Topo
