import FormalConjecturesUtil

/-! # Sparse certificates for vertices of finite real half-space intersections -/

namespace Erdos104.HalfspaceVertex
noncomputable section
open Set Filter
open scoped Topology

variable {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)

/-- Intersection of the chosen closed sides of the hyperplanes. -/
def poly : Set V := {x | ∀ i, H i x ≤ b i}

/-- Equations of hyperplanes active at an extreme point have no joint nonzero direction. -/
theorem active_rigid [Finite I] {x : V} (hx : x ∈ (poly H b).extremePoints ℝ)
    (v : V) (hv : ∀ i, H i x = b i → H i v = 0) : v = 0 := by
  have hg (i : I) : ∀ᶠ (t : ℝ) in 𝓝[>] 0,
      H i (x+t • v) ≤ b i ∧ H i (x-t • v) ≤ b i := by
    rcases (hx.1 i).eq_or_lt with hi | hi
    · exact Eventually.of_forall fun t => by simp [hi, hv i hi]
    · have ha : ContinuousAt (fun t : ℝ => H i x + t * H i v) 0 := by fun_prop
      have hs : ContinuousAt (fun t : ℝ => H i x - t * H i v) 0 := by fun_prop
      have e₁ := ha.eventually_lt_const (show H i x + 0 * H i v < b i by simpa using hi)
      have e₂ := hs.eventually_lt_const (show H i x - 0 * H i v < b i by simpa using hi)
      filter_upwards [(e₁.and e₂).filter_mono nhdsWithin_le_nhds] with t ht
      exact ⟨by simpa using ht.1.le, by simpa using ht.2.le⟩
  obtain ⟨t,hall,ht⟩ := ((eventually_all.mpr hg).and (self_mem_nhdsWithin (a := (0:ℝ))
    (s := Set.Ioi 0))).exists
  have he : x + t • v = x := hx.2 (fun i => (hall i).1) (fun i => (hall i).2)
    (mem_openSegment_add_sub ..)
  exact (smul_eq_zero.mp (add_eq_left.mp he)).resolve_left (ne_of_gt ht)

/-- A vertex has at most `dim V` incident hyperplanes whose joint intersection is this vertex. -/
theorem vertex_certificate [FiniteDimensional ℝ V] [Finite I] {x : V}
    (hx : x ∈ (poly H b).extremePoints ℝ) : ∃ S : Finset I,
      S.card ≤ Module.finrank ℝ V ∧ (∀ i ∈ S, H i x = b i) ∧
        ∀ y : V, (∀ i ∈ S, H i y = b i) → y = x := by
  classical
  let G := H '' {i | H i x = b i}
  obtain ⟨T,hTG,hc,hspan,-⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ G
  choose g hg hval using fun a : T => hTG a.2
  let S := Finset.univ.image g
  refine ⟨S, ?_, ?_, ?_⟩
  · calc S.card ≤ (Finset.univ : Finset T).card := Finset.card_image_le
         _ = Module.finrank ℝ (Submodule.span ℝ G) := by simpa using hc
         _ ≤ Module.finrank ℝ V := by
           rw [← Subspace.dual_finrank_eq (K := ℝ) (V := V)]
           exact (Submodule.span ℝ G).finrank_le
  · intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact hg a
  · intro y hy
    apply sub_eq_zero.mp
    apply active_rigid H b hx
    intro i hi
    have hmem : H i ∈ Submodule.span ℝ (T : Set (V →ₗ[ℝ] ℝ)) :=
      hspan.symm ▸ Submodule.subset_span (show H i ∈ G from ⟨i,hi,rfl⟩)
    have ev : Set.EqOn (⇑(LinearMap.applyₗ (R:=ℝ) (M₂:=ℝ) (y-x)))
        (⇑(0 : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ)) (↑T) := by
      intro a ha
      change a (y-x) = 0
      let a' : T := ⟨a,ha⟩
      rw [← show H (g a') = a from hval a', map_sub,
        hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ a')), show H (g a') x = _ from hg a', sub_self]
    exact LinearMap.eqOn_span ev hmem

/-- Canonical vertex assigned to a list of hyperplanes (zero if not uniquely soluble). -/
def meet (S : Finset I) : V := by
  classical exact if h : ∃! y : V, ∀ i ∈ S, H i y = b i then h.choose else 0

theorem meet_eq (S : Finset I) {x : V} (hx : ∀ i ∈ S, H i x = b i)
    (hu : ∀ y : V, (∀ i ∈ S, H i y = b i) → y = x) : meet H b S = x := by
  classical
  have h : ∃! y : V, ∀ i ∈ S, H i y = b i := ⟨x,hx,hu⟩
  rw [meet, dif_pos h]
  exact hu _ h.choose_spec.1

/-- The meet depends only on the equations *at the sampled indices*. -/
theorem meet_congr {J : Type*} {H' : J → V →ₗ[ℝ] ℝ} {b' : J → ℝ} {S : Finset I} {T : Finset J}
    (h : ∀ x : V, (∀ i ∈ S, H i x = b i) ↔ (∀ j ∈ T, H' j x = b' j)) :
    meet H b S = meet H' b' T := by
  classical
  by_cases hu : ∃! x : V, ∀ i ∈ S, H i x = b i
  · obtain ⟨x,hx,hunique⟩ := hu
    rw [meet_eq H b S hx hunique]
    exact (meet_eq H' b' T ((h x).mp hx) (fun y hy => hunique y ((h y).mpr hy))).symm
  · have hu' : ¬ ∃! x : V, ∀ j ∈ T, H' j x = b' j := by
      rintro ⟨x,hx,hunique⟩
      exact hu ⟨x,(h x).mpr hx,fun y hy => hunique y ((h y).mp hy)⟩
    simp [meet, hu, hu']

/-- The preceding small certificates imply finiteness, without compactness of the cell. -/
theorem finite_extreme [Finite I] [FiniteDimensional ℝ V] : ((poly H b).extremePoints ℝ).Finite := by
  classical
  apply (Set.finite_range (meet H b)).subset
  intro x hx
  obtain ⟨S,-,hS,hx'⟩ := vertex_certificate H b hx
  exact ⟨S, meet_eq H b S hS hx'⟩

end
end Erdos104.HalfspaceVertex
