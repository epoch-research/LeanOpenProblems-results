import Submission.Proof.Work.RealCoordRank

/-! # Coordinate-projection dimension of grade-one traces







-/

namespace Erdos1083.TraceDim28

open Set Filter Module RealRank
open scoped Topology

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]


abbrev gradeSlice (T : Submodule ℝ E) (grade : E →ₗ[ℝ] ℝ) : Set E :=
  {x | x ∈ T ∧ grade x = 1}


abbrev nullSlice (B : LinearMap.BilinForm ℝ E) (T : Submodule ℝ E) (grade : E →ₗ[ℝ] ℝ) : Set E :=
  {x | x ∈ T ∧ grade x = 1 ∧ B x x = 0}

section OpenImage
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


private theorem interior_lift {g : E →ₗ[ℝ] ℝ} {P : E →ₗ[ℝ] V} {C : Set E} {U : Set V}
    (hC : ∀ (t : ℝ) x, x ∈ C → t • x ∈ C)
    (hlift : ∀ y ∈ U, ∃ x ∈ C, g x = 1 ∧ P x = y) (ho : (interior U).Nonempty) :
    (interior (g.prod P '' C)).Nonempty := by
  obtain ⟨y, hy⟩ := ho
  have h₁ : ContinuousAt (Prod.fst : ℝ × V → ℝ) (1, y) := continuous_fst.continuousAt
  have hc : ContinuousAt (fun z : ℝ × V ↦ z.1⁻¹ • z.2) (1, y) :=
    (h₁.inv₀ one_ne_zero).smul continuous_snd.continuousAt
  have hn : Tendsto (fun z : ℝ × V ↦ z.1⁻¹ • z.2) (𝓝 (1, y)) (𝓝 y) := by
    simpa using hc.tendsto
  refine ⟨(1, y), mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [h₁.tendsto.eventually_ne one_ne_zero, hn (mem_interior_iff_mem_nhds.mp hy)]
    with z hz hu
  obtain ⟨x, hx, hg, hp⟩ := hlift _ hu
  refine ⟨z.1 • x, hC _ _ hx, Prod.ext ?_ ?_⟩
  · change g (z.1 • x) = z.1
    simp [hg]
  · change P (z.1 • x) = z.2
    rw [map_smul, hp, smul_inv_smul₀ hz]

private theorem surjective_of_open_image {L : E →ₗ[ℝ] V} {C : Set E}
    (h : (interior (L '' C)).Nonempty) : Function.Surjective L :=
  LinearMap.range_eq_top.mp <| L.range.eq_top_of_nonempty_interior' <|
    h.mono (interior_mono (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩))

private theorem quadratic_on_line {B : LinearMap.BilinForm ℝ E} (hs : B.IsSymm) (x v : E) (t : ℝ) :
    B (x + t • v) (x + t • v) = B v v * (t * t) + (2 * B x v) * t + B x x := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs.eq v x]
  ring


private theorem eq_zero_of_open_null_image {B : LinearMap.BilinForm ℝ E} (hs : B.IsSymm)
    {L : E →ₗ[ℝ] V} (hinj : Function.Injective L)
    (ho : (interior (L '' {x | B x x = 0})).Nonempty) : B = 0 := by
  obtain ⟨z, hz⟩ := ho
  obtain ⟨x, hx : B x x = 0, rfl⟩ := interior_subset hz
  have diag (v : E) : B v v = 0 := by
    have hlim : Tendsto (fun t : ℝ ↦ L x + t • L v) (𝓝 0) (𝓝 (L x)) := by
      simpa using (tendsto_const_nhds (x := L x)).add ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const (L v))
    have hu : ∀ᶠ t : ℝ in 𝓝 0, B (x + t • v) (x + t • v) = 0 := by
      filter_upwards [hlim (mem_interior_iff_mem_nhds.mp hz)] with t ht
      obtain ⟨u, hu, heq⟩ := ht
      exact hinj (show L u = L (x + t • v) by simpa using heq) ▸ hu
    have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    obtain ⟨t, ht, hp, hm⟩ := (hu.and (hn.eventually hu)).exists_gt
    rw [quadratic_on_line hs, hx] at hp hm
    have hh : (2 * (t * t)) * B v v = 0 := by linear_combination hp + hm
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  change B u v = 0
  have hh := diag (u + v)
  simp only [map_add, LinearMap.add_apply, diag, hs.eq v u] at hh
  linarith

end OpenImage

section Projections
variable {T : Submodule ℝ E} {grade : E →ₗ[ℝ] ℝ} {B : LinearMap.BilinForm ℝ E}
variable {F : E →ₗ[ℝ] (ι → ℝ)} {S : Set (ι → ℝ)} {J : Type*} [Fintype J]


private abbrev chartMap (T : Submodule ℝ E) (grade : E →ₗ[ℝ] ℝ) (F : E →ₗ[ℝ] (ι → ℝ))
    (f : J → ι) :=
  (grade.domRestrict T).prod (((LinearMap.funLeft ℝ ℝ f).comp F).domRestrict T)

private theorem open_chart {C : Set T} (hC : ∀ (t : ℝ) x, x ∈ C → t • x ∈ C)
    (hS : ∀ y ∈ S, ∃ x : T, x ∈ C ∧ grade x = 1 ∧ F x = y) (f : J → ι)
    (ho : (interior (project f S)).Nonempty) : (interior (chartMap T grade F f '' C)).Nonempty := by
  apply interior_lift hC _ ho
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hg, rfl⟩ := hS y hy
  exact ⟨x, hx, hg, rfl⟩

variable [FiniteDimensional ℝ E]


theorem card_add_one_le_of_open_gradeSlice (hS : S ⊆ F '' gradeSlice T grade) (f : J → ι)
    (ho : (interior (project f S)).Nonempty) : Fintype.card J + 1 ≤ finrank ℝ T := by
  have h := open_chart (T := T) (grade := grade) (F := F) (C := univ) (fun _ _ _ ↦ trivial)
    (fun y hy ↦ by
      obtain ⟨x, ⟨hx, hg⟩, rfl⟩ := hS hy
      exact ⟨⟨x, hx⟩, trivial, hg, rfl⟩) f ho
  simpa [finrank_prod, finrank_pi, Nat.add_comm] using
    LinearMap.finrank_le_finrank_of_surjective (surjective_of_open_image h)




theorem card_add_two_le_of_open_nullSlice (hs : B.IsSymm) (hB : B.restrict T ≠ 0)
    (hS : S ⊆ F '' nullSlice B T grade) (f : J → ι) (ho : (interior (project f S)).Nonempty) :
    Fintype.card J + 2 ≤ finrank ℝ T := by
  let b := B.restrict T
  have h := open_chart (grade := grade) (F := F) (C := {x : T | b x x = 0})
    (fun t x (hx : b x x = 0) ↦ by simp [hx]) (fun y hy ↦ by
      obtain ⟨x, ⟨hx, hg, hb⟩, rfl⟩ := hS hy
      exact ⟨⟨x, hx⟩, hb, hg, rfl⟩) f ho
  have hsur := surjective_of_open_image h
  have hlt : finrank ℝ (ℝ × (J → ℝ)) < finrank ℝ T := by
    refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective hsur) fun heq ↦ hB ?_
    exact eq_zero_of_open_null_image (hs.restrict T)
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq.symm).mpr hsur) h
  rw [finrank_prod, finrank_self, finrank_pi] at hlt
  omega

end Projections

section Dimensions
variable [Fintype ι] {S : Set (ι → ℝ)}






private theorem active_nonempty (hne : S.Nonempty) : (active S).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hne
  refine ⟨∅, mem_active.mpr ?_⟩
  have h : project (fun i : (∅ : Finset ι) ↦ (i : ι)) S = univ :=
    eq_univ_of_forall fun _ ↦ ⟨x, hx, Subsingleton.elim ..⟩
  rw [OpenProjection, h, interior_univ]
  exact univ_nonempty

private theorem bounds_of_projections {c n : ℕ}
    (h : ∀ I : Finset ι, OpenProjection S I → I.card + c ≤ n) :
    dim S ≤ n - c ∧ (S.Nonempty → dim S + c ≤ n) := by
  refine ⟨Finset.sup_le (fun I hi ↦ Nat.le_sub_of_add_le (h I (mem_active.mp hi))), fun hne ↦ ?_⟩
  obtain ⟨I, hi, hm⟩ := (active S).exists_mem_eq_sup (active_nonempty hne) Finset.card
  rw [dim, hm]
  exact h I (mem_active.mp hi)

variable [FiniteDimensional ℝ E] {T : Submodule ℝ E} {grade : E →ₗ[ℝ] ℝ}
variable {B : LinearMap.BilinForm ℝ E} {F : E →ₗ[ℝ] (ι → ℝ)}



theorem gradeSlice_bounds (hS : S ⊆ F '' gradeSlice T grade) :
    dim S ≤ finrank ℝ T - 1 ∧ (S.Nonempty → dim S + 1 ≤ finrank ℝ T) := by
  apply bounds_of_projections
  intro I hI
  simpa only [Fintype.card_coe] using card_add_one_le_of_open_gradeSlice hS (fun i : I ↦ (i : ι)) hI



theorem nullSlice_bounds (hs : B.IsSymm) (hB : B.restrict T ≠ 0) (hS : S ⊆ F '' nullSlice B T grade) :
    dim S ≤ finrank ℝ T - 2 ∧ (S.Nonempty → dim S + 2 ≤ finrank ℝ T) := by
  apply bounds_of_projections
  intro I hI
  simpa only [Fintype.card_coe] using
    card_add_two_le_of_open_nullSlice hs hB hS (fun i : I ↦ (i : ι)) hI











end Dimensions





















































































































































































end Erdos1083.TraceDim28
