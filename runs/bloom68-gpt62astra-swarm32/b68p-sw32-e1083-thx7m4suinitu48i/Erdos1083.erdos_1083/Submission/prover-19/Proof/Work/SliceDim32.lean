import Submission.Proof.Work.RootSlice
import Submission.Proof.Work.RealCoordRank

/-!
# Projection dimension on grade-one slices

An open projection in the original chart is covered by an affine readout of the
slice chart on the smaller subspace. Its linear part must be onto; in equal
dimensions the readout is a homeomorphism and cannot hide a nonzero polynomial
equation. Nothing is assumed about the format or regularity of the projected set.
-/

namespace Erdos1083.SliceDim32

open Set RealRank

noncomputable section

/-- If an affine image has interior, the target cannot be larger than the source.
In the equality case the source set itself must have interior. -/
private theorem affine_image_bound {n : ℕ} {J : Type*} [Fintype J]
    (b : J → ℝ) (L : (Fin n → ℝ) →ₗ[ℝ] (J → ℝ)) (D : Set (Fin n → ℝ))
    (ho : (interior ((fun w => b + L w) '' D)).Nonempty) :
    Fintype.card J ≤ n ∧ (Fintype.card J = n → (interior D).Nonempty) := by
  let tr := Homeomorph.addLeft b
  have ht : (interior (tr '' (L '' D))).Nonempty := by rwa [image_image]
  rw [← tr.image_interior, image_nonempty] at ht
  have hs : Function.Surjective L := LinearMap.range_eq_top.mp <|
    L.range.eq_top_of_nonempty_interior' (ht.mono (interior_mono (image_subset_range L D)))
  refine ⟨by simpa using LinearMap.finrank_le_finrank_of_surjective hs, ?_⟩
  intro he
  have hr : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (J → ℝ) := by
    simpa using he.symm
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr hs
  let e := (LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv.toHomeomorph
  change (interior (e '' D)).Nonempty at ht
  rwa [← e.image_interior, image_nonempty] at ht

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ℓ : V →ₗ[ℝ] ℝ}
    {G : Submodule ℝ V} {m : ℕ} (c : RootSlice.Chart ℓ G m) (T : Submodule ℝ V)

/-- Coordinates whose grade-one vector belongs to `T`. -/
def linearLocus : Set (Fin m → ℝ) := {z | c.F z ∈ T}

/-- Coordinates whose grade-one vector belongs to `T` and is isotropic for `B`. -/
def quadLocus (B : LinearMap.BilinForm ℝ V) : Set (Fin m → ℝ) :=
  {z | c.F z ∈ T ∧ B (c.F z) (c.F z) = 0}

include c in
/-- The existence of the outer chart already supplies finiteness, even if the
ambient vector space is infinite dimensional. -/
private theorem finite_of_le (hTG : T ≤ G) : FiniteDimensional ℝ T := by
  let f := ℓ.domRestrict G
  let : FiniteDimensional ℝ f.ker := c.dir.finiteDimensional
  let : FiniteDimensional ℝ (G ⧸ f.ker) := f.quotKerEquivRange.symm.finiteDimensional
  let : FiniteDimensional ℝ G := Module.Finite.of_submodule_quotient f.ker
  exact Submodule.finiteDimensional_of_le hTG

/-- Construct the smaller chart only once there is a point, obtained from the open
projection. Pull back *the very same* arbitrary projected slots through the chart. -/
private theorem of_active (hTG : T ≤ G) {S : Set (Fin m → ℝ)} (P : V → Prop)
    (hS : ∀ z ∈ S, c.F z ∈ T ∧ P (c.F z)) {J : Finset (Fin m)} (hJ : J ∈ active S) :
    ∃ n, Module.finrank ℝ T = n + 1 ∧ ∃ c' : RootSlice.Chart ℓ T n,
      J.card ≤ n ∧ (J.card = n → (interior {w | P (c'.F w)}).Nonempty) := by
  let := finite_of_le c T hTG
  obtain ⟨y, hy⟩ := mem_active.mp hJ
  obtain ⟨z₀, hz₀, _⟩ := interior_subset hy
  have hpos : 0 < Module.finrank ℝ T := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨c.F z₀, (hS z₀ hz₀).1⟩, ?_⟩
    intro h
    have hz : c.F z₀ = 0 := congrArg Subtype.val h
    have h1 := c.ell_F z₀
    rw [hz, map_zero] at h1
    exact zero_ne_one h1
  let n := Module.finrank ℝ T - 1
  have hr : Module.finrank ℝ T = n + 1 := by dsimp [n]; omega
  let c' := RootSlice.chartOf ℓ T hr (c.F z₀) (hS z₀ hz₀).1 (c.ell_F z₀)
  let π : (Fin m → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.pi fun j : J => LinearMap.proj j.val
  let read := π.comp c.A.leftInverse
  let b := read (c'.x0 - c.x0)
  let L := read.comp c'.A
  let D := {w | P (c'.F w)}
  have hcover : project (fun j : J => j.val) S ⊆ (fun w => b + L w) '' D := by
    rintro _ ⟨z,hz,rfl⟩
    let x : RootSlice.Slice ℓ T := ⟨c.F z, (hS z hz).1, c.ell_F z⟩
    let w := c'.equiv.symm x
    have hw : c'.F w = c.F z := c'.F_equiv_symm x
    refine ⟨w, show P (c'.F w) from hw.symm ▸ (hS z hz).2, ?_⟩
    have he : c'.x0 - c.x0 + c'.A w = c.A z := by
      calc c'.x0 - c.x0 + c'.A w = c'.F w - c.x0 := by unfold RootSlice.Chart.F; abel
           _ = c.A z := by rw [hw, RootSlice.Chart.F, add_sub_cancel_left]
    change read (c'.x0 - c.x0) + read (c'.A w) = _
    rw [← map_add, he]
    change π (c.A.leftInverse (c.A z)) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr c.A_injective)]
    rfl
  refine ⟨n, hr, c', ?_⟩
  simpa only [Fintype.card_coe] using affine_image_bound b L D
    ((mem_active.mp hJ).mono (interior_mono hcover))

/-- Any subset of a linear slice in the outer chart has projection dimension at most
`finrank T - 1`, with truncated subtraction and no nonemptiness hypothesis. -/
theorem dim_le_of_subset_linearLocus (hTG : T ≤ G) {S : Set (Fin m → ℝ)}
    (hS : S ⊆ linearLocus c T) : dim S ≤ Module.finrank ℝ T - 1 := by
  apply Finset.sup_le
  intro J hJ
  obtain ⟨n, hr, _, hle, _⟩ := of_active c T hTG (fun _ => True)
    (fun z hz => ⟨hS hz, trivial⟩) hJ
  omega

/-- Projection dimension of the entire linear locus. -/
theorem dim_linearLocus (hTG : T ≤ G) : dim (linearLocus c T) ≤ Module.finrank ℝ T - 1 :=
  dim_le_of_subset_linearLocus c T hTG Subset.rfl

/-- Non-total-nullity costs one further dimension, on every subset of the locus. -/
theorem dim_le_of_subset_quadLocus (hTG : T ≤ G) (B : LinearMap.BilinForm ℝ V)
    (hs : B.IsSymm) (hn : ¬ (∀ x ∈ T, ∀ y ∈ T, B x y = 0)) {S : Set (Fin m → ℝ)}
    (hS : S ⊆ quadLocus c T B) : dim S ≤ Module.finrank ℝ T - 2 := by
  apply Finset.sup_le
  intro J hJ
  obtain ⟨n, hr, c', hle, hopen⟩ := of_active c T hTG (fun x => B x x = 0)
    (fun _ hz => hS hz) hJ
  have hne : J.card ≠ n := by
    intro he
    obtain ⟨x, hx, hx'⟩ := (dense_test (c'.quadPoly B) (c'.quadPoly_ne_zero B hs hn)).inter_open_nonempty
      _ isOpen_interior (hopen he)
    have hz := interior_subset hx
    exact hx' ((c'.eval_quadPoly B x).trans hz)
  omega

/-- Projection dimension of the entire non-totally-null quadratic locus. -/
theorem dim_quadLocus (hTG : T ≤ G) (B : LinearMap.BilinForm ℝ V)
    (hs : B.IsSymm) (hn : ¬ (∀ x ∈ T, ∀ y ∈ T, B x y = 0)) :
    dim (quadLocus c T B) ≤ Module.finrank ℝ T - 2 :=
  dim_le_of_subset_quadLocus c T hTG B hs hn Subset.rfl

end

end Erdos1083.SliceDim32
