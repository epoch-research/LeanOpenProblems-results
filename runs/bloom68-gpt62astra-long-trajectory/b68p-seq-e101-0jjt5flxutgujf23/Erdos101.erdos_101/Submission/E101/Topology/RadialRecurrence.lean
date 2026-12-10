import Submission.E101.Topology.RadialPowers
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Support

/-! # Recurrence of deterministic unipotent transport

Both finite and oriented-infinite initial states use the same formula. A
nonfixed vector has a highest nonzero difference of positive order. The
entire forward orbit tends to that difference's unit direction, which is
fixed and hence different from the initial state. Poincaré recurrence then
applies to each generator (simultaneously for countably many generators).
-/
namespace E101.Radial
open Filter Topology Function MeasureTheory Metric NormedSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The compactified powers are actual iterates of one continuous self-map. -/
theorem iterate_transport (E : V ≃ₗ[ℝ] V) (x : Fiber V) (n : ℕ) :
    (transport E)^[n] x = transport (E^n) x := by
  induction n with
  | zero => exact (transport_refl x).symm
  | succ n ih => rw [iterate_succ_apply', ih, ← transport_trans, pow_succ']; rfl

/-- A positive rescaling may be performed simultaneously in the numerator
and denominator to compute a radial limit. -/
theorem tendsto_transport_rescaled {ι : Type*} {l : Filter ι} (x : Fiber V)
    (E : ι → V ≃ₗ[ℝ] V) {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i) (hz : Tendsto a l (𝓝 0))
    {w : V} (hw : w ≠ 0) (h : Tendsto (fun i => a i • E i x.val) l (𝓝 w)) :
    Tendsto (fun i => transport (E i) x) l
      (𝓝 (boundary ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.mpr (norm_normalize hw)⟩)) := by
  apply tendsto_subtype_rng.mpr
  have hd := (hz.mul_const (height x)).add h.norm
  simp only [zero_mul, zero_add] at hd
  apply ((hd.inv₀ (norm_ne_zero_iff.mpr hw)).smul h).congr'
  filter_upwards [ha] with i hi
  simp only [transport_val, norm_smul, Real.norm_of_nonneg hi.le, ← mul_add, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hi.ne', mul_one, denom]

/-- The forward limit, given its highest active difference. -/
theorem tendsto_iterate_topDirection (E : V ≃ₗ[ℝ] V) (x : Fiber V) {k : ℕ} (hk : k ≠ 0)
    (ht : (delta E ^ k) x.val ≠ 0) (hz : (delta E ^ (k+1)) x.val = 0) :
    Tendsto (fun n => (transport E)^[n] x) atTop (𝓝 (boundary
      ⟨NormedSpace.normalize ((delta E ^ k) x.val), mem_sphere_zero_iff_norm.mpr (norm_normalize ht)⟩)) := by
  have hc : 0 < (k.factorial : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)
  simp_rw [iterate_transport]
  have h := tendsto_transport_rescaled x (fun n : ℕ => E^n)
    (a := fun n => ((n : ℝ)^k)⁻¹)
    ((eventually_gt_atTop 0).mono fun n hn => inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hn) _))
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop))
    (smul_ne_zero hc.ne' ht) (tendsto_rescaled_pow E x.val hz)
  simpa only [normalize_smul_of_pos hc] using h

/-- Every nonfixed starting point, on either stratum, goes to a fixed
*oriented* boundary vector (equality as vectors, not just collinearity). -/
theorem nonfixed_tends_to_fixed_boundary (E : V ≃ₗ[ℝ] V) (hU : IsNilpotent (delta E))
    (x : Fiber V) (hx : E x.val ≠ x.val) : ∃ e : Direction V, E e.val = e.val ∧
      Tendsto (fun n => (transport E)^[n] x) atTop (𝓝 (boundary e)) := by
  classical
  have hex : ∃ n : ℕ, (delta E ^ n) x.val = 0 := by
    obtain ⟨m, hm⟩ := hU; exact ⟨m, by rw [hm, LinearMap.zero_apply]⟩
  have hspec := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind, pow_zero, Module.End.one_apply] at hspec
    exact (hx (by simp [hspec])).elim
  | succ k =>
    rw [hfind] at hspec
    have ht : (delta E ^ k) x.val ≠ 0 := Nat.find_min hex (by omega)
    have hk : k ≠ 0 := by
      rintro rfl
      exact hx (sub_eq_zero.mp (by simpa only [Nat.zero_add, pow_one, delta_apply] using hspec))
    let w := (delta E ^ k) x.val
    have hfix : E w = w := sub_eq_zero.mp (by simpa only [pow_succ', Module.End.mul_apply, delta_apply] using hspec)
    exact ⟨⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.mpr (norm_normalize ht)⟩,
      by change E (‖w‖⁻¹ • w) = ‖w‖⁻¹ • w; rw [map_smul, hfix],
      tendsto_iterate_topDirection E x hk ht hspec⟩

/-- In the uncompactified finite chart a nonfixed orbit actually goes to
infinity in norm. In particular even a bounded returning subsequence is impossible. -/
theorem tendsto_norm_pow_of_nonfixed (E : V ≃ₗ[ℝ] V) (hU : IsNilpotent (delta E)) (v : V)
    (hv : E v ≠ v) : Tendsto (fun n : ℕ => ‖(E^n) v‖) atTop atTop := by
  have hx : E (finite v).val ≠ (finite v).val := by
    intro h; apply hv
    calc E v = E (unscale (finite v)) := by rw [unscale_finite]
      _ = unscale (finite v) := by rw [unscale, map_smul, h]
      _ = v := unscale_finite v
  obtain ⟨e, _, h⟩ := nonfixed_tends_to_fixed_boundary E hU (finite v) hx
  exact tendsto_norm_of_finite_boundary (e := e) (by simpa only [iterate_transport, transport_finite] using h)

/-- A recurrent point in the radial ball is fixed already in the original
linear coordinates. -/
theorem fixed_of_recurrent (E : V ≃ₗ[ℝ] V) (hU : IsNilpotent (delta E)) (x : Fiber V)
    (hr : MapClusterPt x atTop (fun n => (transport E)^[n] x)) : E x.val = x.val := by
  by_contra hx
  obtain ⟨e, he, ht⟩ := nonfixed_tends_to_fixed_boundary E hU x hx
  obtain ⟨s, hs, hs'⟩ := hr.exists_seq_tendsto
  have h := tendsto_nhds_unique hs (ht.comp hs')
  exact hx (h ▸ he)

variable [MeasurableSpace V] [BorelSpace V]

/-- Finite invariant measures (in particular probabilities) charge only the
closed ball of the fixed subspace. Invariance is equality of the push-forward. -/
theorem ae_fixed (E : V ≃ₗ[ℝ] V) (hU : IsNilpotent (delta E)) (μ : Measure (Fiber V))
    [IsFiniteMeasure μ] (hinv : μ.map (transport E) = μ) : ∀ᵐ x ∂μ, E x.val = x.val := by
  have hm : MeasurePreserving (transport E) μ μ := ⟨(transport E).continuous.measurable, hinv⟩
  filter_upwards [hm.conservative.ae_frequently_mem_of_mem_nhds] with x hx
  exact fixed_of_recurrent E hU x (mapClusterPt_iff_frequently.mpr hx)

/-- Literal topological support, simultaneously for any family of deterministic
generators. No countability is needed here because the assertion is on support. -/
theorem support_fixed {J : Type*} (E : J → V ≃ₗ[ℝ] V) (hU : ∀ j, IsNilpotent (delta (E j)))
    (μ : Measure (Fiber V)) [IsFiniteMeasure μ] (hinv : ∀ j, μ.map (transport (E j)) = μ) :
    ∀ x ∈ μ.support, ∀ j, E j x.val = x.val := by
  intro x hx j
  have hc := (E j).toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_subtype_val (p := (· ∈ closedBall (0 : V) 1)))
  exact Measure.support_subset_of_isClosed (isClosed_eq hc continuous_subtype_val)
    (ae_fixed (E j) (hU j) μ (hinv j)) hx

/-- Decoding does not lose the conclusion or introduce positive eigenvalues:
a supported point is a finite fixed vector or a unit **fixed vector**. -/
theorem support_finite_or_boundary_fixed {J : Type*} (E : J → V ≃ₗ[ℝ] V) (hU : ∀ j, IsNilpotent (delta (E j)))
    (μ : Measure (Fiber V)) [IsFiniteMeasure μ] (hinv : ∀ j, μ.map (transport (E j)) = μ)
    (x : Fiber V) (hx : x ∈ μ.support) :
    (∃ v : V, x = finite v ∧ ∀ j, E j v = v) ∨ (∃ e : Direction V, x = boundary e ∧ ∀ j, E j e.val = e.val) := by
  have hf := support_fixed E hU μ hinv x hx
  rcases finite_or_boundary x with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · refine .inl ⟨v, rfl, fun j => ?_⟩
    calc E j v = E j (unscale (finite v)) := by rw [unscale_finite]
      _ = unscale (finite v) := by rw [unscale, map_smul, hf]
      _ = v := unscale_finite v
  · exact .inr ⟨e, rfl, hf⟩

end
end E101.Radial
