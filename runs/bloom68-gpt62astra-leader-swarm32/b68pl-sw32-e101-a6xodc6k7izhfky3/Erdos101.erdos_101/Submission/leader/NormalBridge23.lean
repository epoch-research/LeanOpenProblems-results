import Submission.AdelicWeb23
import Submission.WeightedGaugeBridge30

/-! # Residue normals and valued-field hit masks

A single integral lift of a residue normal tests every nonzero ray. In the opposite
direction, take the primitive reduction of the field normal. On a support of nonzero
rays this identifies the two *families of sets*, not just their incidence counts.
-/

namespace Erdos101.NormalBridge23
open Matrix LocalGauge26 WeightedGaugeBridge30 SeedReduction20 FrequencyPrime23 Filter

variable {K Γ I L : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [Fintype I] [Nonempty I]

/-- The coordinate-witness and maximum-height versions of a strict valuation drop agree. -/
theorem hit_iff_redHyper (h x : I → K) : Hit v h x ↔ RedHyper v h x := by
  simpa only [RedHyper, ht, Finset.sup'_eq_sup] using (hit_iff (v := v) (h := h) (x := x))

/-- For a nonzero field normal, its primitive reduction tests all nonzero vectors. -/
theorem hit_iff_reduced {h x : I → K} (hh : h ≠ 0) (hx : x ≠ 0) :
    Hit v h x ↔ reduced v h ⬝ᵥ reduced v x = 0 :=
  (hit_iff_redHyper v h x).trans (redHyper_iff v hh hx)

private theorem residue_zero_iff_lt (a : v.integer) :
    IsLocalRing.residue v.integer a = 0 ↔ v (a : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]

/-- Lift a residue normal coordinatewise. Some lifted coordinate has valuation one,
so the lift already has height one without having to fix a pivot. -/
theorem exists_integral_lift (u : Normal (I := I) v) :
    ∃ a : I → v.integer, (∀ i, IsLocalRing.residue v.integer (a i) = u.val i) ∧
      ht v (fun i => (a i : K)) = 1 := by
  choose a ha using fun i => IsLocalRing.residue_surjective (u.val i)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp u.property
  have hj' : 1 ≤ v (a j : K) := le_of_not_gt fun hlt =>
    hj ((ha j).symm.trans ((residue_zero_iff_lt v (a j)).mpr hlt))
  exact ⟨a, ha, le_antisymm (ht_le v fun i => (a i).property)
    (hj'.trans (entry_le v (fun i => (a i : K)) j))⟩

/-- A height-one integral normal can be reduced as it stands. Only the tested vector
has to be divided by its chosen pivot; no compatibility of choices is assumed. -/
theorem hit_iff_integral (a : I → v.integer) (ha : ht v (fun i => (a i : K)) = 1)
    {x : I → K} (hx : x ≠ 0) :
    Hit v (fun i => (a i : K)) x ↔
      (fun i => IsLocalRing.residue v.integer (a i)) ⬝ᵥ reduced v x = 0 := by
  have hr : IsLocalRing.residue v.integer (a ⬝ᵥ primitive v x) =
      (fun i => IsLocalRing.residue v.integer (a i)) ⬝ᵥ reduced v x := by
    simp [reduced, dotProduct]
  have hd : ((a ⬝ᵥ primitive v x : v.integer) : K) =
      ((fun i => (a i : K)) ⬝ᵥ x) / x (pivot v x) := by
    change v.integer.subtype (∑ i, a i * primitive v x i) = _
    simp only [map_sum, map_mul, Subring.subtype_apply, primitive, dotProduct, Finset.sum_div,
      mul_div_assoc]
  rw [hit_iff_redHyper, RedHyper, ha, one_mul, ← hr, residue_zero_iff_lt, hd, v.map_div,
    pivot_val, div_lt_one₀ (ht_pos v hx)]

/-- One nonzero field normal realizes a given residue normal on *every* nonzero ray. -/
theorem exists_hit_normal (u : Normal (I := I) v) :
    ∃ h : I → K, h ≠ 0 ∧ ∀ x : I → K, x ≠ 0 → (Hit v h x ↔ u.val ⬝ᵥ reduced v x = 0) := by
  obtain ⟨a, ha, h1⟩ := exists_integral_lift v u
  refine ⟨fun i => (a i : K), ?_, fun x hx => ?_⟩
  · intro h0
    rw [h0, ht_zero] at h1
    exact zero_ne_one h1
  · simpa only [ha] using hit_iff_integral v a h1 hx

/-- The converse uses the chosen primitive reduction of the field normal itself. -/
theorem exists_residue_normal {h : I → K} (hh : h ≠ 0) :
    ∃ u : Normal (I := I) v, ∀ x : I → K, x ≠ 0 → (Hit v h x ↔ u.val ⬝ᵥ reduced v x = 0) :=
  ⟨⟨reduced v h, reduced_ne v hh⟩, fun _ hx => hit_iff_reduced v hh hx⟩

/-- The support-restricted mask indexed by a field normal. -/
def hitMask (P : L → I → K) (U : Set L) (h : {w : I → K // w ≠ 0}) : Set L :=
  {p | p ∈ U ∧ Hit v h.val (P p)}

private theorem hitMask_eq_mask (P : L → I → K) (U : Set L) (hP : ∀ p ∈ U, P p ≠ 0)
    (h : {w : I → K // w ≠ 0}) (u : Normal (I := I) v)
    (H : ∀ x : I → K, x ≠ 0 → (Hit v h.val x ↔ u.val ⬝ᵥ reduced v x = 0)) :
    hitMask v P U h = mask v P U u := by
  ext p
  exact and_congr_right fun hp => H _ (hP p hp)

/-- The two parametrizations give exactly the same subsets, including for proper supports. -/
theorem range_hitMask_eq (P : L → I → K) (U : Set L) (hP : ∀ p ∈ U, P p ≠ 0) :
    Set.range (hitMask v P U) = Set.range (mask v P U) := by
  ext M
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨u, hu⟩ := exists_residue_normal v h.property
    exact ⟨u, (hitMask_eq_mask v P U hP h u hu).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨h, hh, H⟩ := exists_hit_normal v u
    exact ⟨⟨h, hh⟩, hitMask_eq_mask v P U hP ⟨h, hh⟩ u H⟩

/-- Uniform tests depend on the range of the family, not on its indexing type. -/
theorem forall_iff_of_range_eq {α β Z : Type*} {M : α → Z} {N : β → Z}
    (hrange : Set.range M = Set.range N) (p : Z → Prop) :
    (∀ a, p (M a)) ↔ ∀ b, p (N b) := by
  calc
    (∀ a, p (M a)) ↔ ∀ z ∈ Set.range M, p z := Set.forall_mem_range.symm
    _ ↔ ∀ z ∈ Set.range N, p z := by rw [hrange]
    _ ↔ ∀ b, p (N b) := Set.forall_mem_range

/-- Reindex a uniform gap for an arbitrary window statistic, preserving the gap constant
and the starting radius. The indexing types need neither be finite nor countable. -/
theorem gap_iff_of_range_eq {α β Z : Type*} {M : α → Z} {N : β → Z}
    (hrange : Set.range M = Set.range N) (area total : ℕ → ℝ) (score : ℕ → Z → ℝ) :
    Gap area total (fun n a => score n (M a)) ↔ Gap area total (fun n b => score n (N b)) := by
  unfold Gap
  exact exists_congr fun c => and_congr_right fun _ => eventually_congr <|
    Eventually.of_forall fun n => forall_iff_of_range_eq hrange
      (fun z => 2 * score n z + c * area n ≤ total n)

/-- In particular, the valued-field and residue-normal gaps are interchangeable for any
set statistic on any nonzero support. -/
theorem gap_hitMask_iff (P : L → I → K) (U : Set L) (hP : ∀ p ∈ U, P p ≠ 0)
    (area total : ℕ → ℝ) (score : ℕ → Set L → ℝ) :
    Gap area total (fun n h => score n (hitMask v P U h)) ↔
      Gap area total (fun n u => score n (mask v P U u)) :=
  gap_iff_of_range_eq (range_hitMask_eq v P U hP) area total score

end Erdos101.NormalBridge23

namespace Erdos101.AdelicSeed20
open IsDedekindDomain NormalBridge23 WeightedGaugeBridge30

/-- In a chart on a proper subspace, nonvanishing is required only on that subspace.
The chart extends by zero outside it, where both masks exclude the label anyway. -/
theorem range_residueMask_eq {L K V D : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype D] [Nonempty D] (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] (q : L → V) {S : Submodule K V}
    (e : S ≃ₗ[K] (D → K)) (hq : ∀ l, q l ∈ S → q l ≠ 0) (v : HeightOneSpectrum R) :
    Set.range (residueMask R q e v) =
      Set.range (mask (v.valuation K) (chart q e) (q ⁻¹' (S : Set V))) := by
  apply range_hitMask_eq (v.valuation K) (chart q e) (q ⁻¹' (S : Set V))
  intro l hl
  change q l ∈ S at hl
  rw [chart, dif_pos hl, ne_eq, e.map_eq_zero_iff]
  exact fun h0 => hq l hl (congrArg Subtype.val h0)

end Erdos101.AdelicSeed20

namespace Erdos101.Seed.Ordinal.Web
open IsDedekindDomain Filter NormalBridge23 FrequencyPrime23 WeightedGaugeBridge30

variable {L E K V D : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (W : Web L E) (P : W.Params) (q : L → V)
variable [Fintype D] [Nonempty D] (R : Type*) [CommRing R] [IsDedekindDomain R]
variable [Algebra R K] [IsFractionRing R K]

/-- The cofinite adelic gap, directly for the residue-field normals in `mask`.
The mixed-event hypothesis uses the same genuine residue masks. The chart `e` may
already include the chosen frame; neither masks nor incidences are recentered. -/
theorem adelic_cofinite_residue_gap (T : W.Tails P.ε) (hp : PairLinear (fun l e => l ∈ W.rows e))
    (hmix : W.SubspaceMixedRare (K := K) P q) {S : Submodule K V}
    (hS : S ∈ HeavyFamily20.cores (W.subspaceDensity P q)) (e : S ≃ₗ[K] (D → K))
    (hq : ∀ l, q l ∈ S → q l ≠ 0)
    (hrare : ∀ θ > (0 : ℝ), ∃ X : ℝ, ∀ᶠ v : HeightOneSpectrum R in cofinite, ∀ r ≥ X,
      ∀ u : Normal (I := D) (v.valuation K),
        ((mixed W.rows (W.inside r)
          (mask (v.valuation K) (AdelicSeed20.chart q e) (q ⁻¹' (S : Set V)) u)).card : ℝ) ≤ θ*r^2) :
    ∀ᶠ v : HeightOneSpectrum R in cofinite,
      Gap (fun n => (n : ℝ)^2) (fun n => incs W.rows (W.inside n) (q ⁻¹' (S : Set V)))
        (fun n u => incs W.rows (W.inside n)
          (mask (v.valuation K) (AdelicSeed20.chart q e) (q ⁻¹' (S : Set V)) u)) := by
  have H := AdelicSeed20.range_residueMask_eq R q e hq
  have hgap := W.adelic_cofinite_gap P q R T hp hmix hS e (by
    intro θ hθ
    obtain ⟨X, hX⟩ := hrare θ hθ
    refine ⟨X, ?_⟩
    filter_upwards [hX] with v hv r hr
    exact (forall_iff_of_range_eq (H v)
      (fun M => ((mixed W.rows (W.inside r) M).card : ℝ) ≤ θ*r^2)).mpr (hv r hr))
  filter_upwards [hgap] with v hv
  exact (gap_iff_of_range_eq (H v) _ _ (fun n M => (incs W.rows (W.inside n) M : ℝ))).mp hv

end Erdos101.Seed.Ordinal.Web
