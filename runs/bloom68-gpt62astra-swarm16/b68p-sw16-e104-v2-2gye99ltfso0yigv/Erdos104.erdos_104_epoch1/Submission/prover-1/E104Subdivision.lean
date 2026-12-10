import Submission.E104Chain
import Mathlib.Analysis.Normed.Module.Convex

/-! E104Subdivision. -/

noncomputable section

open scoped BigOperators
attribute [local instance low] Classical.propDecidable
open E104Chain

namespace E104Subdivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def barycenter (s : Finset E) : E := (s.card : ℝ)⁻¹ • ∑ v ∈ s, v

theorem barycenter_neg (s : Finset E) :
    barycenter (s.image (fun x : E ↦ -x)) = -barycenter s := by
  rw [barycenter, Finset.card_image_of_injective _ neg_injective,
    Finset.sum_image neg_injective.injOn, Finset.sum_neg_distrib, smul_neg, barycenter]

def sdSimplex (s : Finset E) : Ch E :=
  if s.Nonempty then cone (barycenter s) (∑ v : s, sdSimplex (s.erase v.val)) else gen ∅
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem v.property

@[simp] theorem sdSimplex_empty : sdSimplex (∅ : Finset E) = gen ∅ := by
  rw [sdSimplex]; simp

theorem sdSimplex_nonempty {s : Finset E} (hs : s.Nonempty) :
    sdSimplex s = cone (barycenter s) (∑ v ∈ s, sdSimplex (s.erase v)) := by
  rw [sdSimplex, if_pos hs, Finset.sum_coe_sort s (fun v ↦ sdSimplex (s.erase v))]

def sd : Ch E →ₗ[ZMod 2] Ch E := lift sdSimplex

@[simp] theorem sd_gen (s : Finset E) : sd (gen s) = sdSimplex s := lift_gen _ _

@[simp] theorem sd_gen_empty : sd (gen (∅ : Finset E)) = gen ∅ := by simp

theorem sd_gen_nonempty {s : Finset E} (hs : s.Nonempty) :
    sd (gen s) = cone (barycenter s) (sd (d (gen s))) := by
  simp only [sd_gen, sdSimplex_nonempty hs, d_gen, map_sum]

theorem d_sd (c : Ch E) : d (sd c) = sd (d c) := by
  suffices H : (d (V := E)).comp sd = sd.comp d by exact LinearMap.congr_fun H c
  apply chain_ext
  intro s
  change d (sd (gen s)) = sd (d (gen s))
  induction s using Finset.strongInductionOn with | _ s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcycle : d (sd (d (gen s))) = 0 := by
      calc
        d (sd (d (gen s))) = sd (d (d (gen s))) := by
          rw [d_gen s]; simp only [map_sum]
          exact Finset.sum_congr rfl fun v hv ↦ ih _ (Finset.erase_ssubset hv)
        _ = 0 := by simp
    rw [sd_gen_nonempty hs, d_cone_eq, hcycle, map_zero, add_zero]

theorem push_neg_sd (c : Ch E) :
    push (fun x : E ↦ -x) (sd c) = sd (push (fun x : E ↦ -x) c) := by
  let f := fun x : E ↦ -x
  suffices H : (push f).comp sd = sd.comp (push f) by exact LinearMap.congr_fun H c
  apply chain_ext
  intro s
  change push f (sd (gen s)) = sd (push f (gen s))
  induction s using Finset.strongInductionOn with | _ s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · calc
      push f (sd (gen s)) = cone (f (barycenter s)) (push f (sd (d (gen s)))) := by
        rw [sd_gen_nonempty hs, push_cone]
      _ = cone (f (barycenter s)) (sd (push f (d (gen s)))) := by
        apply congrArg (cone (f (barycenter s)))
        rw [d_gen s]; simp only [map_sum]
        exact Finset.sum_congr rfl fun v hv ↦ ih _ (Finset.erase_ssubset hv)
      _ = sd (push f (gen s)) := by
        rw [push_d, push_gen, if_pos neg_injective.injOn, sd_gen_nonempty (hs.image f),
          barycenter_neg]

def sdIter : ℕ → Ch E →ₗ[ZMod 2] Ch E
  | 0 => LinearMap.id
  | k + 1 => sd.comp (sdIter k)

@[simp] theorem sdIter_zero (c : Ch E) : sdIter 0 c = c := rfl

@[simp] theorem sdIter_succ (k : ℕ) (c : Ch E) : sdIter (k + 1) c = sd (sdIter k c) := rfl

@[simp] theorem sdIter_gen_empty (k : ℕ) : sdIter k (gen (∅ : Finset E)) = gen ∅ := by
  induction k with | zero => rfl | succ k ih => simp [ih]

theorem d_sdIter (k : ℕ) (c : Ch E) : d (sdIter k c) = sdIter k (d c) := by
  induction k with | zero => rfl | succ k ih => rw [sdIter_succ, d_sd, ih, sdIter_succ]

theorem push_neg_sdIter (k : ℕ) (c : Ch E) :
    push (fun x : E ↦ -x) (sdIter k c) = sdIter k (push (fun x : E ↦ -x) c) := by
  induction k with | zero => rfl | succ k ih => rw [sdIter_succ, push_neg_sd, ih, sdIter_succ]

theorem barycenter_mem_convexHull {s : Finset E} (hs : s.Nonempty) :
    barycenter s ∈ convexHull ℝ (s : Set E) := by
  have h := s.centerMass_id_mem_convexHull (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (by simpa using (show (0 : ℝ) < s.card by exact_mod_cast hs.card_pos))
  simpa [barycenter, Finset.centerMass] using h

theorem dist_vertex_barycenter_le {s : Finset E} {v : E} (hv : v ∈ s) {m : ℕ}
    (hm : s.card ≤ m + 1) :
    dist v (barycenter s) ≤ (m : ℝ) / (m + 1) * Metric.diam (s : Set E) := by
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨v, hv⟩
  have hdiff : barycenter s - v = (s.card : ℝ)⁻¹ • ∑ x ∈ s.erase v, (x - v) := by
    have hz : ∑ x ∈ s.erase v, (x - v) = ∑ x ∈ s, (x - v) := by
      simpa using s.sum_erase_add (fun x ↦ x - v) hv
    rw [hz, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, inv_smul_smul₀ hpos.ne']
    rfl
  have herase : ((s.erase v).card : ℝ) + 1 = s.card := by
    exact_mod_cast Finset.card_erase_add_one hv
  have hsmall : (s.erase v).card ≤ m := by have := Finset.card_erase_add_one hv; omega
  have hratio : (s.card : ℝ)⁻¹ * (s.erase v).card ≤ (m : ℝ) / (m + 1) := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ hpos (by positivity), ← herase]
    have hm' : ((s.erase v).card : ℝ) ≤ m := by exact_mod_cast hsmall
    linarith
  calc
    dist v (barycenter s) = ‖barycenter s - v‖ := (dist_comm ..).trans (dist_eq_norm ..)
    _ = (s.card : ℝ)⁻¹ * ‖∑ x ∈ s.erase v, (x - v)‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    _ ≤ (s.card : ℝ)⁻¹ * (∑ x ∈ s.erase v, ‖x - v‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ (s.card : ℝ)⁻¹ * (∑ _x ∈ s.erase v, Metric.diam (s : Set E)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
      exact Finset.sum_le_sum fun x hx ↦ (dist_eq_norm x v) ▸
        Metric.dist_le_diam_of_mem s.finite_toSet.isBounded (Finset.mem_of_mem_erase hx) hv
    _ = ((s.card : ℝ)⁻¹ * (s.erase v).card) * Metric.diam (s : Set E) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio Metric.diam_nonneg

theorem dist_barycenter_le {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    {m : ℕ} (hm : s.card ≤ m + 1) :
    dist x (barycenter s) ≤ (m : ℝ) / (m + 1) * Metric.diam (s : Set E) := by
  obtain ⟨v, hv, hle⟩ := convexHull_exists_dist_ge hx (barycenter s)
  exact hle.trans (dist_vertex_barycenter_le hv hm)

theorem mem_support_sd_gen_nonempty {s t : Finset E} (hs : s.Nonempty)
    (ht : t ∈ (sd (gen s)).support) :
    ∃ v ∈ s, ∃ u ∈ (sd (gen (s.erase v))).support,
      barycenter s ∉ u ∧ insert (barycenter s) u = t := by
  rw [sd_gen_nonempty hs] at ht
  obtain ⟨u, hu, hnot, rfl⟩ := mem_support_cone ht
  rw [d_gen s, map_sum] at hu
  obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
  exact ⟨v, hv, u, hu, hnot, rfl⟩

theorem sd_gen_support {s t : Finset E} (ht : t ∈ (sd (gen s)).support) :
    t.card = s.card ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) ∧
      ∀ m : ℕ, s.card ≤ m + 1 →
        Metric.diam (t : Set E) ≤ (m : ℝ) / (m + 1) * Metric.diam (s : Set E) := by
  induction s using Finset.strongInductionOn generalizing t with | _ s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain rfl : t = ∅ := by simpa only [sd_gen_empty, support_gen, Finset.mem_singleton] using ht
    simp
  · obtain ⟨v, hv, u, hu, hnot, rfl⟩ := mem_support_sd_gen_nonempty hs ht
    obtain ⟨hcard, hhull, hmesh⟩ := ih (s.erase v) (Finset.erase_ssubset hv) hu
    have hsub : (↑(s.erase v) : Set E) ⊆ (s : Set E) := Finset.erase_subset v s
    have hverts {x : E} (hx : x ∈ u) : x ∈ convexHull ℝ (s : Set E) :=
      convexHull_mono hsub (hhull (subset_convexHull ℝ (u : Set E) hx))
    refine ⟨by rw [Finset.card_insert_of_notMem hnot, hcard, Finset.card_erase_add_one hv], ?_, ?_⟩
    · apply convexHull_min _ (convex_convexHull ..)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact barycenter_mem_convexHull hs
      · exact hverts hx
    · intro m hm
      have hnonneg : 0 ≤ (m : ℝ) / (m + 1) := by positivity
      have hb := (hmesh m ((Finset.card_le_card (Finset.erase_subset v s)).trans hm)).trans
        (mul_le_mul_of_nonneg_left (Metric.diam_mono hsub s.finite_toSet.isBounded) hnonneg)
      apply Metric.diam_le_of_forall_dist_le (mul_nonneg hnonneg Metric.diam_nonneg)
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · simpa only [dist_self] using mul_nonneg hnonneg (Metric.diam_nonneg (s := (s : Set E)))
      · rw [dist_comm]; exact dist_barycenter_le (hverts hy) hm
      · exact dist_barycenter_le (hverts hx) hm
      · exact (Metric.dist_le_diam_of_mem u.finite_toSet.isBounded hx hy).trans hb

theorem sd_support {c : Ch E} {t : Finset E} (ht : t ∈ (sd c).support) :
    ∃ s ∈ c.support, t.card = s.card ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) ∧
      ∀ m : ℕ, s.card ≤ m + 1 →
        Metric.diam (t : Set E) ≤ (m : ℝ) / (m + 1) * Metric.diam (s : Set E) := by
  obtain ⟨s, hs, hts⟩ := mem_support_map sd ht
  exact ⟨s, hs, sd_gen_support hts⟩

theorem sdIter_support {k : ℕ} {c : Ch E} {t : Finset E} (ht : t ∈ (sdIter k c).support) :
    ∃ s ∈ c.support, t.card = s.card ∧ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) ∧
      ∀ m : ℕ, s.card ≤ m + 1 →
        Metric.diam (t : Set E) ≤ ((m : ℝ) / (m + 1)) ^ k * Metric.diam (s : Set E) := by
  induction k generalizing t with
  | zero => exact ⟨t, ht, rfl, Set.Subset.rfl, fun m _ ↦ by simp⟩
  | succ k ih =>
    rw [sdIter_succ] at ht
    obtain ⟨u, hu, htu, htu', hmesh⟩ := sd_support ht
    obtain ⟨s, hs, hus, hus', hmesh'⟩ := ih hu
    refine ⟨s, hs, htu.trans hus, htu'.trans hus', ?_⟩
    intro m hm
    calc
      _ ≤ (m : ℝ) / (m + 1) * Metric.diam (u : Set E) := hmesh m (hus.trans_le hm)
      _ ≤ (m : ℝ) / (m + 1) * (((m : ℝ) / (m + 1)) ^ k * Metric.diam (s : Set E)) :=
        mul_le_mul_of_nonneg_left (hmesh' m hm) (by positivity)
      _ = _ := by rw [pow_succ', mul_assoc]

@[simp] theorem sdIter_empty_coeff (k : ℕ) (c : Ch E) : sdIter k c ∅ = c ∅ := by
  suffices h : (Finsupp.lapply (∅ : Finset E)).comp (sdIter k) = Finsupp.lapply (∅ : Finset E) by
    exact LinearMap.congr_fun h c
  apply chain_ext
  intro s
  change sdIter k (gen s) ∅ = gen s ∅
  by_cases hs : s = ∅
  · simp [hs]
  · rw [show gen s ∅ = 0 from Finsupp.single_eq_of_ne (Ne.symm hs)]
    apply Finsupp.notMem_support_iff.mp
    intro ht
    obtain ⟨u, hu, hcard, _⟩ := sdIter_support ht
    have hus : u = s := by simpa using hu
    subst u
    exact hs (Finset.card_eq_zero.mp hcard.symm)

theorem sdIter_subordinate {ι : Type*} {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i))
    {c : Ch E} (hc : ∀ s ∈ c.support, ∃ i, (s : Set E) ⊆ C i) (k : ℕ) :
    ∀ t ∈ (sdIter k c).support, ∃ i, (t : Set E) ⊆ C i := by
  intro t ht
  obtain ⟨s, hs, _, hhull, _⟩ := sdIter_support ht
  obtain ⟨i, hi⟩ := hc s hs
  exact ⟨i, (subset_convexHull ℝ _).trans (hhull.trans (convexHull_min hi (hC i)))⟩

theorem exists_fine_sdIter (m : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ c : Ch E,
      (∀ s ∈ c.support, s.card ≤ m + 1 ∧ Metric.diam (s : Set E) ≤ D) →
      ∀ t ∈ (sdIter k c).support, Metric.diam (t : Set E) < ε := by
  let q : ℝ := (m : ℝ) / (m + 1)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const D
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (by simpa using hε : 0 * D < ε)).exists
  refine ⟨k, ?_⟩
  intro c hc t ht
  obtain ⟨s, hs, _, _, hmesh⟩ := sdIter_support ht
  obtain ⟨hcard, hD⟩ := hc s hs
  exact (hmesh m hcard).trans_lt ((mul_le_mul_of_nonneg_left hD (pow_nonneg hq₀ k)).trans_lt hk)

end E104Subdivision
