import Submission.Books
import Submission.AntiConcentration

/-!
# Rules for cheap observations

Cheap observations pull back along measure-preserving maps and are closed under
quotients. Thus the coefficients giving cheap observations form an additive
subgroup. Vanishing Fourier coefficients, on the other hand, force a positive
asymptotic cost on any set of positive measure.
-/

open MeasureTheory Set Filter
open scoped ComplexConjugate
noncomputable section
namespace HN.Harm

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} {E : Set Ω} {D : Set Λ} {f g : Ω → X}

lemma Cheap.pull [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : Λ → X} {h : Ω → Λ}
    (hp : Cheap ν D p) (hd : MeasurableSet D) (hh : MeasurePreserving h μ ν)
    (hs : E ⊆ h ⁻¹' D) : Cheap μ E (fun x => p (h x)) := by
  intro δ hδ a ha
  filter_upwards [hp δ hδ a ha] with N hN
  obtain ⟨B, hB, hprice⟩ := hN
  refine ⟨B.pull h hh.measurable, ?_, ?_⟩
  · exact fun x hx y hy ht => hB (h x) (hs hx) (h y) (hs hy) ht
  · rw [← hh.map_eq, setIntegral_map hd B.measurable_price.aestronglyMeasurable
      hh.measurable.aemeasurable] at hprice
    refine le_trans ?_ hprice
    exact integral_mono_measure (Measure.restrict_mono hs le_rfl)
      (Eventually.of_forall fun x => B.price_nonneg (h x)) ((B.pull h hh.measurable).integrable _)

private lemma dist_ev_div_le (z : A) (χ ψ χ' ψ' : X) :
    dist (ev z (χ / ψ)) (ev z (χ' / ψ')) ≤
      dist (ev z χ) (ev z χ') + dist (ev z ψ) (ev z ψ') := by
  rw [ev_div, ev_div]
  refine (dist_triangle _ (ev z χ' * conj (ev z ψ)) _).trans ?_
  simp only [dist_eq_norm_sub, ← sub_mul, ← mul_sub, norm_mul, ← map_sub,
    Complex.norm_conj, ev_norm, mul_one, one_mul, le_refl]

lemma Cheap.div [IsFiniteMeasure μ] (hf : Cheap μ E f) (hg : Cheap μ E g) :
    Cheap μ E (fun x => f x / g x) := by
  intro δ hδ a ha
  filter_upwards [hf _ (half_pos hδ) _ (half_pos ha), hg _ (half_pos hδ) _ (half_pos ha)]
    with N hN hN'
  obtain ⟨B, hB, hp⟩ := hN
  obtain ⟨C, hC, hq⟩ := hN'
  refine ⟨B.pair C, ?_, ?_⟩
  · intro x hx y hy ht j hj
    obtain ⟨htB, htC⟩ := Book.pair_tag.mp ht
    refine (dist_ev_div_le _ _ _ _ _).trans ?_
    exact (add_le_add (hB x hx y hy htB j hj) (hC x hx y hy htC j hj)).trans_eq (add_halves δ)
  · simp_rw [Book.pair_price]
    rw [integral_add (B.integrable _) (C.integrable _)]
    exact (add_le_add hp hq).trans_eq (by rw [← add_mul, add_halves])

private lemma cheap_act_zero : Cheap μ E (fun x => act 0 (f x)) := by
  intro δ hδ a ha
  refine Eventually.of_forall fun N => ⟨Book.flat (fun _ : Ω => ()) (by simp), ?_, ?_⟩
  · intro x _ y _ _ j _
    simpa using hδ.le
  · simpa [Book.price, Book.flat] using mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) N)

lemma Cheap.linear [IsFiniteMeasure μ] {n : ℕ} {u : Fin n → A} {b : Fin n → ℤ} {m : A}
    (hm : (∑ i, b i • u i) = m) (hu : ∀ i, Cheap μ E (fun x => act (u i) (f x))) :
    Cheap μ E (fun x => act m (f x)) := by
  let S := {v : A | Cheap μ E (fun x => act v (f x))}
  have hsub : ∀ v ∈ S, ∀ w ∈ S, v + -w ∈ S := by
    intro v hv w hw
    have hact (χ : X) : act (v - w) χ = act v χ / act w χ := by
      apply AddChar.ext
      intro z
      simp only [act_apply, sub_mul, AddChar.map_sub_eq_div, AddChar.div_apply']
    change Cheap μ E (fun x => act (v + -w) (f x))
    simp_rw [← sub_eq_add_neg, hact]
    exact Cheap.div hv hw
  let H := AddSubgroup.ofSub S ⟨0, cheap_act_zero⟩ hsub
  rw [← hm]
  change (∑ i, b i • u i) ∈ H
  exact H.sum_mem fun i _ => H.zsmul_mem (hu i) (b i)

/-- On a single tag fiber, the saving over `N * log (3/2)` integrated over the
fiber is at most its Kraft weight. Sum over the fibers to bound the total saving. -/
private lemma Book.Shadows.price_bound [IsProbabilityMeasure μ] {B : Book Ω} {N : ℕ}
    (hs : B.Shadows E f N (1 / 2)) (he : MeasurableSet E) (hf : Measurable f)
    (h0 : ∀ z : A, z ≠ 0 → (∫ w, ev z (f w) ∂μ) = 0) :
    μ.real E * (N * Real.log (3 / 2)) - (∫ x in E, B.price x ∂μ) ≤ 1 := by
  let F (t : B.Tag) := E ∩ {x | B.tag x = t}
  have hF (t : B.Tag) : MeasurableSet (F t) := he.inter (B.meas t)
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro t s hts
    exact disjoint_left.mpr fun _ ht hs => hts (ht.2.symm.trans hs.2)
  have hU : (⋃ t, F t) = E := by ext x; simp [F]
  have hrare (t : B.Tag) : μ.real (F t) ≤ (2 / 3 : ℝ) ^ N := by
    apply rare_ball μ f hf h0 1 one_ne_zero N (F t) (hF t)
    intro x hx y hy j hj
    simpa only [one_mul] using hs x hx.1 y hy.1 (hx.2.trans hy.2.symm) j hj
  let r := (N : ℝ) * Real.log (3 / 2)
  have hi : Integrable (fun x => r - B.price x) μ := (integrable_const r).sub (B.integrable μ)
  calc
    _ = ∫ x in E, r - B.price x ∂μ := by
      rw [integral_sub (integrable_const r) (B.integrable _), setIntegral_const, smul_eq_mul]
    _ = ∑ t, ∫ x in F t, r - B.price x ∂μ := by
      rw [← hU, integral_iUnion_fintype hF hdisj (fun _ => hi.integrableOn)]
    _ ≤ ∑ t, Real.exp (-B.cost t) := by
      refine Finset.sum_le_sum fun t _ => ?_
      calc
        _ = μ.real (F t) * (r - B.cost t) := by
          rw [← smul_eq_mul, ← setIntegral_const]
          refine setIntegral_congr_fun (hF t) fun x hx => ?_
          rw [Book.price, show B.tag x = t from hx.2]
        _ ≤ μ.real (F t) * Real.exp (r - B.cost t) :=
          mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
            (Real.add_one_le_exp _)) measureReal_nonneg
        _ ≤ (2 / 3 : ℝ) ^ N * Real.exp (r - B.cost t) :=
          mul_le_mul_of_nonneg_right (hrare t) (Real.exp_pos _).le
        _ = Real.exp (-B.cost t) := by
          unfold r
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num),
            ← mul_assoc, ← mul_pow]
          norm_num
    _ ≤ 1 := B.kraft

theorem Cheap.null [IsProbabilityMeasure μ] (hc : Cheap μ E f) (he : MeasurableSet E)
    (hf : Measurable f) (h0 : ∀ z : A, z ≠ 0 → (∫ w, ev z (f w) ∂μ) = 0) : μ E = 0 := by
  by_contra h
  have hE : 0 < μ.real E := ENNReal.toReal_pos h (measure_ne_top μ E)
  let a := μ.real E * Real.log (3 / 2) / 2
  have ha : 0 < a := half_pos (mul_pos hE (Real.log_pos (by norm_num)))
  have hlarge : ∀ᶠ N : ℕ in atTop, 1 < a * N :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually (eventually_gt_atTop 1)
  obtain ⟨N, ⟨B, hB, hp⟩, hN⟩ := ((hc (1 / 2) (by norm_num) a ha).and hlarge).exists
  have hbound := hB.price_bound he hf h0
  unfold a at hp hN
  linarith only [hp, hN, hbound]

end HN.Harm
