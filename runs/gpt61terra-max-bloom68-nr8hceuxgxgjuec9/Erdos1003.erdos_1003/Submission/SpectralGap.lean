import Submission.SpectralCompact
import Submission.SpectralFactorization
import Submission.SpectralObstruction

/-!
# Uniform spectral separation for bounded non-Fermat supports

A positive even integer and an odd integer whose non-Fermat prime supports have
fixed cardinality bounds have normalized totients separated by a positive
constant. No coprimality, adjacency, or bound on the number of Fermat prime
factors is assumed.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter

/-- The uniform normalized-totient gap, with independent bounds on the
non-Fermat support of the even and odd inputs. -/
theorem nonFermat_uniform_gap_real (K L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e o : ℕ, 0 < e → Even e → Odd o →
      (nonFermatSupport e).card ≤ K → (nonFermatSupport o).card ≤ L →
      δ ≤ |(normalizedTotient e : ℝ) - (normalizedTotient o : ℝ)| := by
  classical
  by_contra hgap
  have hex (k : ℕ) : ∃ e o : ℕ, 0 < e ∧ Even e ∧ Odd o ∧
      (nonFermatSupport e).card ≤ K ∧ (nonFermatSupport o).card ≤ L ∧
      |(normalizedTotient e : ℝ) - (normalizedTotient o : ℝ)| <
        1 / ((k+1 : ℕ) : ℝ) := by
    have hδ : (0:ℝ) < 1 / ((k+1 : ℕ) : ℝ) := by positivity
    by_contra hn
    apply hgap
    refine ⟨1 / ((k+1 : ℕ) : ℝ), hδ, ?_⟩
    intro e o hepos he ho hecard hocard
    by_contra hh
    exact hn ⟨e, o, hepos, he, ho, hecard, hocard, lt_of_not_ge hh⟩
  choose E O hEpos hEeven hOodd hK hL hclose using hex
  let Z : ℕ → ((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → Bool) × (ℕ → Bool)) :=
    fun k => ((nonFermatSelector (E k), nonFermatSelector (O k)),
      (fermatSelector (E k), fermatSelector (O k)))
  obtain ⟨z, sub, hsubmono, hsubconv⟩ := CompactSpace.tendsto_subseq Z
  have hN : Tendsto (fun k => (Z (sub k)).1) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hsubconv
  have hF : Tendsto (fun k => (Z (sub k)).2) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp hsubconv
  have hNE : Tendsto (fun k => (Z (sub k)).1.1) atTop (𝓝 z.1.1) :=
    (continuous_fst.tendsto z.1).comp hN
  have hNO : Tendsto (fun k => (Z (sub k)).1.2) atTop (𝓝 z.1.2) :=
    (continuous_snd.tendsto z.1).comp hN
  have hFE : Tendsto (fun k => (Z (sub k)).2.1) atTop (𝓝 z.2.1) :=
    (continuous_fst.tendsto z.2).comp hF
  have hFO : Tendsto (fun k => (Z (sub k)).2.2) atTop (𝓝 z.2.2) :=
    (continuous_snd.tendsto z.2).comp hF
  have hNEconv : ∀ p, ∀ᶠ k in atTop,
      p ∈ nonFermatSupport (E (sub k)) ↔ z.1.1 p = true := by
    intro p
    have hc : Tendsto (fun k => nonFermatSelector (E (sub k)) p) atTop (𝓝 (z.1.1 p)) :=
      by simpa [Z] using (tendsto_pi_nhds.mp hNE) p
    have hev := eventually_bool_eq_of_tendsto hc
    filter_upwards [hev] with k hk
    have he := congrArg (fun b : Bool => b = true) hk
    exact Iff.of_eq (by simpa only [nonFermatSelector, decide_eq_true_eq] using he)
  have hNOconv : ∀ p, ∀ᶠ k in atTop,
      p ∈ nonFermatSupport (O (sub k)) ↔ z.1.2 p = true := by
    intro p
    have hc : Tendsto (fun k => nonFermatSelector (O (sub k)) p) atTop (𝓝 (z.1.2 p)) :=
      by simpa [Z] using (tendsto_pi_nhds.mp hNO) p
    have hev := eventually_bool_eq_of_tendsto hc
    filter_upwards [hev] with k hk
    have he := congrArg (fun b : Bool => b = true) hk
    exact Iff.of_eq (by simpa only [nonFermatSelector, decide_eq_true_eq] using he)
  have hFEconv : ∀ j, ∀ᶠ k in atTop, fermatSelector (E (sub k)) j = z.2.1 j := by
    intro j
    apply eventually_bool_eq_of_tendsto
    simpa [Z] using (tendsto_pi_nhds.mp hFE) j
  have hFOconv : ∀ j, ∀ᶠ k in atTop, fermatSelector (O (sub k)) j = z.2.2 j := by
    intro j
    apply eventually_bool_eq_of_tendsto
    simpa [Z] using (tendsto_pi_nhds.mp hFO) j
  obtain ⟨TE, hTEmem, hTEcard, hTEprime, hTEtendsto⟩ :=
    bounded_prime_products_tendsto (fun k => nonFermatSupport (E (sub k))) z.1.1 K
      (fun k => hK (sub k)) (fun k p hp => nonFermatSupport_odd_prime hp) hNEconv
  obtain ⟨TO, hTOmem, hTOcard, hTOprime, hTOtendsto⟩ :=
    bounded_prime_products_tendsto (fun k => nonFermatSupport (O (sub k))) z.1.2 L
      (fun k => hL (sub k)) (fun k p hp => nonFermatSupport_odd_prime hp) hNOconv
  have hFElim : Tendsto (fun k => fermatLimit (fermatSelector (E (sub k)))) atTop
      (𝓝 (fermatLimit z.2.1)) :=
    fermatLimit_tendsto_of_coordinatewise _ _ hFEconv
  have hFOlim : Tendsto (fun k => fermatLimit (fermatSelector (O (sub k)))) atTop
      (𝓝 (fermatLimit z.2.2)) :=
    fermatLimit_tendsto_of_coordinatewise _ _ hFOconv
  have hFEprime : ∀ j, z.2.1 j = true → Nat.Prime (Nat.fermatNumber j) := by
    intro j hj
    obtain ⟨k, hk⟩ := (hFEconv j).exists
    exact fermatSelector_prime (hk.trans hj)
  have hFOprime : ∀ j, z.2.2 j = true → Nat.Prime (Nat.fermatNumber j) := by
    intro j hj
    obtain ⟨k, hk⟩ := (hFOconv j).exists
    exact fermatSelector_prime (hk.trans hj)
  have hElim : Tendsto (fun k => (normalizedTotient (E (sub k)) : ℝ)) atTop
      (𝓝 ((1/2 : ℝ) * primeEulerProd TE * fermatLimit z.2.1)) := by
    have hc : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop (𝓝 (1/2 : ℝ)) := tendsto_const_nhds
    have ht := (hc.mul hTEtendsto).mul hFElim
    apply Filter.Tendsto.congr' _ ht
    apply Eventually.of_forall
    intro k
    have hf := normalizedTotient_spectral_factorization (hEpos (sub k))
    rw [if_pos (hEeven (sub k)).two_dvd] at hf
    exact hf.symm
  have hOlim : Tendsto (fun k => (normalizedTotient (O (sub k)) : ℝ)) atTop
      (𝓝 (primeEulerProd TO * fermatLimit z.2.2)) := by
    have ht := hTOtendsto.mul hFOlim
    apply Filter.Tendsto.congr' _ ht
    apply Eventually.of_forall
    intro k
    have hf := normalizedTotient_spectral_factorization (hOodd (sub k)).pos
    rw [if_neg (hOodd (sub k)).not_two_dvd_nat] at hf
    simpa using hf.symm
  have hnat : Tendsto (fun k : ℕ => (((k+1 : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun k : ℕ => 1 / (((sub k+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hh := hnat.inv_tendsto_atTop.comp hsubmono.tendsto_atTop
    convert hh using 1 <;> funext k <;> simp [one_div]
  have habs : Tendsto (fun k => |(normalizedTotient (E (sub k)) : ℝ) -
      (normalizedTotient (O (sub k)) : ℝ)|) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => abs_nonneg _)
    · intro k
      exact (hclose (sub k)).le
    · exact hinv
  have hEqLimit : (1/2 : ℝ) * primeEulerProd TE * fermatLimit z.2.1 =
      primeEulerProd TO * fermatLimit z.2.2 := by
    have hh := (hElim.sub hOlim).abs
    have hzero := tendsto_nhds_unique hh habs
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  let q : ℚ := (1/2 : ℚ) * primeEulerProdQ TE / primeEulerProdQ TO
  have hTEpos : 0 < primeEulerProdQ TE := primeEulerProdQ_pos (fun p hp => (hTEprime p hp).1)
  have hTOpos : 0 < primeEulerProdQ TO := primeEulerProdQ_pos (fun p hp => (hTOprime p hp).1)
  have hqheight : ratHeight q = 1 := by
    dsimp [q]
    rw [ratHeight_div (mul_pos (by norm_num : 0 < (1/2:ℚ)) hTEpos) hTOpos,
      ratHeight_mul (by norm_num : 0 < (1/2:ℚ)) hTEpos,
      ratHeight_half, ratHeight_primeEulerProdQ hTEprime, ratHeight_primeEulerProdQ hTOprime]
    norm_num
  have hqrel : (q:ℝ) = fermatLimit z.2.2 / fermatLimit z.2.1 := by
    dsimp [q]
    push_cast
    rw [primeEulerProd_cast, primeEulerProd_cast]
    have hTOposR : 0 < primeEulerProd TO := primeEulerProd_pos (fun p hp => (hTOprime p hp).1)
    have hFEpos : 0 < fermatLimit z.2.1 := fermatLimit_pos _
    apply (eq_div_iff (ne_of_gt hFEpos)).mpr
    field_simp [ne_of_gt hTOposR]
    nlinarith [hEqLimit]
  exact (fermatPrime_ratio_height_ne_one hFOprime hFEprime hqrel) hqheight

end Erdos1003.Spectral
