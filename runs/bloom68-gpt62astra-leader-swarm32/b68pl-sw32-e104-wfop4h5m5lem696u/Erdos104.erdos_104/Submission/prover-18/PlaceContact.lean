import Submission.PlaceEuler

/-! # Ramified contact witnesses in an ordinary parameter

This supplies the direct link from a valuative slope witness of the form
`v (S − λ * δ(f)/f) < 1` to an ordinary limit, including when the difference
vanishes identically. Here `λ = π/δπ` and `π` is a parameter of the base place.
-/
noncomputable section
open Filter Polynomial TauCeti
open scoped Topology IntermediateField
namespace Erdos104.PlaceSplit
open PlaceShift

lemma logarithmic_limit (f : ℂ → ℂ) (hf : MeromorphicAt f 0) (n : ℤ)
    (ho : meromorphicOrderAt f 0 = n) :
    Tendsto (fun t => t * deriv f t / f t) (𝓝[≠] 0) (𝓝 (n : ℂ)) := by
  obtain ⟨g,hg,hg0,hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
  have he : f =ᶠ[𝓝[≠] 0] (fun t => t ^ n) * g := by
    filter_upwards [hfg] with t ht; simpa [Pi.mul_apply,smul_eq_mul] using ht
  have hlim : Tendsto (fun t : ℂ => (n : ℂ) + t*(deriv g t / g t)) (𝓝[≠] 0) (𝓝 (n:ℂ)) := by
    have : ContinuousAt (fun t : ℂ => (n : ℂ) + t*(deriv g t / g t)) 0 :=
      continuousAt_const.add (continuousAt_id.mul (hg.deriv.continuousAt.div hg.continuousAt hg0))
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  apply hlim.congr'; filter_upwards [he,he.nhdsNE_deriv,self_mem_nhdsWithin,
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with t ht hd ht0 ht1 ht2
  change t ≠ 0 at ht0
  have hD := ((hasDerivAt_zpow n t (Or.inl ht0)).mul ht2.differentiableAt.hasDerivAt).deriv
  rw [hd,hD,ht]; change _ = t*(_ * t^(n-1)*g t + t^n*deriv g t)/(t^n * g t)
  rw [zpow_sub₀ ht0, zpow_one]; have hp := zpow_ne_zero n ht0; field_simp

variable {F : Type*} [Field F] [Algebra ℂ F] {w : Place ℂ F} (m : Model w)

lemma Model.rep_sub (x y : F) : m.rep (x-y) =ᶠ[𝓝[≠] 0] m.rep x - m.rep y :=
  Germ.coe_eq.mp ((m.rel _).symm.trans (by rw [map_sub,m.rel,m.rel]; rfl))

lemma Model.rep_mul (x y : F) : m.rep (x*y) =ᶠ[𝓝[≠] 0] m.rep x * m.rep y :=
  Germ.coe_eq.mp ((m.rel _).symm.trans (by rw [map_mul,m.rel,m.rel]; rfl))

lemma Model.rep_ne_zero {y : F} (hy : y ≠ 0) : ∀ᶠ t in 𝓝[≠] (0:ℂ), m.rep y t ≠ 0 := by
  rcases (m.mero y).eventually_eq_zero_or_eventually_ne_zero with h|h
  · have ht := meromorphicOrderAt_eq_top_iff.mpr h; simp [m.ord hy] at ht
  · exact h

lemma Model.rep_div (x : F) {y : F} (hy : y ≠ 0) : m.rep (x/y) =ᶠ[𝓝[≠] 0] m.rep x / m.rep y := by
  filter_upwards [m.rep_mul (x/y) y,m.rep_ne_zero hy] with t ht h0
  simp only [div_mul_cancel₀ x hy,Pi.mul_apply] at ht
  exact eq_div_of_mul_eq h0 ht.symm

variable {K : Type*} [Field K] [Algebra ℂ K] [Algebra K F] [IsScalarTower ℂ K F]

theorem Model.slope_limit (v : Place ℂ K) (e : ℕ) (he : 0 < e)
    (hw : ∀ x : K, w.ord (algebraMap K F x) = (e:ℤ) * v.ord x)
    (π : K) [FiniteDimensional ℂ⟮π⟯ K] (hp : m.rep (algebraMap K F π) =ᶠ[𝓝[≠] 0] (fun t => t^e))
    (D : Derivation ℂ K K) (hd : D π ≠ 0) {f : K} (hf : f ≠ 0) (S : K)
    (hwit : v.valuation (S - ((π / D π) * D f / f)) < 1) :
    Tendsto (m.rep (algebraMap K F S)) (𝓝[≠] 0) (𝓝 (v.ord f:ℂ)) := by
  let i := algebraMap K F
  let E := (π / D π) • D
  have hE : E π = π := div_mul_cancel₀ _ hd
  have hf' : i f ≠ 0 := by simpa using i.injective.ne_iff.mpr hf
  have hlog := logarithmic_limit (m.rep (i f)) (m.mero _) (w.ord (i f)) (m.ord hf')
  have hdiv := (tendsto_const_nhds (x:=(e:ℂ)⁻¹)).mul hlog
  have h0 : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hval : ((w.ord (i f):ℤ):ℂ) = (e:ℂ)*(v.ord f:ℂ) := by exact_mod_cast hw f
  rw [hval,inv_mul_cancel_left₀ h0] at hdiv
  have hquot : Tendsto (m.rep (i (E f/f))) (𝓝[≠] 0) (𝓝 (v.ord f:ℂ)) := by
    rw [map_div₀]; apply hdiv.congr'
    filter_upwards [m.rep_div (i (E f)) hf',m.euler π E hE e he hp f] with t hq he'
    change _ = m.rep (i (E f) / i f) t; rw [hq]; change _ = m.rep (i (E f)) t / m.rep (i f) t
    rw [he']; ring
  have hsmall : Tendsto (m.rep (i (S - E f/f))) (𝓝[≠] 0) (𝓝 0) := by
    by_cases h : S - E f/f = 0
    · rw [h,map_zero]; exact m.limit_residue _ 0 (Or.inl (map_zero _).symm)
    · have hn := (v.valuation_lt_one_iff_ord_pos h).mp hwit
      apply m.limit_residue _ 0 (Or.inr ?_)
      rw [map_zero,sub_zero,hw]; exact mul_pos (by exact_mod_cast he) hn
  have hc := hsmall.add hquot
  rw [zero_add] at hc
  apply hc.congr'
  filter_upwards [m.rep_sub (i S) (i (E f/f))] with t ht
  rw [map_sub,ht]; exact sub_add_cancel ..

lemma derivation_ne_param (hK : IsFunctionField ℂ K) (π : K) (ht : Transcendental ℂ π)
    (D : Derivation ℂ K K) (hD : D ≠ 0) : D π ≠ 0 := by
  intro h
  let := hK.finiteDimensional_adjoin ht
  apply hD; apply Derivation.ext; intro x
  exact zero_over_param (k:=ℂ) (RingHom.id K) D π D.map_algebraMap h (map_add D)
    (fun a b => D.leibniz a b) x

/-- Simultaneous complex model for all criteria of the packet argument at a given place:
exact root list, exact power chart, normalized derivatives, valuative slope residues.
The parameter multiplier is **constant** `1/e`, even in the ramified extension. -/
theorem packet_model (hK : IsFunctionField ℂ K) (v : Place ℂ K) (π : K) (hπ : v.ord π=1)
    (D : Derivation ℂ K K) (hD : D ≠ 0) (p : K[X]) (hn : p ≠ 0) :
    ∃ (w : Place ℂ p.SplittingField) (e : ℕ) (m : Model w), 0 < e ∧
      (∀ x : K, w.ord (algebraMap K p.SplittingField x) = e * v.ord x) ∧
      m.rep (algebraMap K p.SplittingField π) =ᶠ[𝓝[≠] 0] (fun t => t^e) ∧
      (∀ x : K, m.rep (algebraMap K p.SplittingField (π/D π * D x)) =ᶠ[𝓝[≠] 0]
        (fun t => (t/e) * deriv (m.rep (algebraMap K p.SplittingField x)) t)) ∧
      (∀ f : K, f ≠ 0 → ∀ S : K, v.valuation (S - π/D π * D f/f) < 1 →
        Tendsto (m.rep (algebraMap K p.SplittingField S)) (𝓝[≠] 0) (𝓝 (v.ord f : ℂ))) ∧
      (∃ (roots : Multiset p.SplittingField), roots.card = p.natDegree ∧
        (∀ᶠ t in 𝓝[≠] (0:ℂ), m.polyRep (p.map (algebraMap K p.SplittingField)) t =
          C (m.rep (algebraMap K p.SplittingField p.leadingCoeff) t) *
          (roots.map (fun r => X - C (m.rep r t))).prod) ∧
        (∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ a : ℂ, (m.polyRep (p.map (algebraMap K p.SplittingField)) t).eval a = 0 ↔
          ∃ r ∈ roots, a = m.rep r t)) := by
  obtain ⟨w,e,m,he,hw,hp⟩ := ramified_model hK v π hπ p
  have ht := v.transcendental_of_ord_ne_zero (hπ ▸ one_ne_zero)
  have hd := derivation_ne_param hK π ht D hD
  let := hK.finiteDimensional_adjoin ht
  have hE : ((π / D π) • D) π = π := div_mul_cancel₀ _ hd
  have hs := SplittingField.splits p
  refine ⟨w,e,m,he,hw,hp, m.euler π _ hE e he hp,
    fun f hf => m.slope_limit v e he hw π hp D hd hf, _, ?_, ?_,m.all_roots _ hs (map_ne_zero hn)⟩
  · rw [hs.natDegree_eq_card_roots.symm, natDegree_map]
  · simpa only [leadingCoeff_map_of_injective (algebraMap K p.SplittingField).injective p] using m.factorization _ hs

end Erdos104.PlaceSplit
