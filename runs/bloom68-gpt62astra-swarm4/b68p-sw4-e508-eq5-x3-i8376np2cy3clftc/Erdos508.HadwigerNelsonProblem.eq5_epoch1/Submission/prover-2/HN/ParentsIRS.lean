import Mathlib

/-! An independently kernel-checkable component of the new *ordinary → measurable*
argument.  The points and norms below are actual complex algebraics.  A finite-measure
law of additive subgroups with rotation-invariant one-point marginals, conditioned on
having some positive integer in the subgroup, is concentrated on the whole group.
This is not the full chromatic-number theorem. -/
namespace HNAudit
open MeasureTheory Filter Set ComplexConjugate
open scoped Topology ENNReal

noncomputable abbrev A := algebraicClosure ℚ ℂ

private lemma root_mem {z : ℂ} (h : z^2 ∈ A) : z ∈ A :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide) (mem_algebraicClosure_iff.mp h))

private lemma alg_norm {z : ℂ} (hz : z ∈ A) : (‖z‖ : ℂ) ∈ A := by
  apply root_mem
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  exact A.mul_mem ((map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr hz) hz

/-- Every algebraic point in the closed disk of radius two has two algebraic unit parents. -/
theorem algebraic_unit_parents (b : A) (hb : ‖(b : ℂ)‖ ≤ 2) :
    ∃ u v : A, ‖(u : ℂ)‖ = 1 ∧ ‖(v : ℂ)‖ = 1 ∧ u+v=b := by
  by_cases hb0 : (b:ℂ) = 0
  · refine ⟨1,-1,by simp,by simp,?_⟩
    apply Subtype.ext
    simpa using hb0.symm
  let r : ℝ := ‖(b : ℂ)‖
  have hr : r > 0 := norm_pos_iff.mpr hb0
  have hr2 : r ≤ 2 := hb
  let t : ℝ := Real.sqrt (1-r^2/4)
  have ht : t^2 = 1-r^2/4 := Real.sq_sqrt (by nlinarith [sq_nonneg (2-r), mul_nonneg (by linarith : 0 ≤ 2-r) (by linarith : 0 ≤ 2+r)])
  let c : ℂ := ⟨r/2,t⟩
  have hc : ‖c‖ = 1 := by
    have h : ‖c‖^2 = 1 := by rw [Complex.sq_norm]; change r/2*(r/2) + t*t = 1; nlinarith
    nlinarith [norm_nonneg c]
  have h4 : (4 : ℂ) ∈ A := A.natCast_mem 4
  have h2 : (2 : ℂ) ∈ A := A.natCast_mem 2
  have rA : (r : ℂ) ∈ A := alg_norm b.property
  have tA : (t : ℂ) ∈ A := by
    apply root_mem
    rw [← Complex.ofReal_pow, ht]
    push_cast
    exact A.sub_mem A.one_mem (A.div_mem (A.pow_mem rA 2) h4)
  have iA : Complex.I ∈ A := by
    apply root_mem
    simp
  have cA : c ∈ A := by
    rw [show c = (r : ℂ)/2 + (t : ℂ)*Complex.I by apply Complex.ext <;> simp [c, Complex.div_ofNat_re,Complex.div_ofNat_im]]
    exact A.add_mem (A.div_mem rA h2) (A.mul_mem tA iA)
  have cA' : conj c ∈ A := (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr cA
  let w : ℂ := (b : ℂ) / r
  have wA : w ∈ A := A.div_mem b.property rA
  have hw : ‖w‖ = 1 := by simp [w, r, hb0]
  refine ⟨⟨w*c, A.mul_mem wA cA⟩,⟨w*conj c,A.mul_mem wA cA'⟩, ?_, ?_, ?_⟩
  · change ‖w*c‖ = 1; simp [hw,hc]
  · change ‖w*conj c‖ = 1; simp [hw,hc]
  · apply Subtype.ext
    change w*c+w*conj c = _
    rw [← mul_add, Complex.add_conj]
    change ((b : ℂ)/r) * (↑(2*(r/2) : ℝ) : ℂ) = _
    push_cast
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']

private lemma countable_A : Countable A := by
  have H : ((A : Set ℂ)).Countable := by
    convert Algebraic.countable ℚ ℂ using 1
    ext z
    exact mem_algebraicClosure_iff
  exact H.to_subtype

/-- The two-parent collapsing argument for an actual law on complex algebraic subgroups.
`hinv` is just the marginal consequence of invariance under rotations; no independence
between parents is assumed. `hpos` follows on the full-rational-span event. -/
theorem full_of_integer_member {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (H : Ω → AddSubgroup A)
    (hM : ∀ z : A, MeasurableSet {w | z ∈ H w})
    (hinv : ∀ (z u : A), ‖(u:ℂ)‖=1 → μ {w | z*u ∉ H w} = μ {w | z ∉ H w})
    (hpos : ∀ᵐ w ∂μ, ∃ k : ℕ, 0<k ∧ (k:A)∈H w) : ∀ᵐ w ∂μ, H w = ⊤ := by
  classical
  let fail (n:ℕ) : Set Ω := {w | (n.factorial : A) ∉ H w}
  have mono : Antitone fail := by
    refine antitone_nat_of_succ_le fun n w hw hn => hw ?_
    simpa [Nat.factorial_succ,nsmul_eq_mul] using (H w).nsmul_mem hn (n+1)
  have hcap : μ (⋂ n, fail n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hpos)
    intro w hw he
    rcases he with ⟨k,hk,hwk⟩
    obtain ⟨c,hc⟩ := Nat.dvd_factorial hk (le_refl k)
    apply Set.mem_iInter.mp hw k
    simpa [hc,nsmul_eq_mul,mul_comm] using (H w).nsmul_mem hwk c
  have hlim := tendsto_measure_iInter_atTop (μ:=μ) (s:=fail)
    (fun n => (hM (n.factorial:A)).compl.nullMeasurableSet) mono ⟨0,measure_ne_top _ _⟩
  rw [hcap] at hlim
  have hlim' : Tendsto (fun n => μ (fail n) + μ (fail n)) atTop (𝓝 0) := by
    simpa only [zero_add,Function.comp_apply] using hlim.add hlim
  have each (b : A) : ∀ᵐ w ∂μ, b ∈ H w := by
    apply ae_iff.mpr
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto hlim'
    obtain ⟨K,hK⟩ := exists_nat_ge ‖(b:ℂ)‖
    filter_upwards [eventually_ge_atTop K] with n hn
    have hk : ‖(b:ℂ)‖ ≤ (n.factorial : ℝ) := hK.trans (by exact_mod_cast hn.trans n.self_le_factorial)
    have hp : (0:ℝ)<n.factorial := by exact_mod_cast n.factorial_pos
    have ha : ‖((b/(n.factorial:A):A):ℂ)‖ ≤ 2 := by
      change ‖(b:ℂ) / (n.factorial : ℂ)‖ ≤ 2
      rw [norm_div,Complex.norm_natCast,div_le_iff₀ hp]
      linarith
    obtain ⟨u,v,hu,hv,hs⟩ := algebraic_unit_parents (b/n.factorial) ha
    have hsum : (n.factorial:A)*u + (n.factorial:A)*v = b := by
      rw [←mul_add,hs,mul_comm,div_mul_cancel₀ _ (by exact_mod_cast n.factorial_ne_zero)]
    let N : A := n.factorial
    calc μ {w | b ∉ H w} ≤ μ ({w | N*u ∉ H w} ∪ {w | N*v ∉ H w}) := by
           apply measure_mono
           intro w hw
           by_contra! h
           have h1 : N*u∈H w ∧ N*v∈H w := by simpa using h
           exact hw (hsum ▸ (H w).add_mem h1.1 h1.2)
         _ ≤ μ {w | N*u ∉ H w} + μ {w | N*v ∉ H w} := measure_union_le ..
         _ = μ (fail n) + μ (fail n) := by rw [hinv _ _ hu,hinv _ _ hv]
  have : Countable A := countable_A
  filter_upwards [ae_all_iff.mpr each] with w hw
  exact top_unique fun x _ => hw x

end HNAudit
