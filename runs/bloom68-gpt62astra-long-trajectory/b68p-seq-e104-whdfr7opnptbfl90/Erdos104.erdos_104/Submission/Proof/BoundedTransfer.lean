import Submission.Proof.RelativePerturb
import Submission.Proof.BoundedElimination
import Submission.Proof.LocalSigns

/-! # Bounded-degree local transfer over real subfields

Reversing the elimination relation before taking the limit keeps its leading
coefficient, of bounded degree, as a nonzero annihilator. This works not
just for coordinates but for every polynomial expression in the very same
tuple. Applied to a primitive element it bounds the *joint* extension degree.
-/

namespace Audit104.QuantTransfer
open Filter
open scoped Topology
noncomputable section

variable {K : Type} [Field K] [Algebra K ℝ]

private def evalTwo (R : Polynomial (Polynomial K)) (z : ℝ × ℝ) : ℝ :=
  R.eval₂ (Polynomial.eval₂RingHom (algebraMap K ℝ) z.1) z.2

private lemma continuous_evalTwo (R : Polynomial (Polynomial K)) : Continuous (evalTwo R) := by
  unfold evalTwo
  simp only [Polynomial.eval₂_eq_sum_range (p := R), Polynomial.coe_eval₂RingHom]
  exact continuous_finsetSum _ fun j _ ↦
    (((R.coeff j).continuous_eval₂ (algebraMap K ℝ)).comp continuous_fst).mul (continuous_snd.pow _)

private theorem leading_annihilates (x : ℕ → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ) (z : ℝ)
    (hz : Tendsto (x ∘ φ) atTop (𝓝 z)) (R : Polynomial (Polynomial K))
    (he : ∀ t, evalTwo R (x t, (t : ℝ) + 1) = 0) : Polynomial.aeval z R.leadingCoeff = 0 := by
  have hrev (t : ℕ) : evalTwo R.reverse (x t, 1 / ((t : ℝ) + 1)) = 0 := by
    let := invertibleOfNonzero (show (t : ℝ) + 1 ≠ 0 by positivity)
    simpa only [evalTwo, invOf_eq_inv, one_div] using
      (Polynomial.eval₂_reverse_eq_zero_iff (Polynomial.eval₂RingHom (algebraMap K ℝ) (x t))
        ((t : ℝ) + 1) R).mpr (he t)
  have hinv : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (continuous_evalTwo R.reverse).continuousAt.tendsto.comp
    (hz.prodMk_nhds (hinv.comp hφ.tendsto_atTop))
  have hzero : Tendsto (fun t ↦ evalTwo R.reverse (x (φ t), 1 / ((φ t : ℕ) + 1 : ℝ)))
      atTop (𝓝 0) := by simpa only [hrev] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ))
  simpa [evalTwo, Polynomial.aeval_def, Polynomial.coeff_zero_reverse] using tendsto_nhds_unique hlim hzero

private theorem bounded_joint_field {ι : Type} [Fintype ι] (z : ι → ℝ) (M : ℕ)
    (h : ∀ p : MvPolynomial ι K, ∃ F : Polynomial K, F ≠ 0 ∧ F.natDegree ≤ M ∧
      Polynomial.aeval (MvPolynomial.aeval z p) F = 0) :
    ∃ (E : IntermediateField K ℝ) (_ : FiniteDimensional K E), Module.finrank K E ≤ M ∧
      ∀ i, z i ∈ E := by
  classical
  have : CharZero K := (algebraMap K ℝ).charZero
  have hs : ∀ a ∈ Set.range z, IsAlgebraic K a := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨F,hF,_,he⟩ := h (.X i)
    exact ⟨F,hF,by simpa only [MvPolynomial.aeval_X] using he⟩
  let E := IntermediateField.adjoin K (Set.range z)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun a ha ↦
    (hs a ha).isIntegral
  refine ⟨E,inferInstance,?_,fun i ↦ IntermediateField.subset_adjoin K _ ⟨i,rfl⟩⟩
  obtain ⟨v,hv⟩ := Field.exists_primitive_element K E
  have hE : IntermediateField.adjoin K {(v : ℝ)} = E := by
    erw [← IntermediateField.lift_adjoin_simple K E v, hv, IntermediateField.lift_top]
  have hm : (v : ℝ) ∈ (MvPolynomial.aeval z (R := K)).range := by
    rw [MvPolynomial.aeval_range, ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hs]
    exact v.property
  obtain ⟨p,hp⟩ := (AlgHom.mem_range _).mp hm
  obtain ⟨F,hF,hdeg,he⟩ := h p
  rw [hp] at he
  have hint : IsIntegral K (v : ℝ) := (show IsAlgebraic K (v : ℝ) from ⟨F,hF,he⟩).isIntegral
  rw [← hE, IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ he) hF).trans hdeg

/-- Sample a zero of a nonnegative polynomial in a single real field of degree
at most `(2*D+1)^m`, where `m` is the number of its real variables. -/
theorem bounded_zero (κ : Type) [Fintype κ] (f : MvPolynomial κ K) (D : ℕ)
    (hD : f.totalDegree ≤ D) (hf : ∀ x : κ → ℝ, 0 ≤ MvPolynomial.aeval x f)
    (hx : ∃ w : κ → ℝ, MvPolynomial.aeval w f = 0) :
    ∃ (E : IntermediateField K ℝ) (_ : FiniteDimensional K E) (z : κ → ℝ),
      Module.finrank K E ≤ (2 * D + 1) ^ Fintype.card κ ∧
      (∀ i, z i ∈ E) ∧ MvPolynomial.aeval z f = 0 := by
  classical
  obtain ⟨x,hx⟩ := hx
  obtain ⟨g,u,z,hg,hu,⟨φ,hφ,hlim⟩,hz⟩ := critical_approx_degree f D hD hf x hx
  have hall (p : MvPolynomial κ K) : ∃ F : Polynomial K, F ≠ 0 ∧
      F.natDegree ≤ (2 * D + 1) ^ Fintype.card κ ∧ Polynomial.aeval (MvPolynomial.aeval z p) F = 0 := by
    have hc : Continuous fun y : κ → ℝ ↦ MvPolynomial.aeval y p := by
      simpa only [MvPolynomial.aeval_def, MvPolynomial.eval_map] using (p.map (algebraMap K ℝ)).continuous_eval
    obtain ⟨R,hR,hdeg,he⟩ := critical_relation_bounded (2*D+1) (Nat.succ_pos _)
      g hg (fun t ↦ (t : ℝ)+1) u hu p
    exact ⟨R.leadingCoeff,Polynomial.leadingCoeff_ne_zero.mpr hR,hdeg,
      leading_annihilates _ _ hφ _ (hc.continuousAt.tendsto.comp hlim) R he⟩
  obtain ⟨E,hE,hle,hm⟩ := bounded_joint_field z _ hall
  exact ⟨E,hE,z,hle,hm,hz⟩

/-- Sign patterns can be sampled arbitrarily near the original tuple. The
joint degree bound is independent of the number of simultaneous tests. -/
theorem local_sign_transfer {ι : Type} [Fintype ι] (S : Finset (MvPolynomial ι K))
    (d : ℕ) (hd : ∀ p ∈ S, p.totalDegree ≤ d) (x : ι → ℝ) (U : Set (ι → ℝ)) (hU : U ∈ 𝓝 x) :
    ∃ (E : IntermediateField K ℝ) (_ : FiniteDimensional K E) (y : ι → ℝ),
      Module.finrank K E ≤ (2 * max (2*d) 4 + 1) ^ (Fintype.card ι + 1) ∧ y ∈ U ∧
      (∀ i, y i ∈ E) ∧ ∀ p ∈ S, SignType.sign (MvPolynomial.aeval y p) = SignType.sign (MvPolynomial.aeval x p) :=
  near_signs_of_bounded_zero (fun _ _ ↦ bounded_zero _) S d hd x U hU

end
end Audit104.QuantTransfer
