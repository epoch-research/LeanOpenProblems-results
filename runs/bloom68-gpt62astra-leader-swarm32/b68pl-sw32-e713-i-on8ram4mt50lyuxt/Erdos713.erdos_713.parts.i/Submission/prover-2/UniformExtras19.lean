import Submission.Uniform19
/-! # Eventual power-law hosts with controlled maximum degree -/

open Filter SimpleGraph Asymptotics
open scoped Classical Topology

namespace Erdos713.Uniform

/-- Uniformly trimmed, almost maximizing `H`-free host at every sufficiently large order. -/
theorem eventual_almost_extremal (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ {A : Type*} {H : SimpleGraph A} {a c : ℝ},
      H ≠ ⊥ → 0<c → 3/2 ≤ a → a ≤ 2 →
      ((fun n : ℕ ↦ (extremalNumber n H : ℝ)) ~[atTop] (fun n ↦ c * (n:ℝ)^a)) →
      ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), H.Free G ∧
        (∀ v, (G.degree v : ℝ) ≤ D*c*(n:ℝ)^(a-1)) ∧
        (1-ε)*(c*(n:ℝ)^a) ≤ G.edgeFinset.card ∧ (G.edgeFinset.card : ℝ) ≤ 2*c*(n:ℝ)^a := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 4 ((128/ε)^2))
  have hK' : 4 ≤ K := by exact_mod_cast ((le_max_left _ _).trans hK.le : (4:ℝ)≤K)
  have hroot : 128 / ε ≤ Real.sqrt (K:ℝ) := (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hK.le))
  have hcoef : 64/Real.sqrt K ≤ ε/2 := by
    have hk₀ : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0<K))
    apply (div_le_iff₀ hk₀).2
    have := (div_le_iff₀ hε).1 hroot
    linarith
  refine ⟨4*K, by omega, ?_⟩
  intro A H a c hH hc ha ha' he
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < c*(n:ℝ)^a := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
    positivity
  have hz := hpos.mono fun _ h ↦ h.ne'
  have ht := (isEquivalent_iff_tendsto_one hz).mp he
  have h₀ := ht.eventually (lt_mem_nhds (show (1:ℝ)-ε/2 < 1 by linarith))
  filter_upwards [eventual_degree_truncate hc ha ha' K hK' he,
    eventual_two_mul_bound hc he,h₀,hpos] with n htr hcap hnear hposn
  change 1-ε/2 < (extremalNumber n H : ℝ) / (c*(n:ℝ)^a) at hnear
  obtain ⟨T,dT,hT⟩ := exists_isExtremal_free (V := Fin n) hH
  have hTf : H.Free T := hT.prop
  have hac := card_edgeFinset_of_isExtremal_free hT
  simp only [Fintype.card_fin] at hac
  let _ : DecidableRel T.Adj := fun _ _ ↦ Classical.propDecidable _
  have hEq : T.edgeFinset.card = extremalNumber n H := by
    convert! hac using 2; ext; simp only [mem_edgeFinset]
  obtain ⟨G,hsub,hdeg,hret⟩ := htr T hTf
  refine ⟨G,fun h ↦ hTf (h.trans (.of_le hsub)),fun v ↦ ?_,?_,?_⟩
  · simpa using hdeg v
  · rw [hEq] at hret
    linarith [mul_le_mul_of_nonneg_right hcoef hposn.le, (lt_div_iff₀ hposn).1 hnear]
  · have : (G.edgeFinset.card : ℝ) ≤ extremalNumber n H := by
      exact_mod_cast (show G.edgeFinset.card ≤ extremalNumber n H by
        simpa using card_edgeFinset_le_extremalNumber (G := G) (fun h ↦ hTf (h.trans (.of_le hsub))))
    exact this.trans hcap

/-- The one-sided lower normalization needed in B, whether the exponent equals 3/2 or exceeds it. -/
theorem eventual_scale_lower {a c : ℝ} {b : ℕ} (hc : 0<c)
    (ha : 3/2 ≤ a) (hlower : a = 3/2 → Real.sqrt b ≤ 2*c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((b:ℝ)*n) / 2 ≤ c*(n:ℝ)^(a-1) := by
  have hnorm : ∀ᶠ n : ℕ in atTop, Real.sqrt b / 2 ≤ c * (n:ℝ)^(a-3/2) := by
    by_cases he : a = 3/2
    · have := hlower he
      filter_upwards with n
      rw [he, sub_self, Real.rpow_zero, mul_one]; linarith
    · have hpos : 0 < a-3/2 := sub_pos.2 (lt_of_le_of_ne ha (Ne.symm he))
      have ht := (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
      have ht' := ht.eventually_ge_atTop (Real.sqrt b/2/c)
      filter_upwards [ht'] with n hn
      exact (div_le_iff₀ hc).1 hn |>.trans_eq (mul_comm _ _)
  filter_upwards [hnorm,eventually_ge_atTop 1] with n hn hN
  have hNp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hprod := mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg (n:ℝ))
  rwa [show a-1=(a-3/2)+(1/2:ℝ) by ring, Real.rpow_add hNp, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity : (0:ℝ)≤b), mul_div_right_comm, ← mul_assoc]

end Erdos713.Uniform
