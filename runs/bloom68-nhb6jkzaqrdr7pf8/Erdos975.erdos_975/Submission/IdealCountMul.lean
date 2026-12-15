import Submission.IdealRootCount

/-!
# Erdős Problem 975 — Ideal Quotient Counts, CRT Multiplicativity, and Number Field Ideal Asymptotics
-/

open Filter Real Polynomial NumberField
open scoped ArithmeticFunction.sigma Topology nonZeroDivisors

namespace Erdos975

/-- Number of ideals `I` of `R` whose quotient `R ⧸ I` has cardinality `d`. -/
noncomputable def idealQuotCount (R : Type*) [CommRing R] (d : ℕ) : ℕ :=
  Nat.card {I : Ideal R // Nat.card (R ⧸ I) = d}

theorem idealQuotCount_one (R : Type*) [CommRing R] : idealQuotCount R 1 = 1 := by
  unfold idealQuotCount
  have : ∀ I : Ideal R, Nat.card (R ⧸ I) = 1 ↔ I = ⊤ := by
    intro I
    exact Submodule.cardQuot_eq_one_iff
  simp_rw [this]
  exact Nat.card_unique

theorem idealQuotCount_prime (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :
    idealQuotCount R p = Nat.card (R →+* ZMod p) :=
  card_ideal_quot_eq_prime_iff R p

theorem natCard_quotient_mem {R : Type*} [CommRing R] (I : Ideal R) :
    (Nat.card (R ⧸ I) : R) ∈ I := by
  rw [← Submodule.cardQuot_apply, Submodule.cardQuot, ← Ideal.Quotient.eq_zero_iff_mem,
    map_natCast, Ideal.Quotient.index_eq_zero]

theorem natCast_mem_of_natCard_quotient_eq {R : Type*} [CommRing R] {I : Ideal R} {d : ℕ}
    (hI : Nat.card (R ⧸ I) = d) : (d : R) ∈ I :=
  hI ▸ natCard_quotient_mem I

theorem isCoprime_natCast_of_coprime (R : Type*) [CommRing R] {m n : ℕ} (hcop : m.Coprime n) :
    IsCoprime (m : R) (n : R) := by
  simpa using hcop.isCoprime.map (Int.castRingHom R)

theorem isCoprime_ideal_of_natCast_mem {R : Type*} [CommRing R] {I₁ I₂ : Ideal R} {m n : ℕ}
    (hcop : m.Coprime n) (hm : (m : R) ∈ I₁) (hn : (n : R) ∈ I₂) :
    IsCoprime I₁ I₂ := by
  rcases isCoprime_natCast_of_coprime R hcop with ⟨a, b, hab⟩
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨a * (m : R), I₁.mul_mem_left _ hm, b * (n : R), I₂.mul_mem_left _ hn, hab⟩

theorem inf_sup_span_natCast_left {R : Type*} [CommRing R] {I₁ I₂ : Ideal R} {m n : ℕ}
    (hcop : m.Coprime n) (hm : (m : R) ∈ I₁) (hn : (n : R) ∈ I₂) :
    (I₁ ⊓ I₂) ⊔ Ideal.span {(m : R)} = I₁ := by
  refine le_antisymm (sup_le inf_le_left ((Ideal.span_singleton_le_iff_mem _).mpr hm)) (fun x hx ↦ ?_)
  rcases isCoprime_natCast_of_coprime R hcop with ⟨a, b, hab⟩
  have hx_eq : x = b * (x * (n : R)) + (m : R) * (x * a) := by
    linear_combination -x * hab
  rw [hx_eq]
  refine Submodule.add_mem_sup ?_ ?_
  · exact ⟨I₁.mul_mem_left _ (I₁.mul_mem_right _ hx), I₂.mul_mem_left _ (I₂.mul_mem_left _ hn)⟩
  · exact Ideal.mem_span_singleton.mpr ⟨x * a, rfl⟩

theorem inf_sup_span_natCast_right {R : Type*} [CommRing R] {I₁ I₂ : Ideal R} {m n : ℕ}
    (hcop : m.Coprime n) (hm : (m : R) ∈ I₁) (hn : (n : R) ∈ I₂) :
    (I₁ ⊓ I₂) ⊔ Ideal.span {(n : R)} = I₂ := by
  rw [inf_comm]
  exact inf_sup_span_natCast_left hcop.symm hn hm

theorem sup_span_inf_sup_span_of_mul_mem {R : Type*} [CommRing R] {I : Ideal R} {m n : ℕ}
    (hcop : m.Coprime n) (hmn : ((m * n : ℕ) : R) ∈ I) :
    (I ⊔ Ideal.span {(m : R)}) ⊓ (I ⊔ Ideal.span {(n : R)}) = I := by
  refine le_antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (le_inf le_sup_left le_sup_left)
  rcases Submodule.mem_sup.mp hx₁ with ⟨i₁, hi₁, z₁, hz₁, rfl⟩
  rcases Ideal.mem_span_singleton.mp hz₁ with ⟨c₁, rfl⟩
  rcases Submodule.mem_sup.mp hx₂ with ⟨i₂, hi₂, z₂, hz₂, h_eq⟩
  rcases Ideal.mem_span_singleton.mp hz₂ with ⟨c₂, rfl⟩
  rcases isCoprime_natCast_of_coprime R hcop with ⟨a, b, hab⟩
  have hmn' : (m : R) * (n : R) ∈ I := by
    simpa [Nat.cast_mul] using hmn
  have hmx : (m : R) * (i₁ + (m : R) * c₁) ∈ I := by
    have heq : (m : R) * (i₁ + (m : R) * c₁) = (m : R) * i₂ + c₂ * ((m : R) * (n : R)) := by
      linear_combination (m : R) * h_eq.symm
    rw [heq]
    exact I.add_mem (I.mul_mem_left _ hi₂) (I.mul_mem_left _ hmn')
  have hnx : (n : R) * (i₁ + (m : R) * c₁) ∈ I := by
    have heq : (n : R) * (i₁ + (m : R) * c₁) = (n : R) * i₁ + c₁ * ((m : R) * (n : R)) := by
      ring
    rw [heq]
    exact I.add_mem (I.mul_mem_left _ hi₁) (I.mul_mem_left _ hmn')
  have hx_eq : i₁ + (m : R) * c₁ =
      a * ((m : R) * (i₁ + (m : R) * c₁)) + b * ((n : R) * (i₁ + (m : R) * c₁)) := by
    linear_combination -(i₁ + (m : R) * c₁) * hab
  rw [hx_eq]
  exact I.add_mem (I.mul_mem_left _ hmx) (I.mul_mem_left _ hnx)

theorem natCard_coprime_of_natCast_eq_zero {Q : Type*} [CommRing Q] {m n : ℕ}
    (hcop : m.Coprime n) (hm0 : (m : Q) = 0) (hQ : 0 < Nat.card Q) :
    (Nat.card Q).Coprime n := by
  by_contra hnot
  rcases Nat.exists_prime_and_dvd hnot with ⟨p, hp_prime, hp_dvd⟩
  have hp_card : p ∣ Nat.card Q := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
  have hp_n : p ∣ n := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
  have : Finite Q := Nat.finite_of_card_ne_zero (ne_of_gt hQ)
  let _ : Fintype Q := Fintype.ofFinite Q
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_fintype : p ∣ Fintype.card Q := by
    rwa [← Nat.card_eq_fintype_card]
  have hnot_unit : ¬IsUnit (p : Q) := not_isUnit_prime_of_dvd_card hp_fintype
  rcases isCoprime_natCast_of_coprime Q hcop with ⟨a, b, hab⟩
  rcases hp_n with ⟨k, rfl⟩
  have hunit : IsUnit (p : Q) := by
    refine IsUnit.of_mul_eq_one ((k : Q) * b) ?_
    push_cast at hab
    linear_combination hab - a * hm0
  exact hnot_unit hunit

theorem natCard_quotient_sup_span_eq {R : Type*} [CommRing R] {I : Ideal R} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) (hI : Nat.card (R ⧸ I) = m * n) :
    Nat.card (R ⧸ (I ⊔ Ideal.span {(m : R)})) = m ∧
      Nat.card (R ⧸ (I ⊔ Ideal.span {(n : R)})) = n := by
  let I₁ := I ⊔ Ideal.span {(m : R)}
  let I₂ := I ⊔ Ideal.span {(n : R)}
  have hm_mem : (m : R) ∈ I₁ := Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hn_mem : (n : R) ∈ I₂ := Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hcop_ideal : IsCoprime I₁ I₂ := isCoprime_ideal_of_natCast_mem hcop hm_mem hn_mem
  have hinf : I₁ ⊓ I₂ = I :=
    sup_span_inf_sup_span_of_mul_mem hcop (natCast_mem_of_natCard_quotient_eq hI)
  have hprod : Nat.card (R ⧸ I₁) * Nat.card (R ⧸ I₂) = m * n := by
    rw [← Nat.card_prod, ← Nat.card_congr (Ideal.quotientInfEquivQuotientProd I₁ I₂ hcop_ideal).toEquiv,
      hinf, hI]
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  have hk₁_pos : 0 < Nat.card (R ⧸ I₁) :=
    Nat.pos_of_ne_zero (fun h ↦ by rw [h, zero_mul] at hprod; omega)
  have hk₂_pos : 0 < Nat.card (R ⧸ I₂) :=
    Nat.pos_of_ne_zero (fun h ↦ by rw [h, mul_zero] at hprod; omega)
  have hm0 : (m : R ⧸ I₁) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I₁), Ideal.Quotient.eq_zero_iff_mem]
    exact hm_mem
  have hn0 : (n : R ⧸ I₂) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I₂), Ideal.Quotient.eq_zero_iff_mem]
    exact hn_mem
  have hcop₁ : (Nat.card (R ⧸ I₁)).Coprime n :=
    natCard_coprime_of_natCast_eq_zero hcop hm0 hk₁_pos
  have hcop₂ : (Nat.card (R ⧸ I₂)).Coprime m :=
    natCard_coprime_of_natCast_eq_zero hcop.symm hn0 hk₂_pos
  have hdvd₁ : Nat.card (R ⧸ I₁) ∣ m := by
    refine hcop₁.dvd_of_dvd_mul_right ?_
    rw [← hprod]
    exact dvd_mul_right _ _
  have hdvd₂ : m ∣ Nat.card (R ⧸ I₁) := by
    refine hcop₂.symm.dvd_of_dvd_mul_left ?_
    rw [mul_comm, hprod]
    exact dvd_mul_right _ _
  have heq₁ : Nat.card (R ⧸ I₁) = m := Nat.dvd_antisymm hdvd₁ hdvd₂
  have heq₂ : Nat.card (R ⧸ I₂) = n := by
    refine Nat.eq_of_mul_eq_mul_left hm ?_
    rw [← heq₁, hprod, heq₁]
  exact ⟨heq₁, heq₂⟩

theorem idealQuotCount_mul_of_coprime (R : Type*) [CommRing R] {m n : ℕ} (hcop : m.Coprime n) :
    idealQuotCount R (m * n) = idealQuotCount R m * idealQuotCount R n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn1
    simp [idealQuotCount_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
    subst hm1
    simp [idealQuotCount_one]
  unfold idealQuotCount
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦
        (⟨I ⊔ Ideal.span {(m : R)}, (natCard_quotient_sup_span_eq hm hn hcop hI).1⟩,
         ⟨I ⊔ Ideal.span {(n : R)}, (natCard_quotient_sup_span_eq hm hn hcop hI).2⟩)
      invFun := fun ⟨⟨I₁, hI₁⟩, ⟨I₂, hI₂⟩⟩ ↦
        ⟨I₁ ⊓ I₂, by
          have hm_mem : (m : R) ∈ I₁ := natCast_mem_of_natCard_quotient_eq hI₁
          have hn_mem : (n : R) ∈ I₂ := natCast_mem_of_natCard_quotient_eq hI₂
          have hcop_ideal : IsCoprime I₁ I₂ := isCoprime_ideal_of_natCast_mem hcop hm_mem hn_mem
          rw [Nat.card_congr (Ideal.quotientInfEquivQuotientProd I₁ I₂ hcop_ideal).toEquiv,
            Nat.card_prod, hI₁, hI₂]⟩
      left_inv := fun ⟨I, hI⟩ ↦ Subtype.ext
        (sup_span_inf_sup_span_of_mul_mem hcop (natCast_mem_of_natCard_quotient_eq hI))
      right_inv := fun ⟨⟨I₁, hI₁⟩, ⟨I₂, hI₂⟩⟩ ↦ by
        have hm_mem : (m : R) ∈ I₁ := natCast_mem_of_natCard_quotient_eq hI₁
        have hn_mem : (n : R) ∈ I₂ := natCast_mem_of_natCard_quotient_eq hI₂
        exact Prod.ext
          (Subtype.ext (inf_sup_span_natCast_left hcop hm_mem hn_mem))
          (Subtype.ext (inf_sup_span_natCast_right hcop hm_mem hn_mem)) }

theorem idealQuotCount_ringOfIntegers_eq_card_absNorm (K : Type*) [Field K] [NumberField K]
    (d : ℕ) :
    idealQuotCount (𝓞 K) d = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d} :=
  rfl

theorem idealQuotCount_ringOfIntegers_eq_card_absNorm₀ (K : Type*) [Field K] [NumberField K]
    {d : ℕ} (hd : 1 ≤ d) :
    idealQuotCount (𝓞 K) d =
      Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = d} := by
  rw [idealQuotCount_ringOfIntegers_eq_card_absNorm]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp (by omega)⟩, hI⟩
      invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The asymptotic density of nonzero ideals of `𝓞 K` ordered by absolute norm (equal to the
residue of the Dedekind zeta function of `K` at `s = 1`). -/
noncomputable def idealDensity (K : Type*) [Field K] [NumberField K] : ℝ :=
  (2 ^ NumberField.InfinitePlace.nrRealPlaces K *
    (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
    NumberField.Units.regulator K * NumberField.classNumber K) /
  (NumberField.Units.torsionOrder K * Real.sqrt |NumberField.discr K|)

theorem idealDensity_pos (K : Type*) [Field K] [NumberField K] : 0 < idealDensity K := by
  unfold idealDensity
  refine div_pos ?_ ?_
  · exact mul_pos (mul_pos (by positivity) (NumberField.Units.regulator_pos K))
      (Nat.cast_pos.mpr (NumberField.classNumber_pos K))
  · exact mul_pos (Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K))
      (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))))

theorem tendsto_sum_idealQuotCount_div (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (idealQuotCount (𝓞 K) d : ℝ)) / (N : ℝ))
      atTop (𝓝 (idealDensity K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    (fun N ↦ ?_)
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum,
    idealQuotCount_ringOfIntegers_eq_card_absNorm]
  congr 1
  congr 1
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 N = Finset.Ioc 0 N from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc N.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

end Erdos975
