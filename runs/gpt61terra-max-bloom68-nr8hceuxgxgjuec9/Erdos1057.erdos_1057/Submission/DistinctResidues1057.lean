import Submission.CrossFiber1057

/-!
# Distinct residues and mixed multiplier pools for Erdős 1057

The set zero-sum and sequence zero-sum guarantees are explicit hypotheses in
`simultaneous_identity_subset`; this file does not prove Olson's theorem or
any asymptotic prime-distribution estimate.  It does not import `Spec.lean`.
The companion research note explains the unconditional paper-level deduction.
-/

namespace DistinctResidues1057

/-- On a range shorter than the reduced modulus, a multiplier pool has no
    collisions in the foreign modulus.  No primality assumption is needed. -/
theorem foreign_residue_injective {k m d e : ℕ}
    (hm : 0 < m)
    (hd : d < m / Nat.gcd k m) (he : e < m / Nat.gcd k m)
    (h : 1 + k*d ≡ 1 + k*e [MOD m]) : d = e := by
  let g := Nat.gcd k m
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right k hm
  have hcop : (k/g).Coprime (m/g) := by
    exact Nat.coprime_div_gcd_div_gcd hgpos
  have hkd : g * (k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)
  have hmd : g * (m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  have h1 : k*d ≡ k*e [MOD m] := Nat.ModEq.add_left_cancel' 1 h
  have h2 : (k/g)*d ≡ (k/g)*e [MOD m/g] := by
    apply Nat.ModEq.mul_left_cancel' (ne_of_gt hgpos)
    simpa only [← Nat.mul_assoc, hkd, hmd] using h1
  have h3 : d ≡ e [MOD m/g] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm.gcd_eq_one h2
  have heq : d % (m/g) = e % (m/g) := h3
  have hd' : d < m/g := hd
  have he' : e < m/g := he
  rw [Nat.mod_eq_of_lt hd', Nat.mod_eq_of_lt he'] at heq
  exact heq

#print axioms foreign_residue_injective
end DistinctResidues1057

open scoped BigOperators
namespace DistinctResidues1057

/-- Greedily extract disjoint short identity blocks.  This is the finite packing
    step needed to combine a set-type zero-sum bound with a sequence-type one. -/
theorem pack_disjoint_identity_blocks {α G : Type*} [DecidableEq α] [CommMonoid G]
    (base : Finset α) (f : α → G) (h : ℕ)
    (short : ∀ T : Finset α, T ⊆ base → h ≤ T.card →
      ∃ U : Finset α, U ⊆ T ∧ U.Nonempty ∧ U.card ≤ h ∧ U.prod f = 1) :
    ∀ (m : ℕ) (S : Finset α), S ⊆ base → h*m ≤ S.card →
      ∃ b : Fin m → Finset α,
        (∀ i, b i ⊆ S ∧ (b i).Nonempty ∧ (b i).card ≤ h ∧ (b i).prod f = 1) ∧
        (∀ i j, i ≠ j → Disjoint (b i) (b j)) := by
  intro m
  induction m with
  | zero =>
    intro S hS hcard
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ m ih =>
    intro S hS hcard
    have hbound : h ≤ S.card := by nlinarith
    obtain ⟨U, hUS, hUnon, hUcard, hUprod⟩ := short S hS hbound
    have hres : h*m ≤ (S \ U).card := by
      rw [Finset.card_sdiff_of_subset hUS]
      have hle : U.card ≤ S.card := Finset.card_le_card hUS
      rw [Nat.mul_succ] at hcard
      omega
    obtain ⟨b, hb, hp⟩ := ih (S \ U) (Finset.sdiff_subset.trans hS) hres
    refine ⟨Fin.cons U b, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using ⟨hUS, hUnon, hUcard, hUprod⟩
      · intro j
        have hj := hb j
        exact ⟨hj.1.trans Finset.sdiff_subset, hj.2.1, hj.2.2.1, hj.2.2.2⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro j
        refine Fin.cases ?_ ?_ j
        · intro hne; exact (hne rfl).elim
        · intro j' _
          simpa using (Finset.disjoint_sdiff.mono_right (hb j').1)
      · intro i' j
        refine Fin.cases ?_ ?_ j
        · intro _
          simpa using (Finset.disjoint_sdiff.mono_right (hb i').1).symm
        · intro j' hne
          have hne' : i' ≠ j' := by
            intro heq; subst j'; exact hne rfl
          simpa using hp i' j' hne'

/-- Combining a short distinct-residue zero-sum guarantee with an arbitrary
    sequence zero-sum guarantee produces a common identity subset. -/
theorem simultaneous_identity_subset {α G H : Type*} [DecidableEq α]
    [CommMonoid G] [CommMonoid H] (base : Finset α) (f : α → G) (g : α → H)
    (h m : ℕ)
    (short : ∀ T : Finset α, T ⊆ base → h ≤ T.card →
      ∃ U : Finset α, U ⊆ T ∧ U.Nonempty ∧ U.card ≤ h ∧ U.prod f = 1)
    (sequence : ∀ v : Fin m → H,
      ∃ J : Finset (Fin m), J.Nonempty ∧ J.prod v = 1)
    {S : Finset α} (hS : S ⊆ base) (hcard : h*m ≤ S.card) :
    ∃ U : Finset α, U ⊆ S ∧ U.Nonempty ∧ U.prod f = 1 ∧ U.prod g = 1 := by
  obtain ⟨b, hb, hp⟩ := pack_disjoint_identity_blocks base f h short m S hS hcard
  obtain ⟨J, hJ, hprod⟩ := sequence (fun i => (b i).prod g)
  have hdisj : (↑J : Set (Fin m)).PairwiseDisjoint b := by
    intro i hi j hj hij
    exact hp i j hij
  refine ⟨J.biUnion b, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (hb i).1 hxi
  · exact hJ.biUnion (fun i hi => (hb i).2.1)
  · rw [Finset.prod_biUnion hdisj]
    exact Finset.prod_eq_one (fun i hi => (hb i).2.2.2)
  · rw [Finset.prod_biUnion hdisj]
    exact hprod

/-- A mixed block's exact lambda identifies the lcm of its two multipliers,
    provided their core parts divide the same coprime core. -/
theorem mixed_multiplier_quotient {k₁ k₂ d₁ d₂ L : ℕ}
    (hc₁ : k₁.Coprime L) (hc₂ : k₂.Coprime L)
    (hd₁ : d₁ ∣ L) (hd₂ : d₂ ∣ L) (hp₁ : 0 < d₁) (hp₂ : 0 < d₂) :
    (Nat.lcm (k₁*d₁) (k₂*d₂)) /
      Nat.gcd (Nat.lcm (k₁*d₁) (k₂*d₂)) L = Nat.lcm k₁ k₂ := by
  let M := Nat.lcm k₁ k₂
  let D := Nat.lcm d₁ d₂
  have hDL : D ∣ L := Nat.lcm_dvd hd₁ hd₂
  have hML : M.Coprime L :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul k₁ k₂) (hc₁.mul_left hc₂)
  have hMD : M.Coprime D := Nat.Coprime.coprime_dvd_right hDL hML
  have hM : M ∣ Nat.lcm (k₁*d₁) (k₂*d₂) := by
    apply Nat.lcm_dvd
    · exact (dvd_mul_right k₁ d₁).trans (Nat.dvd_lcm_left _ _)
    · exact (dvd_mul_right k₂ d₂).trans (Nat.dvd_lcm_right _ _)
  have hD : D ∣ Nat.lcm (k₁*d₁) (k₂*d₂) := by
    apply Nat.lcm_dvd
    · exact (dvd_mul_left d₁ k₁).trans (Nat.dvd_lcm_left _ _)
    · exact (dvd_mul_left d₂ k₂).trans (Nat.dvd_lcm_right _ _)
  have hsplit : Nat.lcm (k₁*d₁) (k₂*d₂) = M*D := by
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
      · exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
    · exact hMD.mul_dvd_of_dvd_of_dvd hM hD
  rw [hsplit]
  exact (CrossFiber1057.recover_multiplier hML hDL (Nat.lcm_pos hp₁ hp₂)).2

/-- All numerical margins used in the optimized two-pool argument. -/
theorem optimized_parameter_margins :
    ((2083:ℚ)/5000 < 5/12) ∧
    ((337:ℚ)/100 * (2961:ℚ)/10000 < 1) ∧
    (1 < (1001:ℚ)/1000) ∧ ((1001:ℚ)/1000 < (337:ℚ)/100) ∧
    ((1 - (2083:ℚ)/5000)/2 < (73:ℚ)/250) ∧
    ((73:ℚ)/250 < ((2083:ℚ)/5000)*(1 - ((1001:ℚ)/1000)/((337:ℚ)/100))) ∧
    (2*((1:ℚ)/2500) <
      ((2083:ℚ)/5000)*(1 - ((1001:ℚ)/1000)/((337:ℚ)/100)) - ((73:ℚ)/250)) ∧
    (299/100 < 2*(1-(2083:ℚ)/5000)/((73:ℚ)/250)-1) := by
  norm_num

/-- Repeatedly remove identity subproducts until fewer than `D` terms remain. -/
theorem greedy_large_identity {α G : Type*} [DecidableEq α] [CommMonoid G]
    (base : Finset α) (f : α → G) (D : ℕ)
    (short : ∀ T : Finset α, T ⊆ base → D ≤ T.card →
      ∃ U : Finset α, U ⊆ T ∧ U.Nonempty ∧ U.prod f = 1) :
    ∀ S : Finset α, S ⊆ base →
      ∃ U : Finset α, U ⊆ S ∧ S.card < U.card + D ∧ U.prod f = 1 := by
  have aux : ∀ n : ℕ, ∀ S : Finset α, S ⊆ base → S.card = n →
      ∃ U : Finset α, U ⊆ S ∧ S.card < U.card + D ∧ U.prod f = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS hSn
      by_cases hsmall : S.card < D
      · refine ⟨∅, by simp, ?_, by simp⟩
        simpa using hsmall
      · have hlarge : D ≤ S.card := by omega
        obtain ⟨V, hVS, hVnon, hVprod⟩ := short S hS hlarge
        have hpos : 0 < V.card := Finset.card_pos.mpr hVnon
        have hle : V.card ≤ S.card := Finset.card_le_card hVS
        have hlt : (S \ V).card < n := by
          rw [Finset.card_sdiff_of_subset hVS]
          omega
        obtain ⟨W, hWsub, hWcard, hWprod⟩ :=
          ih (S \ V).card hlt (S \ V) (Finset.sdiff_subset.trans hS) rfl
        have hdisj : Disjoint V W := Finset.disjoint_sdiff.mono_right hWsub
        refine ⟨V ∪ W, Finset.union_subset hVS (hWsub.trans Finset.sdiff_subset), ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj]
          rw [Finset.card_sdiff_of_subset hVS] at hWcard
          omega
        · rw [Finset.prod_union hdisj, hVprod, hWprod]
          simp
  intro S hS
  exact aux S.card S hS rfl


#print axioms greedy_large_identity

#print axioms mixed_multiplier_quotient
#print axioms optimized_parameter_margins

#print axioms simultaneous_identity_subset

#print axioms pack_disjoint_identity_blocks
end DistinctResidues1057

/-! A concrete two-multiplier identity example, distinct from the no-mixing example. -/
open CrossFiber1057
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace DistinctResidues1057.FiniteExample
def mixA : ℕ := 859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 * 139 * 10627 * 903211 * 1327 * 28843 * 13123111 * 6007
theorem mixA_lambda : ArithmeticFunction.carmichael mixA = 223092870 := by
  dsimp [mixA]
  rw [
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 * 139 * 10627 * 903211 * 1327 * 28843 * 13123111 : ℕ).Coprime 6007),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 * 139 * 10627 * 903211 * 1327 * 28843 : ℕ).Coprime 13123111),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 * 139 * 10627 * 903211 * 1327 : ℕ).Coprime 28843),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 * 139 * 10627 * 903211 : ℕ).Coprime 1327),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 * 139 * 10627 : ℕ).Coprime 903211),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 * 139 : ℕ).Coprime 10627),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 : ℕ).Coprime 139),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 * 463 : ℕ).Coprime 1193011),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 * 211 : ℕ).Coprime 463),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 * 691 : ℕ).Coprime 211),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 * 72931 : ℕ).Coprime 691),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 * 1123 : ℕ).Coprime 72931),
    ArithmeticFunction.carmichael_mul (by norm_num : (859 : ℕ).Coprime 1123),
    lambda_prime (by norm_num : Nat.Prime 859),
    lambda_prime (by norm_num : Nat.Prime 1123),
    lambda_prime (by norm_num : Nat.Prime 72931),
    lambda_prime (by norm_num : Nat.Prime 691),
    lambda_prime (by norm_num : Nat.Prime 211),
    lambda_prime (by norm_num : Nat.Prime 463),
    lambda_prime (by norm_num : Nat.Prime 1193011),
    lambda_prime (by norm_num : Nat.Prime 139),
    lambda_prime (by norm_num : Nat.Prime 10627),
    lambda_prime (by norm_num : Nat.Prime 903211),
    lambda_prime (by norm_num : Nat.Prime 1327),
    lambda_prime (by norm_num : Nat.Prime 28843),
    lambda_prime (by norm_num : Nat.Prime 13123111),
    lambda_prime (by norm_num : Nat.Prime 6007)]
  norm_num [Nat.lcm]
theorem mixA_carmichael : IsCarmichael mixA := by
  apply (carmichael_iff_lambda _).mpr
  refine ⟨by norm_num [mixA], ?_, ?_⟩
  · dsimp [mixA]
    exact Nat.not_prime_mul (a := 859 * 1123 * 72931 * 691 * 211 * 463 * 1193011 * 139 * 10627 * 903211 * 1327 * 28843 * 13123111) (b := 6007) (by norm_num) (by norm_num)
  · rw [mixA_lambda]
    norm_num [mixA]
def mixB : ℕ := 17497481 * 1289 * 318137 * 18089 * 89 * 12377 * 52361 * 15641
theorem mixB_lambda : ArithmeticFunction.carmichael mixB = 297457160 := by
  dsimp [mixB]
  rw [
    ArithmeticFunction.carmichael_mul (by norm_num : (17497481 * 1289 * 318137 * 18089 * 89 * 12377 * 52361 : ℕ).Coprime 15641),
    ArithmeticFunction.carmichael_mul (by norm_num : (17497481 * 1289 * 318137 * 18089 * 89 * 12377 : ℕ).Coprime 52361),
    ArithmeticFunction.carmichael_mul (by norm_num : (17497481 * 1289 * 318137 * 18089 * 89 : ℕ).Coprime 12377),
    ArithmeticFunction.carmichael_mul (by norm_num : (17497481 * 1289 * 318137 * 18089 : ℕ).Coprime 89),
    ArithmeticFunction.carmichael_mul (by norm_num : (17497481 * 1289 * 318137 : ℕ).Coprime 18089),
    ArithmeticFunction.carmichael_mul (by norm_num : (17497481 * 1289 : ℕ).Coprime 318137),
    ArithmeticFunction.carmichael_mul (by norm_num : (17497481 : ℕ).Coprime 1289),
    lambda_prime (by norm_num : Nat.Prime 17497481),
    lambda_prime (by norm_num : Nat.Prime 1289),
    lambda_prime (by norm_num : Nat.Prime 318137),
    lambda_prime (by norm_num : Nat.Prime 18089),
    lambda_prime (by norm_num : Nat.Prime 89),
    lambda_prime (by norm_num : Nat.Prime 12377),
    lambda_prime (by norm_num : Nat.Prime 52361),
    lambda_prime (by norm_num : Nat.Prime 15641)]
  norm_num [Nat.lcm]
theorem mixB_carmichael : IsCarmichael mixB := by
  apply (carmichael_iff_lambda _).mpr
  refine ⟨by norm_num [mixB], ?_, ?_⟩
  · dsimp [mixB]
    exact Nat.not_prime_mul (a := 17497481 * 1289 * 318137 * 18089 * 89 * 12377 * 52361) (b := 15641) (by norm_num) (by norm_num)
  · rw [mixB_lambda]
    norm_num [mixB]
theorem mix_lambda : ArithmeticFunction.carmichael (mixA * mixB) = 892371480 := by
  rw [ArithmeticFunction.carmichael_mul (by norm_num [mixA, mixB]), mixA_lambda, mixB_lambda]
  norm_num [Nat.lcm]

theorem mix_carmichael : IsCarmichael (mixA * mixB) := by
  apply (carmichael_iff_lambda _).mpr
  refine ⟨by norm_num [mixA, mixB], Nat.not_prime_mul (by norm_num [mixA]) (by norm_num [mixB]), ?_⟩
  rw [mix_lambda]
  norm_num [mixA, mixB]

theorem quotients : ArithmeticFunction.carmichael mixA / Nat.gcd (ArithmeticFunction.carmichael mixA) 37182145 = 6 ∧
    ArithmeticFunction.carmichael mixB / Nat.gcd (ArithmeticFunction.carmichael mixB) 37182145 = 8 ∧
    ArithmeticFunction.carmichael (mixA * mixB) / Nat.gcd (ArithmeticFunction.carmichael (mixA * mixB)) 37182145 = 24 := by
  rw [mixA_lambda, mixB_lambda, mix_lambda]
  norm_num [Nat.gcd]

def supportA : Finset ℕ := {859, 1123, 72931, 691, 211, 463, 1193011, 139, 10627, 903211, 1327, 28843, 13123111, 6007}
theorem supportA_properties :
    ∀ p ∈ supportA, Nat.Prime p ∧ 6 ∣ p - 1 ∧ (p - 1) / 6 ∣ 37182145 := by
  intro p hp
  simp only [supportA, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem supportA_product : supportA.prod id = mixA := by decide
def supportB : Finset ℕ := {17497481, 1289, 318137, 18089, 89, 12377, 52361, 15641}
theorem supportB_properties :
    ∀ p ∈ supportB, Nat.Prime p ∧ 8 ∣ p - 1 ∧ (p - 1) / 8 ∣ 37182145 := by
  intro p hp
  simp only [supportB, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem supportB_product : supportB.prod id = mixB := by decide

theorem support_disjoint : Disjoint supportA supportB := by decide

theorem common_cover : mixA.Coprime mixB ∧ mixA ≡ 1 [MOD 892371480] ∧
    mixB ≡ 1 [MOD 892371480] := by
  norm_num [mixA, mixB, Nat.ModEq]

#print axioms supportA_properties
#print axioms supportB_properties
#print axioms supportA_product
#print axioms supportB_product
#print axioms support_disjoint
#print axioms common_cover

#print axioms mixA_carmichael
#print axioms mixB_carmichael
#print axioms mix_carmichael
#print axioms quotients
end DistinctResidues1057.FiniteExample
