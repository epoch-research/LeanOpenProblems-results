import Submission.MonoidReservoir172

/-!
A support-adaptive finite-group strengthening of the special-case
reservoir theorem. The common support is fixed before the finite group,
its multiplication map, the controlled prime family, and the color are chosen.
This file does not import the conjecture and does not settle it.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace AdaptiveGroup172

open ReservoirSpecial172 MonoidReservoir172

universe u v

/-- A factorial is a common exponent for all groups whose cardinality is
bounded by `K`; the group itself may be chosen afterward. -/
theorem factorial_group_exp (K : ℕ) (M : Type v) [Group M] [Fintype M]
    (hK : Fintype.card M ≤ K) (x : M) : x ^ K.factorial = 1 := by
  have hc : 0 < Fintype.card M := Fintype.card_pos
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hc hK
  rw [ht, pow_mul, pow_card_eq_one]
  simp

/-- One positive exponent works for every monoid with at most `K` elements,
even when the monoid is selected after the exponent. -/
theorem uniform_idempotent_power (K : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ (M : Type v) [Monoid M] [Fintype M],
      Fintype.card M ≤ K → ∀ x : M, x^E * x^E = x^E := by
  classical
  let T := Function.End (Fin K)
  have : Finite T := by dsimp [T, Function.End]; infer_instance
  obtain ⟨E, hE, hT⟩ := FiniteMonoid172.common_idempotent_power (M := T)
  refine ⟨E, hE, ?_⟩
  intro M _ _ hK x
  let enc : M → Fin K := fun z => Fin.castLE hK (Fintype.equivFin M z)
  have henc : Function.Injective enc :=
    (Fin.castLE_injective hK).comp (Fintype.equivFin M).injective
  obtain ⟨dec, hdec⟩ := henc.exists_leftInverse
  let f : T := fun z => enc (x * dec z)
  have hp (n : ℕ) (y : M) : (f^n) (enc y) = enc (x^n * y) := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      rfl
    | succ n ih =>
      rw [pow_succ']
      change f ((f^n) (enc y)) = enc (x^(n+1) * y)
      rw [ih]
      dsimp only [f]
      rw [hdec, pow_succ']
      simp only [mul_assoc]
  have ht := congrFun (hT f) (enc 1)
  change (f^E) ((f^E) (enc 1)) = (f^E) (enc 1) at ht
  rw [hp E 1, hp E (x^E * 1)] at ht
  apply henc
  simpa only [mul_one] using ht

/-- The support is uniform over the actual group, homomorphism, controlled
prime family, and color. The group order has only the fixed bound `K`. -/
theorem adaptive_support_mixed (base : ℕ) (hbase : 2 ≤ base)
    (K r m : ℕ) :
    ∃ S : Finset ℕ,
      ∀ (ι : Type u) (M : Type v) [CommGroup M] [Fintype M], Fintype.card M ≤ K →
      ∀ (psi : ℕ → M), psi 1 = 1 →
        (∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y) →
      ∀ (p : ι → ℕ), (∀ j, Nat.Prime (p j)) → (∀ j, p j ∣ base) →
      ∀ color : Finset ℕ → (ι → ℕ) → M → Fin r,
        ∃ a : Fin m → ℕ, Function.Injective a ∧ (∀ j, 0 < a j) ∧
          (∀ j, base ∣ a j) ∧ ∃ c : Fin r,
          ∀ H : Finset (Finset (Fin m)), H.Nonempty →
            (∀ J ∈ H, J.Nonempty) →
            (∀ J ∈ H, ∀ L ∈ H, J ≠ L → Disjoint J L) →
            (∏ J ∈ H, ∑ j ∈ J, a j).primeFactors = S ∧
            psi (∏ J ∈ H, ∑ j ∈ J, a j) = 1 ∧
            color (∏ J ∈ H, ∑ j ∈ J, a j).primeFactors
              (fun i => padicValNat (p i) (∏ J ∈ H, ∑ j ∈ J, a j))
              (psi (∏ J ∈ H, ∑ j ∈ J, a j)) = c := by
  classical
  let E := K.factorial
  let R := base ^ E
  have hE : 0 < E := Nat.factorial_pos K
  have hbaseR : base ∣ R := dvd_pow_self base hE.ne'
  have hRpos : 0 < R := pow_pos (by omega) E
  have hR : 2 ≤ R := hbase.trans (Nat.le_of_dvd hRpos hbaseR)
  obtain ⟨n, hunions⟩ := FiniteUnions172.finite_unions_fin K m
  obtain ⟨N, hfolk⟩ := FiniteFolkman172.finite_folkman r n
  let S := (reservoir R N * R).primeFactors
  refine ⟨S, ?_⟩
  intro ι M _ _ hK psi hone hmul p hprime hpbase color
  have hpsiR : psi R = 1 := by
    rw [FiniteMonoid172.map_pow psi hone hmul (by omega : 0 < base) E]
    exact factorial_group_exp K M hK (psi base)
  have hk : psi R * psi R = psi R := by rw [hpsiR]; simp
  have habs : ∀ x : ℕ, 0 < x → psi x^E * psi R = psi R := by
    intro x hx
    rw [hpsiR, factorial_group_exp K M hK (psi x)]
    simp
  by_cases hm : 0 < m
  · let theta : ℕ → Fin r := fun t =>
      color S (fun j => t * padicValNat (p j) R) 1
    obtain ⟨e, heinj, hepos, c, hc⟩ := hfolk theta
    have hebound : ∀ i, e i ≤ N := by
      intro i
      have h := (hc {i} (by simp)).1
      simpa using h
    let enc : M → Fin K := fun x => Fin.castLE hK (Fintype.equivFin M x)
    have hencinj : Function.Injective enc :=
      (Fin.castLE_injective hK).comp (Fintype.equivFin M).injective
    let f : Finset (Fin n) → Fin K := fun F => enc (psi (freeFactor R N e F))
    obtain ⟨B, hBne, hBdis, d, hmono⟩ := hunions f
    let i0 : Fin m := ⟨0, hm⟩
    let g : M := psi (freeFactor R N e (B i0))
    have hmonoM : ∀ J : Finset (Fin m), J.Nonempty →
        psi (freeFactor R N e (J.biUnion B)) = g := by
      intro J hJ
      apply hencinj
      have hj := hmono J hJ
      have h0 := hmono {i0} (by simp)
      simpa [f, g] using hj.trans h0.symm
    obtain ⟨a, hainj, hapos, hRdiv, hdata⟩ :=
      blocks_mixed_data psi hone hmul hm hR hE hk habs e heinj hepos hebound
        B hBne hBdis g hmonoM
    have hbasediv : ∀ j, base ∣ a j := fun j => hbaseR.trans (hRdiv j)
    refine ⟨a, hainj, hapos, hbasediv, c, ?_⟩
    intro H hH hne hdis
    obtain ⟨I, hI, hs, hpsi, hv⟩ := hdata H hH hne hdis
    have hvec : (fun j => padicValNat (p j) (∏ J ∈ H, ∑ j ∈ J, a j)) =
        (fun j => (∑ i ∈ I, e i) * padicValNat (p j) R) := by
      funext j
      exact hv (p j) (hprime j) ((hpbase j).trans hbaseR)
    have hpsi1 : psi (∏ J ∈ H, ∑ j ∈ J, a j) = 1 := hpsi.trans hpsiR
    refine ⟨hs, hpsi1, ?_⟩
    rw [hs, hpsi1, hvec]
    exact (hc I hI).2
  · have hm0 : m = 0 := by omega
    subst m
    let a : Fin 0 → ℕ := Fin.elim0
    refine ⟨a, ?_, ?_, ?_, color S (fun _ => 0) 1, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro H hH hne hdis
      obtain ⟨J, hJ⟩ := hH
      obtain ⟨i, hi⟩ := hne J hJ
      exact Fin.elim0 i

/-- Exact finite-set formulation, allowing the modulus, prime family,
group, multiplicative homomorphism, and color to be chosen after `S`.
The modulus and all controlled primes must divide the prechosen base. -/
theorem adaptive_support_finite (base : ℕ) (hbase : 2 ≤ base) (K r m : ℕ) :
    ∃ S : Finset ℕ,
      ∀ (ι : Type u) (M : Type v) [CommGroup M] [Fintype M], Fintype.card M ≤ K →
      ∀ (psi : ℕ → M), psi 1 = 1 →
        (∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y) →
      ∀ (p : ι → ℕ), (∀ j, Nat.Prime (p j)) → (∀ j, p j ∣ base) →
      ∀ q : ℕ, q ∣ base →
      ∀ color : ℕ → Finset ℕ → (ι → ℕ) → M → Fin r,
        ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x ∧ base ∣ x) ∧ ∃ c : Fin r,
          ∀ T : Finset A, T.Nonempty →
            (∑ x ∈ T, (x : ℕ)).primeFactors = S ∧
            (∏ x ∈ T, (x : ℕ)).primeFactors = S ∧
            psi (∑ x ∈ T, (x : ℕ)) = 1 ∧
            psi (∏ x ∈ T, (x : ℕ)) = 1 ∧
            color ((∑ x ∈ T, (x : ℕ)) % q) (∑ x ∈ T, (x : ℕ)).primeFactors
              (fun j => padicValNat (p j) (∑ x ∈ T, (x : ℕ)))
              (psi (∑ x ∈ T, (x : ℕ))) = c ∧
            color ((∏ x ∈ T, (x : ℕ)) % q) (∏ x ∈ T, (x : ℕ)).primeFactors
              (fun j => padicValNat (p j) (∏ x ∈ T, (x : ℕ)))
              (psi (∏ x ∈ T, (x : ℕ))) = c := by
  classical
  obtain ⟨S, hS⟩ := adaptive_support_mixed.{u,v} base hbase K r m
  refine ⟨S, ?_⟩
  intro ι M _ _ hK psi hone hmul p hprime hpbase q hqbase color
  obtain ⟨a, hainj, hapos, hadiv, c, hmono⟩ :=
    hS ι M hK psi hone hmul p hprime hpbase (color 0)
  let chi : ℕ → Finset ℕ × M × Fin r × ℕ := fun n =>
    (n.primeFactors, psi n,
      color (n % q) n.primeFactors (fun j => padicValNat (p j) n) (psi n), n % base)
  have hmixed : ∀ H : Finset (Finset (Fin m)), H.Nonempty →
      (∀ F ∈ H, F.Nonempty) →
      (∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) →
      chi (∏ F ∈ H, ∑ i ∈ F, a i) = (S, 1, c, 0) := by
    intro H hH hne hdis
    have h := hmono H hH hne hdis
    have hdivprod : base ∣ ∏ F ∈ H, ∑ i ∈ F, a i := by
      obtain ⟨F, hF⟩ := hH
      have hdivsum : base ∣ ∑ i ∈ F, a i :=
        Finset.dvd_sum (fun i _ => hadiv i)
      exact hdivsum.trans (Finset.dvd_prod_of_mem (fun G => ∑ i ∈ G, a i) hF)
    have hqdiv : q ∣ ∏ F ∈ H, ∑ i ∈ F, a i := hqbase.trans hdivprod
    have hcol : color ((∏ F ∈ H, ∑ i ∈ F, a i) % q)
        (∏ F ∈ H, ∑ i ∈ F, a i).primeFactors
        (fun j => padicValNat (p j) (∏ F ∈ H, ∑ i ∈ F, a i))
        (psi (∏ F ∈ H, ∑ i ∈ F, a i)) = c := by
      simpa only [Nat.mod_eq_zero_of_dvd hqdiv] using h.2.2
    exact Prod.ext h.1 (Prod.ext h.2.1
      (Prod.ext hcol (Nat.mod_eq_zero_of_dvd hdivprod)))
  have hsp : ∀ F : Finset (Fin m), F.Nonempty →
      chi (∑ i ∈ F, a i) = (S, 1, c, 0) ∧
      chi (∏ i ∈ F, a i) = (S, 1, c, 0) := by
    intro F hF
    exact mixed_to_sums_products a chi (S, 1, c, 0) hmixed F hF
  obtain ⟨A, hcard, hpos, hcolor⟩ :=
    finite_indexed_to_finset chi a hainj hapos (S, 1, c, 0) hsp
  refine ⟨A, hcard, ?_, c, ?_⟩
  · intro x hx
    let y : A := ⟨x, hx⟩
    have hs := (hcolor {y} (by simp)).1
    have hmod := congrArg (fun z : Finset ℕ × M × Fin r × ℕ => z.2.2.2) hs
    have hmodx : x % base = 0 := by simpa [chi, y] using hmod
    exact ⟨hpos x hx, Nat.dvd_of_mod_eq_zero hmodx⟩
  · intro T hT
    obtain ⟨hs, hp⟩ := hcolor T hT
    exact ⟨congrArg Prod.fst hs, congrArg Prod.fst hp,
      congrArg (fun z : Finset ℕ × M × Fin r × ℕ => z.2.1) hs,
      congrArg (fun z : Finset ℕ × M × Fin r × ℕ => z.2.1) hp,
      congrArg (fun z : Finset ℕ × M × Fin r × ℕ => z.2.2.1) hs,
      congrArg (fun z : Finset ℕ × M × Fin r × ℕ => z.2.2.1) hp⟩

#print axioms uniform_idempotent_power
#print axioms factorial_group_exp
#print axioms adaptive_support_mixed
#print axioms adaptive_support_finite
end AdaptiveGroup172
