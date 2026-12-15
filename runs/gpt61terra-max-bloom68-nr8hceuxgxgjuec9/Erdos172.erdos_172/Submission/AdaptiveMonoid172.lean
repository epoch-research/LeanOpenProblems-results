import Submission.AdaptiveGroup172

/-! A support-adaptive finite-monoid reservoir, independent of the conjecture. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace AdaptiveMonoid172

open ReservoirSpecial172 MonoidReservoir172
universe u v

/-- Correct the common value by a reservoir-supported saturation factor. -/
theorem corrected_value_sat {M : Type*} [CommMonoid M] (psi : ℕ → M)
    (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (E : ℕ) (hE : 0 < E) (R z : ℕ) (hR : 0 < R) (hz : 0 < z)
    (hk : psi R * psi R = psi R)
    (v0 v t : ℕ) (hv0 : 0 < v0) (hv : 0 < v) (ht : 0 < t)
    (habs : psi v0^E * psi z = psi z) (hcolor : psi v = psi v0) :
    psi ((z * v0^(E-1)) * (R^t * v)) = psi z * psi R := by
  have hidem : IsIdempotentElem (psi R) := hk
  have hpow : (psi R)^t = psi R := hidem.pow_eq ht.ne'
  have hgt : E-1+1 = E := by omega
  have hp0 := FiniteMonoid172.map_pow psi hone hmul hv0 (E-1)
  have hpR := FiniteMonoid172.map_pow psi hone hmul hR t
  have hpowE : (psi v0)^E = (psi v0)^(E-1) * psi v0 := by
    calc
      (psi v0)^E = (psi v0)^(E-1+1) := by rw [hgt]
      _ = (psi v0)^(E-1) * psi v0 := pow_succ _ _
  calc
    psi ((z * v0^(E-1)) * (R^t * v)) =
        (psi z * (psi v0)^(E-1)) * (psi R * psi v0) := by
      rw [hmul _ _ (mul_pos hz (pow_pos hv0 _)) (mul_pos (pow_pos hR _) hv),
        hmul _ _ hz (pow_pos hv0 _), hp0,
        hmul _ _ (pow_pos hR _) hv, hpR, hpow, hcolor]
    _ = (psi v0)^E * psi z * psi R := by rw [hpowE]; ac_rfl
    _ = psi z * psi R := by rw [habs]

/-- Divisibility lets an idempotent power absorb another power. -/
theorem power_absorbs_of_dvd {M : Type*} [CommMonoid M] (psi : ℕ → M)
    (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (E U v : ℕ) (hU : 0 < U) (hv : 0 < v) (hdvd : v ∣ U)
    (hidem : ∀ x : M, x^E * x^E = x^E) :
    psi v^E * psi (U^E) = psi (U^E) := by
  obtain ⟨w, hw⟩ := hdvd
  have hwpos : 0 < w := by
    have hh := hU
    rw [hw] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hmap : psi U = psi v * psi w := by rw [hw, hmul v w hv hwpos]
  rw [FiniteMonoid172.map_pow psi hone hmul hU E, hmap, mul_pow]
  calc
    psi v^E * (psi v^E * psi w^E) = (psi v^E * psi v^E) * psi w^E := by rw [mul_assoc]
    _ = psi v^E * psi w^E := by rw [hidem]

theorem blocks_mixed_data_sat {M : Type*} [CommMonoid M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    {n m R N E z : ℕ} (hm : 0 < m) (hR : 2 ≤ R) (hE : 0 < E)
    (hzpos : 0 < z) (hzcop : z.Coprime R)
    (hzsub : z.primeFactors ⊆ (reservoir R N).primeFactors)
    (hzidem : psi z * psi z = psi z) (hk : psi R * psi R = psi R)
    (habs : ∀ x : ℕ, 0 < x → x ∣ (reservoir R N)^2 → psi x^E * psi z = psi z)
    (e : Fin n → ℕ) (heinj : Function.Injective e) (hepos : ∀ i, 0 < e i)
    (hebound : ∀ i, e i ≤ N) (B : Fin m → Finset (Fin n))
    (hBne : ∀ j, (B j).Nonempty)
    (hBdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (g : M) (hmono : ∀ J : Finset (Fin m), J.Nonempty →
      psi (freeFactor R N e (J.biUnion B)) = g) :
    ∃ a : Fin m → ℕ, Function.Injective a ∧ (∀ j, 0 < a j) ∧
      (∀ j, R ∣ a j) ∧ ∀ H : Finset (Finset (Fin m)), H.Nonempty →
        (∀ J ∈ H, J.Nonempty) →
        (∀ J ∈ H, ∀ K ∈ H, J ≠ K → Disjoint J K) →
        ∃ I : Finset (Fin n), I.Nonempty ∧
          (∏ J ∈ H, ∑ j ∈ J, a j).primeFactors = (reservoir R N * R).primeFactors ∧
          psi (∏ J ∈ H, ∑ j ∈ J, a j) = psi z * psi R ∧
          ∀ p, Nat.Prime p → p ∣ R →
            padicValNat p (∏ J ∈ H, ∑ j ∈ J, a j) =
              (∑ i ∈ I, e i) * padicValNat p R := by
  classical
  let i0 : Fin m := ⟨0, hm⟩
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := hBne i0
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  let v0 := freeFactor R N e (B i0)
  let d := z * v0^(E-1)
  let b : Fin n → ℕ := fun i => reservoir R N * R^(e i)
  let a : Fin m → ℕ := fun j => d * ∑ i ∈ B j, b i
  have hv0pos : 0 < v0 := freeFactor_pos R N e (B i0)
  have hv0g : psi v0 = g := by
    have ht := hmono {i0} (by simp)
    simpa [v0] using ht
  have hv0dvd : v0 ∣ (reservoir R N)^2 := by
    change reservoir R N * cofactor R ((B i0).image e) ∣ _
    rw [pow_two]
    exact mul_dvd_mul_left _ (cofactor_image_dvd e hebound (B i0))
  have hdpos : 0 < d := mul_pos hzpos (pow_pos hv0pos _)
  have hdcop : d.Coprime R := hzcop.mul_left ((freeFactor_coprime R N e (B i0)).pow_left (E-1))
  have hdsub : d.primeFactors ⊆ (reservoir R N).primeFactors := by
    have hvsub : (v0^(E-1)).primeFactors ⊆ (reservoir R N).primeFactors := by
      by_cases hz : E-1 = 0
      · simp [hz]
      · rw [Nat.primeFactors_pow v0 hz]
        exact freeFactor_support_subset e hebound (B i0)
    rw [show d = z * v0^(E-1) from rfl,
      Nat.primeFactors_mul hzpos.ne' (pow_pos hv0pos _).ne']
    exact Finset.union_subset hzsub hvsub
  have hbpos : ∀ i, 0 < b i := by
    intro i
    exact mul_pos (reservoir_pos R N) (pow_pos (by omega) _)
  have hapos : ∀ j, 0 < a j := by
    intro j
    exact mul_pos hdpos (Finset.sum_pos (fun i hi => hbpos i) (hBne j))
  have hadiv : ∀ j, R ∣ a j := by
    intro j
    change R ∣ d * ∑ i ∈ B j, reservoir R N * R^(e i)
    apply dvd_mul_of_dvd_right _ d
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (dvd_pow_self R (hepos i).ne') (reservoir R N)
  have hunion (J : Finset (Fin m)) (hJ : J.Nonempty) : (J.biUnion B).Nonempty :=
    biUnion_nonempty J hJ B (fun j hj => hBne j)
  have hJdata (J : Finset (Fin m)) (hJ : J.Nonempty) :
      (∑ j ∈ J, a j).primeFactors = (reservoir R N * R).primeFactors ∧
      psi (∑ j ∈ J, a j) = psi z * psi R ∧
      ∀ p, Nat.Prime p → p ∣ R →
        padicValNat p (∑ j ∈ J, a j) =
          ((J.biUnion B).image e).min' (Finset.image_nonempty.mpr (hunion J hJ)) *
            padicValNat p R := by
    have hF := hunion J hJ
    have hsum : (∑ j ∈ J, a j) = d * ∑ i ∈ J.biUnion B, b i :=
      sum_block_sums J B hBdis b d
    have hscale := scaled_sum_data e heinj hepos hebound hR hdpos hdsub hdcop
      (J.biUnion B) hF
    have hminpos : 0 < ((J.biUnion B).image e).min' (Finset.image_nonempty.mpr hF) := by
      have hmem := Finset.min'_mem ((J.biUnion B).image e) (Finset.image_nonempty.mpr hF)
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
      rw [← heq]
      exact hepos i
    constructor
    · rw [hsum]
      exact hscale.1
    constructor
    · rw [hsum]
      change psi (d * (∑ i ∈ J.biUnion B, reservoir R N * R^(e i))) = psi z * psi R
      rw [sum_eq_freeFactor e heinj (J.biUnion B) hF]
      apply corrected_value_sat psi hone hmul E hE R z (by omega) hzpos hk
        v0 (freeFactor R N e (J.biUnion B)) _ hv0pos
        (freeFactor_pos R N e _) hminpos (habs v0 hv0pos hv0dvd)
      exact (hmono J hJ).trans hv0g.symm
    · intro p hp hpR
      rw [hsum]
      exact hscale.2 p hp hpR
  have hainj : Function.Injective a := by
    obtain ⟨q, hq, hqR⟩ := Nat.exists_prime_and_dvd (show R ≠ 1 by omega)
    have hvalpos : 0 < padicValNat q R := by
      have hnz : padicValNat q R ≠ 0 := by
        intro hz
        rcases padicValNat.eq_zero_iff.mp hz with hq1 | hR0 | hnot
        · exact hq.ne_one hq1
        · omega
        · exact hnot hqR
      omega
    intro i j hij
    have hvi : padicValNat q (a i) =
        e (leastIndex hnpos e (B i)) * padicValNat q R := by
      have ht := (hJdata {i} (by simp)).2.2 q hq hqR
      have hmin := (leastIndex_spec hnpos e (B i) (hBne i)).2
      simpa only [Finset.singleton_biUnion, Finset.sum_singleton, ← hmin] using ht
    have hvj : padicValNat q (a j) =
        e (leastIndex hnpos e (B j)) * padicValNat q R := by
      have ht := (hJdata {j} (by simp)).2.2 q hq hqR
      have hmin := (leastIndex_spec hnpos e (B j) (hBne j)).2
      simpa only [Finset.singleton_biUnion, Finset.sum_singleton, ← hmin] using ht
    have hv := congrArg (padicValNat q) hij
    rw [hvi, hvj] at hv
    have heq := Nat.mul_right_cancel hvalpos hv
    have hidx := heinj heq
    by_contra hneij
    have hi := (leastIndex_spec hnpos e (B i) (hBne i)).1
    have hj := (leastIndex_spec hnpos e (B j) (hBne j)).1
    exact (Finset.disjoint_left.mp (hBdis i j hneij) hi) (by simpa [hidx] using hj)
  refine ⟨a, hainj, hapos, hadiv, ?_⟩
  intro H hH hne hdis
  let pick : Finset (Fin m) → Fin n := fun J => leastIndex hnpos e (J.biUnion B)
  have hpickmem : ∀ J ∈ H, pick J ∈ J.biUnion B := by
    intro J hJ
    exact (leastIndex_spec hnpos e (J.biUnion B) (hunion J (hne J hJ))).1
  have hpickinj : Set.InjOn pick H := by
    intro J hJ K hK hJK
    by_contra hneJK
    have hd := biUnion_disjoint J K (hdis J hJ K hK hneJK) B hBdis
    exact (Finset.disjoint_left.mp hd (hpickmem J hJ)) (by simpa [hJK] using hpickmem K hK)
  let I := H.image pick
  have hI : I.Nonempty := Finset.image_nonempty.mpr hH
  let out (J : Finset (Fin m)) := ∑ j ∈ J, a j
  have houtpos : ∀ J ∈ H, 0 < out J := by
    intro J hJ
    exact Finset.sum_pos (fun j hj => hapos j) (hne J hJ)
  have hsupp : (∏ J ∈ H, out J).primeFactors = (reservoir R N * R).primeFactors := by
    apply SupportArithmetic172.support_product_constant H hH out
    intro J hJ
    exact ⟨(houtpos J hJ).ne', (hJdata J (hne J hJ)).1⟩
  have hpsi : psi (∏ J ∈ H, out J) = psi z * psi R := by
    rw [FiniteMonoid172.map_finset_prod psi hone hmul H out houtpos]
    have hconst : (∏ J ∈ H, psi (out J)) = (psi z * psi R)^H.card := by
      rw [Finset.prod_congr rfl (fun J hJ => (hJdata J (hne J hJ)).2.1)]
      exact Finset.prod_const _
    rw [hconst]
    exact ((show IsIdempotentElem (psi z) from hzidem).mul
      (show IsIdempotentElem (psi R) from hk)).pow_eq (Finset.card_ne_zero.mpr hH)
  refine ⟨I, hI, hsupp, hpsi, ?_⟩
  intro p hp hpR
  let : Fact (Nat.Prime p) := ⟨hp⟩
  change padicValNat p (∏ J ∈ H, out J) = (∑ i ∈ I, e i) * padicValNat p R
  rw [ValuationColors172.valuation_finset_prod H out (fun J hJ => (houtpos J hJ).ne')]
  have hval : ∀ J ∈ H, padicValNat p (out J) = e (pick J) * padicValNat p R := by
    intro J hJ
    have ht := (hJdata J (hne J hJ)).2.2 p hp hpR
    simpa only [← (leastIndex_spec hnpos e (J.biUnion B) (hunion J (hne J hJ))).2] using ht
  rw [Finset.sum_congr rfl hval, ← Finset.sum_mul]
  dsimp [I]
  rw [Finset.sum_image hpickinj]


/-- One support works for every bounded finite commutative monoid selected
after the support, every multiplicative map, every family of controlled
prime valuations, and every finite coloring. The target idempotent may depend
on the map but is selected before the prime family and the color. -/
theorem adaptive_monoid_support_mixed (base : ℕ) (hbase : 2 ≤ base)
    (K r m : ℕ) :
    ∃ S : Finset ℕ,
      ∀ (M : Type v) [CommMonoid M] [Fintype M], Fintype.card M ≤ K →
      ∀ (psi : ℕ → M), psi 1 = 1 →
        (∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y) →
      ∃ k : M, k*k = k ∧
      ∀ (ι : Type u) (p : ι → ℕ), (∀ j, Nat.Prime (p j)) → (∀ j, p j ∣ base) →
      ∀ color : Finset ℕ → (ι → ℕ) → M → Fin r,
        ∃ a : Fin m → ℕ, Function.Injective a ∧ (∀ j, 0 < a j) ∧
          (∀ j, base ∣ a j) ∧ ∃ c : Fin r,
          ∀ H : Finset (Finset (Fin m)), H.Nonempty →
            (∀ J ∈ H, J.Nonempty) →
            (∀ J ∈ H, ∀ L ∈ H, J ≠ L → Disjoint J L) →
            (∏ J ∈ H, ∑ j ∈ J, a j).primeFactors = S ∧
            psi (∏ J ∈ H, ∑ j ∈ J, a j) = k ∧
            color (∏ J ∈ H, ∑ j ∈ J, a j).primeFactors
              (fun i => padicValNat (p i) (∏ J ∈ H, ∑ j ∈ J, a j))
              (psi (∏ J ∈ H, ∑ j ∈ J, a j)) = c := by
  classical
  obtain ⟨E, hE, hEall⟩ := AdaptiveGroup172.uniform_idempotent_power.{v} K
  let R := base ^ E
  have hbaseR : base ∣ R := dvd_pow_self base hE.ne'
  have hRpos : 0 < R := pow_pos (by omega) E
  have hR : 2 ≤ R := hbase.trans (Nat.le_of_dvd hRpos hbaseR)
  obtain ⟨n, hunions⟩ := FiniteUnions172.finite_unions_fin K m
  obtain ⟨N, hfolk⟩ := FiniteFolkman172.finite_folkman r n
  let U := reservoir R N
  let z := (U^2)^E
  have hUpos : 0 < U := reservoir_pos R N
  have hzpos : 0 < z := pow_pos (pow_pos hUpos 2) E
  have hzcop : z.Coprime R := by
    exact ((reservoir_coprime R N).pow_left 2).pow_left E
  have hzsub : z.primeFactors ⊆ U.primeFactors := by
    change ((U^2)^E).primeFactors ⊆ U.primeFactors
    rw [Nat.primeFactors_pow (U^2) hE.ne', Nat.primeFactors_pow U (by decide : 2 ≠ 0)]
  let S := (U * R).primeFactors
  refine ⟨S, ?_⟩
  intro M _ _ hK psi hone hmul
  have hkR : psi R * psi R = psi R := by
    rw [FiniteMonoid172.map_pow psi hone hmul (by omega : 0 < base) E]
    exact hEall M hK (psi base)
  have hkz : psi z * psi z = psi z := by
    rw [show z = (U^2)^E from rfl,
      FiniteMonoid172.map_pow psi hone hmul (pow_pos hUpos 2) E]
    exact hEall M hK (psi (U^2))
  have habs : ∀ x : ℕ, 0 < x → x ∣ (reservoir R N)^2 →
      psi x^E * psi z = psi z := by
    intro x hx hdvd
    exact power_absorbs_of_dvd psi hone hmul E (U^2) x
      (pow_pos hUpos 2) hx hdvd (hEall M hK)
  let k : M := psi z * psi R
  have hk : k*k = k :=
    (show IsIdempotentElem (psi z) from hkz).mul (show IsIdempotentElem (psi R) from hkR)
  refine ⟨k, hk, ?_⟩
  intro ι p hprime hpbase color
  by_cases hm : 0 < m
  · let theta : ℕ → Fin r := fun t =>
      color S (fun j => t * padicValNat (p j) R) k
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
      blocks_mixed_data_sat psi hone hmul hm hR hE hzpos hzcop hzsub hkz hkR habs
        e heinj hepos hebound B hBne hBdis g hmonoM
    have hbasediv : ∀ j, base ∣ a j := fun j => hbaseR.trans (hRdiv j)
    refine ⟨a, hainj, hapos, hbasediv, c, ?_⟩
    intro H hH hne hdis
    obtain ⟨I, hI, hs, hpsi, hv⟩ := hdata H hH hne hdis
    have hvec : (fun j => padicValNat (p j) (∏ J ∈ H, ∑ j ∈ J, a j)) =
        (fun j => (∑ i ∈ I, e i) * padicValNat (p j) R) := by
      funext j
      exact hv (p j) (hprime j) ((hpbase j).trans hbaseR)
    refine ⟨hs, hpsi, ?_⟩
    rw [hs, hpsi, hvec]
    exact (hc I hI).2
  · have hm0 : m = 0 := by omega
    subst m
    let a : Fin 0 → ℕ := Fin.elim0
    refine ⟨a, ?_, ?_, ?_, color S (fun _ => 0) k, ?_⟩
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

theorem adaptive_monoid_support_finite (base : ℕ) (hbase : 2 ≤ base) (K r m : ℕ) :
    ∃ S : Finset ℕ,
      ∀ (M : Type v) [CommMonoid M] [Fintype M], Fintype.card M ≤ K →
      ∀ (psi : ℕ → M), psi 1 = 1 →
        (∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y) →
      ∃ k : M, k*k = k ∧
      ∀ (ι : Type u) (p : ι → ℕ), (∀ j, Nat.Prime (p j)) → (∀ j, p j ∣ base) →
      ∀ q : ℕ, q ∣ base →
      ∀ color : ℕ → Finset ℕ → (ι → ℕ) → M → Fin r,
        ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x ∧ base ∣ x) ∧ ∃ c : Fin r,
          ∀ T : Finset A, T.Nonempty →
            (∑ x ∈ T, (x : ℕ)).primeFactors = S ∧
            (∏ x ∈ T, (x : ℕ)).primeFactors = S ∧
            psi (∑ x ∈ T, (x : ℕ)) = k ∧
            psi (∏ x ∈ T, (x : ℕ)) = k ∧
            color ((∑ x ∈ T, (x : ℕ)) % q) (∑ x ∈ T, (x : ℕ)).primeFactors
              (fun j => padicValNat (p j) (∑ x ∈ T, (x : ℕ)))
              (psi (∑ x ∈ T, (x : ℕ))) = c ∧
            color ((∏ x ∈ T, (x : ℕ)) % q) (∏ x ∈ T, (x : ℕ)).primeFactors
              (fun j => padicValNat (p j) (∏ x ∈ T, (x : ℕ)))
              (psi (∏ x ∈ T, (x : ℕ))) = c := by
  classical
  obtain ⟨S, hS⟩ := adaptive_monoid_support_mixed.{u,v} base hbase K r m
  refine ⟨S, ?_⟩
  intro M _ _ hK psi hone hmul
  obtain ⟨k, hk, hSk⟩ := hS M hK psi hone hmul
  refine ⟨k, hk, ?_⟩
  intro ι p hprime hpbase q hqbase color
  obtain ⟨a, hainj, hapos, hadiv, c, hmono⟩ :=
    hSk ι p hprime hpbase (color 0)
  let chi : ℕ → Finset ℕ × M × Fin r × ℕ := fun n =>
    (n.primeFactors, psi n,
      color (n % q) n.primeFactors (fun j => padicValNat (p j) n) (psi n), n % base)
  have hmixed : ∀ H : Finset (Finset (Fin m)), H.Nonempty →
      (∀ F ∈ H, F.Nonempty) →
      (∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) →
      chi (∏ F ∈ H, ∑ i ∈ F, a i) = (S, k, c, 0) := by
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
      chi (∑ i ∈ F, a i) = (S, k, c, 0) ∧
      chi (∏ i ∈ F, a i) = (S, k, c, 0) := by
    intro F hF
    exact mixed_to_sums_products a chi (S, k, c, 0) hmixed F hF
  obtain ⟨A, hcard, hpos, hcolor⟩ :=
    finite_indexed_to_finset chi a hainj hapos (S, k, c, 0) hsp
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

#print axioms adaptive_monoid_support_finite
#print axioms adaptive_monoid_support_mixed
#print axioms power_absorbs_of_dvd
#print axioms blocks_mixed_data_sat
#print axioms corrected_value_sat
end AdaptiveMonoid172
