import Mathlib
import Submission.FiniteMonoid172
import Submission.FiniteUnions172
import Submission.ReservoirSpecial172

/-!
A kernel-checked finite-monoid enhancement of the prime-support reservoir.
All statements here are independent of the unrestricted sum-product
conjecture; `Submission/Spec.lean` is not imported.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace MonoidReservoir172

open ReservoirSpecial172

/-- The part of a scaled sum coprime to `R`. -/
def freeFactor {n : ℕ} (R N : ℕ) (e : Fin n → ℕ) (F : Finset (Fin n)) : ℕ :=
  reservoir R N * cofactor R (F.image e)

theorem freeFactor_pos {n : ℕ} (R N : ℕ) (e : Fin n → ℕ) (F : Finset (Fin n)) :
    0 < freeFactor R N e F := by
  exact mul_pos (reservoir_pos R N) (cofactor_pos R (F.image e))

theorem freeFactor_coprime {n : ℕ} (R N : ℕ) (e : Fin n → ℕ) (F : Finset (Fin n)) :
    (freeFactor R N e F).Coprime R := by
  exact (reservoir_coprime R N).mul_left (cofactor_coprime R (F.image e))

theorem cofactor_image_dvd {n R N : ℕ} (e : Fin n → ℕ) (hebound : ∀ i, e i ≤ N)
    (F : Finset (Fin n)) : cofactor R (F.image e) ∣ reservoir R N := by
  apply cofactor_dvd_reservoir
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  apply Finset.mem_range.mpr
  have := hebound i
  omega

theorem freeFactor_support_subset {n R N : ℕ} (e : Fin n → ℕ)
    (hebound : ∀ i, e i ≤ N) (F : Finset (Fin n)) :
    (freeFactor R N e F).primeFactors ⊆ (reservoir R N).primeFactors := by
  have hU : reservoir R N ≠ 0 := (reservoir_pos R N).ne'
  have hu : cofactor R (F.image e) ≠ 0 := (cofactor_pos R _).ne'
  rw [freeFactor, Nat.primeFactors_mul hU hu]
  exact Finset.union_subset (Finset.Subset.rfl)
    (Nat.primeFactors_mono (cofactor_image_dvd e hebound F) hU)

/-- Factor a nonempty sum into its least power of `R` and its `R`-free factor. -/
theorem sum_eq_freeFactor {n R N : ℕ} (e : Fin n → ℕ) (heinj : Function.Injective e)
    (F : Finset (Fin n)) (hF : F.Nonempty) :
    (∑ i ∈ F, reservoir R N * R^(e i)) =
      R^((F.image e).min' (Finset.image_nonempty.mpr hF)) * freeFactor R N e F := by
  have hE : (F.image e).Nonempty := Finset.image_nonempty.mpr hF
  have himage : (∑ k ∈ F.image e, R^k) = ∑ i ∈ F, R^(e i) :=
    Finset.sum_image heinj.injOn
  calc
    (∑ i ∈ F, reservoir R N * R^(e i)) = reservoir R N * (∑ i ∈ F, R^(e i)) :=
      (Finset.mul_sum F (fun i => R^(e i)) (reservoir R N)).symm
    _ = reservoir R N * (∑ k ∈ F.image e, R^k) := by rw [himage]
    _ = R^((F.image e).min' hE) * freeFactor R N e F := by
      rw [← cofactor_factor R (F.image e) hE]
      simp only [freeFactor]
      ac_rfl

/-- Scaling by a positive `R`-coprime factor with support inside the
reservoir preserves the common support and all valuations at primes of `R`. -/
theorem scale_support_and_val {d U R x : ℕ} (hdpos : 0 < d) (hUpos : 0 < U)
    (hRpos : 0 < R) (hxpos : 0 < x) (hdsub : d.primeFactors ⊆ U.primeFactors)
    (hdcop : d.Coprime R) (hsupp : x.primeFactors = (U*R).primeFactors) :
    (d*x).primeFactors = (U*R).primeFactors ∧
      ∀ p, Nat.Prime p → p ∣ R → padicValNat p (d*x) = padicValNat p x := by
  have hdsubS : d.primeFactors ⊆ (U*R).primeFactors :=
    hdsub.trans (Nat.primeFactors_mono (Nat.dvd_mul_right U R)
      (mul_ne_zero hUpos.ne' hRpos.ne'))
  constructor
  · rw [Nat.primeFactors_mul hdpos.ne' hxpos.ne', hsupp]
    ext q
    simp only [Finset.mem_union]
    exact ⟨fun h => h.elim (fun hq => hdsubS hq) id, Or.inr⟩
  · intro p hp hpR
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have hnp : ¬ p ∣ d := by
      intro hpd
      have hp1 : p ∣ 1 := by
        have h := Nat.dvd_gcd hpd hpR
        simpa [hdcop.gcd_eq_one] using h
      exact hp.not_dvd_one hp1
    rw [padicValNat.mul hdpos.ne' hxpos.ne', padicValNat.eq_zero_of_not_dvd hnp,
      zero_add]

/-- The scaled sums retain the reserved support and their least-exponent
valuation formulas. -/
theorem scaled_sum_data {n R N d : ℕ} (e : Fin n → ℕ)
    (heinj : Function.Injective e) (hepos : ∀ i, 0 < e i)
    (hebound : ∀ i, e i ≤ N) (hR : 2 ≤ R) (hdpos : 0 < d)
    (hdsub : d.primeFactors ⊆ (reservoir R N).primeFactors)
    (hdcop : d.Coprime R) (F : Finset (Fin n)) (hF : F.Nonempty) :
    (d * (∑ i ∈ F, reservoir R N * R^(e i))).primeFactors =
      (reservoir R N * R).primeFactors ∧
    ∀ p, Nat.Prime p → p ∣ R →
      padicValNat p (d * (∑ i ∈ F, reservoir R N * R^(e i))) =
        (F.image e).min' (Finset.image_nonempty.mpr hF) * padicValNat p R := by
  have hsumpos : 0 < ∑ i ∈ F, reservoir R N * R^(e i) :=
    Finset.sum_pos (fun i hi => mul_pos (reservoir_pos R N) (pow_pos (by omega) _)) hF
  have ht := sum_support_formula e heinj hepos hebound hR F hF
  have hs := scale_support_and_val hdpos (reservoir_pos R N) (by omega) hsumpos
    hdsub hdcop ht.1
  refine ⟨hs.1, ?_⟩
  intro p hp hpR
  rw [hs.2 p hp hpR]
  exact ht.2 p hp hpR

/-- A nonempty union of nonempty blocks is nonempty. -/
theorem biUnion_nonempty {α β : Type*} [DecidableEq β]
    (J : Finset α) (hJ : J.Nonempty) (B : α → Finset β)
    (hB : ∀ j ∈ J, (B j).Nonempty) : (J.biUnion B).Nonempty := by
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨x, hx⟩ := hB j hj
  exact ⟨x, Finset.mem_biUnion.mpr ⟨j, hj, hx⟩⟩

/-- Disjoint sets of indices give disjoint unions of pairwise disjoint blocks. -/
theorem biUnion_disjoint {α β : Type*} [DecidableEq β]
    (J K : Finset α) (hJK : Disjoint J K) (B : α → Finset β)
    (hBdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    Disjoint (J.biUnion B) (K.biUnion B) := by
  apply Finset.disjoint_left.mpr
  intro x hxJ hxK
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxJ
  obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hxK
  have hjk : j ≠ k := by
    intro heq
    subst k
    exact (Finset.disjoint_left.mp hJK hj) hk
  exact (Finset.disjoint_left.mp (hBdis j k hjk) hxj) hxk

/-- The sum of disjoint block sums is the sum over their union. -/
theorem sum_block_sums {α β : Type*} [DecidableEq β]
    (J : Finset α) (B : α → Finset β)
    (hBdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (b : β → ℕ) (d : ℕ) :
    (∑ j ∈ J, d * (∑ i ∈ B j, b i)) = d * ∑ i ∈ J.biUnion B, b i := by
  have hp : (↑J : Set α).PairwiseDisjoint B := by
    intro i hi j hj hij
    exact hBdis i j hij
  calc
    (∑ j ∈ J, d * (∑ i ∈ B j, b i)) = d * (∑ j ∈ J, ∑ i ∈ B j, b i) :=
      (Finset.mul_sum J (fun j => ∑ i ∈ B j, b i) d).symm
    _ = d * (∑ i ∈ J.biUnion B, b i) := by rw [Finset.sum_biUnion hp]

/-- A correction by a coprime factor forces the fixed absorbing idempotent. -/
theorem corrected_value {M : Type*} [CommMonoid M] (psi : ℕ → M)
    (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (E : ℕ) (hE : 0 < E) (R : ℕ) (hR : 0 < R)
    (hk : psi R * psi R = psi R)
    (habs : ∀ x : ℕ, 0 < x → psi x^E * psi R = psi R)
    (v0 v t : ℕ) (hv0 : 0 < v0) (hv : 0 < v) (ht : 0 < t)
    (hcolor : psi v = psi v0) :
    psi (v0^(E-1) * (R^t * v)) = psi R := by
  have hidem : IsIdempotentElem (psi R) := hk
  have hpow : (psi R)^t = psi R := hidem.pow_eq ht.ne'
  have hgt : E-1+1 = E := by omega
  have hpowv := FiniteMonoid172.map_pow psi hone hmul hv0 (E-1)
  have hpowR := FiniteMonoid172.map_pow psi hone hmul hR t
  have hpowE : (psi v0)^E = (psi v0)^(E-1) * psi v0 := by
    calc
      (psi v0)^E = (psi v0)^(E-1+1) := by rw [hgt]
      _ = (psi v0)^(E-1) * psi v0 := pow_succ _ _
  calc
    psi (v0^(E-1) * (R^t * v)) =
        psi (v0^(E-1)) * psi (R^t * v) :=
      hmul _ _ (pow_pos hv0 _) (mul_pos (pow_pos hR _) hv)
    _ = (psi v0)^(E-1) * (psi R * psi v0) := by
      rw [hpowv, hmul _ _ (pow_pos hR _) hv, hpowR, hpow, hcolor]
    _ = (psi v0)^E * psi R := by
      rw [hpowE]
      ac_rfl
    _ = psi R := habs v0 hv0

/-- After a finite-unions selection, one common coprime correction yields
an injective family whose disjoint products of sums have fixed support,
fixed monoid value, and a valuation parameter in the original finite-sums
set of exponents. -/
theorem blocks_mixed_data {M : Type*} [CommMonoid M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    {n m R N E : ℕ} (hm : 0 < m) (hR : 2 ≤ R) (hE : 0 < E)
    (hk : psi R * psi R = psi R)
    (habs : ∀ x : ℕ, 0 < x → psi x^E * psi R = psi R)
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
          psi (∏ J ∈ H, ∑ j ∈ J, a j) = psi R ∧
          ∀ p, Nat.Prime p → p ∣ R →
            padicValNat p (∏ J ∈ H, ∑ j ∈ J, a j) =
              (∑ i ∈ I, e i) * padicValNat p R := by
  classical
  let i0 : Fin m := ⟨0, hm⟩
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := hBne i0
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  let v0 := freeFactor R N e (B i0)
  let d := v0^(E-1)
  let b : Fin n → ℕ := fun i => reservoir R N * R^(e i)
  let a : Fin m → ℕ := fun j => d * ∑ i ∈ B j, b i
  have hv0pos : 0 < v0 := freeFactor_pos R N e (B i0)
  have hv0g : psi v0 = g := by
    have ht := hmono {i0} (by simp)
    simpa [v0] using ht
  have hdpos : 0 < d := pow_pos hv0pos _
  have hdcop : d.Coprime R := (freeFactor_coprime R N e (B i0)).pow_left (E-1)
  have hdsub : d.primeFactors ⊆ (reservoir R N).primeFactors := by
    by_cases hz : E-1 = 0
    · simp [d, hz]
    · change (v0^(E-1)).primeFactors ⊆ _
      rw [Nat.primeFactors_pow v0 hz]
      exact freeFactor_support_subset e hebound (B i0)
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
      psi (∑ j ∈ J, a j) = psi R ∧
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
      change psi (d * (∑ i ∈ J.biUnion B, reservoir R N * R^(e i))) = psi R
      rw [sum_eq_freeFactor e heinj (J.biUnion B) hF]
      apply corrected_value psi hone hmul E hE R (by omega) hk habs
        v0 (freeFactor R N e (J.biUnion B)) _ hv0pos
        (freeFactor_pos R N e _) hminpos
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
  let z (J : Finset (Fin m)) := ∑ j ∈ J, a j
  have hzpos : ∀ J ∈ H, 0 < z J := by
    intro J hJ
    exact Finset.sum_pos (fun j hj => hapos j) (hne J hJ)
  have hsupp : (∏ J ∈ H, z J).primeFactors = (reservoir R N * R).primeFactors := by
    apply SupportArithmetic172.support_product_constant H hH z
    intro J hJ
    exact ⟨(hzpos J hJ).ne', (hJdata J (hne J hJ)).1⟩
  have hpsi : psi (∏ J ∈ H, z J) = psi R := by
    rw [FiniteMonoid172.map_finset_prod psi hone hmul H z hzpos]
    have hconst : (∏ J ∈ H, psi (z J)) = (psi R)^H.card := by
      rw [Finset.prod_congr rfl (fun J hJ => (hJdata J (hne J hJ)).2.1)]
      exact Finset.prod_const _
    rw [hconst]
    exact (show IsIdempotentElem (psi R) from hk).pow_eq (Finset.card_ne_zero.mpr hH)
  refine ⟨I, hI, hsupp, hpsi, ?_⟩
  intro p hp hpR
  let : Fact (Nat.Prime p) := ⟨hp⟩
  change padicValNat p (∏ J ∈ H, z J) = (∑ i ∈ I, e i) * padicValNat p R
  rw [ValuationColors172.valuation_finset_prod H z (fun J hJ => (hzpos J hJ).ne')]
  have hval : ∀ J ∈ H, padicValNat p (z J) = e (pick J) * padicValNat p R := by
    intro J hJ
    have ht := (hJdata J (hne J hJ)).2.2 p hp hpR
    simpa only [← (leastIndex_spec hnpos e (J.biUnion B) (hunion J (hne J hJ))).2] using ht
  rw [Finset.sum_congr rfl hval, ← Finset.sum_mul]
  dsimp [I]
  rw [Finset.sum_image hpickinj]

/-- The least idempotent in the finite commutative monoid image of
positive naturals: it lies in the image and is absorbed by every
idempotent in that image. -/
def CanonicalImageIdempotent {M : Type*} [Monoid M] (psi : ℕ → M) (k : M) : Prop :=
  k*k = k ∧ (∃ t : ℕ, 0 < t ∧ psi t = k) ∧
    ∀ t : ℕ, 0 < t → psi t * psi t = psi t → psi t * k = k

/-- This characterization determines the idempotent uniquely, regardless
of the auxiliary base, bounds, or coloring. -/
theorem canonical_image_idempotent_unique {M : Type*} [CommMonoid M]
    (psi : ℕ → M) {k l : M}
    (hk : CanonicalImageIdempotent psi k) (hl : CanonicalImageIdempotent psi l) :
    k = l := by
  obtain ⟨hkid, ⟨x, hx, hxeq⟩, hkabs⟩ := hk
  obtain ⟨hlid, ⟨y, hy, hyeq⟩, hlabs⟩ := hl
  have hkl : k*l = l := by
    have hxid : psi x * psi x = psi x := by rw [hxeq]; exact hkid
    simpa only [hxeq] using hlabs x hx hxid
  have hlk : l*k = k := by
    have hyid : psi y * psi y = psi y := by rw [hyeq]; exact hlid
    simpa only [hyeq] using hkabs y hy hyid
  calc
    k = l*k := hlk.symm
    _ = k*l := mul_comm _ _
    _ = l := hkl

/-- The value supplied by the saturated base is the canonical image
idempotent, not merely an arbitrary idempotent of the target monoid. -/
theorem saturated_value_canonical {M : Type*} [Monoid M] (psi : ℕ → M)
    {E R : ℕ} (hE : 0 < E) (hR : 0 < R) (hk : psi R * psi R = psi R)
    (habs : ∀ x : ℕ, 0 < x → psi x^E * psi R = psi R) :
    CanonicalImageIdempotent psi (psi R) := by
  refine ⟨hk, ⟨R, hR, rfl⟩, ?_⟩
  intro x hx hxid
  have hpow : psi x ^ E = psi x :=
    (show IsIdempotentElem (psi x) from hxid).pow_eq hE.ne'
  simpa only [hpow] using habs x hx

/-- The finite image of the positive naturals under a multiplicative map. -/
noncomputable def positiveImage {M : Type*} [Finite M] (psi : ℕ → M) : Finset M := by
  classical
  let : Fintype M := Fintype.ofFinite M
  exact Finset.univ.filter (fun c => ∃ t : ℕ, 0 < t ∧ psi t = c)

theorem mem_positiveImage {M : Type*} [Finite M] (psi : ℕ → M) (c : M) :
    c ∈ positiveImage psi ↔ ∃ t : ℕ, 0 < t ∧ psi t = c := by
  classical
  simp [positiveImage]

/-- The paper's explicit formula: the product of the idempotent powers
of all elements in the image of the positive naturals. -/
noncomputable def canonicalProduct {M : Type*} [CommMonoid M] [Finite M]
    (psi : ℕ → M) (E : ℕ) : M := ∏ c ∈ positiveImage psi, c^E

/-- The explicit product satisfies the canonical characterization. -/
theorem canonical_product_idempotent {M : Type*} [CommMonoid M] [Finite M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (E : ℕ) (hE : 0 < E)
    (hpow : ∀ c ∈ positiveImage psi, c^E * c^E = c^E) :
    CanonicalImageIdempotent psi (canonicalProduct psi E) := by
  classical
  let C : Finset M := positiveImage psi
  let w : M → ℕ := fun c => (FiniteMonoid172.rep psi c)^E
  have hwpos : ∀ c ∈ C, 0 < w c := by
    intro c hc
    exact pow_pos (FiniteMonoid172.rep_pos psi c) E
  have hwvalue : ∀ c ∈ C, psi (w c) = c^E := by
    intro c hc
    obtain ⟨x, hx, hxc⟩ := (mem_positiveImage psi c).1 hc
    have hrep : psi (FiniteMonoid172.rep psi c) = c := by
      have h := FiniteMonoid172.rep_value psi x hx
      simpa only [hxc] using h
    dsimp only [w]
    rw [FiniteMonoid172.map_pow psi hone hmul (FiniteMonoid172.rep_pos psi c), hrep]
  have hprodid : canonicalProduct psi E * canonicalProduct psi E =
      canonicalProduct psi E := by
    dsimp only [canonicalProduct]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun c hc => hpow c hc)
  have hinimage : ∃ t : ℕ, 0 < t ∧ psi t = canonicalProduct psi E := by
    refine ⟨∏ c ∈ C, w c, Finset.prod_pos hwpos, ?_⟩
    rw [FiniteMonoid172.map_finset_prod psi hone hmul C w hwpos]
    exact Finset.prod_congr rfl hwvalue
  refine ⟨hprodid, hinimage, ?_⟩
  intro t ht htid
  have htC : psi t ∈ C := (mem_positiveImage psi (psi t)).2 ⟨t, ht, rfl⟩
  have htE : (psi t)^E = psi t :=
    (show IsIdempotentElem (psi t) from htid).pow_eq hE.ne'
  have hsplit : (psi t)^E * ∏ c ∈ C.erase (psi t), c^E =
      canonicalProduct psi E := Finset.mul_prod_erase C (fun c => c^E) htC
  calc
    psi t * canonicalProduct psi E =
        psi t * ((psi t)^E * ∏ c ∈ C.erase (psi t), c^E) := by rw [hsplit]
    _ = psi t * (psi t * ∏ c ∈ C.erase (psi t), c^E) := by rw [htE]
    _ = psi t * ∏ c ∈ C.erase (psi t), c^E := by rw [← mul_assoc, htid]
    _ = canonicalProduct psi E := by simpa only [htE] using hsplit

/-- The unique idempotent selected in the reservoir theorem is exactly
the explicit product in the paper proof. -/
theorem canonical_product_eq {M : Type*} [CommMonoid M] [Finite M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (E : ℕ) (hE : 0 < E)
    (hpow : ∀ c ∈ positiveImage psi, c^E * c^E = c^E)
    {k : M} (hk : CanonicalImageIdempotent psi k) :
    k = canonicalProduct psi E :=
  canonical_image_idempotent_unique psi hk
    (canonical_product_idempotent psi hone hmul E hE hpow)

/-- The product formula is independent of the choice of common
positive idempotent exponent. -/
theorem canonical_product_independent {M : Type*} [CommMonoid M] [Finite M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (E F : ℕ) (hE : 0 < E) (hF : 0 < F)
    (hpowE : ∀ c ∈ positiveImage psi, c^E * c^E = c^E)
    (hpowF : ∀ c ∈ positiveImage psi, c^F * c^F = c^F) :
    canonicalProduct psi E = canonicalProduct psi F :=
  canonical_image_idempotent_unique psi
    (canonical_product_idempotent psi hone hmul E hE hpowE)
    (canonical_product_idempotent psi hone hmul F hF hpowF)

/-- Fixed support, arbitrary exact valuations at controlled primes, and a
fixed idempotent value of any finite multiplicative invariant.  The
idempotent is chosen before `r,m`; the support is chosen before the color.
All disjoint products of nonempty sums are included. -/
theorem support_valuation_monoid_mixed {ι M : Type*} [CommMonoid M] [Finite M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (base : ℕ) (hbase : 2 ≤ base) (p : ι → ℕ)
    (hprime : ∀ j, Nat.Prime (p j)) (hdiv : ∀ j, p j ∣ base) :
    ∃ k : M, CanonicalImageIdempotent psi k ∧ ∀ r m : ℕ,
      ∃ S : Finset ℕ, ∀ color : Finset ℕ → (ι → ℕ) → M → Fin r,
        ∃ a : Fin m → ℕ, Function.Injective a ∧ (∀ j, 0 < a j) ∧
          (∀ j, base ∣ a j) ∧ ∃ c : Fin r,
          ∀ H : Finset (Finset (Fin m)), H.Nonempty →
            (∀ J ∈ H, J.Nonempty) →
            (∀ J ∈ H, ∀ K ∈ H, J ≠ K → Disjoint J K) →
            (∏ J ∈ H, ∑ j ∈ J, a j).primeFactors = S ∧
            psi (∏ J ∈ H, ∑ j ∈ J, a j) = k ∧
            color (∏ J ∈ H, ∑ j ∈ J, a j).primeFactors
              (fun i => padicValNat (p i) (∏ J ∈ H, ∑ j ∈ J, a j))
              (psi (∏ J ∈ H, ∑ j ∈ J, a j)) = c := by
  classical
  obtain ⟨E, R, hE, hR, hbaseR, hEall, hk, habs⟩ :=
    FiniteMonoid172.saturating_base psi hone hmul base hbase
  have hdivR (j : ι) : p j ∣ R := (hdiv j).trans hbaseR
  refine ⟨psi R, saturated_value_canonical psi hE (by omega) hk habs, ?_⟩
  intro r m
  obtain ⟨n, hunions⟩ := FiniteUnions172.finite_unions_finite_type (κ := M) m
  obtain ⟨N, hfolk⟩ := FiniteFolkman172.finite_folkman r n
  let S := (reservoir R N * R).primeFactors
  refine ⟨S, ?_⟩
  intro color
  by_cases hm : 0 < m
  · let theta : ℕ → Fin r := fun t =>
      color S (fun j => t * padicValNat (p j) R) (psi R)
    obtain ⟨e, heinj, hepos, c, hc⟩ := hfolk theta
    have hebound : ∀ i, e i ≤ N := by
      intro i
      have h := (hc {i} (by simp)).1
      simpa using h
    let f : Finset (Fin n) → M := fun F => psi (freeFactor R N e F)
    obtain ⟨B, hBne, hBdis, g, hmono⟩ := hunions f
    obtain ⟨a, hainj, hapos, hRdiv, hdata⟩ :=
      blocks_mixed_data psi hone hmul hm hR hE hk habs e heinj hepos hebound
        B hBne hBdis g hmono
    have hbasediv : ∀ j, base ∣ a j := fun j => hbaseR.trans (hRdiv j)
    refine ⟨a, hainj, hapos, hbasediv, c, ?_⟩
    intro H hH hne hdis
    obtain ⟨I, hI, hs, hpsi, hv⟩ := hdata H hH hne hdis
    have hvec : (fun j => padicValNat (p j) (∏ J ∈ H, ∑ j ∈ J, a j)) =
        (fun j => (∑ i ∈ I, e i) * padicValNat (p j) R) := by
      funext j
      exact hv (p j) (hprime j) (hdivR j)
    refine ⟨hs, hpsi, ?_⟩
    rw [hs, hpsi, hvec]
    exact (hc I hI).2
  · have hm0 : m = 0 := by omega
    subst m
    let a : Fin 0 → ℕ := Fin.elim0
    refine ⟨a, ?_, ?_, ?_, color S (fun _ => 0) (psi R), ?_⟩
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


/-- Exact-cardinality finite-set consequence, in the subtype-finset form
used by the specification.  Both subset sums and subset products have the
same fixed support, multiplicative invariant, and color. -/
theorem support_valuation_monoid_finite {ι M : Type*} [CommMonoid M] [Finite M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (base : ℕ) (hbase : 2 ≤ base) (p : ι → ℕ)
    (hprime : ∀ j, Nat.Prime (p j)) (hdiv : ∀ j, p j ∣ base) :
    ∃ k : M, CanonicalImageIdempotent psi k ∧ ∀ r m : ℕ,
      ∃ S : Finset ℕ, ∀ color : Finset ℕ → (ι → ℕ) → M → Fin r,
        ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x ∧ base ∣ x) ∧ ∃ c : Fin r,
          ∀ T : Finset A, T.Nonempty →
            (∑ x ∈ T, (x : ℕ)).primeFactors = S ∧
            (∏ x ∈ T, (x : ℕ)).primeFactors = S ∧
            psi (∑ x ∈ T, (x : ℕ)) = k ∧
            psi (∏ x ∈ T, (x : ℕ)) = k ∧
            color (∑ x ∈ T, (x : ℕ)).primeFactors
              (fun j => padicValNat (p j) (∑ x ∈ T, (x : ℕ)))
              (psi (∑ x ∈ T, (x : ℕ))) = c ∧
            color (∏ x ∈ T, (x : ℕ)).primeFactors
              (fun j => padicValNat (p j) (∏ x ∈ T, (x : ℕ)))
              (psi (∏ x ∈ T, (x : ℕ))) = c := by
  classical
  obtain ⟨k, hk, hmain⟩ :=
    support_valuation_monoid_mixed psi hone hmul base hbase p hprime hdiv
  refine ⟨k, hk, ?_⟩
  intro r m
  obtain ⟨S, hS⟩ := hmain r m
  refine ⟨S, ?_⟩
  intro color
  obtain ⟨a, hainj, hapos, hadiv, c, hmono⟩ := hS color
  let chi : ℕ → Finset ℕ × M × Fin r × ℕ := fun n =>
    (n.primeFactors, psi n,
      color n.primeFactors (fun j => padicValNat (p j) n) (psi n), n % base)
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
    exact Prod.ext h.1 (Prod.ext h.2.1
      (Prod.ext h.2.2 (Nat.mod_eq_zero_of_dvd hdivprod)))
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

/-- The same finite-set conclusion for an arbitrary joint color of a fixed
residue, the full prime support, finitely many exact prime valuations, and a
finite multiplicative invariant.  The common support is chosen before the
coloring. -/
theorem support_valuation_monoid_modulo_finite {ι M : Type*}
    [Fintype ι] [CommMonoid M] [Finite M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (p : ι → ℕ) (hprime : ∀ j, Nat.Prime (p j)) (q : ℕ) (hq : 0 < q)
    (r m : ℕ) :
    ∃ S : Finset ℕ, ∀ color : ℕ → Finset ℕ → (ι → ℕ) → M → Fin r,
      ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ c : Fin r,
        ∀ T : Finset A, T.Nonempty →
          (∑ x ∈ T, (x : ℕ)).primeFactors = S ∧
          (∏ x ∈ T, (x : ℕ)).primeFactors = S ∧
          color ((∑ x ∈ T, (x : ℕ)) % q) (∑ x ∈ T, (x : ℕ)).primeFactors
            (fun j => padicValNat (p j) (∑ x ∈ T, (x : ℕ)))
            (psi (∑ x ∈ T, (x : ℕ))) = c ∧
          color ((∏ x ∈ T, (x : ℕ)) % q) (∏ x ∈ T, (x : ℕ)).primeFactors
            (fun j => padicValNat (p j) (∏ x ∈ T, (x : ℕ)))
            (psi (∏ x ∈ T, (x : ℕ))) = c := by
  classical
  let P : ℕ := ∏ i, p i
  let base : ℕ := 2 * q * P
  have hP : 0 < P := Finset.prod_pos (fun i _ => (hprime i).pos)
  have hqp : 0 < q * P := Nat.mul_pos hq hP
  have hbase : 2 ≤ base := by dsimp [base]; nlinarith
  have hqbase : q ∣ base := dvd_mul_of_dvd_left (dvd_mul_left q 2) P
  have hpbase : ∀ i, p i ∣ base := by
    intro i
    have hd : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    exact dvd_mul_of_dvd_right hd (2 * q)
  obtain ⟨k, hk, hmain⟩ :=
    support_valuation_monoid_finite psi hone hmul base hbase p hprime hpbase
  obtain ⟨S, hS⟩ := hmain r m
  refine ⟨S, ?_⟩
  intro color
  obtain ⟨A, hcard, ha, c, hmono⟩ := hS (color 0)
  refine ⟨A, hcard, (fun x hx => (ha x hx).1), c, ?_⟩
  intro T hT
  have hsum : q ∣ ∑ x ∈ T, (x : ℕ) :=
    Finset.dvd_sum (fun x _ => hqbase.trans (ha x.val x.property).2)
  obtain ⟨x, hx⟩ := hT
  have hprod : q ∣ ∏ x ∈ T, (x : ℕ) :=
    (hqbase.trans (ha x.val x.property).2).trans
      (Finset.dvd_prod_of_mem (fun y : A => (y : ℕ)) hx)
  have h := hmono T ⟨x, hx⟩
  refine ⟨h.1, h.2.1, ?_⟩
  simpa only [Nat.mod_eq_zero_of_dvd hsum, Nat.mod_eq_zero_of_dvd hprod] using
    ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

#print axioms support_valuation_monoid_modulo_finite
#print axioms freeFactor_support_subset
#print axioms sum_eq_freeFactor
#print axioms scale_support_and_val
#print axioms scaled_sum_data
#print axioms biUnion_disjoint
#print axioms corrected_value
#print axioms blocks_mixed_data
#print axioms canonical_image_idempotent_unique
#print axioms saturated_value_canonical
#print axioms canonical_product_idempotent
#print axioms canonical_product_eq
#print axioms canonical_product_independent
#print axioms support_valuation_monoid_mixed
#print axioms support_valuation_monoid_finite

end MonoidReservoir172
