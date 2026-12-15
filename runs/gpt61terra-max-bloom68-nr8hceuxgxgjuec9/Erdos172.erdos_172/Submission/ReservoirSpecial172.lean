import Mathlib
import Submission.FiniteFolkman172
import Submission.SupportArithmetic172
import Submission.ValuationColors172

/-!
Finite prime-support reservoirs with arbitrary valuation-vector colors.
This file formalizes a special case of the argument in
Erdos172SupportReservoir.md.  It does not import or modify Spec.lean and
is not a proof of the arbitrary-color conjecture.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace ReservoirSpecial172

/-- The factor left after removing the least power of R from a finite sum. -/
def cofactor (R : ℕ) (F : Finset ℕ) : ℕ :=
  if hF : F.Nonempty then ∑ e ∈ F, R ^ (e - F.min' hF) else 1

/-- Every nonempty cofactor is `1` plus a multiple of `R`. -/
theorem cofactor_form (R : ℕ) (F : Finset ℕ) (hF : F.Nonempty) :
    ∃ z : ℕ, cofactor R F = 1 + R*z := by
  let m := F.min' hF
  have hm : m ∈ F := Finset.min'_mem F hF
  have hdiv : R ∣ ∑ i ∈ F.erase m, R ^ (i-m) := by
    apply Finset.dvd_sum
    intro i hi
    have hlt : m < i := Finset.min'_lt_of_mem_erase_min' F hF hi
    exact dvd_pow_self R (by omega)
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨z, ?_⟩
  rw [cofactor, dif_pos hF]
  calc
    (∑ i ∈ F, R^(i-m)) = R^(m-m) + ∑ i ∈ F.erase m, R^(i-m) :=
      (Finset.add_sum_erase F (fun i => R^(i-m)) hm).symm
    _ = 1 + R*z := by simp [hz]

theorem cofactor_pos (R : ℕ) (F : Finset ℕ) : 0 < cofactor R F := by
  by_cases hF : F.Nonempty
  · obtain ⟨z, hz⟩ := cofactor_form R F hF
    rw [hz]
    omega
  · simp [cofactor, hF]

theorem cofactor_coprime (R : ℕ) (F : Finset ℕ) : (cofactor R F).Coprime R := by
  by_cases hF : F.Nonempty
  · obtain ⟨z, hz⟩ := cofactor_form R F hF
    rw [hz, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left R
  · simp [cofactor, hF]

/-- Remove the least power exactly, even when the base is not prime. -/
theorem cofactor_factor (R : ℕ) (F : Finset ℕ) (hF : F.Nonempty) :
    R^(F.min' hF) * cofactor R F = ∑ e ∈ F, R^e := by
  rw [cofactor, dif_pos hF, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [← pow_add]
  have hmin := Finset.min'_le F e he
  congr 1
  omega

/-- Reserve the cofactors of all sums using exponents up to the fixed bound. -/
def reservoir (R N : ℕ) : ℕ :=
  ∏ F ∈ (Finset.range (N+1)).powerset, cofactor R F

theorem reservoir_pos (R N : ℕ) : 0 < reservoir R N := by
  unfold reservoir
  exact Finset.prod_pos (fun F hF => cofactor_pos R F)

theorem reservoir_coprime (R N : ℕ) : (reservoir R N).Coprime R := by
  unfold reservoir
  apply Nat.Coprime.prod_left
  intro F hF
  exact cofactor_coprime R F

theorem cofactor_dvd_reservoir (R N : ℕ) (F : Finset ℕ)
    (hF : F ⊆ Finset.range (N+1)) : cofactor R F ∣ reservoir R N := by
  unfold reservoir
  exact Finset.dvd_prod_of_mem (cofactor R) (Finset.mem_powerset.mpr hF)

/-- Any nonempty sum of the selected reservoir-scaled powers has the
reserved support and the minimum-exponent valuation at each prime of `R`. -/
theorem sum_support_formula {m R N : ℕ} (e : Fin m → ℕ)
    (heinj : Function.Injective e) (hepos : ∀ i, 0 < e i)
    (hebound : ∀ i, e i ≤ N) (hR : 2 ≤ R)
    (F : Finset (Fin m)) (hF : F.Nonempty) :
    (∑ i ∈ F, reservoir R N * R^(e i)).primeFactors =
      (reservoir R N * R).primeFactors ∧
    ∀ p, Nat.Prime p → p ∣ R →
      padicValNat p (∑ i ∈ F, reservoir R N * R^(e i)) =
        (F.image e).min' (Finset.image_nonempty.mpr hF) * padicValNat p R := by
  classical
  let U := reservoir R N
  let E := F.image e
  have hE : E.Nonempty := Finset.image_nonempty.mpr hF
  let mn := E.min' hE
  have hmnpos : 0 < mn := by
    have hm := Finset.min'_mem E hE
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
    change 0 < E.min' hE
    rw [← he]
    exact hepos i
  have hEsub : E ⊆ Finset.range (N+1) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    have := hebound i
    omega
  have hu : cofactor R E ∣ U := cofactor_dvd_reservoir R N E hEsub
  have himage : (∑ k ∈ E, R^k) = ∑ i ∈ F, R^(e i) := by
    dsimp [E]
    exact Finset.sum_image heinj.injOn
  have hsum : (∑ i ∈ F, U * R^(e i)) = 1 * U * R^mn * cofactor R E := by
    calc
      (∑ i ∈ F, U * R^(e i)) = U * (∑ i ∈ F, R^(e i)) :=
        (Finset.mul_sum F (fun i => R^(e i)) U).symm
      _ = U * (∑ k ∈ E, R^k) := by rw [himage]
      _ = 1 * U * R^mn * cofactor R E := by
        rw [← cofactor_factor R E hE]
        simp only [one_mul, mul_assoc, mn]
  have hU : U ≠ 0 := (reservoir_pos R N).ne'
  have hR0 : R ≠ 0 := by omega
  constructor
  · change (∑ i ∈ F, U * R^(e i)).primeFactors = (U*R).primeFactors
    rw [hsum]
    exact SupportArithmetic172.support_absorb hU hR0 (one_dvd U) hu hmnpos.ne'
  · intro p hp hpR
    let : Fact (Nat.Prime p) := ⟨hp⟩
    change padicValNat p (∑ i ∈ F, U * R^(e i)) = mn * padicValNat p R
    rw [hsum]
    exact SupportArithmetic172.valuation_absorb hU hR0 (reservoir_coprime R N)
      (one_dvd U) hu hpR

/-- Select an index attaining the least exponent in a nonempty block. -/
noncomputable def leastIndex {m : ℕ} (hm : 0 < m) (e : Fin m → ℕ)
    (F : Finset (Fin m)) : Fin m := by
  classical
  exact if hF : F.Nonempty then
    Classical.choose (Finset.mem_image.mp (Finset.min'_mem (F.image e)
      (Finset.image_nonempty.mpr hF)))
  else ⟨0, hm⟩

theorem leastIndex_spec {m : ℕ} (hm : 0 < m) (e : Fin m → ℕ)
    (F : Finset (Fin m)) (hF : F.Nonempty) :
    leastIndex hm e F ∈ F ∧ e (leastIndex hm e F) =
      (F.image e).min' (Finset.image_nonempty.mpr hF) := by
  classical
  unfold leastIndex
  simp only [dif_pos hF]
  exact Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem (F.image e)
    (Finset.image_nonempty.mpr hF)))

/-- For a disjoint product of nonempty sums, the prime support is reserved
and the valuation parameter is a nonempty finite sum of chosen exponents. -/
theorem mixed_support_formula {m R N : ℕ} (hm : 0 < m) (e : Fin m → ℕ)
    (heinj : Function.Injective e) (hepos : ∀ i, 0 < e i)
    (hebound : ∀ i, e i ≤ N) (hR : 2 ≤ R)
    (H : Finset (Finset (Fin m))) (hH : H.Nonempty)
    (hne : ∀ F ∈ H, F.Nonempty)
    (hdis : ∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) :
    ∃ I : Finset (Fin m), I.Nonempty ∧
      (∏ F ∈ H, ∑ i ∈ F, reservoir R N * R^(e i)).primeFactors =
        (reservoir R N * R).primeFactors ∧
      ∀ p, Nat.Prime p → p ∣ R →
        padicValNat p (∏ F ∈ H, ∑ i ∈ F, reservoir R N * R^(e i)) =
          (∑ i ∈ I, e i) * padicValNat p R := by
  classical
  let pick : Finset (Fin m) → Fin m := leastIndex hm e
  have hpickmem : ∀ F ∈ H, pick F ∈ F := by
    intro F hF
    exact (leastIndex_spec hm e F (hne F hF)).1
  have hpickinj : Set.InjOn pick H := by
    intro F hF G hG hFG
    by_contra hneFG
    have hd := hdis F hF G hG hneFG
    have hmF := hpickmem F hF
    have hmG := hpickmem G hG
    exact (Finset.disjoint_left.mp hd hmF) (by simpa [hFG] using hmG)
  let I := H.image pick
  have hI : I.Nonempty := Finset.image_nonempty.mpr hH
  let z (F : Finset (Fin m)) := ∑ i ∈ F, reservoir R N * R^(e i)
  have hzpos : ∀ F ∈ H, 0 < z F := by
    intro F hF
    exact Finset.sum_pos
      (fun i hi => mul_pos (reservoir_pos R N) (pow_pos (by omega) _)) (hne F hF)
  have hsupp : (∏ F ∈ H, z F).primeFactors = (reservoir R N * R).primeFactors := by
    apply SupportArithmetic172.support_product_constant H hH z
    intro F hF
    exact ⟨(hzpos F hF).ne', (sum_support_formula e heinj hepos hebound hR F (hne F hF)).1⟩
  refine ⟨I, hI, hsupp, ?_⟩
  intro p hp hpR
  let : Fact (Nat.Prime p) := ⟨hp⟩
  change padicValNat p (∏ F ∈ H, z F) = (∑ i ∈ I, e i) * padicValNat p R
  rw [ValuationColors172.valuation_finset_prod H z (fun F hF => (hzpos F hF).ne')]
  have hval : ∀ F ∈ H, padicValNat p (z F) = e (pick F) * padicValNat p R := by
    intro F hF
    have ht := (sum_support_formula e heinj hepos hebound hR F (hne F hF)).2 p hp hpR
    simpa only [← (leastIndex_spec hm e F (hne F hF)).2] using ht
  rw [Finset.sum_congr rfl hval, ← Finset.sum_mul]
  dsimp [I]
  rw [Finset.sum_image hpickinj]

/-- Uniform support reservoir: `S` is selected *before* an arbitrary
finite coloring of exact prime support and the specified valuation vector.
All products of sums over nonempty disjoint blocks are monochromatic. -/
theorem support_valuation_mixed {ι : Type*} (r m R : ℕ) (hR : 2 ≤ R)
    (p : ι → ℕ) (hprime : ∀ j, Nat.Prime (p j)) (hdiv : ∀ j, p j ∣ R) :
    ∃ S : Finset ℕ, ∀ color : Finset ℕ → (ι → ℕ) → Fin r,
      ∃ a : Fin m → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∃ c : Fin r,
        ∀ H : Finset (Finset (Fin m)), H.Nonempty →
          (∀ F ∈ H, F.Nonempty) →
          (∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) →
          (∏ F ∈ H, ∑ i ∈ F, a i).primeFactors = S ∧
          color (∏ F ∈ H, ∑ i ∈ F, a i).primeFactors
            (fun j => padicValNat (p j) (∏ F ∈ H, ∑ i ∈ F, a i)) = c := by
  classical
  obtain ⟨N, hfolk⟩ := FiniteFolkman172.finite_folkman r m
  let S := (reservoir R N * R).primeFactors
  refine ⟨S, ?_⟩
  intro color
  by_cases hm : 0 < m
  · let f : ℕ → Fin r := fun t => color S (fun j => t * padicValNat (p j) R)
    obtain ⟨e, heinj, hepos, c, hc⟩ := hfolk f
    have hebound : ∀ i, e i ≤ N := by
      intro i
      have h := (hc {i} (by simp)).1
      simpa using h
    let a : Fin m → ℕ := fun i => reservoir R N * R^(e i)
    have hainj : Function.Injective a := by
      intro i j hij
      apply heinj
      apply Nat.pow_right_injective hR
      exact Nat.mul_left_cancel (reservoir_pos R N) hij
    have hapos : ∀ i, 0 < a i := by
      intro i
      exact mul_pos (reservoir_pos R N) (pow_pos (by omega) _)
    refine ⟨a, hainj, hapos, c, ?_⟩
    intro H hH hne hdis
    dsimp only [a]
    obtain ⟨I, hI, hs, hv⟩ :=
      mixed_support_formula hm e heinj hepos hebound hR H hH hne hdis
    have hvec : (fun j => padicValNat (p j)
        (∏ F ∈ H, ∑ i ∈ F, reservoir R N * R^(e i))) =
        (fun j => (∑ i ∈ I, e i) * padicValNat (p j) R) := by
      funext j
      exact hv (p j) (hprime j) (hdiv j)
    constructor
    · exact hs
    · rw [hs, hvec]
      exact (hc I hI).2
  · have hm0 : m = 0 := by omega
    subst m
    let a : Fin 0 → ℕ := Fin.elim0
    refine ⟨a, ?_, ?_, color S (fun _ => 0), ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro H hH hne hdis
      obtain ⟨F, hF⟩ := hH
      obtain ⟨i, hi⟩ := hne F hF
      exact Fin.elim0 i

/-- Products of disjoint sums include both finite sums and finite products. -/
theorem mixed_to_sums_products {α κ : Type*} [DecidableEq α]
    (a : α → ℕ) (chi : ℕ → κ) (c : κ)
    (h : ∀ H : Finset (Finset α), H.Nonempty →
      (∀ F ∈ H, F.Nonempty) →
      (∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) →
      chi (∏ F ∈ H, ∑ i ∈ F, a i) = c)
    (F : Finset α) (hF : F.Nonempty) :
    chi (∑ i ∈ F, a i) = c ∧ chi (∏ i ∈ F, a i) = c := by
  classical
  have hsum := h {F} (by simp) (by simpa using hF) (by simp)
  let H : Finset (Finset α) := F.image (fun i => {i})
  have hH : H.Nonempty := Finset.image_nonempty.mpr hF
  have hne : ∀ G ∈ H, G.Nonempty := by
    intro G hG
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG
    simp
  have hdis : ∀ G ∈ H, ∀ K ∈ H, G ≠ K → Disjoint G K := by
    intro G hG K hK hGK
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hK
    apply Finset.disjoint_singleton.mpr
    intro hij
    apply hGK
    rw [hij]
  have hprod := h H hH hne hdis
  have hp : (∏ G ∈ H, ∑ i ∈ G, a i) = ∏ i ∈ F, a i := by
    dsimp [H]
    rw [Finset.prod_image Finset.singleton_injective.injOn]
    simp
  exact ⟨by simpa using hsum, by simpa [hp] using hprod⟩

/-- Transfer an injectively indexed finite witness to a finset of exactly
`m` positive numbers, with the subtype-finset sums/products used in Spec. -/
theorem finite_indexed_to_finset {κ : Type*} (chi : ℕ → κ) {m : ℕ}
    (a : Fin m → ℕ) (hainj : Function.Injective a) (hapos : ∀ i, 0 < a i)
    (c : κ) (hcolor : ∀ F : Finset (Fin m), F.Nonempty →
      chi (∑ i ∈ F, a i) = c ∧ chi (∏ i ∈ F, a i) = c) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧
      ∀ T : Finset A, T.Nonempty →
        chi (∑ x ∈ T, (x : ℕ)) = c ∧ chi (∏ x ∈ T, (x : ℕ)) = c := by
  classical
  let A := Finset.univ.image a
  have hcard : A.card = m := by simp [A, Finset.card_image_of_injective _ hainj]
  have hpos : ∀ x ∈ A, 0 < x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hapos i
  refine ⟨A, hcard, hpos, ?_⟩
  intro T hT
  have pre (x : A) : ∃ i : Fin m, a i = (x : ℕ) := by
    have hx : (x : ℕ) ∈ A := x.property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, hi⟩
  let index : A → Fin m := fun x => Classical.choose (pre x)
  have index_spec (x : A) : a (index x) = (x : ℕ) := Classical.choose_spec (pre x)
  have index_inj : Function.Injective index := by
    intro x y h
    apply Subtype.ext
    calc
      (x : ℕ) = a (index x) := (index_spec x).symm
      _ = a (index y) := by rw [h]
      _ = (y : ℕ) := index_spec y
  let F := T.image index
  have hF : F.Nonempty := Finset.image_nonempty.mpr hT
  have hs : (∑ i ∈ F, a i) = ∑ x ∈ T, (x : ℕ) := by
    dsimp [F]
    rw [Finset.sum_image index_inj.injOn]
    exact Finset.sum_congr rfl (fun x _ => index_spec x)
  have hp : (∏ i ∈ F, a i) = ∏ x ∈ T, (x : ℕ) := by
    dsimp [F]
    rw [Finset.prod_image index_inj.injOn]
    exact Finset.prod_congr rfl (fun x _ => index_spec x)
  have h := hcolor F hF
  simpa [hs, hp] using h

/-- The exact finset-shaped finite consequence, including a common prime
support fixed before the coloring.  This is a special case, not Erdős 172
for unrestricted colorings. -/
theorem support_valuation_finite {ι : Type*} (r m R : ℕ) (hR : 2 ≤ R)
    (p : ι → ℕ) (hprime : ∀ j, Nat.Prime (p j)) (hdiv : ∀ j, p j ∣ R) :
    ∃ S : Finset ℕ, ∀ color : Finset ℕ → (ι → ℕ) → Fin r,
      ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ c : Fin r,
        ∀ T : Finset A, T.Nonempty →
          (∑ x ∈ T, (x : ℕ)).primeFactors = S ∧
          (∏ x ∈ T, (x : ℕ)).primeFactors = S ∧
          color (∑ x ∈ T, (x : ℕ)).primeFactors
            (fun j => padicValNat (p j) (∑ x ∈ T, (x : ℕ))) = c ∧
          color (∏ x ∈ T, (x : ℕ)).primeFactors
            (fun j => padicValNat (p j) (∏ x ∈ T, (x : ℕ))) = c := by
  classical
  obtain ⟨S, hS⟩ := support_valuation_mixed r m R hR p hprime hdiv
  refine ⟨S, ?_⟩
  intro color
  obtain ⟨a, hainj, hapos, c, hmono⟩ := hS color
  let chi : ℕ → Finset ℕ × Fin r := fun n =>
    (n.primeFactors, color n.primeFactors (fun j => padicValNat (p j) n))
  have hmixed : ∀ H : Finset (Finset (Fin m)), H.Nonempty →
      (∀ F ∈ H, F.Nonempty) →
      (∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) →
      chi (∏ F ∈ H, ∑ i ∈ F, a i) = (S, c) := by
    intro H hH hne hdis
    have h := hmono H hH hne hdis
    exact Prod.ext h.1 h.2
  have hsp : ∀ F : Finset (Fin m), F.Nonempty →
      chi (∑ i ∈ F, a i) = (S,c) ∧ chi (∏ i ∈ F, a i) = (S,c) := by
    intro F hF
    exact mixed_to_sums_products a chi (S,c) hmixed F hF
  obtain ⟨A, hcard, hpos, hcolor⟩ :=
    finite_indexed_to_finset chi a hainj hapos (S,c) hsp
  refine ⟨A, hcard, hpos, c, ?_⟩
  intro T hT
  obtain ⟨hs, hp⟩ := hcolor T hT
  exact ⟨congrArg Prod.fst hs, congrArg Prod.fst hp,
    congrArg Prod.snd hs, congrArg Prod.snd hp⟩

#print axioms cofactor_factor
#print axioms reservoir_coprime
#print axioms sum_support_formula
#print axioms mixed_support_formula
#print axioms support_valuation_mixed
#print axioms mixed_to_sums_products
#print axioms finite_indexed_to_finset
#print axioms support_valuation_finite

end ReservoirSpecial172
