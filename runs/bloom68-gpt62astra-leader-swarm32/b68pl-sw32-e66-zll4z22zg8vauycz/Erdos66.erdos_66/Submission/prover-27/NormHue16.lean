import FormalConjecturesUtil

/-! Uniform collision bounds for a norm-based coloring of parabolic solution branches. -/
namespace Erdos66.NormHue

open Polynomial Finset

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]

/-- Polynomial in `t` computing `N(w + t * g)`. -/
noncomputable def normLine (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E]
    [FiniteDimensional K E] (w g : E) : K[X] := by
  classical exact if g = 0 then C (Algebra.norm K w) else C (Algebra.norm K g) *
    ((Algebra.lmul K E) (-(w/g))).charpoly

lemma eval_normLine (w g : E) (t : K) :
    (normLine K w g).eval t = Algebra.norm K (w + algebraMap K E t * g) := by
  classical
  by_cases hg : g = 0
  · simp [normLine, hg]
  simp only [normLine, hg, if_false, eval_mul, eval_C, LinearMap.eval_charpoly]
  rw [← (Algebra.lmul K E).commutes, ← map_sub, ← Algebra.norm_apply, ← map_mul]
  congr 1
  field_simp
  ring

lemma degree_normLine_nonconstant (w g : E) (hg : g ≠ 0) :
    (normLine K w g).natDegree = Module.finrank K E := by
  classical
  simp only [normLine, hg, if_false, natDegree_C_mul (Algebra.norm_ne_zero_iff.mpr hg),
    LinearMap.charpoly_natDegree]

lemma normLine_ne_zero (w g : E) (hg : g ≠ 0) : normLine K w g ≠ 0 := by
  classical
  simp only [normLine, hg, if_false]
  exact mul_ne_zero (C_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hg)) (LinearMap.charpoly_monic _).ne_zero

/-- Odd-degree polynomial cannot cancel with its reflection: the leading coefficient doubles. -/
lemma natDegree_reflectDiff {p : K[X]} (hp : p ≠ 0) (h : Odd p.natDegree)
    (h2 : (2 : K) ≠ 0) : (p - p.comp (-X)).natDegree = p.natDegree := by
  have hdeg : (p.comp (-X)).natDegree = p.natDegree := by simp [natDegree_comp]
  have hcoeff : (p.comp (-X)).coeff p.natDegree = -p.leadingCoeff := by
    rw [← hdeg, coeff_natDegree, comp_neg_X_leadingCoeff_eq, h.neg_one_pow, neg_one_mul]
  apply Nat.le_antisymm
  · exact (natDegree_sub_le ..).trans (by rw [hdeg, max_self])
  · apply le_natDegree_of_ne_zero
    rw [coeff_sub, coeff_natDegree, hcoeff, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero h2 (leadingCoeff_ne_zero.mpr hp)

/-- Scalar hue from a list of blocks in a field extension. -/
noncomputable def hue {b : ℕ} (u : K) (x : Fin b → E) : K :=
  ∑ j : Fin b, u ^ (j : ℕ) * Algebra.norm K (x j)

/-- The two branch evaluations, with the common denominator cleared, differ by a
nonzero polynomial whose degree is controlled by block size and number. -/
theorem exists_collision_poly {b : ℕ} (w g : Fin b → E) (hg : ∃ j, g j ≠ 0)
    (s c : K) (hs : s ≠ 0) (hc : c ≠ 0) (h2 : (2:K) ≠ 0) (hd : Odd (Module.finrank K E)) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ Module.finrank K E + 2*b ∧
      ∀ (t u : K), u*(1+c*t^2) = s →
        hue u (fun j => w j + algebraMap K E t * g j) =
          hue u (fun j => w j - algebraMap K E t * g j) → P.eval t = 0 := by
  classical
  let den : K[X] := 1 + C c * X^2
  have hdenDeg : den.natDegree = 2 := by
    dsimp [den]
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · simp [natDegree_C_mul hc]
    · simp [natDegree_C_mul hc]
  have hden : den ≠ 0 := by intro e; simp [e] at hdenDeg
  let dpol (j : Fin b) : K[X] := normLine K (w j) (g j) - (normLine K (w j) (g j)).comp (-X)
  have hdz (j : Fin b) (h : g j = 0) : dpol j = 0 := by simp [dpol, normLine, h]
  have hdg (j : Fin b) (h : g j ≠ 0) : (dpol j).natDegree = Module.finrank K E := by
    have he := degree_normLine_nonconstant (K := K) (w j) (g j) h
    exact (natDegree_reflectDiff (normLine_ne_zero _ _ h) (he.symm ▸ hd) h2).trans he
  have hdn (j : Fin b) (h : g j ≠ 0) : dpol j ≠ 0 := by
    intro e
    have := hdg j h
    rw [e, natDegree_zero] at this
    rcases hd with ⟨a, ha⟩
    omega
  let term (j : Fin b) : K[X] := C (s^(j : ℕ)) * (den^(b - (j : ℕ)) * dpol j)
  have htz (j : Fin b) (h : g j = 0) : term j = 0 := by simp [term, hdz j h]
  have htg (j : Fin b) (h : g j ≠ 0) :
      (term j).natDegree = 2*(b-(j:ℕ)) + Module.finrank K E := by
    dsimp only [term]
    rw [natDegree_C_mul (pow_ne_zero _ hs),
      natDegree_mul (pow_ne_zero _ hden) (hdn j h), natDegree_pow, hdenDeg, hdg j h, Nat.mul_comm]
  let T := ∑ j, term j
  refine ⟨T, ?_, ?_, ?_⟩
  · let js := univ.filter (fun j => g j ≠ 0)
    have hjs : js.Nonempty := by simpa [js, Finset.Nonempty] using hg
    obtain ⟨j, hj, hjmin⟩ := exists_min_image js (fun j : Fin b => (j:ℕ)) hjs
    have hjg : g j ≠ 0 := by simpa [js] using hj
    let D := (term j).natDegree
    have hjcoeff : T.coeff D = (term j).leadingCoeff := by
      dsimp only [T]
      rw [finsetSum_coeff, sum_eq_single j, coeff_natDegree]
      · intro k _ hkj
        by_cases hk : g k = 0
        · rw [htz k hk]; simp
        apply coeff_eq_zero_of_natDegree_lt
        dsimp [D]
        rw [htg k hk, htg j hjg]
        have hle := hjmin k (by simp [js, hk])
        have hne : (k:ℕ) ≠ (j:ℕ) := fun h => hkj (Fin.ext h)
        have := k.isLt
        omega
      · simp
    have htj : term j ≠ 0 := by
      intro hz
      have := htg j hjg
      rw [hz, natDegree_zero] at this
      have := j.isLt
      omega
    intro he
    apply leadingCoeff_ne_zero.mpr htj
    rw [← hjcoeff, he]; simp
  · apply natDegree_sum_le_of_forall_le
    intro j _
    by_cases h : g j = 0
    · simp [htz j h]
    rw [htg j h]
    omega
  · intro t u htu he
    have hden_t : den.eval t = 1+c*t^2 := by simp [den]
    have heval (j : Fin b) : (term j).eval t = (1+c*t^2)^b *
        (u^(j:ℕ) * (Algebra.norm K (w j + algebraMap K E t * g j) -
                     Algebra.norm K (w j - algebraMap K E t * g j))) := by
      have hjle : (j:ℕ) ≤ b := j.isLt.le
      simp only [term, eval_mul, eval_C, eval_pow, hden_t, dpol, eval_sub, eval_comp,
        eval_neg, eval_X, eval_normLine, map_neg, neg_mul, ← sub_eq_add_neg]
      rw [← htu, mul_pow]
      have eq : (1+c*t^2)^(j:ℕ) * (1+c*t^2)^(b-(j:ℕ)) = (1+c*t^2)^b := by rw [← pow_add, Nat.add_sub_of_le hjle]
      rw [← eq]
      ring
    dsimp only [T]
    rw [eval_finsetSum]
    simp_rw [heval]
    rw [← mul_sum]
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    change (1+c*t^2)^b * (hue u _ - hue u _) = 0
    rw [he, sub_self, mul_zero]

/-- For any list of distinct parameters `t`, at most `d + 2b` corresponding branch pairs
have equal hues, provided `u(1+c*t²) = s`. Here `d` is the (odd) degree of each block. -/
theorem collision_bound {b : ℕ} (w g : Fin b → E) (hg : ∃ j, g j ≠ 0)
    (s c : K) (hs : s ≠ 0) (hc : c ≠ 0) (h2 : (2:K) ≠ 0) (hd : Odd (Module.finrank K E))
    {J : Type*} [Fintype J] (t u : J → K) (ht : Function.Injective t)
    (htu : ∀ i, u i * (1+c*t i^2) = s)
    (hcol : ∀ i, hue (u i) (fun j => w j + algebraMap K E (t i) * g j) =
                 hue (u i) (fun j => w j - algebraMap K E (t i) * g j)) :
    Fintype.card J ≤ Module.finrank K E + 2*b := by
  obtain ⟨P, hP, hdeg, hroots⟩ := exists_collision_poly w g hg s c hs hc h2 hd
  apply LE.le.trans _ hdeg
  by_contra! h
  exact hP (P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero ht (fun i => hroots _ _ (htu i) (hcol i)) h)

/-- Ready-to-use version for digit vectors: over a finite field of odd characteristic,
one scalar-valued hue suffices, and no more than `4 * sqrt m + 3` distinct parameters
can have both endpoint hues equal on a common nonconstant affine line. -/
theorem exists_vector_hue (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    ∃ H : K → (Fin m → K) → K, ∀ (w g : Fin m → K) (s c : K),
      g ≠ 0 → s ≠ 0 → c ≠ 0 →
      ∀ (T : Finset K) (u : K → K),
        (∀ t ∈ T, u t * (1+c*t^2) = s) →
        (∀ t ∈ T, H (u t) (w + t • g) = H (u t) (w - t • g)) →
        T.card ≤ 4 * m.sqrt + 3 := by
  classical
  let d := 2*m.sqrt+1
  let b := m.sqrt+1
  have : NeZero d := ⟨by dsimp [d]; omega⟩
  let E := FiniteField.Extension K p d
  have hdim : Module.finrank K E = d := FiniteField.finrank_extension K p d
  have hd : Odd (Module.finrank K E) := ⟨m.sqrt, hdim⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin m → K) →ₗ[K] (Fin b → E), Function.Injective L := by
    apply finrank_le_iff_exists_linearMap.mp
    rw [Module.finrank_pi, Module.finrank_pi_fintype, Fintype.card_fin]
    simp only [hdim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [b,d]
    nlinarith [Nat.lt_succ_sqrt' m]
  refine ⟨fun u a => hue u (L a), ?_⟩
  intro w g s c hg hs hc T u heqt heqh
  have hdir : ∃ j, L g j ≠ 0 := by
    by_contra! hn
    apply hg
    apply hL
    ext j
    simpa using hn j
  have coll (t : T) : hue (u t) (fun j => L w j + algebraMap K E (t:K) * L g j) =
                      hue (u t) (fun j => L w j - algebraMap K E (t:K) * L g j) := by
    have heval : hue (u t) (L (w + (t:K) • g)) = hue (u t) (L (w - (t:K) • g)) := heqh t t.property
    rw [map_add, map_sub, L.map_smul] at heval
    simpa only [Pi.add_def, Pi.sub_def, Pi.smul_def, Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply] using heval
  have h := collision_bound (L w) (L g) hdir s c hs hc h2 hd (J:=T) (·.val)
    (fun t => u t) Subtype.val_injective (fun t => heqt t t.property) coll
  simp only [Fintype.card_coe, hdim] at h
  dsimp [d, b] at h
  omega

end Erdos66.NormHue

#print axioms Erdos66.NormHue.exists_vector_hue
