import FormalConjecturesUtil
import Submission.CurveBound
import Submission.Bertini

/-!
# Prime-Square Algebraic Dichotomy

This file proves the **Prime-Square Algebraic Dichotomy** (`Erdos571.prime_square_algebraic_dichotomy`):
for fixed dimensions and degree bounds `(N, E, M, L, d)`, there exist constants `C` and `p₀` such
that for every prime `p ≥ p₀` and every finite field `K` of cardinality `p ^ 2`, every constructible
set `S ⊆ K ^ N` cut out by `E` polynomial equations of total degree `≤ d` and `M` disjunctions of
`L` polynomial inequations of total degree `≤ d` satisfies either `|S| ≤ C` or `|S| ^ 2 ≥ p ^ 3`.

The proof proceeds by contradiction via an ultraproduct `K_u ⊆ Ω_u` of the finite fields `K_n` and
their algebraic closures `Ω_n`, constructing a Frobenius-invariant maximal large prime ideal
`P_max ⊆ Ω_u[X]`, descending its generators to `K_u[X]`, applying `Erdos571.charZero_plane_curve_slice`,
and descending the resulting absolutely irreducible plane curve back to a large prime-square field
`K_n` to contradict `Erdos571.plane_curve_points_lower_bound`.
-/

namespace Erdos571

namespace Dichotomy

/- ### Section 1: Ultraproduct of Fields, Characteristic Zero, Algebraic Closure, and Frobenius -/

/-- The maximal ideal of sequences vanishing `𝒰`-almost everywhere in `∀ n, F n`. -/
def ultraIdeal (𝒰 : Ultrafilter ℕ) (F : ℕ → Type*) [∀ n, Field (F n)] : Ideal (∀ n, F n) where
  carrier := {f | ∀ᶠ n in (𝒰 : Filter ℕ), f n = 0}
  add_mem' ha hb := (ha.and hb).mono fun _ ⟨h1, h2⟩ => by simp [h1, h2]
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  smul_mem' _ _ hx := hx.mono fun _ h => by simp [h]

instance ultraIdeal_isMaximal (𝒰 : Ultrafilter ℕ) (F : ℕ → Type*) [∀ n, Field (F n)] :
    (ultraIdeal 𝒰 F).IsMaximal := by
  classical
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have hbot : ∀ᶠ n : ℕ in (𝒰 : Filter ℕ), False :=
      h1.mono fun _ hn => one_ne_zero hn
    exact 𝒰.neBot.ne (Filter.empty_mem_iff_bot.mp hbot)
  · intro J x hIJ hx hxJ
    have hx_ne : ∀ᶠ n in (𝒰 : Filter ℕ), x n ≠ 0 := by
      rwa [Ultrafilter.eventually_not]
    let z : ∀ n, F n := fun n => if x n = 0 then 1 else 0
    let y : ∀ n, F n := fun n => (x n)⁻¹
    have hz : z ∈ ultraIdeal 𝒰 F := hx_ne.mono fun _ hn => if_neg hn
    have h1 : (1 : ∀ n, F n) = z + y * x := by
      ext n
      by_cases h0 : x n = 0
      · simp [z, y, h0]
      · simp [z, y, h0]
    rw [h1]
    exact J.add_mem (hIJ hz) (J.mul_mem_left y hxJ)

/-- The ultraproduct field of a family of fields `F : ℕ → Type*` along an ultrafilter `𝒰`. -/
abbrev Ultra (𝒰 : Ultrafilter ℕ) (F : ℕ → Type*) [∀ n, Field (F n)] :=
  (∀ n, F n) ⧸ ultraIdeal 𝒰 F

noncomputable instance ultraField (𝒰 : Ultrafilter ℕ) (F : ℕ → Type*) [∀ n, Field (F n)] :
    Field (Ultra 𝒰 F) :=
  Ideal.Quotient.field (ultraIdeal 𝒰 F)

/-- Canonical quotient homomorphism `(∀ n, F n) →+* Ultra 𝒰 F`. -/
def ultraMk (𝒰 : Ultrafilter ℕ) {F : ℕ → Type*} [∀ n, Field (F n)] :
    (∀ n, F n) →+* Ultra 𝒰 F :=
  Ideal.Quotient.mk (ultraIdeal 𝒰 F)

lemma ultraMk_eq_zero_iff {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (f : ∀ n, F n) :
    ultraMk 𝒰 f = 0 ↔ ∀ᶠ n in (𝒰 : Filter ℕ), f n = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma ultraMk_eq_iff {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (f g : ∀ n, F n) :
    ultraMk 𝒰 f = ultraMk 𝒰 g ↔ ∀ᶠ n in (𝒰 : Filter ℕ), f n = g n := by
  rw [← sub_eq_zero, ← map_sub, ultraMk_eq_zero_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun n => sub_eq_zero)

lemma ultraMk_ne_iff {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (f g : ∀ n, F n) :
    ultraMk 𝒰 f ≠ ultraMk 𝒰 g ↔ ∀ᶠ n in (𝒰 : Filter ℕ), f n ≠ g n := by
  rw [ne_eq, ultraMk_eq_iff, Ultrafilter.eventually_not]

lemma ultraMk_surjective (𝒰 : Ultrafilter ℕ) {F : ℕ → Type*} [∀ n, Field (F n)] :
    Function.Surjective (ultraMk 𝒰 (F := F)) :=
  Ideal.Quotient.mk_surjective

/-- Pick a representative sequence for an element of `Ultra 𝒰 F`. -/
noncomputable def ultraRep {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (x : Ultra 𝒰 F) : ∀ n, F n :=
  Classical.choose (ultraMk_surjective 𝒰 x)

@[simp]
lemma ultraMk_ultraRep {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (x : Ultra 𝒰 F) : ultraMk 𝒰 (ultraRep x) = x :=
  Classical.choose_spec (ultraMk_surjective 𝒰 x)

lemma ultraMk_sum {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {ι : Type*} (s : Finset ι) (f : ι → ∀ n, F n) :
    ultraMk 𝒰 (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, ultraMk 𝒰 (f i) := by
  have h : (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, f i := by
    ext n
    simp
  rw [h, map_sum]

/-- Componentwise ring homomorphism between ultraproducts. -/
noncomputable def ultraMap {𝒰 : Ultrafilter ℕ} {F G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Field (G n)] (φ : ∀ n, F n →+* G n) :
    Ultra 𝒰 F →+* Ultra 𝒰 G :=
  Ideal.Quotient.lift (ultraIdeal 𝒰 F)
    ((ultraMk 𝒰).comp (RingHom.pi fun n => (φ n).comp (Pi.evalRingHom F n)))
    (fun f hf => by
      change ultraMk 𝒰 (fun n => φ n (f n)) = 0
      rw [ultraMk_eq_zero_iff]
      exact hf.mono fun n hn => by simp [hn])

@[simp]
lemma ultraMap_ultraMk {𝒰 : Ultrafilter ℕ} {F G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Field (G n)] (φ : ∀ n, F n →+* G n) (f : ∀ n, F n) :
    ultraMap φ (ultraMk 𝒰 f) = ultraMk 𝒰 (fun n => φ n (f n)) := rfl

/-- Componentwise ring equivalence between ultraproducts. -/
noncomputable def ultraEquiv {𝒰 : Ultrafilter ℕ} {F G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Field (G n)] (e : ∀ n, F n ≃+* G n) :
    Ultra 𝒰 F ≃+* Ultra 𝒰 G where
  toFun := ultraMap fun n => (e n).toRingHom
  invFun := ultraMap fun n => (e n).symm.toRingHom
  left_inv x := by
    obtain ⟨f, rfl⟩ := ultraMk_surjective 𝒰 x
    simp
  right_inv x := by
    obtain ⟨f, rfl⟩ := ultraMk_surjective 𝒰 x
    simp
  map_mul' := map_mul (ultraMap fun n => (e n).toRingHom)
  map_add' := map_add (ultraMap fun n => (e n).toRingHom)

@[simp]
lemma ultraEquiv_ultraMk {𝒰 : Ultrafilter ℕ} {F G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Field (G n)] (e : ∀ n, F n ≃+* G n) (f : ∀ n, F n) :
    ultraEquiv e (ultraMk 𝒰 f) = ultraMk 𝒰 (fun n => e n (f n)) := rfl

/-- If the characteristics `p n` of `F n` tend to infinity along `𝒰`, then `Ultra 𝒰 F` has
characteristic zero. -/
lemma ultra_charZero {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (p : ℕ → ℕ) [∀ n, CharP (F n) (p n)]
    (hp_large : ∀ k : ℕ, ∀ᶠ n in (𝒰 : Filter ℕ), k < p n) :
    CharZero (Ultra 𝒰 F) := by
  have : CharP (Ultra 𝒰 F) 0 := ⟨fun k => by
    constructor
    · intro hk
      rw [zero_dvd_iff]
      by_contra hk0
      have hcast : (k : Ultra 𝒰 F) = ultraMk 𝒰 (fun n => (k : F n)) := by
        rw [← map_natCast (ultraMk 𝒰) k]
        rfl
      rw [hcast, ultraMk_eq_zero_iff] at hk
      have hboth := hk.and (hp_large k)
      obtain ⟨n, hkn, hlt⟩ := hboth.exists
      have hdvd : p n ∣ k := (CharP.cast_eq_zero_iff (F n) (p n) k).mp hkn
      exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd) hlt
    · intro hk
      rw [zero_dvd_iff.mp hk, Nat.cast_zero]⟩
  exact CharP.charP_to_charZero (Ultra 𝒰 F)

/-- An ultraproduct of algebraically closed fields is algebraically closed. -/
lemma ultra_isAlgClosed {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    [∀ n, IsAlgClosed (F n)] :
    IsAlgClosed (Ultra 𝒰 F) := by
  refine IsAlgClosed.of_exists_root (Ultra 𝒰 F) fun f hf_monic hf_irr => ?_
  have hd_pos : 1 ≤ f.natDegree := by
    by_contra h
    have h0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic h0
    exact hf_irr.not_isUnit (hf1 ▸ isUnit_one)
  let d : ℕ := f.natDegree
  let c : ℕ → ∀ n, F n := fun j => ultraRep (f.coeff j)
  let fn : ∀ n, Polynomial (F n) := fun n =>
    Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.C (c j n) * Polynomial.X ^ j
  have hfn_deg : ∀ n, (fn n).degree ≠ 0 := by
    intro n
    let low : Polynomial (F n) := ∑ j ∈ Finset.range d, Polynomial.C (c j n) * Polynomial.X ^ j
    have hlow_lt : low.natDegree < (Polynomial.X ^ d : Polynomial (F n)).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      by_cases hlow0 : low = 0
      · rw [hlow0, Polynomial.natDegree_zero]
        omega
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun j hj => ?_⟩
        rw [Finset.mem_range] at hj
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (c j n) j) hj
    have hnat : (fn n).natDegree = d := by
      change (Polynomial.X ^ d + low).natDegree = d
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow_lt, Polynomial.natDegree_X_pow]
    have hne : fn n ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hnat
      omega
    rw [Polynomial.degree_eq_natDegree hne, hnat]
    exact_mod_cast (by omega : d ≠ 0)
  let r : ∀ n, F n := fun n => Classical.choose (IsAlgClosed.exists_root (fn n) (hfn_deg n))
  have hr : ∀ n, (fn n).eval (r n) = 0 := fun n =>
    Classical.choose_spec (IsAlgClosed.exists_root (fn n) (hfn_deg n))
  refine ⟨ultraMk 𝒰 r, ?_⟩
  have hf_eq : f = Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.C (f.coeff j) * Polynomial.X ^ j := by
    have h1 := Polynomial.as_sum_range_C_mul_X_pow f
    rw [Finset.sum_range_succ, Polynomial.coeff_natDegree, hf_monic.leadingCoeff,
      Polynomial.C_1, one_mul, add_comm] at h1
    exact h1
  rw [hf_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
  have hsum :
      ultraMk 𝒰 r ^ d + ∑ j ∈ Finset.range d, (Polynomial.C (f.coeff j) * Polynomial.X ^ j).eval (ultraMk 𝒰 r) =
      ultraMk 𝒰 (fun n => (fn n).eval (r n)) := by
    have hterm : ∀ j ∈ Finset.range d,
        (Polynomial.C (f.coeff j) * Polynomial.X ^ j).eval (ultraMk 𝒰 r) =
          ultraMk 𝒰 (fun n => c j n * (r n) ^ j) := by
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← ultraMk_ultraRep (f.coeff j), ← map_pow, ← map_mul]
      rfl
    rw [Finset.sum_congr rfl hterm, ← map_pow, ← map_sum, ← map_add]
    congr 1
    ext n
    simp [fn, Polynomial.eval_finsetSum]
  rw [hsum, ultraMk_eq_zero_iff]
  exact Filter.Eventually.of_forall hr

/-- Fixed-field characterization of the componentwise `p n ^ 2`-Frobenius automorphism on the
ultraproduct of algebraic closures of prime-square finite fields. -/
lemma ultra_frob_fixed_iff {𝒰 : Ultrafilter ℕ}
    {p : ℕ → ℕ} (hp : ∀ n, (p n).Prime)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Fintype (K n)]
    (hcard : ∀ n, Fintype.card (K n) = (p n) ^ 2)
    (σ_n : ∀ n, AlgebraicClosure (K n) ≃+* AlgebraicClosure (K n))
    (hσ_n : ∀ n (y : AlgebraicClosure (K n)), σ_n n y = y ^ ((p n) ^ 2))
    (x : Ultra 𝒰 (fun n => AlgebraicClosure (K n))) :
    ultraEquiv σ_n x = x ↔
      x ∈ Set.range (ultraMap (𝒰 := 𝒰) fun n => algebraMap (K n) (AlgebraicClosure (K n))) := by
  classical
  obtain ⟨g, rfl⟩ := ultraMk_surjective 𝒰 x
  constructor
  · intro hx
    rw [ultraEquiv_ultraMk, ultraMk_eq_iff] at hx
    have hpow : ∀ᶠ n in (𝒰 : Filter ℕ), (g n) ^ ((p n) ^ 2) = g n :=
      hx.mono fun n hn => by rwa [← hσ_n n]
    let f : ∀ n, K n := fun n =>
      if h : (g n) ^ ((p n) ^ 2) = g n then
        Classical.choose (CurveBound.mem_range_algebraMap_of_pow_sq_eq (hp n) (hcard n) h)
      else 0
    refine ⟨ultraMk 𝒰 f, ?_⟩
    rw [ultraMap_ultraMk, ultraMk_eq_iff]
    exact hpow.mono fun n hn => by
      simp only [f, dif_pos hn]
      exact Classical.choose_spec (CurveBound.mem_range_algebraMap_of_pow_sq_eq (hp n) (hcard n) hn)
  · rintro ⟨a, ha⟩
    obtain ⟨f, rfl⟩ := ultraMk_surjective 𝒰 a
    rw [← ha, ultraMap_ultraMk, ultraEquiv_ultraMk, ultraMk_eq_iff]
    refine Filter.Eventually.of_forall fun n => ?_
    rw [hσ_n n, ← map_pow, ← hcard n, FiniteField.pow_card]

/- ### Section 2: Ultraproduct Polynomial Lifting, `clearEval` Descent, and Irreducibility -/

/-- A finite set of exponent vectors containing all monomials of total degree `≤ d`. -/
noncomputable def boundedMonomials (N d : ℕ) : Finset (Fin N →₀ ℕ) :=
  (Finset.univ : Finset (Fin N → Fin (d + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)))

lemma mem_boundedMonomials_of_sum_le {N d : ℕ} {s : Fin N →₀ ℕ}
    (hs : (s.sum fun _ e => e) ≤ d) : s ∈ boundedMonomials N d := by
  rw [boundedMonomials, Finset.mem_image]
  have hi : ∀ i : Fin N, s i < d + 1 := by
    intro i
    have h1 : s i ≤ ∑ j : Fin N, s j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (s.sum fun _ e => e) = ∑ j : Fin N, s j :=
      Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)
    omega
  refine ⟨fun i => ⟨s i, hi i⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

lemma support_subset_boundedMonomials {R : Type*} [CommSemiring R] {N d : ℕ}
    {p : MvPolynomial (Fin N) R} (hdeg : p.totalDegree ≤ d) :
    p.support ⊆ boundedMonomials N d := by
  intro s hs
  apply mem_boundedMonomials_of_sum_le
  have hle : (s.sum fun _ e => e) ≤ p.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hs
  exact le_trans hle hdeg

lemma mvPolynomial_eq_sum_boundedMonomials {R : Type*} [CommSemiring R] {N d : ℕ}
    {p : MvPolynomial (Fin N) R} (hdeg : p.totalDegree ≤ d) :
    p = ∑ s ∈ boundedMonomials N d, MvPolynomial.monomial s (p.coeff s) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  refine Finset.sum_subset (support_subset_boundedMonomials hdeg) fun s _ hs => ?_
  rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]

/-- Collect a degree-bounded sequence of multivariate polynomials into `MvPolynomial (Fin N) (Ultra 𝒰 F)`. -/
noncomputable def ultraMvPoly (𝒰 : Ultrafilter ℕ) {F : ℕ → Type*} [∀ n, Field (F n)]
    {N : ℕ} (d : ℕ) (p_seq : ∀ n, MvPolynomial (Fin N) (F n)) :
    MvPolynomial (Fin N) (Ultra 𝒰 F) :=
  ∑ s ∈ boundedMonomials N d,
    MvPolynomial.monomial s (ultraMk 𝒰 fun n => (p_seq n).coeff s)

lemma coeff_ultraMvPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {N d : ℕ} {p_seq : ∀ n, MvPolynomial (Fin N) (F n)}
    (hdeg : ∀ n, (p_seq n).totalDegree ≤ d) (s : Fin N →₀ ℕ) :
    (ultraMvPoly 𝒰 d p_seq).coeff s = ultraMk 𝒰 (fun n => (p_seq n).coeff s) := by
  classical
  rw [ultraMvPoly, MvPolynomial.coeff_sum]
  by_cases hs : s ∈ boundedMonomials N d
  · rw [Finset.sum_eq_single s]
    · simp [MvPolynomial.coeff_monomial]
    · intro t _ hts
      simp [MvPolynomial.coeff_monomial, hts]
    · intro hnot
      exact (hnot hs).elim
  · have hzero : ∀ t ∈ boundedMonomials N d,
        MvPolynomial.coeff s (MvPolynomial.monomial t (ultraMk 𝒰 fun n => (p_seq n).coeff t)) = 0 := by
      intro t ht
      have hts : t ≠ s := fun h => hs (h ▸ ht)
      simp [MvPolynomial.coeff_monomial, hts]
    rw [Finset.sum_eq_zero hzero]
    symm
    rw [ultraMk_eq_zero_iff]
    refine Filter.Eventually.of_forall fun n => ?_
    exact MvPolynomial.notMem_support_iff.mp fun hmem =>
      hs (support_subset_boundedMonomials (hdeg n) hmem)

lemma eval_ultraMvPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {N d : ℕ} {p_seq : ∀ n, MvPolynomial (Fin N) (F n)}
    (hdeg : ∀ n, (p_seq n).totalDegree ≤ d) (x : Fin N → ∀ n, F n) :
    MvPolynomial.eval (fun i => ultraMk 𝒰 (x i)) (ultraMvPoly 𝒰 d p_seq) =
      ultraMk 𝒰 (fun n => MvPolynomial.eval (fun i => x i n) (p_seq n)) := by
  rw [ultraMvPoly, map_sum]
  have hterm : ∀ s ∈ boundedMonomials N d,
      MvPolynomial.eval (fun i => ultraMk 𝒰 (x i))
          (MvPolynomial.monomial s (ultraMk 𝒰 fun n => (p_seq n).coeff s)) =
        ultraMk 𝒰 (fun n => (p_seq n).coeff s * s.prod fun i e => (x i n) ^ e) := by
    intro s _
    rw [MvPolynomial.eval_monomial]
    have hprod : (s.prod fun i e => (ultraMk 𝒰 (x i)) ^ e) =
        ultraMk 𝒰 (fun n => s.prod fun i e => (x i n) ^ e) := by
      rw [Finsupp.prod]
      have h1 : (∏ i ∈ s.support, (ultraMk 𝒰 (x i)) ^ s i) =
          ∏ i ∈ s.support, ultraMk 𝒰 (fun n => (x i n) ^ s i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← map_pow]
        rfl
      rw [h1, ← map_prod]
      congr 1
      ext n
      rw [Finsupp.prod, Finset.prod_apply]
    rw [hprod, ← map_mul]
    rfl
  rw [Finset.sum_congr rfl hterm, ← map_sum]
  congr 1
  ext n
  rw [Finset.sum_apply]
  conv_rhs => rw [mvPolynomial_eq_sum_boundedMonomials (hdeg n)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial]

lemma support_eventually_eq_ultraMvPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {N d : ℕ} {p_seq : ∀ n, MvPolynomial (Fin N) (F n)}
    (hdeg : ∀ n, (p_seq n).totalDegree ≤ d) :
    ∀ᶠ n in (𝒰 : Filter ℕ), (p_seq n).support = (ultraMvPoly 𝒰 d p_seq).support := by
  have hsub_u : (ultraMvPoly 𝒰 d p_seq).support ⊆ boundedMonomials N d := by
    intro s hs
    by_contra hnot
    rw [MvPolynomial.mem_support_iff, coeff_ultraMvPoly hdeg] at hs
    apply hs
    rw [ultraMk_eq_zero_iff]
    refine Filter.Eventually.of_forall fun n => ?_
    exact MvPolynomial.notMem_support_iff.mp fun hmem =>
      hnot (support_subset_boundedMonomials (hdeg n) hmem)
  have hall : ∀ s ∈ boundedMonomials N d,
      ∀ᶠ n in (𝒰 : Filter ℕ),
        s ∈ (p_seq n).support ↔ s ∈ (ultraMvPoly 𝒰 d p_seq).support := by
    intro s _
    by_cases hs : s ∈ (ultraMvPoly 𝒰 d p_seq).support
    · have hs' : (ultraMvPoly 𝒰 d p_seq).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      rw [coeff_ultraMvPoly hdeg] at hs'
      have hne : ultraMk 𝒰 (fun n => (p_seq n).coeff s) ≠ ultraMk 𝒰 (fun _ => 0) := hs'
      rw [ultraMk_ne_iff] at hne
      exact hne.mono fun n hn => by
        simp [MvPolynomial.mem_support_iff, hn, hs]
    · have h0 : (ultraMvPoly 𝒰 d p_seq).coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [coeff_ultraMvPoly hdeg, ultraMk_eq_zero_iff] at h0
      exact h0.mono fun n hn => by simp [MvPolynomial.mem_support_iff, hn, hs]
  rw [← Filter.eventually_all_finset] at hall
  exact hall.mono fun n hn => by
    ext s
    by_cases hs : s ∈ boundedMonomials N d
    · exact hn s hs
    · constructor
      · intro h; exact (hs (support_subset_boundedMonomials (hdeg n) h)).elim
      · intro h; exact (hs (hsub_u h)).elim

lemma totalDegree_eventually_eq_ultraMvPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {N d : ℕ} {p_seq : ∀ n, MvPolynomial (Fin N) (F n)}
    (hdeg : ∀ n, (p_seq n).totalDegree ≤ d) :
    ∀ᶠ n in (𝒰 : Filter ℕ), (p_seq n).totalDegree = (ultraMvPoly 𝒰 d p_seq).totalDegree :=
  (support_eventually_eq_ultraMvPoly hdeg).mono fun n hn => by
    simp only [MvPolynomial.totalDegree, hn]

lemma ultraMvPoly_prod {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {N d M : ℕ} {q_seq : ∀ n, Fin M → MvPolynomial (Fin N) (F n)}
    (hdeg : ∀ n j, (q_seq n j).totalDegree ≤ d) :
    ultraMvPoly 𝒰 (M * d) (fun n => ∏ j : Fin M, q_seq n j) =
      ∏ j : Fin M, ultraMvPoly 𝒰 d (fun n => q_seq n j) := by
  have hprod_deg : ∀ n (s : Finset (Fin M)),
      (∏ j ∈ s, q_seq n j).totalDegree ≤ s.card * d := by
    intro n s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hdeg n a) ih)
  have hmain : ∀ (s : Finset (Fin M)),
      ultraMvPoly 𝒰 (s.card * d) (fun n => ∏ j ∈ s, q_seq n j) =
        ∏ j ∈ s, ultraMvPoly 𝒰 d (fun n => q_seq n j) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      ext m
      rw [Finset.card_empty, zero_mul, Finset.prod_empty, coeff_ultraMvPoly (fun n => by simp)]
      simp only [Finset.prod_empty, MvPolynomial.coeff_one]
      split_ifs with hm
      · exact map_one (ultraMk 𝒰)
      · exact map_zero (ultraMk 𝒰)
    | insert a s ha ih =>
      ext m
      have hdeg_ins : ∀ n, (∏ j ∈ insert a s, q_seq n j).totalDegree ≤ (insert a s).card * d :=
        fun n => hprod_deg n (insert a s)
      rw [coeff_ultraMvPoly hdeg_ins, Finset.prod_insert ha, MvPolynomial.coeff_mul, ← ih]
      simp only [Finset.prod_insert ha, MvPolynomial.coeff_mul]
      rw [ultraMk_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [coeff_ultraMvPoly (fun n => hdeg n a), coeff_ultraMvPoly (fun n => hprod_deg n s),
        ← map_mul]
      rfl
  simpa using hmain Finset.univ

/-- Collect a degree-bounded sequence of univariate polynomials into `Polynomial (Ultra 𝒰 F)`. -/
noncomputable def ultraPoly (𝒰 : Ultrafilter ℕ) {F : ℕ → Type*} [∀ n, Field (F n)]
    (D : ℕ) (p_seq : ∀ n, Polynomial (F n)) : Polynomial (Ultra 𝒰 F) :=
  ∑ j ∈ Finset.range (D + 1),
    Polynomial.C (ultraMk 𝒰 fun n => (p_seq n).coeff j) * Polynomial.X ^ j

lemma coeff_ultraPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {D : ℕ} {p_seq : ∀ n, Polynomial (F n)}
    (hdeg : ∀ᶠ n in (𝒰 : Filter ℕ), (p_seq n).natDegree ≤ D) (j : ℕ) :
    (ultraPoly 𝒰 D p_seq).coeff j = ultraMk 𝒰 (fun n => (p_seq n).coeff j) := by
  classical
  rw [ultraPoly, Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ D
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hkj)]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · have hzero : ∀ k ∈ Finset.range (D + 1),
        (Polynomial.C (ultraMk 𝒰 fun n => (p_seq n).coeff k) * Polynomial.X ^ k).coeff j = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    rw [Finset.sum_eq_zero hzero]
    symm
    rw [ultraMk_eq_zero_iff]
    exact hdeg.mono fun n hn => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma ultraPoly_eq_iff {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {D : ℕ} {p_seq q_seq : ∀ n, Polynomial (F n)}
    (hp : ∀ᶠ n in (𝒰 : Filter ℕ), (p_seq n).natDegree ≤ D)
    (hq : ∀ᶠ n in (𝒰 : Filter ℕ), (q_seq n).natDegree ≤ D) :
    ultraPoly 𝒰 D p_seq = ultraPoly 𝒰 D q_seq ↔ ∀ᶠ n in (𝒰 : Filter ℕ), p_seq n = q_seq n := by
  constructor
  · intro heq
    have hcoeff : ∀ j ∈ Finset.range (D + 1),
        ∀ᶠ n in (𝒰 : Filter ℕ), (p_seq n).coeff j = (q_seq n).coeff j := by
      intro j _
      rw [← ultraMk_eq_iff, ← coeff_ultraPoly hp, ← coeff_ultraPoly hq, heq]
    rw [← Filter.eventually_all_finset] at hcoeff
    exact (hcoeff.and (hp.and hq)).mono fun n ⟨hc, hpn, hqn⟩ => by
      ext j
      by_cases hj : j ≤ D
      · exact hc j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · intro heq
    ext j
    rw [coeff_ultraPoly hp, coeff_ultraPoly hq, ultraMk_eq_iff]
    exact heq.mono fun n hn => by rw [hn]

/-- Lift a univariate polynomial over `Ultra 𝒰 F` to a sequence of polynomials over `F n`. -/
noncomputable def liftPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (p : Polynomial (Ultra 𝒰 F)) (n : ℕ) : Polynomial (F n) :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (ultraRep (p.coeff j) n) * Polynomial.X ^ j

lemma natDegree_liftPoly_le {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (p : Polynomial (Ultra 𝒰 F)) (n : ℕ) :
    (liftPoly p n).natDegree ≤ p.natDegree := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  rw [Finset.mem_range] at hj
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

lemma coeff_liftPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (p : Polynomial (Ultra 𝒰 F)) (n j : ℕ) :
    (liftPoly p n).coeff j = if j ≤ p.natDegree then ultraRep (p.coeff j) n else 0 := by
  classical
  rw [liftPoly, Polynomial.finsetSum_coeff]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hkj)]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

lemma ultraPoly_liftPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (p : Polynomial (Ultra 𝒰 F)) {D : ℕ} (hD : p.natDegree ≤ D) :
    ultraPoly 𝒰 D (liftPoly p) = p := by
  ext j
  rw [coeff_ultraPoly (Filter.Eventually.of_forall fun n => le_trans (natDegree_liftPoly_le p n) hD)]
  by_cases hj : j ≤ p.natDegree
  · simp [coeff_liftPoly, hj]
  · simp only [coeff_liftPoly, hj, ↓reduceIte]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact map_zero (ultraMk 𝒰)

lemma liftPoly_ne_zero {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {p : Polynomial (Ultra 𝒰 F)} (hp : p ≠ 0) :
    ∀ᶠ n in (𝒰 : Filter ℕ), liftPoly p n ≠ 0 := by
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hne : ultraMk 𝒰 (ultraRep (p.coeff p.natDegree)) ≠ ultraMk 𝒰 0 := by
    simpa using hlc
  rw [ultraMk_ne_iff] at hne
  exact hne.mono fun n hn h0 => hn (by
    have := congrArg (fun q : Polynomial (F n) => q.coeff p.natDegree) h0
    simpa [coeff_liftPoly] using this)

/-- Maximum `X`-degree among the coefficients of a bivariate polynomial in `R[X][Y]`. -/
noncomputable def bivXDeg {R : Type*} [Semiring R] (P : Polynomial (Polynomial R)) : ℕ :=
  (Finset.range (P.natDegree + 1)).sup fun j => (P.coeff j).natDegree

lemma coeff_natDegree_le_bivXDeg {R : Type*} [Semiring R]
    (P : Polynomial (Polynomial R)) (j : ℕ) :
    (P.coeff j).natDegree ≤ bivXDeg P := by
  by_cases hj : j ≤ P.natDegree
  · exact Finset.le_sup (f := fun j => (P.coeff j).natDegree)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.natDegree_zero]
    exact Nat.zero_le _

/-- Collect a degree-bounded sequence of bivariate polynomials into `Polynomial (Polynomial (Ultra 𝒰 F))`. -/
noncomputable def ultraBivPoly (𝒰 : Ultrafilter ℕ) {F : ℕ → Type*} [∀ n, Field (F n)]
    (Dy Dx : ℕ) (P_seq : ∀ n, Polynomial (Polynomial (F n))) :
    Polynomial (Polynomial (Ultra 𝒰 F)) :=
  ∑ j ∈ Finset.range (Dy + 1),
    Polynomial.C (ultraPoly 𝒰 Dx fun n => (P_seq n).coeff j) * Polynomial.X ^ j

lemma coeff_ultraBivPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {Dy Dx : ℕ} {P_seq : ∀ n, Polynomial (Polynomial (F n))}
    (hy : ∀ᶠ n in (𝒰 : Filter ℕ), (P_seq n).natDegree ≤ Dy)
    (hx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((P_seq n).coeff j).natDegree ≤ Dx)
    (j k : ℕ) :
    ((ultraBivPoly 𝒰 Dy Dx P_seq).coeff j).coeff k =
      ultraMk 𝒰 (fun n => ((P_seq n).coeff j).coeff k) := by
  classical
  rw [ultraBivPoly, Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ Dy
  · rw [Finset.sum_eq_single j]
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      exact coeff_ultraPoly (hx.mono fun n hn => hn j) k
    · intro l _ hlj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hlj)]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · have hzero : ∀ l ∈ Finset.range (Dy + 1),
        (Polynomial.C (ultraPoly 𝒰 Dx fun n => (P_seq n).coeff l) * Polynomial.X ^ l).coeff j = 0 := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    rw [Finset.sum_eq_zero hzero, Polynomial.coeff_zero]
    symm
    rw [ultraMk_eq_zero_iff]
    exact hy.mono fun n hn => by
      have h0 : (P_seq n).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, Polynomial.coeff_zero]

lemma ultraBivPoly_eq_iff {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {Dy Dx : ℕ} {P_seq Q_seq : ∀ n, Polynomial (Polynomial (F n))}
    (hPy : ∀ᶠ n in (𝒰 : Filter ℕ), (P_seq n).natDegree ≤ Dy)
    (hPx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((P_seq n).coeff j).natDegree ≤ Dx)
    (hQy : ∀ᶠ n in (𝒰 : Filter ℕ), (Q_seq n).natDegree ≤ Dy)
    (hQx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((Q_seq n).coeff j).natDegree ≤ Dx) :
    ultraBivPoly 𝒰 Dy Dx P_seq = ultraBivPoly 𝒰 Dy Dx Q_seq ↔
      ∀ᶠ n in (𝒰 : Filter ℕ), P_seq n = Q_seq n := by
  constructor
  · intro heq
    have hcoeff : ∀ j ∈ Finset.range (Dy + 1), ∀ k ∈ Finset.range (Dx + 1),
        ∀ᶠ n in (𝒰 : Filter ℕ), ((P_seq n).coeff j).coeff k = ((Q_seq n).coeff j).coeff k := by
      intro j _ k _
      rw [← ultraMk_eq_iff, ← coeff_ultraBivPoly hPy hPx, ← coeff_ultraBivPoly hQy hQx, heq]
    have hcoeff' : ∀ᶠ n in (𝒰 : Filter ℕ),
        ∀ j ∈ Finset.range (Dy + 1), ∀ k ∈ Finset.range (Dx + 1),
          ((P_seq n).coeff j).coeff k = ((Q_seq n).coeff j).coeff k := by
      rw [Filter.eventually_all_finset]
      intro j hj
      rw [Filter.eventually_all_finset]
      exact hcoeff j hj
    exact (hcoeff'.and ((hPy.and hPx).and (hQy.and hQx))).mono fun n ⟨hc, ⟨hpy, hpx⟩, ⟨hqy, hqx⟩⟩ => by
      ext j k
      by_cases hj : j ≤ Dy
      · by_cases hk : k ≤ Dx
        · exact hc j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
            k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpx j) (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hqx j) (by omega))]
      · have hp0 : (P_seq n).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hq0 : (Q_seq n).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hp0, hq0]
  · intro heq
    ext j k
    rw [coeff_ultraBivPoly hPy hPx, coeff_ultraBivPoly hQy hQx, ultraMk_eq_iff]
    exact heq.mono fun n hn => by rw [hn]

lemma biv_add_bounds {R : Type*} [Semiring R]
    {P Q : Polynomial (Polynomial R)} {Dy Dx : ℕ}
    (hPy : P.natDegree ≤ Dy) (hPx : ∀ j, (P.coeff j).natDegree ≤ Dx)
    (hQy : Q.natDegree ≤ Dy) (hQx : ∀ j, (Q.coeff j).natDegree ≤ Dx) :
    (P + Q).natDegree ≤ Dy ∧ ∀ j, ((P + Q).coeff j).natDegree ≤ Dx := by
  refine ⟨le_trans (Polynomial.natDegree_add_le P Q) (max_le hPy hQy), fun j => ?_⟩
  rw [Polynomial.coeff_add]
  exact le_trans (Polynomial.natDegree_add_le (P.coeff j) (Q.coeff j)) (max_le (hPx j) (hQx j))

lemma biv_mul_bounds {R : Type*} [Semiring R]
    {P Q : Polynomial (Polynomial R)} {Dy₁ Dx₁ Dy₂ Dx₂ : ℕ}
    (hPy : P.natDegree ≤ Dy₁) (hPx : ∀ j, (P.coeff j).natDegree ≤ Dx₁)
    (hQy : Q.natDegree ≤ Dy₂) (hQx : ∀ j, (Q.coeff j).natDegree ≤ Dx₂) :
    (P * Q).natDegree ≤ Dy₁ + Dy₂ ∧ ∀ j, ((P * Q).coeff j).natDegree ≤ Dx₁ + Dx₂ := by
  refine ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hPy hQy), fun j => ?_⟩
  rw [Polynomial.coeff_mul]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun ab _ => ?_⟩
  exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hPx ab.1) (hQx ab.2))

lemma biv_pow_bounds {R : Type*} [Semiring R]
    {P : Polynomial (Polynomial R)} {Dy Dx : ℕ}
    (hPy : P.natDegree ≤ Dy) (hPx : ∀ j, (P.coeff j).natDegree ≤ Dx) (k : ℕ) :
    (P ^ k).natDegree ≤ k * Dy ∧ ∀ j, ((P ^ k).coeff j).natDegree ≤ k * Dx := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul, Polynomial.natDegree_one, le_refl, true_and]
    intro j
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact biv_mul_bounds ih.1 ih.2 hPy hPx

lemma biv_sum_bounds {R ι : Type*} [Semiring R] (s : Finset ι)
    {f : ι → Polynomial (Polynomial R)} {Dy Dx : ℕ}
    (hy : ∀ i ∈ s, (f i).natDegree ≤ Dy)
    (hx : ∀ i ∈ s, ∀ j, ((f i).coeff j).natDegree ≤ Dx) :
    (∑ i ∈ s, f i).natDegree ≤ Dy ∧ ∀ j, ((∑ i ∈ s, f i).coeff j).natDegree ≤ Dx := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := ih (fun i hi => hy i (Finset.mem_insert_of_mem hi))
      (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    exact biv_add_bounds (hy a (Finset.mem_insert_self a s))
      (hx a (Finset.mem_insert_self a s)) h1.1 h1.2

lemma ultraBivPoly_add {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {Dy Dx : ℕ} {P_seq Q_seq : ∀ n, Polynomial (Polynomial (F n))}
    (hPy : ∀ᶠ n in (𝒰 : Filter ℕ), (P_seq n).natDegree ≤ Dy)
    (hPx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((P_seq n).coeff j).natDegree ≤ Dx)
    (hQy : ∀ᶠ n in (𝒰 : Filter ℕ), (Q_seq n).natDegree ≤ Dy)
    (hQx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((Q_seq n).coeff j).natDegree ≤ Dx) :
    ultraBivPoly 𝒰 Dy Dx (fun n => P_seq n + Q_seq n) =
      ultraBivPoly 𝒰 Dy Dx P_seq + ultraBivPoly 𝒰 Dy Dx Q_seq := by
  have hsumy : ∀ᶠ n in (𝒰 : Filter ℕ), (P_seq n + Q_seq n).natDegree ≤ Dy :=
    (hPy.and hQy).mono fun n h => le_trans (Polynomial.natDegree_add_le (P_seq n) (Q_seq n)) (max_le h.1 h.2)
  have hsumx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((P_seq n + Q_seq n).coeff j).natDegree ≤ Dx :=
    (hPx.and hQx).mono fun n h j => by
      rw [Polynomial.coeff_add]
      exact le_trans (Polynomial.natDegree_add_le ((P_seq n).coeff j) ((Q_seq n).coeff j)) (max_le (h.1 j) (h.2 j))
  ext j k
  rw [coeff_ultraBivPoly hsumy hsumx, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_ultraBivPoly hPy hPx, coeff_ultraBivPoly hQy hQx, ← map_add]
  congr 1

lemma ultraBivPoly_mul {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {Dy₁ Dx₁ Dy₂ Dx₂ : ℕ} {P_seq Q_seq : ∀ n, Polynomial (Polynomial (F n))}
    (hPy : ∀ᶠ n in (𝒰 : Filter ℕ), (P_seq n).natDegree ≤ Dy₁)
    (hPx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((P_seq n).coeff j).natDegree ≤ Dx₁)
    (hQy : ∀ᶠ n in (𝒰 : Filter ℕ), (Q_seq n).natDegree ≤ Dy₂)
    (hQx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((Q_seq n).coeff j).natDegree ≤ Dx₂) :
    ultraBivPoly 𝒰 (Dy₁ + Dy₂) (Dx₁ + Dx₂) (fun n => P_seq n * Q_seq n) =
      ultraBivPoly 𝒰 Dy₁ Dx₁ P_seq * ultraBivPoly 𝒰 Dy₂ Dx₂ Q_seq := by
  have hmy : ∀ᶠ n in (𝒰 : Filter ℕ), (P_seq n * Q_seq n).natDegree ≤ Dy₁ + Dy₂ :=
    (hPy.and hQy).mono fun _ h => le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h.1 h.2)
  have hmx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((P_seq n * Q_seq n).coeff j).natDegree ≤ Dx₁ + Dx₂ :=
    ((hPy.and hPx).and (hQy.and hQx)).mono fun _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ =>
      (biv_mul_bounds h1 h2 h3 h4).2
  ext j k
  rw [coeff_ultraBivPoly hmy hmx, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  rw [ultraMk_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [ultraMk_sum]
  refine Finset.sum_congr rfl fun cd _ => ?_
  rw [coeff_ultraBivPoly hPy hPx, coeff_ultraBivPoly hQy hQx, ← map_mul]
  rfl

lemma ultraBivPoly_C {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {Dx : ℕ} {p_seq : ∀ n, Polynomial (F n)}
    (hpx : ∀ᶠ n in (𝒰 : Filter ℕ), (p_seq n).natDegree ≤ Dx) :
    ultraBivPoly 𝒰 0 Dx (fun n => Polynomial.C (p_seq n)) = Polynomial.C (ultraPoly 𝒰 Dx p_seq) := by
  ext j k
  have hy : ∀ᶠ n in (𝒰 : Filter ℕ), (Polynomial.C (p_seq n)).natDegree ≤ 0 :=
    Filter.Eventually.of_forall fun _ => by simp
  have hx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ l, ((Polynomial.C (p_seq n)).coeff l).natDegree ≤ Dx :=
    hpx.mono fun n hn l => by
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hn
      · simp
  rw [coeff_ultraBivPoly hy hx, Polynomial.coeff_C]
  split_ifs with hj
  · subst hj
    simp [coeff_ultraPoly hpx]
  · simp only [Polynomial.coeff_C, hj, ↓reduceIte, Polynomial.coeff_zero]
    exact map_zero (ultraMk 𝒰)

lemma ultraBivPoly_congr_deg {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {Dy₁ Dx₁ Dy₂ Dx₂ : ℕ} {P_seq : ∀ n, Polynomial (Polynomial (F n))}
    (hPy : ∀ᶠ n in (𝒰 : Filter ℕ), (P_seq n).natDegree ≤ Dy₁)
    (hPx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((P_seq n).coeff j).natDegree ≤ Dx₁)
    (hDy : Dy₁ ≤ Dy₂) (hDx : Dx₁ ≤ Dx₂) :
    ultraBivPoly 𝒰 Dy₁ Dx₁ P_seq = ultraBivPoly 𝒰 Dy₂ Dx₂ P_seq := by
  ext j k
  rw [coeff_ultraBivPoly hPy hPx,
    coeff_ultraBivPoly (hPy.mono fun _ h => le_trans h hDy)
      (hPx.mono fun _ h l => le_trans (h l) hDx)]

lemma ultraBivPoly_map {𝒰 : Ultrafilter ℕ} {F G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Field (G n)] (φ : ∀ n, F n →+* G n)
    {Dy Dx : ℕ} {P_seq : ∀ n, Polynomial (Polynomial (F n))}
    (hPy : ∀ᶠ n in (𝒰 : Filter ℕ), (P_seq n).natDegree ≤ Dy)
    (hPx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((P_seq n).coeff j).natDegree ≤ Dx) :
    ultraBivPoly 𝒰 Dy Dx (fun n => (P_seq n).map (Polynomial.mapRingHom (φ n))) =
      (ultraBivPoly 𝒰 Dy Dx P_seq).map (Polynomial.mapRingHom (ultraMap φ)) := by
  have hGy : ∀ᶠ n in (𝒰 : Filter ℕ),
      ((P_seq n).map (Polynomial.mapRingHom (φ n))).natDegree ≤ Dy :=
    hPy.mono fun _ h => le_trans Polynomial.natDegree_map_le h
  have hGx : ∀ᶠ n in (𝒰 : Filter ℕ),
      ∀ j, (((P_seq n).map (Polynomial.mapRingHom (φ n))).coeff j).natDegree ≤ Dx :=
    hPx.mono fun n h j => by
      rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact le_trans Polynomial.natDegree_map_le (h j)
  ext j k
  rw [coeff_ultraBivPoly hGy hGx, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, coeff_ultraBivPoly hPy hPx, ultraMap_ultraMk]
  congr 1
  ext n
  simp

/-- Lift a bivariate polynomial over `Ultra 𝒰 F` to a sequence of bivariate polynomials over `F n`. -/
noncomputable def liftBivPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (P : Polynomial (Polynomial (Ultra 𝒰 F))) (n : ℕ) : Polynomial (Polynomial (F n)) :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (liftPoly (P.coeff j) n) * Polynomial.X ^ j

lemma liftBivPoly_bounds {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (P : Polynomial (Polynomial (Ultra 𝒰 F))) (n : ℕ) :
    (liftBivPoly P n).natDegree ≤ P.natDegree ∧
      ∀ j, ((liftBivPoly P n).coeff j).natDegree ≤ bivXDeg P := by
  classical
  constructor
  · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    rw [Finset.mem_range] at hj
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
  · intro j
    rw [liftBivPoly, Polynomial.finsetSum_coeff]
    by_cases hj : j ≤ P.natDegree
    · rw [Finset.sum_eq_single j]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        exact le_trans (natDegree_liftPoly_le (P.coeff j) n) (coeff_natDegree_le_bivXDeg P j)
      · intro k _ hkj
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hkj)]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
    · have hzero : ∀ k ∈ Finset.range (P.natDegree + 1),
          (Polynomial.C (liftPoly (P.coeff k) n) * Polynomial.X ^ k).coeff j = 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      rw [Finset.sum_eq_zero hzero, Polynomial.natDegree_zero]
      exact Nat.zero_le _

lemma ultraBivPoly_liftBivPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    (P : Polynomial (Polynomial (Ultra 𝒰 F))) {Dy Dx : ℕ}
    (hDy : P.natDegree ≤ Dy) (hDx : bivXDeg P ≤ Dx) :
    ultraBivPoly 𝒰 Dy Dx (liftBivPoly P) = P := by
  classical
  have hy : ∀ᶠ n in (𝒰 : Filter ℕ), (liftBivPoly P n).natDegree ≤ Dy :=
    Filter.Eventually.of_forall fun n => le_trans (liftBivPoly_bounds P n).1 hDy
  have hx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((liftBivPoly P n).coeff j).natDegree ≤ Dx :=
    Filter.Eventually.of_forall fun n j => le_trans ((liftBivPoly_bounds P n).2 j) hDx
  ext j k
  rw [coeff_ultraBivPoly hy hx]
  have hcoeff_j : ∀ n, (liftBivPoly P n).coeff j =
      if j ≤ P.natDegree then liftPoly (P.coeff j) n else 0 := by
    intro n
    rw [liftBivPoly, Polynomial.finsetSum_coeff]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hlj)]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
    · refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  simp only [hcoeff_j]
  by_cases hj : j ≤ P.natDegree
  · simp only [hj, ↓reduceIte, coeff_liftPoly]
    by_cases hk : k ≤ (P.coeff j).natDegree
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact map_zero (ultraMk 𝒰)
  · simp only [hj, ↓reduceIte, Polynomial.coeff_zero]
    have hP0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0, Polynomial.coeff_zero]
    exact map_zero (ultraMk 𝒰)

lemma liftBivPoly_monic_natDegree {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {P : Polynomial (Polynomial (Ultra 𝒰 F))} (hP : P.Monic) :
    ∀ᶠ n in (𝒰 : Filter ℕ), (liftBivPoly P n).Monic ∧ (liftBivPoly P n).natDegree = P.natDegree := by
  have hcoeff_top : ∀ᶠ n in (𝒰 : Filter ℕ), (liftBivPoly P n).coeff P.natDegree = 1 := by
    have h1 : ultraPoly 𝒰 (bivXDeg P) (fun n => (liftBivPoly P n).coeff P.natDegree) =
        ultraPoly 𝒰 (bivXDeg P) (fun _ => (1 : Polynomial (F _))) := by
      ext k
      rw [coeff_ultraPoly (Filter.Eventually.of_forall fun n => (liftBivPoly_bounds P n).2 P.natDegree),
        coeff_ultraPoly (Filter.Eventually.of_forall fun _ => by simp)]
      have hL : ((ultraBivPoly 𝒰 P.natDegree (bivXDeg P) (liftBivPoly P)).coeff P.natDegree).coeff k =
          ultraMk 𝒰 (fun n => ((liftBivPoly P n).coeff P.natDegree).coeff k) :=
        coeff_ultraBivPoly (Filter.Eventually.of_forall fun n => (liftBivPoly_bounds P n).1)
          (Filter.Eventually.of_forall fun n => (liftBivPoly_bounds P n).2) P.natDegree k
      rw [← hL, ultraBivPoly_liftBivPoly P le_rfl le_rfl, Polynomial.coeff_natDegree, hP.leadingCoeff]
      simp only [Polynomial.coeff_one]
      split_ifs
      · exact (map_one (ultraMk 𝒰)).symm
      · exact (map_zero (ultraMk 𝒰)).symm
    exact (ultraPoly_eq_iff
      (Filter.Eventually.of_forall fun n => (liftBivPoly_bounds P n).2 P.natDegree)
      (Filter.Eventually.of_forall fun _ => by simp)).mp h1
  exact hcoeff_top.mono fun n hn => by
    have hle : (liftBivPoly P n).natDegree ≤ P.natDegree := (liftBivPoly_bounds P n).1
    have hge : P.natDegree ≤ (liftBivPoly P n).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hn]; exact one_ne_zero)
    have hdeg : (liftBivPoly P n).natDegree = P.natDegree := le_antisymm hle hge
    refine ⟨?_, hdeg⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hn]

/-- Compatibility of `clearEval` with ultraproduct polynomial collection. -/
lemma ultraBivPoly_clearEval {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*} [∀ n, Field (F n)]
    {N d Dx_D Dy_c Dx_c : ℕ}
    {p_seq : ∀ n, MvPolynomial (Fin N) (F n)}
    {D_seq : ∀ n, Polynomial (F n)}
    {coords_seq : ∀ n, Fin N → Polynomial (Polynomial (F n))}
    (hp : ∀ n, (p_seq n).totalDegree ≤ d)
    (hD : ∀ n, (D_seq n).natDegree ≤ Dx_D)
    (hcy : ∀ n i, (coords_seq n i).natDegree ≤ Dy_c)
    (hcx : ∀ n i j, ((coords_seq n i).coeff j).natDegree ≤ Dx_c) :
    (∀ n, (clearEval (D_seq n) (coords_seq n) (p_seq n)).natDegree ≤ d * Dy_c ∧
      ∀ j, ((clearEval (D_seq n) (coords_seq n) (p_seq n)).coeff j).natDegree ≤
        d * Dx_D + d * Dx_c) ∧
    ultraBivPoly 𝒰 (d * Dy_c) (d * Dx_D + d * Dx_c)
        (fun n => clearEval (D_seq n) (coords_seq n) (p_seq n)) =
      clearEval (ultraPoly 𝒰 Dx_D D_seq)
        (fun i => ultraBivPoly 𝒰 Dy_c Dx_c (fun n => coords_seq n i))
        (ultraMvPoly 𝒰 d p_seq) := by
  have hterm_bounds : ∀ (n : ℕ) (s : Fin N →₀ ℕ),
      (s.sum fun _ e => e) ≤ d → ∀ (k : ℕ), k ≤ d →
        (Polynomial.C (Polynomial.C ((p_seq n).coeff s) * (D_seq n) ^ k) *
            ∏ i : Fin N, (coords_seq n i) ^ (s i)).natDegree ≤ d * Dy_c ∧
        ∀ j, ((Polynomial.C (Polynomial.C ((p_seq n).coeff s) * (D_seq n) ^ k) *
            ∏ i : Fin N, (coords_seq n i) ^ (s i)).coeff j).natDegree ≤ d * Dx_D + d * Dx_c := by
    intro n s hs k hk
    have hprod : ∀ (S : Finset (Fin N)),
        (∏ i ∈ S, (coords_seq n i) ^ (s i)).natDegree ≤ (∑ i ∈ S, s i) * Dy_c ∧
        ∀ j, ((∏ i ∈ S, (coords_seq n i) ^ (s i)).coeff j).natDegree ≤ (∑ i ∈ S, s i) * Dx_c := by
      intro S
      classical
      induction S using Finset.induction with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, zero_mul, Polynomial.natDegree_one,
          le_refl, true_and]
        intro j
        rw [Polynomial.coeff_one]
        split_ifs <;> simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.add_mul, Nat.add_mul]
        have hpow := biv_pow_bounds (hcy n a) (hcx n a) (s a)
        exact biv_mul_bounds hpow.1 hpow.2 ih.1 ih.2
    have hsum_le : ∑ i : Fin N, s i ≤ d := by
      rwa [← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
    have hP := hprod Finset.univ
    have hPy : (∏ i : Fin N, (coords_seq n i) ^ (s i)).natDegree ≤ d * Dy_c :=
      le_trans hP.1 (Nat.mul_le_mul_right Dy_c hsum_le)
    have hPx : ∀ j, ((∏ i : Fin N, (coords_seq n i) ^ (s i)).coeff j).natDegree ≤ d * Dx_c :=
      fun j => le_trans (hP.2 j) (Nat.mul_le_mul_right Dx_c hsum_le)
    have hCx : (Polynomial.C ((p_seq n).coeff s) * (D_seq n) ^ k).natDegree ≤ d * Dx_D := by
      calc (Polynomial.C ((p_seq n).coeff s) * (D_seq n) ^ k).natDegree
          ≤ (Polynomial.C ((p_seq n).coeff s)).natDegree + ((D_seq n) ^ k).natDegree :=
            Polynomial.natDegree_mul_le
        _ = ((D_seq n) ^ k).natDegree := by simp
        _ ≤ k * (D_seq n).natDegree := Polynomial.natDegree_pow_le
        _ ≤ d * Dx_D := Nat.mul_le_mul hk (hD n)
    have hC_biv : (Polynomial.C (Polynomial.C ((p_seq n).coeff s) * (D_seq n) ^ k)).natDegree ≤ 0 ∧
        ∀ j, ((Polynomial.C (Polynomial.C ((p_seq n).coeff s) * (D_seq n) ^ k)).coeff j).natDegree ≤
          d * Dx_D := by
      refine ⟨by rw [Polynomial.natDegree_C], fun j => ?_⟩
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hCx
      · simp
    have hm := biv_mul_bounds hC_biv.1 hC_biv.2 hPy hPx
    simpa only [zero_add] using hm
  have hclear_bounds : ∀ n,
      (clearEval (D_seq n) (coords_seq n) (p_seq n)).natDegree ≤ d * Dy_c ∧
      ∀ j, ((clearEval (D_seq n) (coords_seq n) (p_seq n)).coeff j).natDegree ≤
        d * Dx_D + d * Dx_c := by
    intro n
    rw [clearEval]
    refine biv_sum_bounds (p_seq n).support ?_ ?_
    · intro s hs
      have hle : (s.sum fun _ e => e) ≤ (p_seq n).totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hs
      exact (hterm_bounds n s (le_trans hle (hp n)) _ (le_trans (Nat.sub_le _ _) (hp n))).1
    · intro s hs
      have hle : (s.sum fun _ e => e) ≤ (p_seq n).totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hs
      exact (hterm_bounds n s (le_trans hle (hp n)) _ (le_trans (Nat.sub_le _ _) (hp n))).2
  refine ⟨hclear_bounds, ?_⟩
  let pu := ultraMvPoly 𝒰 d p_seq
  let Du := ultraPoly 𝒰 Dx_D D_seq
  let cu : Fin N → Polynomial (Polynomial (Ultra 𝒰 F)) :=
    fun i => ultraBivPoly 𝒰 Dy_c Dx_c (fun n => coords_seq n i)
  have hsupp_ev := support_eventually_eq_ultraMvPoly (𝒰 := 𝒰) hp
  have htdeg_ev := totalDegree_eventually_eq_ultraMvPoly (𝒰 := 𝒰) hp
  have hterm_eq : ∀ s ∈ pu.support,
      ultraBivPoly 𝒰 (d * Dy_c) (d * Dx_D + d * Dx_c)
        (fun n => Polynomial.C (Polynomial.C ((p_seq n).coeff s) *
            (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)) *
          ∏ i : Fin N, (coords_seq n i) ^ (s i)) =
      Polynomial.C (Polynomial.C (pu.coeff s) * Du ^ (pu.totalDegree - s.sum fun _ e => e)) *
        ∏ i : Fin N, (cu i) ^ (s i) := by
    intro s hs
    have hpu_deg : pu.totalDegree ≤ d := by
      obtain ⟨n, hn⟩ := htdeg_ev.exists
      rw [← hn]
      exact hp n
    have hs_sum : (s.sum fun _ e => e) ≤ d := by
      have hle : (s.sum fun _ e => e) ≤ pu.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hs
      exact le_trans hle hpu_deg
    have hk_le : pu.totalDegree - (s.sum fun _ e => e) ≤ d :=
      le_trans (Nat.sub_le _ _) hpu_deg
    have hDpow : ∀ k : ℕ,
        ultraPoly 𝒰 (k * Dx_D) (fun n => (D_seq n) ^ k) = Du ^ k := by
      intro k
      induction k with
      | zero =>
        ext j
        rw [zero_mul, pow_zero, coeff_ultraPoly (Filter.Eventually.of_forall fun _ => by simp)]
        simp only [pow_zero, Polynomial.coeff_one]
        split_ifs
        · exact map_one (ultraMk 𝒰)
        · exact map_zero (ultraMk 𝒰)
      | succ k ih =>
        ext j
        simp_rw [pow_succ]
        rw [← ih,
          coeff_ultraPoly (Filter.Eventually.of_forall fun n => by
            calc ((D_seq n) ^ k * D_seq n).natDegree
                ≤ ((D_seq n) ^ k).natDegree + (D_seq n).natDegree := Polynomial.natDegree_mul_le
              _ ≤ k * (D_seq n).natDegree + (D_seq n).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_pow_le _
              _ ≤ k * Dx_D + Dx_D := Nat.add_le_add (Nat.mul_le_mul_left k (hD n)) (hD n)
              _ = (k + 1) * Dx_D := by rw [Nat.succ_mul])]
        simp only [Polynomial.coeff_mul]
        rw [ultraMk_sum]
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [coeff_ultraPoly (Filter.Eventually.of_forall fun n =>
              le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k (hD n))),
            coeff_ultraPoly (Filter.Eventually.of_forall hD), ← map_mul]
        rfl
    have hCD : ultraPoly 𝒰 (d * Dx_D)
        (fun n => Polynomial.C ((p_seq n).coeff s) *
          (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)) =
        Polynomial.C (pu.coeff s) * Du ^ (pu.totalDegree - s.sum fun _ e => e) := by
      set k := pu.totalDegree - s.sum fun _ e => e
      have hdeg_n : ∀ n, (Polynomial.C ((p_seq n).coeff s) * (D_seq n) ^ k).natDegree ≤ d * Dx_D := by
        intro n
        calc (Polynomial.C ((p_seq n).coeff s) * (D_seq n) ^ k).natDegree
            ≤ ((D_seq n) ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ k * (D_seq n).natDegree := Polynomial.natDegree_pow_le
          _ ≤ d * Dx_D := Nat.mul_le_mul hk_le (hD n)
      ext j
      rw [coeff_ultraPoly (Filter.Eventually.of_forall hdeg_n), Polynomial.coeff_C_mul,
        ← hDpow k,
        coeff_ultraPoly (Filter.Eventually.of_forall fun n =>
          le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k (hD n))),
        coeff_ultraMvPoly hp, ← map_mul]
      congr 1
      ext n
      rw [Polynomial.coeff_C_mul]
      rfl
    have hcpow : ∀ (i : Fin N) (e : ℕ),
        ultraBivPoly 𝒰 (e * Dy_c) (e * Dx_c) (fun n => (coords_seq n i) ^ e) = (cu i) ^ e := by
      intro i e
      induction e with
      | zero =>
        ext j k
        rw [zero_mul, zero_mul, pow_zero,
          coeff_ultraBivPoly (Filter.Eventually.of_forall fun _ => by simp)
            (Filter.Eventually.of_forall fun _ l => by
              rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp)]
        simp only [pow_zero, Polynomial.coeff_one]
        split_ifs
        · simp only [Polynomial.coeff_one]
          split_ifs
          · exact map_one (ultraMk 𝒰)
          · exact map_zero (ultraMk 𝒰)
        · simp only [Polynomial.coeff_zero]
          exact map_zero (ultraMk 𝒰)
      | succ e ih =>
        simp_rw [pow_succ]
        rw [Nat.succ_mul, Nat.succ_mul, ← ih]
        exact ultraBivPoly_mul
          (Filter.Eventually.of_forall fun n => (biv_pow_bounds (hcy n i) (hcx n i) e).1)
          (Filter.Eventually.of_forall fun n => (biv_pow_bounds (hcy n i) (hcx n i) e).2)
          (Filter.Eventually.of_forall fun n => hcy n i)
          (Filter.Eventually.of_forall fun n => hcx n i)
    have hprod_bounds : ∀ (S : Finset (Fin N)) (n : ℕ),
        (∏ i ∈ S, (coords_seq n i) ^ (s i)).natDegree ≤ (∑ i ∈ S, s i) * Dy_c ∧
        ∀ j, ((∏ i ∈ S, (coords_seq n i) ^ (s i)).coeff j).natDegree ≤ (∑ i ∈ S, s i) * Dx_c := by
      intro S n
      classical
      induction S using Finset.induction with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, zero_mul, Polynomial.natDegree_one,
          le_refl, true_and]
        intro j; rw [Polynomial.coeff_one]; split_ifs <;> simp
      | insert b T hb ihT =>
        rw [Finset.prod_insert hb, Finset.sum_insert hb, Nat.add_mul, Nat.add_mul]
        have hpb := biv_pow_bounds (hcy n b) (hcx n b) (s b)
        exact biv_mul_bounds hpb.1 hpb.2 ihT.1 ihT.2
    have hcprod : ∀ (S : Finset (Fin N)),
        ultraBivPoly 𝒰 ((∑ i ∈ S, s i) * Dy_c) ((∑ i ∈ S, s i) * Dx_c)
          (fun n => ∏ i ∈ S, (coords_seq n i) ^ (s i)) =
        ∏ i ∈ S, (cu i) ^ (s i) := by
      intro S
      classical
      induction S using Finset.induction with
      | empty =>
        ext j k
        rw [Finset.sum_empty, zero_mul, zero_mul, Finset.prod_empty,
          coeff_ultraBivPoly (Filter.Eventually.of_forall fun _ => by simp)
            (Filter.Eventually.of_forall fun _ l => by
              rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> simp)]
        simp only [Finset.prod_empty, Polynomial.coeff_one]
        split_ifs
        · simp only [Polynomial.coeff_one]
          split_ifs
          · exact map_one (ultraMk 𝒰)
          · exact map_zero (ultraMk 𝒰)
        · simp only [Polynomial.coeff_zero]
          exact map_zero (ultraMk 𝒰)
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Nat.add_mul, Nat.add_mul, ← ih, ← hcpow a (s a)]
        simpa only [Finset.prod_insert ha] using ultraBivPoly_mul
          (Filter.Eventually.of_forall fun n => (biv_pow_bounds (hcy n a) (hcx n a) (s a)).1)
          (Filter.Eventually.of_forall fun n => (biv_pow_bounds (hcy n a) (hcx n a) (s a)).2)
          (Filter.Eventually.of_forall fun n => (hprod_bounds S n).1)
          (Filter.Eventually.of_forall fun n => (hprod_bounds S n).2)
    have hsum_le : ∑ i : Fin N, s i ≤ d := by
      rwa [← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
    have hC_step : ultraBivPoly 𝒰 0 (d * Dx_D)
        (fun n => Polynomial.C (Polynomial.C ((p_seq n).coeff s) *
          (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e))) =
        Polynomial.C (Polynomial.C (pu.coeff s) * Du ^ (pu.totalDegree - s.sum fun _ e => e)) := by
      rw [ultraBivPoly_C (Filter.Eventually.of_forall fun n => by
        calc (Polynomial.C ((p_seq n).coeff s) *
              (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)).natDegree
            ≤ ((D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)).natDegree :=
              Polynomial.natDegree_C_mul_le _ _
          _ ≤ (pu.totalDegree - s.sum fun _ e => e) * (D_seq n).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ d * Dx_D := Nat.mul_le_mul hk_le (hD n)), hCD]
    have hP_step : ultraBivPoly 𝒰 (d * Dy_c) (d * Dx_c)
        (fun n => ∏ i : Fin N, (coords_seq n i) ^ (s i)) =
        ∏ i : Fin N, (cu i) ^ (s i) := by
      rw [← ultraBivPoly_congr_deg
        (Filter.Eventually.of_forall fun n => (hprod_bounds Finset.univ n).1)
        (Filter.Eventually.of_forall fun n => (hprod_bounds Finset.univ n).2)
        (Nat.mul_le_mul_right Dy_c hsum_le)
        (Nat.mul_le_mul_right Dx_c hsum_le)]
      exact hcprod Finset.univ
    rw [← hC_step, ← hP_step]
    have hm := ultraBivPoly_mul
      (𝒰 := 𝒰) (Dy₁ := 0) (Dx₁ := d * Dx_D) (Dy₂ := d * Dy_c) (Dx₂ := d * Dx_c)
      (P_seq := fun n => Polynomial.C (Polynomial.C ((p_seq n).coeff s) *
        (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)))
      (Q_seq := fun n => ∏ i : Fin N, (coords_seq n i) ^ (s i))
      (Filter.Eventually.of_forall fun _ => by rw [Polynomial.natDegree_C])
      (Filter.Eventually.of_forall fun n j => by
        rw [Polynomial.coeff_C]
        split_ifs
        · calc (Polynomial.C ((p_seq n).coeff s) *
                (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)).natDegree
              ≤ ((D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)).natDegree :=
                Polynomial.natDegree_C_mul_le _ _
            _ ≤ (pu.totalDegree - s.sum fun _ e => e) * (D_seq n).natDegree :=
                Polynomial.natDegree_pow_le
            _ ≤ d * Dx_D := Nat.mul_le_mul hk_le (hD n)
        · simp)
      (Filter.Eventually.of_forall fun n =>
        le_trans (hprod_bounds Finset.univ n).1 (Nat.mul_le_mul_right Dy_c hsum_le))
      (Filter.Eventually.of_forall fun n j =>
        le_trans ((hprod_bounds Finset.univ n).2 j) (Nat.mul_le_mul_right Dx_c hsum_le))
    simpa only [zero_add] using hm
  have hsum_step : ∀ (S : Finset (Fin N →₀ ℕ)), S ⊆ pu.support →
      ultraBivPoly 𝒰 (d * Dy_c) (d * Dx_D + d * Dx_c)
        (fun n => ∑ s ∈ S,
          Polynomial.C (Polynomial.C ((p_seq n).coeff s) *
              (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)) *
            ∏ i : Fin N, (coords_seq n i) ^ (s i)) =
      ∑ s ∈ S,
        Polynomial.C (Polynomial.C (pu.coeff s) * Du ^ (pu.totalDegree - s.sum fun _ e => e)) *
          ∏ i : Fin N, (cu i) ^ (s i) := by
    intro S hS
    have hpu_deg : pu.totalDegree ≤ d := by
      obtain ⟨n, hn⟩ := htdeg_ev.exists
      rw [← hn]
      exact hp n
    classical
    induction S using Finset.induction with
    | empty =>
      ext j k
      simp only [Finset.sum_empty]
      rw [coeff_ultraBivPoly (Filter.Eventually.of_forall fun _ => by simp)
        (Filter.Eventually.of_forall fun _ _ => by simp)]
      simp only [Polynomial.coeff_zero]
      exact map_zero (ultraMk 𝒰)
    | insert a S ha ih =>
      have ha_mem : a ∈ pu.support := hS (Finset.mem_insert_self a S)
      have hS_sub : S ⊆ pu.support := fun s hs => hS (Finset.mem_insert_of_mem hs)
      have ha_sum : (a.sum fun _ e => e) ≤ d := by
        have hle : (a.sum fun _ e => e) ≤ pu.totalDegree := by
          rw [MvPolynomial.totalDegree]
          exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) ha_mem
        exact le_trans hle hpu_deg
      have hS_b : ∀ n,
          (∑ s ∈ S, Polynomial.C (Polynomial.C ((p_seq n).coeff s) *
              (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)) *
            ∏ i : Fin N, (coords_seq n i) ^ (s i)).natDegree ≤ d * Dy_c ∧
          ∀ j, ((∑ s ∈ S, Polynomial.C (Polynomial.C ((p_seq n).coeff s) *
              (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)) *
            ∏ i : Fin N, (coords_seq n i) ^ (s i)).coeff j).natDegree ≤ d * Dx_D + d * Dx_c := by
        intro n
        refine biv_sum_bounds S ?_ ?_
        · intro s hs
          have hle : (s.sum fun _ e => e) ≤ pu.totalDegree := by
            rw [MvPolynomial.totalDegree]
            exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) (hS_sub hs)
          exact (hterm_bounds n s (le_trans hle hpu_deg) _ (le_trans (Nat.sub_le _ _) hpu_deg)).1
        · intro s hs
          have hle : (s.sum fun _ e => e) ≤ pu.totalDegree := by
            rw [MvPolynomial.totalDegree]
            exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) (hS_sub hs)
          exact (hterm_bounds n s (le_trans hle hpu_deg) _ (le_trans (Nat.sub_le _ _) hpu_deg)).2
      simp_rw [Finset.sum_insert ha]
      rw [ultraBivPoly_add
        (Filter.Eventually.of_forall fun n =>
          (hterm_bounds n a ha_sum _ (le_trans (Nat.sub_le _ _) hpu_deg)).1)
        (Filter.Eventually.of_forall fun n =>
          (hterm_bounds n a ha_sum _ (le_trans (Nat.sub_le _ _) hpu_deg)).2)
        (Filter.Eventually.of_forall fun n => (hS_b n).1)
        (Filter.Eventually.of_forall fun n => (hS_b n).2),
        hterm_eq a ha_mem, ih hS_sub]
  rw [clearEval, ← hsum_step pu.support Finset.Subset.rfl]
  have hpu_deg : pu.totalDegree ≤ d := by
    obtain ⟨n, hn⟩ := htdeg_ev.exists
    rw [← hn]
    exact hp n
  have hS_all : ∀ n,
      (∑ s ∈ pu.support, Polynomial.C (Polynomial.C ((p_seq n).coeff s) *
          (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)) *
        ∏ i : Fin N, (coords_seq n i) ^ (s i)).natDegree ≤ d * Dy_c ∧
      ∀ j, ((∑ s ∈ pu.support, Polynomial.C (Polynomial.C ((p_seq n).coeff s) *
          (D_seq n) ^ (pu.totalDegree - s.sum fun _ e => e)) *
        ∏ i : Fin N, (coords_seq n i) ^ (s i)).coeff j).natDegree ≤ d * Dx_D + d * Dx_c := by
    intro n
    refine biv_sum_bounds pu.support ?_ ?_
    · intro s hs
      have hle : (s.sum fun _ e => e) ≤ pu.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hs
      exact (hterm_bounds n s (le_trans hle hpu_deg) _ (le_trans (Nat.sub_le _ _) hpu_deg)).1
    · intro s hs
      have hle : (s.sum fun _ e => e) ≤ pu.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hs
      exact (hterm_bounds n s (le_trans hle hpu_deg) _ (le_trans (Nat.sub_le _ _) hpu_deg)).2
  rw [ultraBivPoly_eq_iff
    (Filter.Eventually.of_forall fun n => (hclear_bounds n).1)
    (Filter.Eventually.of_forall fun n => (hclear_bounds n).2)
    (Filter.Eventually.of_forall fun n => (hS_all n).1)
    (Filter.Eventually.of_forall fun n => (hS_all n).2)]
  exact (hsupp_ev.and htdeg_ev).mono fun n ⟨hs, ht⟩ => by
    simp only [clearEval, hs, ht, pu]

/-- A reducible monic polynomial `F ∈ L[X][Y]` of `Y`-degree `≥ 1` and `X`-degrees `≤ D_bound`
factors into two monic polynomials of smaller positive `Y`-degrees and `X`-degrees bounded by
`F.natDegree * D_bound`. -/
lemma exists_monic_factor_of_not_irreducible {L : Type*} [Field L]
    {F : Polynomial (Polynomial L)} {D_bound : ℕ}
    (hmonic : F.Monic) (hdeg : 1 ≤ F.natDegree)
    (hxdeg : ∀ j, (F.coeff j).natDegree ≤ D_bound)
    (hnot : ¬ Irreducible F) :
    ∃ U V : Polynomial (Polynomial L),
      F = U * V ∧ U.Monic ∧ V.Monic ∧
      1 ≤ U.natDegree ∧ U.natDegree < F.natDegree ∧
      1 ≤ V.natDegree ∧ V.natDegree < F.natDegree ∧
      (∀ j, (U.coeff j).natDegree ≤ F.natDegree * D_bound) ∧
      (∀ j, (V.coeff j).natDegree ≤ F.natDegree * D_bound) := by
  have hF_not_unit : ¬ IsUnit F := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hnot
  push Not at hnot
  obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hnot hF_not_unit
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hAB
    exact hmonic.ne_zero hAB
  have hBne : B ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hAB
    exact hmonic.ne_zero hAB
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hmonic.leadingCoeff]
  have huA : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
  obtain ⟨u, hu⟩ := huA
  let uinv : Polynomial L := ↑u⁻¹
  let U : Polynomial (Polynomial L) := Polynomial.C uinv * A
  let V : Polynomial (Polynomial L) := Polynomial.C (u : Polynomial L) * B
  have hUV : F = U * V := by
    simp only [U, V, uinv]
    calc F = A * B := hAB
      _ = Polynomial.C ((↑u⁻¹ : Polynomial L) * (u : Polynomial L)) * (A * B) := by
          rw [Units.inv_mul, Polynomial.C_1, one_mul]
      _ = Polynomial.C (↑u⁻¹ : Polynomial L) * A * (Polynomial.C (u : Polynomial L) * B) := by
          rw [Polynomial.C_mul]; ring
  have hU_monic : U.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact Units.inv_mul u
  have hV_monic : V.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hu, hlc]
  have hU_pos : 1 ≤ U.natDegree := by
    by_contra h
    have h0 : U.natDegree = 0 := by omega
    have hU1 : U = 1 := Polynomial.eq_one_of_monic_natDegree_zero hU_monic h0
    have hA_eq : A = Polynomial.C (u : Polynomial L) := by
      calc A = Polynomial.C (u : Polynomial L) * U := by
            simp only [U, uinv, ← mul_assoc, ← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1, one_mul]
        _ = Polynomial.C (u : Polynomial L) := by rw [hU1, mul_one]
    exact hAnu (hA_eq ▸ Polynomial.isUnit_C.mpr u.isUnit)
  have hV_pos : 1 ≤ V.natDegree := by
    by_contra h
    have h0 : V.natDegree = 0 := by omega
    have hV1 : V = 1 := Polynomial.eq_one_of_monic_natDegree_zero hV_monic h0
    have hB_eq : B = Polynomial.C uinv := by
      calc B = Polynomial.C uinv * V := by
            simp only [V, uinv, ← mul_assoc, ← Polynomial.C_mul, Units.inv_mul, Polynomial.C_1, one_mul]
        _ = Polynomial.C uinv := by rw [hV1, mul_one]
    exact hBnu (hB_eq ▸ Polynomial.isUnit_C.mpr u⁻¹.isUnit)
  have hdeg_sum : F.natDegree = U.natDegree + V.natDegree := by
    rw [hUV, hU_monic.natDegree_mul' hV_monic.ne_zero]
  have hF_bound : ∀ j, F.coeff j ≠ 0 →
      (F.coeff j).natDegree + j * D_bound ≤ F.natDegree * D_bound := by
    intro j hj
    have hj_le : j ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero hj
    rcases eq_or_lt_of_le hj_le with rfl | hlt
    · rw [Polynomial.coeff_natDegree, hmonic.leadingCoeff, Polynomial.natDegree_one, zero_add]
    · have h1 : (F.coeff j).natDegree ≤ D_bound := hxdeg j
      have h2 : j + 1 ≤ F.natDegree := hlt
      calc (F.coeff j).natDegree + j * D_bound
          ≤ D_bound + j * D_bound := Nat.add_le_add_right h1 _
        _ = (j + 1) * D_bound := by rw [Nat.succ_mul, add_comm]
        _ ≤ F.natDegree * D_bound := Nat.mul_le_mul_right D_bound h2
  obtain ⟨hUx, hVx⟩ := Bertini.monic_factor_coeff_natDegree_le hUV hU_monic hV_monic hF_bound
  refine ⟨U, V, hUV, hU_monic, hV_monic, hU_pos, by omega, hV_pos, by omega, ?_, ?_⟩
  · intro j
    exact le_trans (hUx j) (Nat.mul_le_mul_right D_bound (by omega))
  · intro j
    exact le_trans (hVx j) (Nat.mul_le_mul_right D_bound (by omega))

/-- Ultraproduct irreducibility descent: if a degree-bounded sequence of monic polynomials
`F_seq n ∈ (F n)[X][Y]` gives an irreducible ultraproduct polynomial, then `F_seq n` is
irreducible for `𝒰`-almost all `n`. -/
lemma eventually_irreducible_of_ultraBivPoly {𝒰 : Ultrafilter ℕ} {F : ℕ → Type*}
    [∀ n, Field (F n)] {d_F D_bound : ℕ}
    {F_seq : ∀ n, Polynomial (Polynomial (F n))}
    (hd_F : 1 ≤ d_F)
    (hmonic : ∀ᶠ n in (𝒰 : Filter ℕ), (F_seq n).Monic ∧ (F_seq n).natDegree = d_F)
    (hxdeg : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((F_seq n).coeff j).natDegree ≤ D_bound)
    (hirr : Irreducible (ultraBivPoly 𝒰 d_F D_bound F_seq)) :
    ∀ᶠ n in (𝒰 : Filter ℕ), Irreducible (F_seq n) := by
  classical
  by_contra hnot
  rw [← Ultrafilter.eventually_not] at hnot
  have hfac : ∀ᶠ n in (𝒰 : Filter ℕ),
      ∃ e : Fin d_F, 1 ≤ e.1 ∧
        ∃ U V : Polynomial (Polynomial (F n)),
          F_seq n = U * V ∧ U.Monic ∧ V.Monic ∧
          U.natDegree = e.1 ∧ V.natDegree = d_F - e.1 ∧
          (∀ j, (U.coeff j).natDegree ≤ d_F * D_bound) ∧
          (∀ j, (V.coeff j).natDegree ≤ d_F * D_bound) := by
    exact ((hmonic.and hxdeg).and hnot).mono fun n ⟨⟨⟨hm, hd⟩, hx⟩, hni⟩ => by
      obtain ⟨U, V, hUV, hUm, hVm, hU1, hUlt, hV1, _, hUx, hVx⟩ :=
        exists_monic_factor_of_not_irreducible hm (hd ▸ hd_F) hx hni
      have hsum : U.natDegree + V.natDegree = d_F := by
        rw [← hd, hUV, hUm.natDegree_mul' hVm.ne_zero]
      refine ⟨⟨U.natDegree, hd ▸ hUlt⟩, hU1, U, V, hUV, hUm, hVm, rfl, by dsimp; omega, ?_, ?_⟩
      · simpa [hd] using hUx
      · simpa [hd] using hVx
  rw [Ultrafilter.eventually_exists_iff] at hfac
  obtain ⟨e, he⟩ := hfac
  have he_pos : 1 ≤ e.1 := by
    obtain ⟨_, h1, _⟩ := he.exists
    exact h1
  let P_n : ℕ → Prop := fun n =>
    ∃ U V : Polynomial (Polynomial (F n)),
      F_seq n = U * V ∧ U.Monic ∧ V.Monic ∧
      U.natDegree = e.1 ∧ V.natDegree = d_F - e.1 ∧
      (∀ j, (U.coeff j).natDegree ≤ d_F * D_bound) ∧
      (∀ j, (V.coeff j).natDegree ≤ d_F * D_bound)
  have hP_ev : ∀ᶠ n in (𝒰 : Filter ℕ), P_n n := he.mono fun _ h => h.2
  let U_seq : ∀ n, Polynomial (Polynomial (F n)) := fun n =>
    if h : P_n n then Classical.choose h else 0
  let V_seq : ∀ n, Polynomial (Polynomial (F n)) := fun n =>
    if h : P_n n then Classical.choose (Classical.choose_spec h) else 0
  have hUV_ev : ∀ᶠ n in (𝒰 : Filter ℕ),
      F_seq n = U_seq n * V_seq n ∧ (U_seq n).Monic ∧ (V_seq n).Monic ∧
      (U_seq n).natDegree = e.1 ∧ (V_seq n).natDegree = d_F - e.1 ∧
      (∀ j, ((U_seq n).coeff j).natDegree ≤ d_F * D_bound) ∧
      (∀ j, ((V_seq n).coeff j).natDegree ≤ d_F * D_bound) :=
    hP_ev.mono fun n hn => by
      simp only [U_seq, V_seq, dif_pos hn]
      exact Classical.choose_spec (Classical.choose_spec hn)
  let U_u := ultraBivPoly 𝒰 e.1 (d_F * D_bound) U_seq
  let V_u := ultraBivPoly 𝒰 (d_F - e.1) (d_F * D_bound) V_seq
  have hUy : ∀ᶠ n in (𝒰 : Filter ℕ), (U_seq n).natDegree ≤ e.1 :=
    hUV_ev.mono fun _ h => le_of_eq h.2.2.2.1
  have hUx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((U_seq n).coeff j).natDegree ≤ d_F * D_bound :=
    hUV_ev.mono fun _ h => h.2.2.2.2.2.1
  have hVy : ∀ᶠ n in (𝒰 : Filter ℕ), (V_seq n).natDegree ≤ d_F - e.1 :=
    hUV_ev.mono fun _ h => le_of_eq h.2.2.2.2.1
  have hVx : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((V_seq n).coeff j).natDegree ≤ d_F * D_bound :=
    hUV_ev.mono fun _ h => h.2.2.2.2.2.2
  have hF_eq : ultraBivPoly 𝒰 d_F D_bound F_seq = U_u * V_u := by
    have hmul := ultraBivPoly_mul hUy hUx hVy hVx
    have hed : e.1 + (d_F - e.1) = d_F := Nat.add_sub_of_le (le_of_lt e.2)
    rw [← hmul, hed]
    rw [ultraBivPoly_congr_deg (hmonic.mono fun _ h => le_of_eq h.2) hxdeg le_rfl
      (by
        calc D_bound = 1 * D_bound := (one_mul _).symm
          _ ≤ d_F * D_bound := Nat.mul_le_mul_right D_bound hd_F
          _ ≤ d_F * D_bound + d_F * D_bound := Nat.le_add_right _ _)]
    rw [ultraBivPoly_eq_iff (hmonic.mono fun _ h => le_of_eq h.2)
      (hxdeg.mono fun _ h j => le_trans (h j) (by
        calc D_bound = 1 * D_bound := (one_mul _).symm
          _ ≤ d_F * D_bound := Nat.mul_le_mul_right D_bound hd_F
          _ ≤ d_F * D_bound + d_F * D_bound := Nat.le_add_right _ _))
      ((hUy.and hVy).mono fun _ h => by
        have := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h.1 h.2)
        omega)
      (((hUy.and hUx).and (hVy.and hVx)).mono fun _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ =>
        (biv_mul_bounds h1 h2 h3 h4).2)]
    exact hUV_ev.mono fun _ h => h.1
  have hU_not_unit : ¬ IsUnit U_u := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hU0 : U_u.coeff e.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc0 : (U_u.coeff e.1).coeff 0 = 0 := by rw [hU0, Polynomial.coeff_zero]
    rw [coeff_ultraBivPoly hUy hUx] at hc0
    rw [ultraMk_eq_zero_iff] at hc0
    obtain ⟨n, h1, h2⟩ := (hc0.and hUV_ev).exists
    have hlc : (U_seq n).coeff e.1 = 1 := by
      rw [← h2.2.2.2.1, Polynomial.coeff_natDegree, h2.2.1.leadingCoeff]
    rw [hlc, Polynomial.coeff_one_zero] at h1
    exact one_ne_zero h1
  have hV_not_unit : ¬ IsUnit V_u := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hv_pos : 1 ≤ d_F - e.1 := by omega
    have hV0 : V_u.coeff (d_F - e.1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc0 : (V_u.coeff (d_F - e.1)).coeff 0 = 0 := by rw [hV0, Polynomial.coeff_zero]
    rw [coeff_ultraBivPoly hVy hVx] at hc0
    rw [ultraMk_eq_zero_iff] at hc0
    obtain ⟨n, h1, h2⟩ := (hc0.and hUV_ev).exists
    have hlc : (V_seq n).coeff (d_F - e.1) = 1 := by
      rw [← h2.2.2.2.2.1, Polynomial.coeff_natDegree, h2.2.2.1.leadingCoeff]
    rw [hlc, Polynomial.coeff_one_zero] at h1
    exact one_ne_zero h1
  rcases hirr.isUnit_or_isUnit hF_eq with hU | hV
  · exact hU_not_unit hU
  · exact hV_not_unit hV

/- ### Section 3: `σ`-Invariant Maximal Large Prime Ideal and Galois Ideal Descent -/

/-- The group homomorphism sending a field automorphism `σ ∈ RingAut Ω` to the coefficient-wise
automorphism `MvPolynomial.mapEquiv (Fin N) σ ∈ RingAut (MvPolynomial (Fin N) Ω)`. -/
noncomputable def mvMapAut (N : ℕ) {Ω : Type*} [Field Ω] :
    RingAut Ω →* RingAut (MvPolynomial (Fin N) Ω) where
  toFun σ := MvPolynomial.mapEquiv (Fin N) σ
  map_one' := RingEquiv.ext fun p => by
    change MvPolynomial.map (RingHom.id Ω) p = p
    exact MvPolynomial.map_id p
  map_mul' σ τ := RingEquiv.ext fun p => by
    change MvPolynomial.map ((σ.toRingHom).comp τ.toRingHom) p =
      MvPolynomial.map σ.toRingHom (MvPolynomial.map τ.toRingHom p)
    exact (MvPolynomial.map_map τ.toRingHom σ.toRingHom p).symm

lemma mvMapAut_apply {N : ℕ} {Ω : Type*} [Field Ω] (σ : RingAut Ω) (p : MvPolynomial (Fin N) Ω) :
    mvMapAut N σ p = MvPolynomial.map σ.toRingHom p := rfl

lemma mvMapAut_zpow_apply {N : ℕ} {Ω : Type*} [Field Ω] (σ : RingAut Ω) (m : ℤ)
    (p : MvPolynomial (Fin N) Ω) :
    ((mvMapAut N σ) ^ m) p = MvPolynomial.map ((σ ^ m).toRingHom) p := by
  rw [← map_zpow]
  rfl

lemma aut_zpow_fix {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (σ : RingAut Ω) (hσ : ∀ c : K, σ (algebraMap K Ω c) = algebraMap K Ω c)
    (m : ℤ) (c : K) :
    (σ ^ m) (algebraMap K Ω c) = algebraMap K Ω c := by
  have hnat : ∀ k : ℕ, (σ ^ k) (algebraMap K Ω c) = algebraMap K Ω c := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', RingAut.mul_apply, ih, hσ]
  cases m with
  | ofNat k =>
    simpa using hnat k
  | negSucc k =>
    have h1 : (σ ^ (k + 1)) ((σ ^ Int.negSucc k) (algebraMap K Ω c)) = algebraMap K Ω c := by
      have hmul : σ ^ (k + 1 : ℤ) * σ ^ Int.negSucc k = 1 := by
        rw [← zpow_add]
        have : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
        rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, this, zpow_zero]
      have := congrArg (fun e : RingAut Ω => e (algebraMap K Ω c)) hmul
      simp [RingAut.mul_apply] at this
      exact this
    apply (σ ^ (k + 1)).injective
    rw [h1, hnat (k + 1)]

lemma mvMapAut_map_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}
    (σ : RingAut Ω) (hσ : ∀ c : K, σ (algebraMap K Ω c) = algebraMap K Ω c)
    (p : MvPolynomial (Fin N) K) :
    mvMapAut N σ (MvPolynomial.map (algebraMap K Ω) p) = MvPolynomial.map (algebraMap K Ω) p := by
  rw [mvMapAut_apply, MvPolynomial.map_map]
  have hcomp : σ.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω := by
    ext c
    exact hσ c
  rw [hcomp]

lemma eval_mvMapAut_zpow {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}
    (σ : RingAut Ω) (hσ : ∀ c : K, σ (algebraMap K Ω c) = algebraMap K Ω c)
    (z : Fin N → K) (m : ℤ) (p : MvPolynomial (Fin N) Ω) :
    MvPolynomial.eval (fun i => algebraMap K Ω (z i)) (((mvMapAut N σ) ^ m) p) =
      (σ ^ m) (MvPolynomial.eval (fun i => algebraMap K Ω (z i)) p) := by
  rw [mvMapAut_zpow_apply, MvPolynomial.eval_map]
  have hev := MvPolynomial.hom_eval₂ p (RingHom.id Ω) (σ ^ m).toRingHom
    (fun i => algebraMap K Ω (z i))
  simp only [RingHom.comp_id] at hev
  change MvPolynomial.eval₂ (σ ^ m).toRingHom (fun i => algebraMap K Ω (z i)) p =
    (σ ^ m).toRingHom (MvPolynomial.eval₂ (RingHom.id Ω) (fun i => algebraMap K Ω (z i)) p)
  rw [hev]
  congr 1
  ext i
  exact (aut_zpow_fix σ hσ m (z i)).symm

/-- An ideal `I` is `e`-invariant if `x ∈ I ↔ e x ∈ I` for all `x`. -/
def IsAutInv {R : Type*} [CommRing R] (e : RingAut R) (I : Ideal R) : Prop :=
  ∀ x : R, x ∈ I ↔ e x ∈ I

lemma isAutInv_sup {R : Type*} [CommRing R] {e : RingAut R} {I J : Ideal R}
    (hI : IsAutInv e I) (hJ : IsAutInv e J) : IsAutInv e (I ⊔ J) := by
  intro x
  constructor
  · intro hx
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨e a, (hI a).mp ha, e b, (hJ b).mp hb, (map_add e a b).symm⟩
  · intro hx
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, b, hb, hab⟩
    have ha' : e.symm a ∈ I := (hI (e.symm a)).mpr (by simpa using ha)
    have hb' : e.symm b ∈ J := (hJ (e.symm b)).mpr (by simpa using hb)
    refine ⟨e.symm a, ha', e.symm b, hb', ?_⟩
    rw [← map_add, hab, e.symm_apply_apply]

lemma isAutInv_span_of_image_eq {R : Type*} [CommRing R] {e : RingAut R} {s : Set R}
    (hs : e '' s = s) : IsAutInv e (Ideal.span s) := by
  have hmap : Ideal.map e.toRingHom (Ideal.span s) = Ideal.span s := by
    rw [Ideal.map_span]
    exact congrArg Ideal.span hs
  have hmaps : Ideal.map e.symm.toRingHom (Ideal.span s) = Ideal.span s := by
    have hs' : e.symm '' s = s := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [← hs] at hz
        rcases hz with ⟨w, hw, rfl⟩
        simpa using hw
      · intro hy
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        rw [← hs]
        exact ⟨y, hy, rfl⟩
    rw [Ideal.map_span]
    exact congrArg Ideal.span hs'
  intro x
  constructor
  · intro hx
    rw [← hmap]
    exact Ideal.mem_map_of_mem e.toRingHom hx
  · intro hx
    have h1 : e.symm (e x) ∈ Ideal.map e.symm.toRingHom (Ideal.span s) :=
      Ideal.mem_map_of_mem e.symm.toRingHom hx
    rw [hmaps, e.symm_apply_apply] at h1
    exact h1

lemma isAutInv_span_orbit {R : Type*} [CommRing R] (e : RingAut R) (f : R) :
    IsAutInv e (Ideal.span (Set.range fun m : ℤ => (e ^ m) f)) := by
  apply isAutInv_span_of_image_eq
  ext y
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨m + 1, ?_⟩
    dsimp only
    rw [zpow_add_one, RingAut.mul_apply]
    have hcomm : e ^ m * e = e * e ^ m := by
      rw [← zpow_one_add, ← zpow_add_one, add_comm]
    have := congrArg (fun g : RingAut R => g f) hcomm
    simpa [RingAut.mul_apply] using this
  · rintro ⟨m, rfl⟩
    refine ⟨(e ^ (m - 1)) f, ⟨m - 1, rfl⟩, ?_⟩
    have h1 : e * e ^ (m - 1) = e ^ m := by
      rw [← zpow_one_add]
      congr 1
      omega
    have := congrArg (fun g : RingAut R => g f) h1
    simpa [RingAut.mul_apply] using this

open Classical in
/-- Galois ideal descent: any `σPoly`-invariant ideal `P ⊆ Ω[X]` (where `K = Ω^σ`) is generated
by finitely many polynomials over `K`. -/
lemma galois_ideal_descent {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}
    (σ : RingAut Ω) (hσ_fix : ∀ x : Ω, σ x = x ↔ x ∈ Set.range (algebraMap K Ω))
    (P : Ideal (MvPolynomial (Fin N) Ω)) (hP_inv : IsAutInv (mvMapAut N σ) P) :
    ∃ gens : Finset (MvPolynomial (Fin N) K),
      P = Ideal.span ((gens.image (MvPolynomial.map (algebraMap K Ω)) : Finset _) : Set _) ∧
      ∀ g ∈ gens, MvPolynomial.map (algebraMap K Ω) g ∈ P := by
  classical
  have hσK : ∀ c : K, σ (algebraMap K Ω c) = algebraMap K Ω c :=
    fun c => (hσ_fix (algebraMap K Ω c)).mpr ⟨c, rfl⟩
  let ι : K →+* Ω := algebraMap K Ω
  let φ : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) Ω := MvPolynomial.map ι
  let P₀ : Ideal (MvPolynomial (Fin N) K) := P.comap φ
  obtain ⟨gens, hgens⟩ := IsNoetherian.noetherian P₀
  let W : Ideal (MvPolynomial (Fin N) Ω) := Ideal.map φ P₀
  have hW_span : W = Ideal.span (φ '' (gens : Set (MvPolynomial (Fin N) K))) := by
    rw [show W = Ideal.map φ P₀ from rfl, ← hgens, Ideal.map_span]
  have hW_le : W ≤ P := Ideal.map_comap_le
  have hW_inv : IsAutInv (mvMapAut N σ) W := by
    rw [hW_span]
    apply isAutInv_span_of_image_eq
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, (mvMapAut_map_eq σ hσK p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨φ p, ⟨p, hp, rfl⟩, mvMapAut_map_eq σ hσK p⟩
  -- Basis of `K[X] ⧸ P₀` over `K`, lifted to `K[X]`
  let B := Module.Basis.ofVectorSpace K (MvPolynomial (Fin N) K ⧸ P₀)
  let idx := Module.Basis.ofVectorSpaceIndex K (MvPolynomial (Fin N) K ⧸ P₀)
  let b : idx → MvPolynomial (Fin N) K := fun α =>
    Classical.choose (Ideal.Quotient.mk_surjective (B α))
  have hb : ∀ α : idx, Ideal.Quotient.mk P₀ (b α) = B α := fun α =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective (B α))
  -- `Ω`-linear independence of `{φ (b α)}` modulo `W`
  have hlin_indep : ∀ (s : Finset idx) (c : idx → Ω),
      (∑ α ∈ s, MvPolynomial.C (c α) * φ (b α)) ∈ W → ∀ α ∈ s, c α = 0 := by
    intro s c hmem α hα
    by_contra hcα
    obtain ⟨ψ, hψ⟩ := Bertini.exists_linearMap_ne_zero (K := K) hcα
    rw [hW_span] at hmem
    have hproj : Bertini.mapCoord ψ (∑ β ∈ s, MvPolynomial.C (c β) * φ (b β)) ∈ P₀ := by
      have h1 := Bertini.mapCoord_mem_span gens ψ hmem
      have hgens' : Ideal.span (gens : Set (MvPolynomial (Fin N) K)) = P₀ := hgens
      rwa [hgens'] at h1
    have hproj_eq : Bertini.mapCoord ψ (∑ β ∈ s, MvPolynomial.C (c β) * φ (b β)) =
        ∑ β ∈ s, MvPolynomial.C (ψ (c β)) * b β := by
      rw [Bertini.mapCoord_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Bertini.mapCoord_mul_map, Bertini.mapCoord_C]
    rw [hproj_eq] at hproj
    have hq0 : Ideal.Quotient.mk P₀ (∑ β ∈ s, MvPolynomial.C (ψ (c β)) * b β) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hproj
    rw [map_sum] at hq0
    have hq_smul : ∑ β ∈ s, (ψ (c β)) • B β = 0 := by
      rw [← hq0]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← hb β, MvPolynomial.C_mul']
      exact (map_smul (Ideal.Quotient.mkₐ K P₀) (ψ (c β)) (b β)).symm
    exact hψ ((linearIndependent_iff'.mp B.linearIndependent) s (fun β => ψ (c β)) hq_smul α hα)
  -- Every `f ∈ Ω[X]` is congruent modulo `W` to a finite `Ω`-combination of `{φ (b α)}`
  have hexists_rep : ∀ f : MvPolynomial (Fin N) Ω,
      ∃ (s : Finset idx) (c : idx → Ω),
        f - ∑ α ∈ s, MvPolynomial.C (c α) * φ (b α) ∈ W := by
    intro f
    have hmon : ∀ m : Fin N →₀ ℕ,
        ∃ (s : Finset idx) (c : idx → K),
          MvPolynomial.monomial m (1 : K) - ∑ α ∈ s, MvPolynomial.C (c α) * b α ∈ P₀ := by
      intro m
      let r := B.repr (Ideal.Quotient.mk P₀ (MvPolynomial.monomial m (1 : K)))
      refine ⟨r.support, fun α => r α, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum]
      have hcomb := B.linearCombination_repr (Ideal.Quotient.mk P₀ (MvPolynomial.monomial m (1 : K)))
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcomb
      conv_lhs => rw [← hcomb]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← hb α, MvPolynomial.C_mul']
      exact (map_smul (Ideal.Quotient.mkₐ K P₀) (r α) (b α)).symm
    let sm : (Fin N →₀ ℕ) → Finset idx := fun m => Classical.choose (hmon m)
    let cm : (Fin N →₀ ℕ) → idx → K := fun m => Classical.choose (Classical.choose_spec (hmon m))
    have hcm : ∀ m, MvPolynomial.monomial m (1 : K) - ∑ α ∈ sm m, MvPolynomial.C (cm m α) * b α ∈ P₀ :=
      fun m => Classical.choose_spec (Classical.choose_spec (hmon m))
    let s : Finset idx := f.support.biUnion sm
    let c : idx → Ω := fun α =>
      ∑ m ∈ f.support, if α ∈ sm m then f.coeff m * ι (cm m α) else 0
    refine ⟨s, c, ?_⟩
    have hterm : ∀ m ∈ f.support,
        MvPolynomial.monomial m (f.coeff m) -
          ∑ α ∈ s, MvPolynomial.C (if α ∈ sm m then f.coeff m * ι (cm m α) else 0) * φ (b α) ∈ W := by
      intro m hm
      have hmemP₀ : φ (MvPolynomial.monomial m (1 : K) - ∑ α ∈ sm m, MvPolynomial.C (cm m α) * b α) ∈ W :=
        Ideal.mem_map_of_mem φ (hcm m)
      have hmulW : MvPolynomial.C (f.coeff m) *
          φ (MvPolynomial.monomial m (1 : K) - ∑ α ∈ sm m, MvPolynomial.C (cm m α) * b α) ∈ W :=
        W.mul_mem_left _ hmemP₀
      have heq : MvPolynomial.C (f.coeff m) *
          φ (MvPolynomial.monomial m (1 : K) - ∑ α ∈ sm m, MvPolynomial.C (cm m α) * b α) =
          MvPolynomial.monomial m (f.coeff m) -
            ∑ α ∈ s, MvPolynomial.C (if α ∈ sm m then f.coeff m * ι (cm m α) else 0) * φ (b α) := by
        rw [map_sub, mul_sub, MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial,
          mul_one, map_sum, Finset.mul_sum]
        congr 1
        have hsub : sm m ⊆ s := Finset.subset_biUnion_of_mem sm hm
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun α hα => ?_
          rw [if_pos hα, map_mul, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
        · intro α _ hα
          simp [hα]
      rwa [← heq]
    have hsum_mem : ∑ m ∈ f.support,
        (MvPolynomial.monomial m (f.coeff m) -
          ∑ α ∈ s, MvPolynomial.C (if α ∈ sm m then f.coeff m * ι (cm m α) else 0) * φ (b α)) ∈ W :=
      W.sum_mem hterm
    have hsum_eq : (∑ m ∈ f.support,
        (MvPolynomial.monomial m (f.coeff m) -
          ∑ α ∈ s, MvPolynomial.C (if α ∈ sm m then f.coeff m * ι (cm m α) else 0) * φ (b α))) =
        f - ∑ α ∈ s, MvPolynomial.C (c α) * φ (b α) := by
      rw [Finset.sum_sub_distrib, ← MvPolynomial.as_sum f, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [c, map_sum, Finset.sum_mul]
    rwa [← hsum_eq]
  -- Prove `P = W` by minimal support size of a counterexample
  have hPW : P = W := by
    by_contra hne
    have hex : ∃ f, f ∈ P ∧ f ∉ W := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hall hW_le)
    let PropK : ℕ → Prop := fun k =>
      ∃ (f : MvPolynomial (Fin N) Ω) (s : Finset idx) (c : idx → Ω),
        f ∈ P ∧ f ∉ W ∧ s.card = k ∧ f - ∑ α ∈ s, MvPolynomial.C (c α) * φ (b α) ∈ W
    have hexK : ∃ k, PropK k := by
      obtain ⟨f0, hf0P, hf0W⟩ := hex
      obtain ⟨s0, c0, h0⟩ := hexists_rep f0
      exact ⟨s0.card, f0, s0, c0, hf0P, hf0W, rfl, h0⟩
    let k : ℕ := Nat.find hexK
    obtain ⟨f, s, c, hfP, hfW, hscard, hfrep⟩ := Nat.find_spec hexK
    have hs_ne : s.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty, sub_zero] at hfrep
      exact hfW hfrep
    obtain ⟨α₀, hα₀⟩ := hs_ne
    have hcα₀ : c α₀ ≠ 0 := by
      intro h0
      have hcard_lt : (s.erase α₀).card < Nat.find hexK := by
        rw [← hscard]
        exact Finset.card_erase_lt_of_mem hα₀
      have hrep' : f - ∑ α ∈ s.erase α₀, MvPolynomial.C (c α) * φ (b α) ∈ W := by
        have hsum_eq : ∑ α ∈ s, MvPolynomial.C (c α) * φ (b α) =
            ∑ α ∈ s.erase α₀, MvPolynomial.C (c α) * φ (b α) := by
          rw [← Finset.add_sum_erase s _ hα₀, h0, map_zero, zero_mul, zero_add]
        rwa [← hsum_eq]
      exact Nat.find_min hexK hcard_lt ⟨f, s.erase α₀, c, hfP, hfW, rfl, hrep'⟩
    -- Normalize so coefficient at `α₀` is `1`
    let g : MvPolynomial (Fin N) Ω := MvPolynomial.C (c α₀)⁻¹ * f
    let d : idx → Ω := fun α => (c α₀)⁻¹ * c α
    have hgP : g ∈ P := P.mul_mem_left _ hfP
    have hgW : g ∉ W := by
      intro hgW'
      apply hfW
      have : f = MvPolynomial.C (c α₀) * g := by
        simp only [g, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcα₀, map_one, one_mul]
      rw [this]
      exact W.mul_mem_left _ hgW'
    have hgrep : g - ∑ α ∈ s, MvPolynomial.C (d α) * φ (b α) ∈ W := by
      have hmul : MvPolynomial.C (c α₀)⁻¹ * (f - ∑ α ∈ s, MvPolynomial.C (c α) * φ (b α)) ∈ W :=
        W.mul_mem_left _ hfrep
      have heq : MvPolynomial.C (c α₀)⁻¹ * (f - ∑ α ∈ s, MvPolynomial.C (c α) * φ (b α)) =
          g - ∑ α ∈ s, MvPolynomial.C (d α) * φ (b α) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [d, map_mul, mul_assoc]
      rwa [← heq]
    -- Apply `mvMapAut N σ` and subtract `g`
    let h : MvPolynomial (Fin N) Ω := mvMapAut N σ g - g
    have hhP : h ∈ P := P.sub_mem ((hP_inv g).mp hgP) hgP
    have hσ_rep : mvMapAut N σ g - ∑ α ∈ s, MvPolynomial.C (σ (d α)) * φ (b α) ∈ W := by
      have h1 := (hW_inv _).mp hgrep
      have heq : mvMapAut N σ (g - ∑ α ∈ s, MvPolynomial.C (d α) * φ (b α)) =
          mvMapAut N σ g - ∑ α ∈ s, MvPolynomial.C (σ (d α)) * φ (b α) := by
        rw [map_sub, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_mul, mvMapAut_map_eq σ hσK (b α)]
        congr 1
        exact MvPolynomial.map_C σ.toRingHom (d α)
      rwa [← heq]
    have hhrep : h - ∑ α ∈ s.erase α₀, MvPolynomial.C (σ (d α) - d α) * φ (b α) ∈ W := by
      have hsub := W.sub_mem hσ_rep hgrep
      have hdα₀ : d α₀ = 1 := inv_mul_cancel₀ hcα₀
      have heq : (mvMapAut N σ g - ∑ α ∈ s, MvPolynomial.C (σ (d α)) * φ (b α)) -
          (g - ∑ α ∈ s, MvPolynomial.C (d α) * φ (b α)) =
          h - ∑ α ∈ s.erase α₀, MvPolynomial.C (σ (d α) - d α) * φ (b α) := by
        have hsum_sub :
            (∑ α ∈ s, MvPolynomial.C (σ (d α)) * φ (b α)) -
              (∑ α ∈ s, MvPolynomial.C (d α) * φ (b α)) =
            ∑ α ∈ s.erase α₀, MvPolynomial.C (σ (d α) - d α) * φ (b α) := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase s _ hα₀]
          have hzero : MvPolynomial.C (σ (d α₀)) * φ (b α₀) -
              MvPolynomial.C (d α₀) * φ (b α₀) = 0 := by
            rw [hdα₀, map_one, sub_self]
          rw [hzero, zero_add]
          refine Finset.sum_congr rfl fun α _ => by rw [← sub_mul, map_sub]
        calc (mvMapAut N σ g - ∑ α ∈ s, MvPolynomial.C (σ (d α)) * φ (b α)) -
              (g - ∑ α ∈ s, MvPolynomial.C (d α) * φ (b α))
            = (mvMapAut N σ g - g) -
              ((∑ α ∈ s, MvPolynomial.C (σ (d α)) * φ (b α)) -
                ∑ α ∈ s, MvPolynomial.C (d α) * φ (b α)) := by abel
          _ = h - ∑ α ∈ s.erase α₀, MvPolynomial.C (σ (d α) - d α) * φ (b α) := by rw [hsum_sub]
      rwa [← heq]
    have hhW : h ∈ W := by
      by_contra hhnotW
      have hcard_lt : (s.erase α₀).card < Nat.find hexK := by
        rw [← hscard]
        exact Finset.card_erase_lt_of_mem hα₀
      exact Nat.find_min hexK hcard_lt ⟨h, s.erase α₀, fun α => σ (d α) - d α, hhP, hhnotW, rfl, hhrep⟩
    have hdiffW : (∑ α ∈ s.erase α₀, MvPolynomial.C (σ (d α) - d α) * φ (b α)) ∈ W := by
      have := W.sub_mem hhW hhrep
      simpa using this
    have hd_fix : ∀ α ∈ s, σ (d α) = d α := by
      intro α hα
      by_cases hαeq : α = α₀
      · subst hαeq
        rw [show d α = 1 from inv_mul_cancel₀ hcα₀, map_one]
      · have h0 := hlin_indep (s.erase α₀) (fun β => σ (d β) - d β) hdiffW α
          (Finset.mem_erase.mpr ⟨hαeq, hα⟩)
        exact sub_eq_zero.mp h0
    have hd_range : ∀ α ∈ s, ∃ a : K, ι a = d α := fun α hα => (hσ_fix (d α)).mp (hd_fix α hα)
    let a : idx → K := fun α => if hα : α ∈ s then Classical.choose (hd_range α hα) else 0
    have ha : ∀ α ∈ s, ι (a α) = d α := fun α hα => by
      simp only [a, dif_pos hα]
      exact Classical.choose_spec (hd_range α hα)
    let g₀ : MvPolynomial (Fin N) K := ∑ α ∈ s, MvPolynomial.C (a α) * b α
    have hφg₀ : φ g₀ = ∑ α ∈ s, MvPolynomial.C (d α) * φ (b α) := by
      simp only [g₀, map_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [map_mul, MvPolynomial.map_C, ha α hα]
    rw [← hφg₀] at hgrep
    have hφg₀P : φ g₀ ∈ P := by
      have := P.sub_mem hgP (hW_le hgrep)
      simpa using this
    have hg₀P₀ : g₀ ∈ P₀ := hφg₀P
    have hφg₀W : φ g₀ ∈ W := Ideal.mem_map_of_mem φ hg₀P₀
    have hgW_contra : g ∈ W := by
      have := W.add_mem hgrep hφg₀W
      simpa using this
    exact hgW hgW_contra
  refine ⟨gens, ?_, ?_⟩
  · rw [hPW, hW_span, Finset.coe_image]
  · intro g hg
    have : g ∈ P₀ := by
      rw [← hgens]
      exact Ideal.subset_span hg
    exact this

open Classical in
/-- Construct a `σ`-invariant prime ideal `P_max ⊆ Ω[X]` of positive dimension, finitely generated
over `K` by `gens` containing every `P_u i`, together with a choice `t_choice : Fin M → Fin L`
such that `∏ j, Q_u j (t_choice j)` does not vanish on `P_max`. -/
lemma exists_sigma_inv_prime_descent {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (σ : RingAut Ω)
    (hσ_fix : ∀ x : Ω, σ x = x ↔ x ∈ Set.range (algebraMap K Ω))
    {N E M L : ℕ}
    (P_u : Fin E → MvPolynomial (Fin N) K)
    (Q_u : Fin M → Fin L → MvPolynomial (Fin N) K)
    (hLarge_init : ∀ k : ℕ, ∃ pts : Fin k → (Fin N → K),
      Function.Injective pts ∧
      (∀ r i, MvPolynomial.eval (pts r) (P_u i) = 0) ∧
      (∀ r j, ∃ t, MvPolynomial.eval (pts r) (Q_u j t) ≠ 0)) :
    ∃ (P_max : Ideal (MvPolynomial (Fin N) Ω))
      (gens : Finset (MvPolynomial (Fin N) K))
      (t_choice : Fin M → Fin L),
      P_max.IsPrime ∧
      P_max = Ideal.span ((gens.image (MvPolynomial.map (algebraMap K Ω)) : Finset _) : Set _) ∧
      (∀ i : Fin E, P_u i ∈ gens) ∧
      MvPolynomial.map (algebraMap K Ω) (∏ j : Fin M, Q_u j (t_choice j)) ∉ P_max ∧
      (∃ i : Fin N, ¬ IsAlgebraic Ω (Ideal.Quotient.mk P_max (MvPolynomial.X i))) := by
  classical
  have hσK : ∀ c : K, σ (algebraMap K Ω c) = algebraMap K Ω c :=
    fun c => (hσ_fix (algebraMap K Ω c)).mpr ⟨c, rfl⟩
  let ι : K →+* Ω := algebraMap K Ω
  let φ : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) Ω := MvPolynomial.map ι
  let σPoly : RingAut (MvPolynomial (Fin N) Ω) := mvMapAut N σ
  let I_init : Ideal (MvPolynomial (Fin N) Ω) := Ideal.span (Set.range fun i => φ (P_u i))
  let IsLarge : Ideal (MvPolynomial (Fin N) Ω) → Prop := fun I =>
    ∀ k : ℕ, ∃ pts : Fin k → (Fin N → K),
      Function.Injective pts ∧
      (∀ r, ∀ f ∈ I, MvPolynomial.eval (fun i => ι (pts r i)) f = 0) ∧
      (∀ r j, ∃ t, MvPolynomial.eval (pts r) (Q_u j t) ≠ 0)
  have hI_init_inv : IsAutInv σPoly I_init := by
    apply isAutInv_span_of_image_eq
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (mvMapAut_map_eq σ hσK (P_u i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨φ (P_u i), ⟨i, rfl⟩, mvMapAut_map_eq σ hσK (P_u i)⟩
  have hI_init_large : IsLarge I_init := by
    intro k
    obtain ⟨pts, hinj, hP, hQ⟩ := hLarge_init k
    refine ⟨pts, hinj, ?_, hQ⟩
    intro r f hf
    let ker_r : Ideal (MvPolynomial (Fin N) Ω) :=
      RingHom.ker (MvPolynomial.eval (fun i => ι (pts r i)))
    have hle : I_init ≤ ker_r := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change MvPolynomial.eval (fun j => ι (pts r j)) (φ (P_u i)) = 0
      rw [MvPolynomial.eval_map]
      have hev := MvPolynomial.hom_eval₂ (P_u i) (RingHom.id K) ι (pts r)
      simp only [RingHom.comp_id] at hev
      change MvPolynomial.eval₂ ι (fun j => ι (pts r j)) (P_u i) = 0
      rw [← hev, show MvPolynomial.eval₂ (RingHom.id K) (pts r) (P_u i) =
        MvPolynomial.eval (pts r) (P_u i) from rfl, hP r i, map_zero]
    exact hle hf
  -- Pick a maximal element `P_max` of `{I | I_init ≤ I ∧ IsAutInv σPoly I ∧ IsLarge I}`
  let 𝒮 : Set (Ideal (MvPolynomial (Fin N) Ω)) :=
    {I | I_init ≤ I ∧ IsAutInv σPoly I ∧ IsLarge I}
  have h𝒮_ne : 𝒮.Nonempty := ⟨I_init, le_rfl, hI_init_inv, hI_init_large⟩
  obtain ⟨(P_max : Ideal (MvPolynomial (Fin N) Ω)), ⟨hP_ge, hP_inv, hP_large⟩, hP_max⟩ :=
    (set_has_maximal_iff_noetherian.mpr (MvPolynomial.isNoetherianRing_fin (R := Ω) (n := N)))
      𝒮 h𝒮_ne
  -- Prove `P_max.IsPrime`
  have hP_prime : P_max.IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · intro htop
      obtain ⟨pts, _, hvan, _⟩ := hP_large 1
      have h1 : (1 : MvPolynomial (Fin N) Ω) ∈ P_max := by rw [htop]; trivial
      have h0 := hvan 0 1 h1
      rw [map_one] at h0
      exact one_ne_zero h0
    · intro f g hfg
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hf, hg⟩
      let I₁ : Ideal (MvPolynomial (Fin N) Ω) :=
        P_max ⊔ Ideal.span (Set.range fun m : ℤ => (σPoly ^ m) f)
      let I₂ : Ideal (MvPolynomial (Fin N) Ω) :=
        P_max ⊔ Ideal.span (Set.range fun m : ℤ => (σPoly ^ m) g)
      have hI₁_gt : P_max < I₁ := by
        refine lt_of_le_of_ne le_sup_left fun heq => hf ?_
        rw [heq]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, by simp⟩)
      have hI₂_gt : P_max < I₂ := by
        refine lt_of_le_of_ne le_sup_left fun heq => hg ?_
        rw [heq]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, by simp⟩)
      have hI₁_not_large : ¬ IsLarge I₁ := fun hL =>
        hP_max I₁ ⟨le_trans hP_ge le_sup_left,
          isAutInv_sup hP_inv (isAutInv_span_orbit σPoly f), hL⟩ hI₁_gt
      have hI₂_not_large : ¬ IsLarge I₂ := fun hL =>
        hP_max I₂ ⟨le_trans hP_ge le_sup_left,
          isAutInv_sup hP_inv (isAutInv_span_orbit σPoly g), hL⟩ hI₂_gt
      simp only [IsLarge] at hI₁_not_large hI₂_not_large
      push Not at hI₁_not_large hI₂_not_large
      obtain ⟨k₁, hk₁⟩ := hI₁_not_large
      obtain ⟨k₂, hk₂⟩ := hI₂_not_large
      obtain ⟨pts, hinj, hvan, hQ⟩ := hP_large (k₁ + k₂)
      let s₁ : Finset (Fin (k₁ + k₂)) :=
        Finset.univ.filter fun r => MvPolynomial.eval (fun i => ι (pts r i)) f = 0
      let s₂ : Finset (Fin (k₁ + k₂)) :=
        Finset.univ.filter fun r => MvPolynomial.eval (fun i => ι (pts r i)) g = 0
      have hunion : (Finset.univ : Finset (Fin (k₁ + k₂))) ⊆ s₁ ∪ s₂ := by
        intro r _
        have hmul : MvPolynomial.eval (fun i => ι (pts r i)) f *
            MvPolynomial.eval (fun i => ι (pts r i)) g = 0 := by
          rw [← map_mul]
          exact hvan r (f * g) hfg
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hcard_le : k₁ + k₂ ≤ s₁.card + s₂.card := by
        calc k₁ + k₂ = (Finset.univ : Finset (Fin (k₁ + k₂))).card := by simp
          _ ≤ (s₁ ∪ s₂).card := Finset.card_le_card hunion
          _ ≤ s₁.card + s₂.card := Finset.card_union_le s₁ s₂
      have hcases : k₁ ≤ s₁.card ∨ k₂ ≤ s₂.card := by omega
      rcases hcases with hle₁ | hle₂
      · let emb : Fin k₁ ↪o Fin (k₁ + k₂) :=
          (Fin.castLEOrderEmb hle₁).trans (s₁.orderEmbOfFin rfl)
        let pts₁ : Fin k₁ → (Fin N → K) := fun r => pts (emb r)
        have hpts₁_inj : Function.Injective pts₁ := hinj.comp emb.injective
        have hpts₁_mem : ∀ r : Fin k₁, emb r ∈ s₁ := fun r =>
          Finset.orderEmbOfFin_mem s₁ rfl (Fin.castLE hle₁ r)
        have hvan₁ : ∀ r, ∀ h ∈ I₁, MvPolynomial.eval (fun i => ι (pts₁ r i)) h = 0 := by
          intro r h hhI₁
          let ker_r : Ideal (MvPolynomial (Fin N) Ω) :=
            RingHom.ker (MvPolynomial.eval (fun i => ι (pts₁ r i)))
          have hI₁_le : I₁ ≤ ker_r := by
            refine sup_le (fun p hp => hvan (emb r) p hp) ?_
            rw [Ideal.span_le]
            rintro _ ⟨m, rfl⟩
            change MvPolynomial.eval (fun i => ι (pts₁ r i)) ((σPoly ^ m) f) = 0
            rw [eval_mvMapAut_zpow σ hσK (pts₁ r) m f]
            have hf0 : MvPolynomial.eval (fun i => ι (pts₁ r i)) f = 0 :=
              (Finset.mem_filter.mp (hpts₁_mem r)).2
            rw [hf0, map_zero]
          exact hI₁_le hhI₁
        obtain ⟨r, j, hQ0⟩ := hk₁ pts₁ hpts₁_inj hvan₁
        obtain ⟨t, ht⟩ := hQ (emb r) j
        exact ht (hQ0 t)
      · let emb : Fin k₂ ↪o Fin (k₁ + k₂) :=
          (Fin.castLEOrderEmb hle₂).trans (s₂.orderEmbOfFin rfl)
        let pts₂ : Fin k₂ → (Fin N → K) := fun r => pts (emb r)
        have hpts₂_inj : Function.Injective pts₂ := hinj.comp emb.injective
        have hpts₂_mem : ∀ r : Fin k₂, emb r ∈ s₂ := fun r =>
          Finset.orderEmbOfFin_mem s₂ rfl (Fin.castLE hle₂ r)
        have hvan₂ : ∀ r, ∀ h ∈ I₂, MvPolynomial.eval (fun i => ι (pts₂ r i)) h = 0 := by
          intro r h hhI₂
          let ker_r : Ideal (MvPolynomial (Fin N) Ω) :=
            RingHom.ker (MvPolynomial.eval (fun i => ι (pts₂ r i)))
          have hI₂_le : I₂ ≤ ker_r := by
            refine sup_le (fun p hp => hvan (emb r) p hp) ?_
            rw [Ideal.span_le]
            rintro _ ⟨m, rfl⟩
            change MvPolynomial.eval (fun i => ι (pts₂ r i)) ((σPoly ^ m) g) = 0
            rw [eval_mvMapAut_zpow σ hσK (pts₂ r) m g]
            have hg0 : MvPolynomial.eval (fun i => ι (pts₂ r i)) g = 0 :=
              (Finset.mem_filter.mp (hpts₂_mem r)).2
            rw [hg0, map_zero]
          exact hI₂_le hhI₂
        obtain ⟨r, j, hQ0⟩ := hk₂ pts₂ hpts₂_inj hvan₂
        obtain ⟨t, ht⟩ := hQ (emb r) j
        exact ht (hQ0 t)
  -- Galois descent: finite generating set `gens ⊆ K[X]` containing all `P_u i`
  obtain ⟨gens₀, hgens₀_eq, hgens₀_mem⟩ := galois_ideal_descent σ hσ_fix P_max hP_inv
  let gens : Finset (MvPolynomial (Fin N) K) := gens₀ ∪ Finset.univ.image P_u
  have hgens_eq : P_max = Ideal.span ((gens.image φ : Finset _) : Set _) := by
    apply le_antisymm
    · rw [hgens₀_eq]
      refine Ideal.span_mono ?_
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx ⊢
      rcases hx with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_union_left _ hp, rfl⟩
    · rw [Ideal.span_le]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_union.mp hp with hp₀ | hpP
      · exact hgens₀_mem p hp₀
      · rcases Finset.mem_image.mp hpP with ⟨i, _, rfl⟩
        exact hP_ge (Ideal.subset_span ⟨i, rfl⟩)
  have hPu_mem : ∀ i : Fin E, P_u i ∈ gens := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  -- Pick `t_choice : Fin M → Fin L` with `φ (Q_u j (t_choice j)) ∉ P_max`
  have ht_exists : ∀ j : Fin M, ∃ t : Fin L, φ (Q_u j t) ∉ P_max := by
    intro j
    obtain ⟨pts, _, hvan, hQ⟩ := hP_large 1
    obtain ⟨t, ht⟩ := hQ 0 j
    refine ⟨t, fun hmem => ht ?_⟩
    have h0 := hvan 0 (φ (Q_u j t)) hmem
    rw [MvPolynomial.eval_map] at h0
    have hev := MvPolynomial.hom_eval₂ (Q_u j t) (RingHom.id K) ι (pts 0)
    simp only [RingHom.comp_id] at hev
    change MvPolynomial.eval₂ ι (fun i => ι (pts 0 i)) (Q_u j t) = 0 at h0
    rw [← hev] at h0
    exact ι.injective (by rw [map_zero]; exact h0)
  let t_choice : Fin M → Fin L := fun j => Classical.choose (ht_exists j)
  have ht_notMem : ∀ j : Fin M, φ (Q_u j (t_choice j)) ∉ P_max := fun j =>
    Classical.choose_spec (ht_exists j)
  have hG_notMem : φ (∏ j : Fin M, Q_u j (t_choice j)) ∉ P_max := by
    rw [map_prod, hP_prime.prod_mem_iff]
    rintro ⟨j, _, hj⟩
    exact ht_notMem j hj
  -- Positive dimension: some `X i` is not algebraic over `Ω` modulo `P_max`
  have hpos_dim : ∃ i : Fin N, ¬ IsAlgebraic Ω (Ideal.Quotient.mk P_max (MvPolynomial.X i)) := by
    by_contra hall
    push Not at hall
    have hlin : ∀ i : Fin N, ∃ a : Ω, MvPolynomial.X i - MvPolynomial.C a ∈ P_max := by
      intro i
      obtain ⟨q, hq_ne, hq_eval⟩ := hall i
      let q' : Polynomial Ω := Polynomial.C q.leadingCoeff⁻¹ * q
      have hq'_monic : q'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)]
      have hq'_eval : Polynomial.aeval (Ideal.Quotient.mk P_max (MvPolynomial.X i)) q' = 0 := by
        simp [q', map_mul, hq_eval]
      have hq'_prod : q' = (q'.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
        (IsAlgClosed.splits q').eq_prod_roots_of_monic hq'_monic
      rw [hq'_prod, map_multiset_prod, Multiset.map_map] at hq'_eval
      have : P_max.IsPrime := hP_prime
      have : IsDomain (MvPolynomial (Fin N) Ω ⧸ P_max) := Ideal.Quotient.isDomain P_max
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hq'_eval
      obtain ⟨a, _, ha⟩ := hq'_eval
      refine ⟨a, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have halg : algebraMap Ω (MvPolynomial (Fin N) Ω ⧸ P_max) a =
          Ideal.Quotient.mk P_max (MvPolynomial.C a) := rfl
      simpa [Function.comp, Polynomial.aeval_C, halg] using ha
    let a : Fin N → Ω := fun i => Classical.choose (hlin i)
    have ha : ∀ i : Fin N, MvPolynomial.X i - MvPolynomial.C (a i) ∈ P_max := fun i =>
      Classical.choose_spec (hlin i)
    obtain ⟨pts, hinj, hvan, _⟩ := hP_large 2
    have hEq : pts 0 = pts 1 := by
      ext i
      have h0 := hvan 0 (MvPolynomial.X i - MvPolynomial.C (a i)) (ha i)
      have h1 := hvan 1 (MvPolynomial.X i - MvPolynomial.C (a i)) (ha i)
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h0 h1
      exact ι.injective (h0.trans h1.symm)
    exact (by decide : (0 : Fin 2) ≠ 1) (hinj hEq)
  exact ⟨P_max, gens, t_choice, hP_prime, hgens_eq, hPu_mem, hG_notMem, hpos_dim⟩

/- ### Section 4: Finite-Field Fiber Counting and Ultraproduct Descent -/

open Classical in
/-- Over any finite field `K`, if a monic plane curve `F(X, Y) = 0` carries a rational
parameterization `coords / D` recovering the `i₀`-th coordinate as `X`, vanishing on `P` modulo `F`,
and satisfying a Bézout certificate for `∏ j, Q j (t_choice j)` modulo `F` with nonzero `S_poly`,
then `|C(K)| ≤ deg_Y(F) * |S| + deg_Y(F) * (deg D + deg S_poly)`. -/
lemma finite_field_curve_card_bound {K : Type*} [Field K] [Fintype K]
    {N E M L : ℕ}
    (P : Fin E → MvPolynomial (Fin N) K)
    (Q : Fin M → Fin L → MvPolynomial (Fin N) K)
    (t_choice : Fin M → Fin L)
    (F : Polynomial (Polynomial K)) (hF_monic : F.Monic)
    (D S_poly : Polynomial K) (hD_ne : D ≠ 0) (hS_ne : S_poly ≠ 0)
    (coords : Fin N → Polynomial (Polynomial K)) (i₀ : Fin N)
    (hcoords_i₀ : coords i₀ = Polynomial.C (Polynomial.X * D))
    (hP_dvd : ∀ i : Fin E, ∃ Q_i : Polynomial (Polynomial K), clearEval D coords (P i) = Q_i * F)
    (A B : Polynomial (Polynomial K))
    (hbez : A * clearEval D coords (∏ j : Fin M, Q j (t_choice j)) + B * F = Polynomial.C S_poly) :
    let S := Finset.univ.filter (fun x : Fin N → K =>
      (∀ i, MvPolynomial.eval x (P i) = 0) ∧
      (∀ j, ∃ t, MvPolynomial.eval x (Q j t) ≠ 0))
    let C_all := Finset.univ.filter (fun xy : K × K =>
      (F.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)
    C_all.card ≤ F.natDegree * S.card + F.natDegree * (D.natDegree + S_poly.natDegree) := by
  intro S C_all
  have hfiber_x : ∀ x : K,
      (Finset.univ.filter fun y : K =>
        (F.map (Polynomial.evalRingHom x)).eval y = 0).card ≤ F.natDegree := by
    intro x
    let fx : Polynomial K := F.map (Polynomial.evalRingHom x)
    have hfx_monic : fx.Monic := hF_monic.map (Polynomial.evalRingHom x)
    have hfx_ne : fx ≠ 0 := hfx_monic.ne_zero
    have hfx_deg : fx.natDegree = F.natDegree := hF_monic.natDegree_map (Polynomial.evalRingHom x)
    have hsub : (Finset.univ.filter fun y : K => fx.eval y = 0) ⊆ fx.roots.toFinset := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfx_ne]
      exact hy.2
    calc (Finset.univ.filter fun y : K => fx.eval y = 0).card
        ≤ fx.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ fx.roots.card := Multiset.toFinset_card_le fx.roots
      _ ≤ fx.natDegree := Polynomial.card_roots' fx
      _ = F.natDegree := hfx_deg
  let C_good : Finset (K × K) :=
    C_all.filter fun xy => D.eval xy.1 ≠ 0 ∧ S_poly.eval xy.1 ≠ 0
  let C_bad : Finset (K × K) :=
    C_all.filter fun xy => D.eval xy.1 = 0 ∨ S_poly.eval xy.1 = 0
  have hsplit : C_all.card ≤ C_good.card + C_bad.card := by
    have hsub : C_all ⊆ C_good ∪ C_bad := by
      intro xy hxy
      by_cases h : D.eval xy.1 ≠ 0 ∧ S_poly.eval xy.1 ≠ 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxy, h⟩)
      · rw [not_and_or, not_not, not_not] at h
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxy, h⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le C_good C_bad)
  -- Bound `C_bad.card ≤ F.natDegree * (D.natDegree + S_poly.natDegree)`
  have hbad_card : C_bad.card ≤ F.natDegree * (D.natDegree + S_poly.natDegree) := by
    let badX : Finset K := D.roots.toFinset ∪ S_poly.roots.toFinset
    have hbadX_card : badX.card ≤ D.natDegree + S_poly.natDegree := by
      calc badX.card
          ≤ D.roots.toFinset.card + S_poly.roots.toFinset.card := Finset.card_union_le _ _
        _ ≤ D.roots.card + S_poly.roots.card :=
            Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
        _ ≤ D.natDegree + S_poly.natDegree :=
            Nat.add_le_add (Polynomial.card_roots' D) (Polynomial.card_roots' S_poly)
    have hmaps : ∀ xy ∈ C_bad, xy.1 ∈ badX := by
      intro xy hxy
      have hbad := (Finset.mem_filter.mp hxy).2
      rcases hbad with hD0 | hS0
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr hD0))
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hS_ne).mpr hS0))
    have hfib : ∀ x ∈ badX, (C_bad.filter fun xy => xy.1 = x).card ≤ F.natDegree := by
      intro x _
      refine le_trans (Finset.card_le_card_of_injOn Prod.snd (t := Finset.univ.filter fun y : K =>
          (F.map (Polynomial.evalRingHom x)).eval y = 0) ?_ ?_) (hfiber_x x)
      · intro xy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hxy ⊢
        rcases hxy with ⟨hxy_bad, hfst⟩
        have hF0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hxy_bad).1).2
        rw [hfst] at hF0
        exact ⟨Finset.mem_univ _, hF0⟩
      · intro a ha b hb hsnd
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        exact Prod.ext (ha.2.trans hb.2.symm) hsnd
    exact le_trans (Finset.card_le_mul_card_image_of_maps_to hmaps F.natDegree hfib)
      (Nat.mul_le_mul_left F.natDegree hbadX_card)
  -- Bound `C_good.card ≤ F.natDegree * S.card`
  have hgood_card : C_good.card ≤ F.natDegree * S.card := by
    let φ : K × K → (Fin N → K) := fun xy i =>
      ((coords i).map (Polynomial.evalRingHom xy.1)).eval xy.2 / D.eval xy.1
    have hmaps : ∀ xy ∈ C_good, φ xy ∈ S := by
      intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hxy_all, hDx, hSx⟩
      have hF0 : (F.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0 :=
        (Finset.mem_filter.mp hxy_all).2
      let ev : Polynomial (Polynomial K) →+* K :=
        (Polynomial.evalRingHom xy.2).comp (Polynomial.mapRingHom (Polynomial.evalRingHom xy.1))
      have hevF : ev F = 0 := hF0
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i
        obtain ⟨Q_i, hQi⟩ := hP_dvd i
        have hcle := eval_clearEval D coords (P i) xy.1 xy.2 hDx
        have hcle0 : ((clearEval D coords (P i)).map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0 := by
          change ev (clearEval D coords (P i)) = 0
          rw [hQi, map_mul, hevF, mul_zero]
        rw [hcle0] at hcle
        rcases mul_eq_zero.mp hcle.symm with hpow | hevP
        · exact (pow_ne_zero _ hDx hpow).elim
        · exact hevP
      · intro j
        refine ⟨t_choice j, ?_⟩
        have hbez_ev := congrArg ev hbez
        simp only [map_add, map_mul, hevF, mul_zero, add_zero] at hbez_ev
        have hevC : ev (Polynomial.C S_poly) = S_poly.eval xy.1 := by
          simp [ev, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
        rw [hevC] at hbez_ev
        have hcle_ne : ev (clearEval D coords (∏ j : Fin M, Q j (t_choice j))) ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hbez_ev
          exact hSx hbez_ev.symm
        have hcle := eval_clearEval D coords (∏ j : Fin M, Q j (t_choice j)) xy.1 xy.2 hDx
        change ev (clearEval D coords (∏ j : Fin M, Q j (t_choice j))) = _ at hcle
        rw [hcle] at hcle_ne
        have hprod_ne : MvPolynomial.eval (φ xy) (∏ j : Fin M, Q j (t_choice j)) ≠ 0 :=
          right_ne_zero_of_mul hcle_ne
        rw [map_prod, Finset.prod_ne_zero_iff] at hprod_ne
        exact hprod_ne j (Finset.mem_univ j)
    have hfib : ∀ z ∈ S, (C_good.filter fun xy => φ xy = z).card ≤ F.natDegree := by
      intro z _
      have hf_fst : ∀ xy ∈ C_good, φ xy i₀ = xy.1 := by
        intro xy hxy
        have hDx : D.eval xy.1 ≠ 0 := (Finset.mem_filter.mp hxy).2.1
        change ((coords i₀).map (Polynomial.evalRingHom xy.1)).eval xy.2 / D.eval xy.1 = xy.1
        rw [hcoords_i₀, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_X, mul_div_cancel_right₀ _ hDx]
      refine le_trans (Finset.card_le_card_of_injOn Prod.snd (t := Finset.univ.filter fun y : K =>
          (F.map (Polynomial.evalRingHom (z i₀))).eval y = 0) ?_ ?_) (hfiber_x (z i₀))
      · intro xy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hxy ⊢
        rcases hxy with ⟨hxy_good, hφ⟩
        have hfst : xy.1 = z i₀ := by
          rw [← hf_fst xy hxy_good, hφ]
        have hF0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hxy_good).1).2
        rw [hfst] at hF0
        exact ⟨Finset.mem_univ _, hF0⟩
      · intro a ha b hb hsnd
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have ha1 : a.1 = z i₀ := by rw [← hf_fst a ha.1, ha.2]
        have hb1 : b.1 = z i₀ := by rw [← hf_fst b hb.1, hb.2]
        exact Prod.ext (ha1.trans hb1.symm) hsnd
    exact Finset.card_le_mul_card_image_of_maps_to hmaps F.natDegree hfib
  omega

open Classical in
/-- Bundled counterexample at index `n` for the contradiction setup of
`prime_square_algebraic_dichotomy`. -/
structure Counterexample (N E M L d n : ℕ) where
  p : ℕ
  hp : p.Prime
  hle : n ≤ p
  K : Type
  instField : Field K
  instFintype : Fintype K
  hcard : Fintype.card K = p ^ 2
  P : Fin E → MvPolynomial (Fin N) K
  Q : Fin M → Fin L → MvPolynomial (Fin N) K
  hP : ∀ i, (P i).totalDegree ≤ d
  hQ : ∀ j t, (Q j t).totalDegree ≤ d
  hcard_gt : n < (Finset.univ.filter (fun x : Fin N → K =>
    (∀ i, MvPolynomial.eval x (P i) = 0) ∧
    (∀ j, ∃ t, MvPolynomial.eval x (Q j t) ≠ 0))).card
  hcard_sq : (Finset.univ.filter (fun x : Fin N → K =>
    (∀ i, MvPolynomial.eval x (P i) = 0) ∧
    (∀ j, ∃ t, MvPolynomial.eval x (Q j t) ≠ 0))).card ^ 2 < p ^ 3

end Dichotomy

open Classical in
/-- **Prime-Square Algebraic Dichotomy**: for fixed dimensions and degree bounds `(N, E, M, L, d)`,
there exist constants `C` and `p₀` such that for every prime `p ≥ p₀`, every finite field `K` of
cardinality `p ^ 2`, and every system of `E` polynomial equations and `M` disjunctions of `L`
polynomial inequations of total degree `≤ d` over `K`, the solution set `S ⊆ K ^ N` satisfies
either `|S| ≤ C` or `|S| ^ 2 ≥ p ^ 3`. -/
theorem prime_square_algebraic_dichotomy (N E M L d : ℕ) :
    ∃ (C p₀ : ℕ), ∀ (p : ℕ), p.Prime → p₀ ≤ p →
      ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ 2 →
      ∀ (P : Fin E → MvPolynomial (Fin N) K) (Q : Fin M → Fin L → MvPolynomial (Fin N) K),
        (∀ i, (P i).totalDegree ≤ d) →
        (∀ j t, (Q j t).totalDegree ≤ d) →
        let S := Finset.univ.filter (fun x : Fin N → K =>
          (∀ i, MvPolynomial.eval x (P i) = 0) ∧
          (∀ j, ∃ t, MvPolynomial.eval x (Q j t) ≠ 0))
        S.card ≤ C ∨ p ^ 3 ≤ S.card ^ 2 := by
  by_contra hnot
  push Not at hnot
  -- Step 1: Extract a sequence of counterexamples `ce n` for every `n : ℕ`
  have hce : ∀ n : ℕ, Nonempty (Dichotomy.Counterexample N E M L d n) := by
    intro n
    obtain ⟨p, hp, hle, K, instF, instFin, hcard, P, Q, hP, hQ, hdisj⟩ := hnot n n
    dsimp only at hdisj
    push Not at hdisj
    exact ⟨⟨p, hp, hle, K, instF, instFin, hcard, P, Q, hP, hQ, hdisj.1, hdisj.2⟩⟩
  let ce : ∀ n : ℕ, Dichotomy.Counterexample N E M L d n := fun n => Classical.choice (hce n)
  let K : ℕ → Type := fun n => (ce n).K
  let _ : ∀ n, Field (K n) := fun n => (ce n).instField
  let _ : ∀ n, Fintype (K n) := fun n => (ce n).instFintype
  let Ω : ℕ → Type := fun n => AlgebraicClosure (K n)
  -- Step 2: Nonprincipal ultrafilter `𝒰`, ultraproduct fields `K_u ⊆ Ω_u`, and Frobenius `σ`
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have h𝒰_ge : ∀ m : ℕ, ∀ᶠ n in (𝒰 : Filter ℕ), m ≤ n := fun m =>
    Ultrafilter.of_le Filter.atTop (Filter.eventually_ge_atTop m)
  have h𝒰_p_gt : ∀ m : ℕ, ∀ᶠ n in (𝒰 : Filter ℕ), m < (ce n).p := fun m =>
    (h𝒰_ge (m + 1)).mono fun n hn => by have := (ce n).hle; omega
  let K_u := Dichotomy.Ultra 𝒰 K
  let Ω_u := Dichotomy.Ultra 𝒰 Ω
  let ι_u : K_u →+* Ω_u := Dichotomy.ultraMap fun n => algebraMap (K n) (Ω n)
  let _ : Algebra K_u Ω_u := ι_u.toAlgebra
  have hFact_p : ∀ n, Fact (ce n).p.Prime := fun n => ⟨(ce n).hp⟩
  have hCharP_K : ∀ n, CharP (K n) (ce n).p := fun n =>
    CurveBound.charP_of_card_sq (ce n).hp (ce n).hcard
  have hCharP_Ω : ∀ n, CharP (Ω n) (ce n).p := fun n =>
    (RingHom.charP_iff_charP (algebraMap (K n) (Ω n)) (ce n).p).mp (hCharP_K n)
  have _ : CharZero K_u := Dichotomy.ultra_charZero (fun n => (ce n).p) h𝒰_p_gt
  have _ : IsAlgClosed Ω_u := Dichotomy.ultra_isAlgClosed
  let σ_n : ∀ n, Ω n ≃+* Ω n := fun n =>
    @CurveBound.frobQEquiv (Ω n) _ _ (ce n).p (hFact_p n) (hCharP_Ω n)
  have hσ_n : ∀ n (y : Ω n), σ_n n y = y ^ ((ce n).p ^ 2) := fun n y =>
    @CurveBound.frobQEquiv_apply (Ω n) _ _ (ce n).p (hFact_p n) (hCharP_Ω n) y
  let σ : RingAut Ω_u := Dichotomy.ultraEquiv σ_n
  have hσ_fix : ∀ x : Ω_u, σ x = x ↔ x ∈ Set.range (algebraMap K_u Ω_u) := fun x =>
    Dichotomy.ultra_frob_fixed_iff (fun n => (ce n).hp) (fun n => (ce n).hcard) σ_n hσ_n x
  -- Step 3: Lift `P_seq, Q_seq` to `P_u, Q_u` and verify largeness of the solution set
  let P_u : Fin E → MvPolynomial (Fin N) K_u := fun i =>
    Dichotomy.ultraMvPoly 𝒰 d fun n => (ce n).P i
  let Q_u : Fin M → Fin L → MvPolynomial (Fin N) K_u := fun j t =>
    Dichotomy.ultraMvPoly 𝒰 d fun n => (ce n).Q j t
  let S_n : ∀ n, Finset (Fin N → K n) := fun n =>
    Finset.univ.filter (fun x : Fin N → K n =>
      (∀ i, MvPolynomial.eval x ((ce n).P i) = 0) ∧
      (∀ j, ∃ t, MvPolynomial.eval x ((ce n).Q j t) ≠ 0))
  have hLarge_init : ∀ k : ℕ, ∃ pts : Fin k → (Fin N → K_u),
      Function.Injective pts ∧
      (∀ r i, MvPolynomial.eval (pts r) (P_u i) = 0) ∧
      (∀ r j, ∃ t, MvPolynomial.eval (pts r) (Q_u j t) ≠ 0) := by
    intro k
    let pts_n : ∀ n, Fin k → (Fin N → K n) := fun n r =>
      if hle : k ≤ (S_n n).card then
        ((S_n n).equivFin.symm (Fin.castLE hle r)).1
      else 0
    have hpts_n_good : ∀ᶠ n in (𝒰 : Filter ℕ),
        Function.Injective (pts_n n) ∧ ∀ r : Fin k, pts_n n r ∈ S_n n := by
      refine (h𝒰_ge k).mono fun n hn => ?_
      have hle : k ≤ (S_n n).card := le_of_lt (lt_of_le_of_lt hn (ce n).hcard_gt)
      refine ⟨?_, ?_⟩
      · intro r₁ r₂ heq
        simp only [pts_n, dif_pos hle] at heq
        exact Fin.castLE_injective hle ((S_n n).equivFin.symm.injective (Subtype.ext heq))
      · intro r
        simp only [pts_n, dif_pos hle]
        exact ((S_n n).equivFin.symm (Fin.castLE hle r)).2
    let pts : Fin k → (Fin N → K_u) := fun r i =>
      Dichotomy.ultraMk 𝒰 fun n => pts_n n r i
    refine ⟨pts, ?_, ?_, ?_⟩
    · intro r₁ r₂ heq
      have hcoord : ∀ i : Fin N, ∀ᶠ n in (𝒰 : Filter ℕ), pts_n n r₁ i = pts_n n r₂ i := by
        intro i
        have hi := congrFun heq i
        exact (Dichotomy.ultraMk_eq_iff _ _).mp hi
      rw [← Filter.eventually_all] at hcoord
      obtain ⟨n, hEq_n, hinj_n, _⟩ := (hcoord.and hpts_n_good).exists
      exact hinj_n (funext hEq_n)
    · intro r i
      change MvPolynomial.eval (fun a => Dichotomy.ultraMk 𝒰 fun n => pts_n n r a)
        (Dichotomy.ultraMvPoly 𝒰 d fun n => (ce n).P i) = 0
      rw [Dichotomy.eval_ultraMvPoly (fun n => (ce n).hP i), Dichotomy.ultraMk_eq_zero_iff]
      exact hpts_n_good.mono fun n hn => (Finset.mem_filter.mp (hn.2 r)).2.1 i
    · intro r j
      have hex_n : ∀ᶠ n in (𝒰 : Filter ℕ),
          ∃ t : Fin L, MvPolynomial.eval (pts_n n r) ((ce n).Q j t) ≠ 0 :=
        hpts_n_good.mono fun n hn => (Finset.mem_filter.mp (hn.2 r)).2.2 j
      rw [Ultrafilter.eventually_exists_iff] at hex_n
      obtain ⟨t, ht⟩ := hex_n
      refine ⟨t, ?_⟩
      change MvPolynomial.eval (fun a => Dichotomy.ultraMk 𝒰 fun n => pts_n n r a)
        (Dichotomy.ultraMvPoly 𝒰 d fun n => (ce n).Q j t) ≠ Dichotomy.ultraMk 𝒰 (fun _ => 0)
      rw [Dichotomy.eval_ultraMvPoly (fun n => (ce n).hQ j t), Dichotomy.ultraMk_ne_iff]
      exact ht
  -- Step 4 & 5: Find `P_max`, descend generators `gens`, construct `G₀`, apply `charZero_plane_curve_slice`
  obtain ⟨P_max, gens, t_choice, hP_prime, hP_gen, hPu_mem, hG_notMem, hpos_dim⟩ :=
    Dichotomy.exists_sigma_inv_prime_descent σ hσ_fix P_u Q_u hLarge_init
  let G₀ : MvPolynomial (Fin N) K_u := ∏ j : Fin M, Q_u j (t_choice j)
  obtain ⟨F, D_poly, coords, i₀, A, B, S_poly,
      hF_monic, hF_deg_pos, hF_irr, hD_ne, hS_ne, hcoords_i₀, hgens_dvd, hbez⟩ :=
    Erdos571.charZero_plane_curve_slice gens G₀ P_max hP_prime hP_gen hG_notMem hpos_dim
  -- Step 6: Lift slice data back to `K_n` and contradict `plane_curve_points_lower_bound`
  let d_F : ℕ := F.natDegree
  let D_bound : ℕ := max d_F (Dichotomy.bivXDeg F)
  obtain ⟨C_cb, p₀_cb, hcb⟩ := Erdos571.plane_curve_points_lower_bound D_bound
  let F_n : ∀ n, Polynomial (Polynomial (K n)) := Dichotomy.liftBivPoly F
  let D_n : ∀ n, Polynomial (K n) := Dichotomy.liftPoly D_poly
  let coords_n : ∀ n, Fin N → Polynomial (Polynomial (K n)) := fun n i =>
    Dichotomy.liftBivPoly (coords i) n
  let A_n : ∀ n, Polynomial (Polynomial (K n)) := Dichotomy.liftBivPoly A
  let B_n : ∀ n, Polynomial (Polynomial (K n)) := Dichotomy.liftBivPoly B
  let S_poly_n : ∀ n, Polynomial (K n) := Dichotomy.liftPoly S_poly
  let G₀_n : ∀ n, MvPolynomial (Fin N) (K n) := fun n => ∏ j : Fin M, (ce n).Q j (t_choice j)
  -- Uniform degree bounds for `coords_n`, `D_n`, `A_n`, `B_n`, `S_poly_n`, `G₀_n`
  let Dx_D : ℕ := D_poly.natDegree
  let Dy_c : ℕ := (Finset.univ : Finset (Fin N)).sup fun i => (coords i).natDegree
  let Dx_c : ℕ := (Finset.univ : Finset (Fin N)).sup fun i => Dichotomy.bivXDeg (coords i)
  have hD_deg_n : ∀ n, (D_n n).natDegree ≤ Dx_D := fun n => Dichotomy.natDegree_liftPoly_le D_poly n
  have hcy_n : ∀ n i, (coords_n n i).natDegree ≤ Dy_c := fun n i =>
    le_trans (Dichotomy.liftBivPoly_bounds (coords i) n).1
      (Finset.le_sup (f := fun i : Fin N => (coords i).natDegree) (Finset.mem_univ i))
  have hcx_n : ∀ n i j, ((coords_n n i).coeff j).natDegree ≤ Dx_c := fun n i j =>
    le_trans ((Dichotomy.liftBivPoly_bounds (coords i) n).2 j)
      (Finset.le_sup (f := fun i : Fin N => Dichotomy.bivXDeg (coords i)) (Finset.mem_univ i))
  have hcoords_ultra : ∀ i : Fin N,
      Dichotomy.ultraBivPoly 𝒰 Dy_c Dx_c (fun n => coords_n n i) = coords i := fun i =>
    Dichotomy.ultraBivPoly_liftBivPoly (coords i)
      (Finset.le_sup (f := fun i : Fin N => (coords i).natDegree) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i : Fin N => Dichotomy.bivXDeg (coords i)) (Finset.mem_univ i))
  have hD_ultra : Dichotomy.ultraPoly 𝒰 Dx_D D_n = D_poly :=
    Dichotomy.ultraPoly_liftPoly D_poly le_rfl
  -- (1) `F_n` is eventually monic of degree `d_F` (and `X`-degree `≤ D_bound` everywhere)
  have hF_monic_ev : ∀ᶠ n in (𝒰 : Filter ℕ), (F_n n).Monic ∧ (F_n n).natDegree = d_F :=
    Dichotomy.liftBivPoly_monic_natDegree hF_monic
  have hF_xdeg_all : ∀ n j, ((F_n n).coeff j).natDegree ≤ D_bound := fun n j =>
    le_trans ((Dichotomy.liftBivPoly_bounds F n).2 j) (le_max_right _ _)
  -- (2) `F_n` over `Ω n` is eventually irreducible
  have hF_irr_ev : ∀ᶠ n in (𝒰 : Filter ℕ),
      Irreducible ((F_n n).map (Polynomial.mapRingHom (algebraMap (K n) (Ω n)))) := by
    let FΩ_n : ∀ n, Polynomial (Polynomial (Ω n)) := fun n =>
      (F_n n).map (Polynomial.mapRingHom (algebraMap (K n) (Ω n)))
    have hFΩ_monic : ∀ᶠ n in (𝒰 : Filter ℕ), (FΩ_n n).Monic ∧ (FΩ_n n).natDegree = d_F :=
      hF_monic_ev.mono fun n ⟨hm, hd⟩ =>
        ⟨hm.map _, by rw [hm.natDegree_map, hd]⟩
    have hFΩ_xdeg : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j, ((FΩ_n n).coeff j).natDegree ≤ D_bound :=
      Filter.Eventually.of_forall fun n j => by
        change (((F_n n).map (Polynomial.mapRingHom (algebraMap (K n) (Ω n)))).coeff j).natDegree ≤ D_bound
        rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
        exact le_trans Polynomial.natDegree_map_le (hF_xdeg_all n j)
    have hFΩ_ultra : Dichotomy.ultraBivPoly 𝒰 d_F D_bound FΩ_n =
        F.map (Polynomial.mapRingHom (algebraMap K_u Ω_u)) := by
      have hmap := Dichotomy.ultraBivPoly_map (𝒰 := 𝒰) (fun n => algebraMap (K n) (Ω n))
        (Dy := d_F) (Dx := D_bound) (P_seq := F_n)
        (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds F n).1)
        (Filter.Eventually.of_forall fun n => hF_xdeg_all n)
      rw [Dichotomy.ultraBivPoly_liftBivPoly F le_rfl (le_max_right _ _)] at hmap
      exact hmap
    exact Dichotomy.eventually_irreducible_of_ultraBivPoly hF_deg_pos hFΩ_monic hFΩ_xdeg
      (hFΩ_ultra ▸ hF_irr)
  -- (3) `D_n ≠ 0` and `S_poly_n ≠ 0` eventually
  have hD_ne_ev : ∀ᶠ n in (𝒰 : Filter ℕ), D_n n ≠ 0 := Dichotomy.liftPoly_ne_zero hD_ne
  have hS_ne_ev : ∀ᶠ n in (𝒰 : Filter ℕ), S_poly_n n ≠ 0 := Dichotomy.liftPoly_ne_zero hS_ne
  -- (4) `coords_n n i₀ = Polynomial.C (Polynomial.X * D_n n)` eventually
  have hcoords_i₀_ev : ∀ᶠ n in (𝒰 : Filter ℕ),
      coords_n n i₀ = Polynomial.C (Polynomial.X * D_n n) := by
    let Dy_eq := Dy_c
    let Dx_eq := max Dx_c (Dx_D + 1)
    have hXD_deg : ∀ n, (Polynomial.X * D_n n).natDegree ≤ Dx_D + 1 := fun n => by
      calc (Polynomial.X * D_n n).natDegree
          ≤ (Polynomial.X : Polynomial (K n)).natDegree + (D_n n).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + Dx_D := Nat.add_le_add Polynomial.natDegree_X_le (hD_deg_n n)
        _ = Dx_D + 1 := add_comm _ _
    have hXD_ultra : Dichotomy.ultraPoly 𝒰 (Dx_D + 1) (fun n => Polynomial.X * D_n n) =
        Polynomial.X * D_poly := by
      ext k
      rw [Dichotomy.coeff_ultraPoly (Filter.Eventually.of_forall hXD_deg)]
      cases k with
      | zero =>
        simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
        exact map_zero (Dichotomy.ultraMk 𝒰)
      | succ k =>
        simp only [Polynomial.coeff_X_mul]
        rw [← hD_ultra, Dichotomy.coeff_ultraPoly (Filter.Eventually.of_forall hD_deg_n)]
    have hRHS_ultra : Dichotomy.ultraBivPoly 𝒰 Dy_eq Dx_eq
        (fun n => Polynomial.C (Polynomial.X * D_n n)) = Polynomial.C (Polynomial.X * D_poly) := by
      rw [← Dichotomy.ultraBivPoly_congr_deg (Dy₁ := 0) (Dx₁ := Dx_D + 1)
        (Filter.Eventually.of_forall fun _ => by rw [Polynomial.natDegree_C])
        (Filter.Eventually.of_forall fun n j => by
          rw [Polynomial.coeff_C]; split_ifs; exact hXD_deg n; simp)
        (Nat.zero_le _) (le_max_right _ _),
        Dichotomy.ultraBivPoly_C (Filter.Eventually.of_forall hXD_deg), hXD_ultra]
    have hLHS_ultra : Dichotomy.ultraBivPoly 𝒰 Dy_eq Dx_eq (fun n => coords_n n i₀) = coords i₀ := by
      rw [← Dichotomy.ultraBivPoly_congr_deg (Dy₁ := Dy_c) (Dx₁ := Dx_c)
        (Filter.Eventually.of_forall fun n => hcy_n n i₀)
        (Filter.Eventually.of_forall fun n => hcx_n n i₀)
        le_rfl (le_max_left _ _), hcoords_ultra i₀]
    rw [← Dichotomy.ultraBivPoly_eq_iff (Dy := Dy_eq) (Dx := Dx_eq)
      (Filter.Eventually.of_forall fun n => hcy_n n i₀)
      (Filter.Eventually.of_forall fun n j => le_trans (hcx_n n i₀ j) (le_max_left _ _))
      (Filter.Eventually.of_forall fun _ => by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
      (Filter.Eventually.of_forall fun n j => by
        rw [Polynomial.coeff_C]; split_ifs
        · exact le_trans (hXD_deg n) (le_max_right _ _)
        · simp)]
    rw [hLHS_ultra, hRHS_ultra, hcoords_i₀]
  -- (5) For every `i : Fin E`, `∃ Q_i, clearEval D_n (coords_n n) ((ce n).P i) = Q_i * F_n n` eventually
  have hP_dvd_ev : ∀ᶠ n in (𝒰 : Filter ℕ),
      ∀ i : Fin E, ∃ Q_i : Polynomial (Polynomial (K n)),
        clearEval (D_n n) (coords_n n) ((ce n).P i) = Q_i * F_n n := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨Q_i, hQi⟩ := hgens_dvd (P_u i) (hPu_mem i)
    let Q_i_n : ∀ n, Polynomial (Polynomial (K n)) := Dichotomy.liftBivPoly Q_i
    have hcle := Dichotomy.ultraBivPoly_clearEval (𝒰 := 𝒰) (fun n => (ce n).hP i) hD_deg_n hcy_n hcx_n
    let Dy_m := max (d * Dy_c) (Q_i.natDegree + d_F)
    let Dx_m := max (d * Dx_D + d * Dx_c) (Dichotomy.bivXDeg Q_i + D_bound)
    have hLHS_b : ∀ n,
        (clearEval (D_n n) (coords_n n) ((ce n).P i)).natDegree ≤ Dy_m ∧
        ∀ j, ((clearEval (D_n n) (coords_n n) ((ce n).P i)).coeff j).natDegree ≤ Dx_m := fun n =>
      ⟨le_trans (hcle.1 n).1 (le_max_left _ _), fun j => le_trans ((hcle.1 n).2 j) (le_max_left _ _)⟩
    have hRHS_b : ∀ n,
        (Q_i_n n * F_n n).natDegree ≤ Dy_m ∧
        ∀ j, ((Q_i_n n * F_n n).coeff j).natDegree ≤ Dx_m := fun n => by
      have hm := Dichotomy.biv_mul_bounds (Dichotomy.liftBivPoly_bounds Q_i n).1
        (Dichotomy.liftBivPoly_bounds Q_i n).2 (Dichotomy.liftBivPoly_bounds F n).1 (hF_xdeg_all n)
      exact ⟨le_trans hm.1 (le_max_right _ _), fun j => le_trans (hm.2 j) (le_max_right _ _)⟩
    have hLHS_u : Dichotomy.ultraBivPoly 𝒰 Dy_m Dx_m
        (fun n => clearEval (D_n n) (coords_n n) ((ce n).P i)) =
        clearEval D_poly coords (P_u i) := by
      rw [← Dichotomy.ultraBivPoly_congr_deg
        (Filter.Eventually.of_forall fun n => (hcle.1 n).1)
        (Filter.Eventually.of_forall fun n => (hcle.1 n).2)
        (le_max_left _ _) (le_max_left _ _), hcle.2, hD_ultra]
      congr 1
      funext a
      exact hcoords_ultra a
    have hRHS_u : Dichotomy.ultraBivPoly 𝒰 Dy_m Dx_m (fun n => Q_i_n n * F_n n) = Q_i * F := by
      rw [← Dichotomy.ultraBivPoly_congr_deg (Dy₁ := Q_i.natDegree + d_F)
        (Dx₁ := Dichotomy.bivXDeg Q_i + D_bound)
        (Filter.Eventually.of_forall fun n =>
          (Dichotomy.biv_mul_bounds (Dichotomy.liftBivPoly_bounds Q_i n).1
            (Dichotomy.liftBivPoly_bounds Q_i n).2 (Dichotomy.liftBivPoly_bounds F n).1
            (hF_xdeg_all n)).1)
        (Filter.Eventually.of_forall fun n =>
          (Dichotomy.biv_mul_bounds (Dichotomy.liftBivPoly_bounds Q_i n).1
            (Dichotomy.liftBivPoly_bounds Q_i n).2 (Dichotomy.liftBivPoly_bounds F n).1
            (hF_xdeg_all n)).2)
        (le_max_right _ _) (le_max_right _ _),
        Dichotomy.ultraBivPoly_mul
          (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds Q_i n).1)
          (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds Q_i n).2)
          (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds F n).1)
          (Filter.Eventually.of_forall fun n => hF_xdeg_all n),
        Dichotomy.ultraBivPoly_liftBivPoly Q_i le_rfl le_rfl,
        Dichotomy.ultraBivPoly_liftBivPoly F le_rfl (le_max_right _ _)]
    have heq_ev : ∀ᶠ n in (𝒰 : Filter ℕ),
        clearEval (D_n n) (coords_n n) ((ce n).P i) = Q_i_n n * F_n n := by
      rw [← Dichotomy.ultraBivPoly_eq_iff (Dy := Dy_m) (Dx := Dx_m)
        (Filter.Eventually.of_forall fun n => (hLHS_b n).1)
        (Filter.Eventually.of_forall fun n => (hLHS_b n).2)
        (Filter.Eventually.of_forall fun n => (hRHS_b n).1)
        (Filter.Eventually.of_forall fun n => (hRHS_b n).2)]
      rw [hLHS_u, hRHS_u, hQi]
    exact heq_ev.mono fun n hn => ⟨Q_i_n n, hn⟩
  -- (6) Bézout identity descends eventually
  have hbez_ev : ∀ᶠ n in (𝒰 : Filter ℕ),
      A_n n * clearEval (D_n n) (coords_n n) (G₀_n n) + B_n n * F_n n =
        Polynomial.C (S_poly_n n) := by
    have hG₀_deg : ∀ n, (G₀_n n).totalDegree ≤ M * d := by
      intro n
      have haux : ∀ s : Finset (Fin M),
          (∏ j ∈ s, (ce n).Q j (t_choice j)).totalDegree ≤ s.card * d := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
          exact le_trans (MvPolynomial.totalDegree_mul _ _)
            (Nat.add_le_add ((ce n).hQ a (t_choice a)) ih)
      simpa [G₀_n] using haux Finset.univ
    have hG₀_ultra : Dichotomy.ultraMvPoly 𝒰 (M * d) G₀_n = G₀ :=
      Dichotomy.ultraMvPoly_prod (fun n j => (ce n).hQ j (t_choice j))
    have hcle := Dichotomy.ultraBivPoly_clearEval (𝒰 := 𝒰) hG₀_deg hD_deg_n hcy_n hcx_n
    let Dy1 := A.natDegree + M * d * Dy_c
    let Dx1 := Dichotomy.bivXDeg A + (M * d * Dx_D + M * d * Dx_c)
    let Dy2 := B.natDegree + d_F
    let Dx2 := Dichotomy.bivXDeg B + D_bound
    let Dy_b := max Dy1 Dy2
    let Dx_b := max (max Dx1 Dx2) S_poly.natDegree
    have ht1_b : ∀ n, (A_n n * clearEval (D_n n) (coords_n n) (G₀_n n)).natDegree ≤ Dy1 ∧
        ∀ j, ((A_n n * clearEval (D_n n) (coords_n n) (G₀_n n)).coeff j).natDegree ≤ Dx1 := fun n =>
      Dichotomy.biv_mul_bounds (Dichotomy.liftBivPoly_bounds A n).1
        (Dichotomy.liftBivPoly_bounds A n).2 (hcle.1 n).1 (hcle.1 n).2
    have ht2_b : ∀ n, (B_n n * F_n n).natDegree ≤ Dy2 ∧
        ∀ j, ((B_n n * F_n n).coeff j).natDegree ≤ Dx2 := fun n =>
      Dichotomy.biv_mul_bounds (Dichotomy.liftBivPoly_bounds B n).1
        (Dichotomy.liftBivPoly_bounds B n).2 (Dichotomy.liftBivPoly_bounds F n).1 (hF_xdeg_all n)
    have hLHS_b : ∀ n,
        (A_n n * clearEval (D_n n) (coords_n n) (G₀_n n) + B_n n * F_n n).natDegree ≤ Dy_b ∧
        ∀ j, ((A_n n * clearEval (D_n n) (coords_n n) (G₀_n n) + B_n n * F_n n).coeff j).natDegree ≤
          Dx_b := fun n =>
      Dichotomy.biv_add_bounds
        (le_trans (ht1_b n).1 (le_max_left _ _))
        (fun j => le_trans ((ht1_b n).2 j) (le_trans (le_max_left _ _) (le_max_left _ _)))
        (le_trans (ht2_b n).1 (le_max_right _ _))
        (fun j => le_trans ((ht2_b n).2 j) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hRHS_b : ∀ n, (Polynomial.C (S_poly_n n)).natDegree ≤ Dy_b ∧
        ∀ j, ((Polynomial.C (S_poly_n n)).coeff j).natDegree ≤ Dx_b := fun n => by
      refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun j => ?_⟩
      rw [Polynomial.coeff_C]
      split_ifs
      · exact le_trans (Dichotomy.natDegree_liftPoly_le S_poly n) (le_max_right _ _)
      · simp
    have ht1_u : Dichotomy.ultraBivPoly 𝒰 Dy_b Dx_b
        (fun n => A_n n * clearEval (D_n n) (coords_n n) (G₀_n n)) =
        A * clearEval D_poly coords G₀ := by
      rw [← Dichotomy.ultraBivPoly_congr_deg (Dy₁ := Dy1) (Dx₁ := Dx1)
        (Filter.Eventually.of_forall fun n => (ht1_b n).1)
        (Filter.Eventually.of_forall fun n => (ht1_b n).2)
        (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
        Dichotomy.ultraBivPoly_mul
          (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds A n).1)
          (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds A n).2)
          (Filter.Eventually.of_forall fun n => (hcle.1 n).1)
          (Filter.Eventually.of_forall fun n => (hcle.1 n).2),
        Dichotomy.ultraBivPoly_liftBivPoly A le_rfl le_rfl, hcle.2, hD_ultra, hG₀_ultra]
      congr 2
      funext a
      exact hcoords_ultra a
    have ht2_u : Dichotomy.ultraBivPoly 𝒰 Dy_b Dx_b (fun n => B_n n * F_n n) = B * F := by
      rw [← Dichotomy.ultraBivPoly_congr_deg (Dy₁ := Dy2) (Dx₁ := Dx2)
        (Filter.Eventually.of_forall fun n => (ht2_b n).1)
        (Filter.Eventually.of_forall fun n => (ht2_b n).2)
        (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
        Dichotomy.ultraBivPoly_mul
          (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds B n).1)
          (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds B n).2)
          (Filter.Eventually.of_forall fun n => (Dichotomy.liftBivPoly_bounds F n).1)
          (Filter.Eventually.of_forall fun n => hF_xdeg_all n),
        Dichotomy.ultraBivPoly_liftBivPoly B le_rfl le_rfl,
        Dichotomy.ultraBivPoly_liftBivPoly F le_rfl (le_max_right _ _)]
    have hRHS_u : Dichotomy.ultraBivPoly 𝒰 Dy_b Dx_b (fun n => Polynomial.C (S_poly_n n)) =
        Polynomial.C S_poly := by
      rw [← Dichotomy.ultraBivPoly_congr_deg (Dy₁ := 0) (Dx₁ := S_poly.natDegree)
        (Filter.Eventually.of_forall fun _ => by rw [Polynomial.natDegree_C])
        (Filter.Eventually.of_forall fun n j => by
          rw [Polynomial.coeff_C]; split_ifs
          · exact Dichotomy.natDegree_liftPoly_le S_poly n
          · simp)
        (Nat.zero_le _) (le_max_right _ _),
        Dichotomy.ultraBivPoly_C (Filter.Eventually.of_forall fun n =>
          Dichotomy.natDegree_liftPoly_le S_poly n),
        Dichotomy.ultraPoly_liftPoly S_poly le_rfl]
    rw [← Dichotomy.ultraBivPoly_eq_iff (Dy := Dy_b) (Dx := Dx_b)
      (Filter.Eventually.of_forall fun n => (hLHS_b n).1)
      (Filter.Eventually.of_forall fun n => (hLHS_b n).2)
      (Filter.Eventually.of_forall fun n => (hRHS_b n).1)
      (Filter.Eventually.of_forall fun n => (hRHS_b n).2),
      Dichotomy.ultraBivPoly_add
        (Filter.Eventually.of_forall fun n => le_trans (ht1_b n).1 (le_max_left _ _))
        (Filter.Eventually.of_forall fun n j =>
          le_trans ((ht1_b n).2 j) (le_trans (le_max_left _ _) (le_max_left _ _)))
        (Filter.Eventually.of_forall fun n => le_trans (ht2_b n).1 (le_max_right _ _))
        (Filter.Eventually.of_forall fun n j =>
          le_trans ((ht2_b n).2 j) (le_trans (le_max_right _ _) (le_max_left _ _))),
      ht1_u, ht2_u, hRHS_u, hbez]
  -- Step 7: Pick one large `n` satisfying all descended properties and obtain contradiction
  let M₁ : ℕ := D_bound.factorial * d_F
  let M₂ : ℕ := D_bound.factorial * (d_F * (D_poly.natDegree + S_poly.natDegree)) + C_cb
  let p_big : ℕ := max p₀_cb (2 * M₂ + 4 * M₁ ^ 2 + 1)
  have hall_ev : ∀ᶠ n in (𝒰 : Filter ℕ),
      ((F_n n).Monic ∧ (F_n n).natDegree = d_F) ∧
      Irreducible ((F_n n).map (Polynomial.mapRingHom (algebraMap (K n) (Ω n)))) ∧
      D_n n ≠ 0 ∧ S_poly_n n ≠ 0 ∧
      coords_n n i₀ = Polynomial.C (Polynomial.X * D_n n) ∧
      (∀ i : Fin E, ∃ Q_i : Polynomial (Polynomial (K n)),
        clearEval (D_n n) (coords_n n) ((ce n).P i) = Q_i * F_n n) ∧
      A_n n * clearEval (D_n n) (coords_n n) (G₀_n n) + B_n n * F_n n = Polynomial.C (S_poly_n n) ∧
      p_big < (ce n).p :=
    hF_monic_ev.and (hF_irr_ev.and (hD_ne_ev.and (hS_ne_ev.and
      (hcoords_i₀_ev.and (hP_dvd_ev.and (hbez_ev.and (h𝒰_p_gt p_big)))))))
  obtain ⟨n, ⟨hFn_monic, hFn_deg⟩, hFn_irr, hDn_ne, hSn_ne, hcn_i₀, hPn_dvd, hbezn, hpn_big⟩ :=
    hall_ev.exists
  let q : ℕ := (ce n).p
  have hq_ge_p₀ : p₀_cb ≤ q := le_trans (le_max_left _ _) (le_of_lt hpn_big)
  have hq_ge_big : 2 * M₂ + 4 * M₁ ^ 2 + 1 ≤ q := le_trans (le_max_right _ _) (le_of_lt hpn_big)
  have hq_pos : 1 ≤ q := by omega
  -- Apply Bombieri plane-curve lower bound
  have hlower := hcb q (ce n).hp hq_ge_p₀ (K n) (ce n).hcard (F_n n)
    hFn_monic (hFn_deg ▸ hF_deg_pos) (hFn_deg ▸ le_max_left _ _) (hF_xdeg_all n) hFn_irr
  -- Apply finite-field fiber-counting upper bound
  have hupper := Dichotomy.finite_field_curve_card_bound (ce n).P (ce n).Q t_choice
    (F_n n) hFn_monic (D_n n) (S_poly_n n) hDn_ne hSn_ne (coords_n n) i₀ hcn_i₀
    hPn_dvd (A_n n) (B_n n) hbezn
  -- Combine bounds to contradict `(S_n n).card ^ 2 < q ^ 3`
  let s : ℕ := (S_n n).card
  have hs_sq : s ^ 2 < q ^ 3 := (ce n).hcard_sq
  have hD_deg_le : (D_n n).natDegree ≤ D_poly.natDegree := hD_deg_n n
  have hS_deg_le : (S_poly_n n).natDegree ≤ S_poly.natDegree :=
    Dichotomy.natDegree_liftPoly_le S_poly n
  have hcomb : q ^ 2 ≤ M₁ * s + M₂ * q := by
    have h1 : (Finset.univ.filter (fun xy : K n × K n =>
        ((F_n n).map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)).card ≤
        d_F * s + d_F * (D_poly.natDegree + S_poly.natDegree) := by
      rw [hFn_deg] at hupper
      exact le_trans hupper (Nat.add_le_add_left (Nat.mul_le_mul_left d_F
        (Nat.add_le_add hD_deg_le hS_deg_le)) _)
    have h2 : q ^ 2 ≤ D_bound.factorial * (d_F * s + d_F * (D_poly.natDegree + S_poly.natDegree)) +
        C_cb * q :=
      le_trans hlower (Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _)
    have h3 : D_bound.factorial * (d_F * (D_poly.natDegree + S_poly.natDegree)) ≤
        D_bound.factorial * (d_F * (D_poly.natDegree + S_poly.natDegree)) * q :=
      Nat.le_mul_of_pos_right _ hq_pos
    have hmul_dist : D_bound.factorial * (d_F * s + d_F * (D_poly.natDegree + S_poly.natDegree)) =
        M₁ * s + D_bound.factorial * (d_F * (D_poly.natDegree + S_poly.natDegree)) := by
      simp only [M₁, mul_add, mul_assoc]
    have hM2_mul : M₂ * q =
        D_bound.factorial * (d_F * (D_poly.natDegree + S_poly.natDegree)) * q + C_cb * q := by
      simp only [M₂, add_mul]
    linarith
  have hq2_le : q ^ 2 ≤ 2 * M₁ * s := by
    have h2M2 : 2 * M₂ * q ≤ q ^ 2 := by nlinarith
    nlinarith
  have hq4_le : q ^ 4 ≤ 4 * M₁ ^ 2 * s ^ 2 := by
    have hsq : (q ^ 2) ^ 2 ≤ (2 * M₁ * s) ^ 2 := Nat.pow_le_pow_left hq2_le 2
    nlinarith
  have hq4_lt : 4 * M₁ ^ 2 * s ^ 2 < q ^ 4 := by
    have h1 : 4 * M₁ ^ 2 * s ^ 2 ≤ 4 * M₁ ^ 2 * q ^ 3 :=
      Nat.mul_le_mul_left _ (le_of_lt hs_sq)
    have hq3_pos : 0 < q ^ 3 := by positivity
    have h2 : (4 * M₁ ^ 2 + 1) * q ^ 3 ≤ q * q ^ 3 :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 4 * M₁ ^ 2 * q ^ 3 < q ^ 4 := by
      have h4 : (4 * M₁ ^ 2 + 1) * q ^ 3 = 4 * M₁ ^ 2 * q ^ 3 + q ^ 3 := by ring
      have h5 : q * q ^ 3 = q ^ 4 := by ring
      omega
    exact lt_of_le_of_lt h1 h3
  omega

end Erdos571
