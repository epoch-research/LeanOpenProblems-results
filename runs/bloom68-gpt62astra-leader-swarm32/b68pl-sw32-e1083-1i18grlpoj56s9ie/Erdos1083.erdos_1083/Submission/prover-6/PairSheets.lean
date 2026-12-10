import Submission.DistanceEstimateImports
import Submission.SimultaneousNormalization
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Submission.ReducedUnion

/-! # Pair Sheets and its supporting estimates -/

section File_RadialFields
/-  # Direction fields and conjugate sheets of a space curve -/
namespace Erdos1083.RadialFields
open MvPolynomial
open scoped Polynomial IntermediateField IntermediateField.algebraAdjoinAdjoin
variable {k L N : Type*} [Field k] [Field L] [Field N] [Algebra k L] [Algebra k N]
variable {σ : Type*}
noncomputable def coneMap (k : Type*) [Field k] [Algebra k L] (z : σ → L) :
    MvPolynomial σ k →ₐ[k] L[X] := aeval (fun i => Polynomial.C (z i) * Polynomial.X)
def ratios (z : σ → L) (i : σ) : σ → L := fun j => z j / z i
noncomputable def atPivot (j : σ) (f : MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ m ∈ f.support, monomial m (f.coeff m) * X j ^ (f.totalDegree-m.sum fun _ e => e)
lemma atPivot_homogeneous (j : σ) (f : MvPolynomial σ k) :
    (atPivot j f).IsHomogeneous f.totalDegree := by
  apply IsHomogeneous.sum
  intro m hm
  have hh := (isHomogeneous_monomial (f.coeff m) (n := m.degree) rfl).mul
    (isHomogeneous_X_pow (R := k) j (f.totalDegree-m.sum fun _ e => e))
  have hs := le_totalDegree (p := f) hm
  change (monomial m (coeff m f) * X j ^ (f.totalDegree - m.sum (fun _ e => e))).IsHomogeneous
    (m.sum (fun _ e => e) + (f.totalDegree-m.sum (fun _ e=> e))) at hh
  rwa [Nat.add_sub_of_le hs] at hh
@[simp] lemma aeval_atPivot (j : σ) (f : MvPolynomial σ k) (z : σ → L) (hz : z j = 1) :
    aeval z (atPivot j f) = aeval z f := by
  unfold atPivot
  conv_rhs => rw [f.as_sum, map_sum]
  simp only [map_sum, map_mul, map_pow, aeval_X, hz, one_pow, mul_one]
section Scaling
variable {S : Type*} [CommRing S] [Algebra k S] [Algebra L S] [IsScalarTower k L S]
lemma aeval_scale_monomial (z : σ → L) (s : S) (m : σ →₀ ℕ) (c : k) :
    aeval (fun i => algebraMap L S (z i) * s) (monomial m c) =
    algebraMap L S (aeval z (monomial m c)) * s^(m.sum fun _ e => e) := by
  classical
  simp only [aeval_monomial, Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, ← IsScalarTower.algebraMap_apply k L S,
    mul_assoc]
lemma aeval_scale {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsHomogeneous d) (z : σ → L) (s : S) :
    aeval (fun i => algebraMap L S (z i) * s) f = algebraMap L S (aeval z f) * s^d := by
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [aeval_scale_monomial]
  rw [hf.degree_eq_sum_deg_support hm]; rfl
end Scaling
lemma coneMap_atPivot (z : σ → L) (j : σ) (hz : z j ≠ 0) (f : MvPolynomial σ k) :
    coneMap k z (atPivot j f) = Polynomial.C (aeval (ratios z j) f) *
      (Polynomial.C (z j) * Polynomial.X)^f.totalDegree := by
  unfold coneMap
  have hcoords : (fun i => Polynomial.C (z i) * Polynomial.X) =
      (fun i => algebraMap L L[X] (ratios z j i) * (Polynomial.C (z j) * Polynomial.X)) := by
    funext i; change _ = Polynomial.C (z i / z j) * (Polynomial.C (z j) * Polynomial.X)
    rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hz]
  rw [hcoords, aeval_scale (atPivot_homogeneous j f), aeval_atPivot]
  · rfl
  · simpa [ratios] using div_self hz
theorem ker_ratios_eq_of_ray_ker_eq (z : σ → L) (w : σ → N) (j : σ) (hz : z j ≠ 0) (hw : w j ≠ 0)
    (h : RingHom.ker (coneMap k z) = RingHom.ker (coneMap k w)) :
    RingHom.ker (aeval (R := k) (ratios z j)) = RingHom.ker (aeval (R := k) (ratios w j)) := by
  ext f
  have hh := (congrArg (fun I : Ideal (MvPolynomial σ k) => atPivot j f ∈ I) h).to_iff
  simp only [RingHom.mem_ker, coneMap_atPivot _ _ hz, coneMap_atPivot _ _ hw, mul_eq_zero,
    Polynomial.C_eq_zero, pow_eq_zero_iff', Polynomial.X_ne_zero, hz, hw, or_self, false_and,
    or_false] at hh
  exact hh
theorem field_map_of_equal_relations (z : σ → L) (w : σ → N)
    (h : RingHom.ker (aeval (R := k) z) = RingHom.ker (aeval (R := k) w)) :
    ∃ φ : IntermediateField.adjoin k (Set.range z) →ₐ[k] N,
      ∀ i, φ ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ = w i := by
  let A := Algebra.adjoin k (Set.range z)
  let q : MvPolynomial σ k →ₐ[k] A := (aeval z).codRestrict A fun p => by
    dsimp [A]; rw [← aeval_range]; exact ⟨p,rfl⟩
  have hq : Function.Surjective q := by
    rintro ⟨a,ha⟩
    change a ∈ Algebra.adjoin k (Set.range z) at ha
    rw [← aeval_range] at ha
    obtain ⟨p,hp⟩ := ha
    exact ⟨p,Subtype.ext hp⟩
  have hk : RingHom.ker q = RingHom.ker (aeval (R := k) w) := by
    rw [← h]; ext p; change q p = 0 ↔ aeval z p = 0
    exact Subtype.coe_inj.symm
  let g := AlgHom.liftOfSurjective q hq (aeval (R := k) w) hk.le
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨p,rfl⟩ := hq a
    have hzero : aeval w p = 0 := ((AlgHom.liftOfSurjective_apply q hq (aeval (R := k) w) hk.le p).symm.trans ha)
    change p ∈ RingHom.ker q
    rw [hk]; exact hzero
  let φ : IntermediateField.adjoin k (Set.range z) →ₐ[k] N := IsFractionRing.liftAlgHom hg
  refine ⟨φ, fun i => ?_⟩
  let a : A := q (X i)
  have hid : algebraMap A (IntermediateField.adjoin k (Set.range z)) a =
      ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ := Subtype.ext (aeval_X z i)
  rw [← hid]; change IsFractionRing.liftAlgHom hg (algebraMap A _ a) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (AlgHom.liftOfSurjective_apply q hq (aeval (R := k) w) hk.le (X i)).trans (aeval_X w i)
@[simp] lemma eval_coneMap (z : σ → L) (s : L) (F : MvPolynomial σ k) :
    (coneMap k z F).eval s = aeval (fun i => z i * s) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [coneMap, IsScalarTower.algebraMap_apply k L L[X]]
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f i h => simp only [map_mul, Polynomial.eval_mul, h, aeval_X]; simp [coneMap]
private lemma not_five_primes {R : Type*} [CommRing R] (hd : ringKrullDim R = 3)
    (I₀ I₁ I₂ I₃ I₄ : Ideal R) [I₀.IsPrime] [I₁.IsPrime] [I₂.IsPrime] [I₃.IsPrime] [I₄.IsPrime]
    (h₁ : I₀ < I₁) (h₂ : I₁ < I₂) (h₃ : I₂ < I₃) (h₄ : I₃ < I₄) : False := by
  let A : Fin 5 → PrimeSpectrum R := ![⟨I₀,inferInstance⟩,⟨I₁,inferInstance⟩,
    ⟨I₂,inferInstance⟩,⟨I₃,inferInstance⟩,⟨I₄,inferInstance⟩]
  let seq : LTSeries (PrimeSpectrum R) := ⟨4, A, fun i => by
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄⟩
  have hb := Order.LTSeries.length_le_krullDim seq
  change 4 ≤ ringKrullDim R at hb
  rw [hd] at hb
  norm_num at hb
theorem ray_kernel_eq_span [IsAlgClosed k] (z : Fin 3 → L) (j : Fin 3) (hz : z j ≠ 0)
    (hne : ¬ ∃ w : Fin 3 → k, ∀ i, ratios z j i = algebraMap k L (w i))
    (f : MvPolynomial (Fin 3) k) {h : ℕ} (hf : Irreducible f) (hfhom : f.IsHomogeneous h)
    (hzero : aeval z f = 0) : RingHom.ker (coneMap k z) = Ideal.span {f} := by
  let R := MvPolynomial (Fin 3) k
  let Q := RingHom.ker (aeval (R := k) (ratios z j))
  let J := RingHom.ker (coneMap k z)
  let I : Ideal R := Ideal.span {f}
  have hi : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime
  have hj : J.IsPrime := RingHom.ker_isPrime _
  have hq : Q.IsPrime := RingHom.ker_isPrime _
  have h₁ : (⊥ : Ideal R) < I := bot_lt_iff_ne_bot.mpr (fun hh => hf.ne_zero (Ideal.span_singleton_eq_bot.mp hh))
  have h₂ : I ≤ J := by
    apply (Ideal.span_singleton_le_iff_mem J).mpr
    change coneMap k z f = 0
    exact (aeval_scale (S := L[X]) hfhom z Polynomial.X).trans (by simp [hzero])
  have hjq : J ≤ Q := by
    intro p hp
    have hh := congrArg (Polynomial.eval (z j)⁻¹) (show coneMap k z p = 0 from hp)
    change aeval (ratios z j) p = 0
    change aeval (fun i => z i / z j) p = 0
    simpa [div_eq_mul_inv] using hh
  have h₃ : J < Q := lt_of_le_of_ne hjq fun he => by
    have hgood : (X j-1 : R) ∈ Q := by change aeval (ratios z j) _ = 0; simp [ratios, hz]
    rw [← he] at hgood
    have hh := congrArg (Polynomial.eval 0) (show coneMap k z (X j-1) = 0 from hgood)
    simp at hh
  obtain ⟨M,hM,hQM⟩ := Ideal.exists_le_maximal Q hq.ne_top
  have h₄ : Q < M := lt_of_le_of_ne hQM fun he => by
    obtain ⟨w,hw⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hM
    apply hne; refine ⟨w, fun i => ?_⟩
    have hmem : (X i-C (w i) : R) ∈ Q := by
      rw [he,hw,mem_vanishingIdeal_singleton_iff]; simp
    change aeval (ratios z j) (X i - C (w i)) = 0 at hmem
    simpa [sub_eq_zero] using hmem
  by_contra he
  have hd : ringKrullDim R = 3 := by simp [R, ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  exact not_five_primes hd ⊥ I J Q M h₁ (lt_of_le_of_ne h₂ (Ne.symm he)) h₃ h₄
theorem exists_field_map_of_cone [IsAlgClosed k] (z : Fin 3 → L) (w : Fin 3 → N) (j : Fin 3)
    (hz : z j ≠ 0) (hw : w j ≠ 0)
    (hnz : ¬ ∃ t : Fin 3 → k, ∀ i, ratios z j i = algebraMap k L (t i))
    (hnw : ¬ ∃ t : Fin 3 → k, ∀ i, ratios w j i = algebraMap k N (t i))
    {f : MvPolynomial (Fin 3) k} {h : ℕ} (hf : Irreducible f) (hfhom : f.IsHomogeneous h)
    (hzero : aeval z f = 0) (hwzero : aeval w f = 0) :
    ∃ φ : IntermediateField.adjoin k (Set.range (ratios z j)) →ₐ[k] N,
      ∀ i, φ ⟨ratios z j i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ = ratios w j i := by
  apply field_map_of_equal_relations
  apply ker_ratios_eq_of_ray_ker_eq _ _ _ hz hw
  exact (ray_kernel_eq_span z j hz hnz f hf hfhom hzero).trans
    (ray_kernel_eq_span w j hw hnw f hf hfhom hwzero).symm
lemma univariate_degree (q : σ → L[X]) (h : ∀ i, (q i).natDegree ≤ 1) (f : MvPolynomial σ k) :
    (aeval q f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm; rw [aeval_monomial]
  rw [IsScalarTower.algebraMap_apply k L L[X]]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
  change (∏ i ∈ m.support, (q i)^(m i)).natDegree ≤ _
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans _ (le_totalDegree hm)
  exact Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) (h i))
private lemma subst_aeval {E : Type*} [CommRing E] [Algebra k E] [Algebra L E]
    [IsScalarTower k L E] (t : E) (q : σ → L[X]) (f : MvPolynomial σ k) :
    Polynomial.aeval t (aeval q f) = aeval (fun i => Polynomial.aeval t (q i)) f :=
  MvPolynomial.comp_aeval_apply q ((Polynomial.aeval t).restrictScalars k) f
open scoped Matrix in
theorem projected_equation_ne_zero [Infinite k] {u : L} (hu : Transcendental k u)
    {f : MvPolynomial (Fin 3) k} (hf : f ≠ 0) {h : ℕ} (hfhom : f.IsHomogeneous h) :
    aeval (![1, Polynomial.C u, Polynomial.X] : Fin 3 → L[X]) f ≠ 0 := by
  intro he
  have hz (c : k) : aeval (![1,Polynomial.X,Polynomial.C c] : Fin 3 → k[X]) f = 0 := by
    apply (transcendental_iff_injective.mp hu)
    rw [map_zero, subst_aeval]
    have hgen := congrArg (Polynomial.aeval (algebraMap k L c)) he
    rw [subst_aeval, map_zero] at hgen
    convert! hgen using 2
    ext i; fin_cases i <;> simp
  have hab (b c : k) : eval (![1,b,c] : Fin 3→k) f = 0 := by
    have hbc := congrArg (Polynomial.aeval b) (hz c)
    rw [subst_aeval, map_zero] at hbc
    change aeval (![1,b,c] : Fin 3 → k) f = 0
    convert! hbc using 2
    ext i; fin_cases i <;> simp
  apply hf
  have hprod : (X 0 : MvPolynomial (Fin 3) k) * f = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, eval_X, map_zero]
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hid : z = fun i => algebraMap k k ((![1,z 1/z 0,z 2/z 0] : Fin 3→k) i) * z 0 := by
        funext i; fin_cases i <;> simp [hz]
      have hc := aeval_scale hfhom (![1,z 1/z 0,z 2/z 0] : Fin 3→k) (z 0)
      rw [←hid] at hc
      change aeval z f = algebraMap k k (eval ![1,z 1/z 0,z 2/z 0] f) * _ at hc
      simp [hab] at hc
      rw [show eval z f = 0 from hc, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left (X_ne_zero _)
open scoped Matrix in
theorem direction_finrank_le [Infinite k] {E : Type*} [Field E] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] (u : L) (v : E) (hu : Transcendental k u)
    {f : MvPolynomial (Fin 3) k} (hf : f ≠ 0) {h : ℕ} (hfhom : f.IsHomogeneous h)
    (hF : aeval (![1,algebraMap L E u,v] : Fin 3→E) f = 0) :
    FiniteDimensional L L⟮v⟯ ∧ Module.finrank L L⟮v⟯ ≤ h := by
  classical
  let q : Fin 3 → L[X] := ![1,Polynomial.C u,Polynomial.X]
  let g := aeval q f
  have hq : g ≠ 0 := projected_equation_ne_zero hu hf hfhom
  have hg : Polynomial.aeval v g = 0 := by
    rw [show g = aeval q f from rfl, subst_aeval]
    convert! hF using 2
    ext i; fin_cases i <;> simp [q]
  have hi : IsIntegral L v := (show IsAlgebraic L v from ⟨g,hq,hg⟩).isIntegral
  refine ⟨IntermediateField.adjoin.finiteDimensional hi,?_⟩
  rw [IntermediateField.adjoin.finrank hi]
  apply (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hg) hq).trans
  exact (univariate_degree q (by intro i; fin_cases i <;> simp [q]) f).trans (hfhom.totalDegree hf).le
noncomputable abbrev DirField (k : Type*) [Field k] [Algebra k L] (z : σ → L) (j : σ) :=
  IntermediateField.adjoin k (Set.range (ratios z j))
theorem exists_ray_sheets [IsAlgClosed N] [CharZero L] (a : σ → k) (y : σ → L) (w : σ → N)
    (j : σ) (hyj : y j-algebraMap k L (a j) ≠ 0) (hwj : w j ≠ 0)
    (z : σ → L) (hz : ∀ i, z i = y i - algebraMap k L (a i))
    (hgend : IntermediateField.adjoin k (Set.range y) = ⊤)
    (hfin : FiniteDimensional (DirField k z j) L)
    (φ : DirField k z j →ₐ[k] N)
    (hφ : ∀ i, φ ⟨ratios z j i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ = ratios w j i) :
    ∃ Y : Finset (σ → N), Y.card = Module.finrank (DirField k z j) L ∧
      ∀ v ∈ Y, RingHom.ker (aeval (R := k) v) = RingHom.ker (aeval (R := k) y) ∧
      ∃ r : N, r ≠ 0 ∧ v = (fun i => algebraMap k N (a i)) + r • w := by
  classical
  let D := DirField k z j
  let : Algebra D N := φ.toRingHom.toAlgebra
  have : IsScalarTower k D N := .of_algebraMap_eq fun x => (φ.commutes x).symm
  let s (γ : L →ₐ[D] N) : σ → N := fun i => γ (y i)
  have hsinj : Function.Injective s := by
    intro γ δ h
    apply AlgHom.ext
    intro x
    have hx : x ∈ IntermediateField.adjoin k (Set.range y) := hgend ▸ trivial
    apply IntermediateField.adjoin_induction k (p := fun z _ => γ z = δ z) _ _ _ _ _ hx
    · rintro _ ⟨i, rfl⟩; exact congrFun h i
    · intro c; exact ((γ.restrictScalars k).commutes c).trans ((δ.restrictScalars k).commutes c).symm
    · intro b c _ _ hb hc; simp [hb,hc]
    · intro b _ hb; simp [hb]
    · intro b c _ _ hb hc; simp [hb,hc]
  let : Fintype (L →ₐ[D] N) := Fintype.ofFinite _
  refine ⟨Finset.univ.image s, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hsinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Field.finSepDegree_eq_of_isAlgClosed, Field.finSepDegree_eq_finrank_of_isSeparable]
  rintro v hv
  obtain ⟨γ,_,rfl⟩ := Finset.mem_image.mp hv
  let ρ := γ.restrictScalars k
  have hzj : γ (z j) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff γ γ.injective, hz]; exact hyj
  constructor
  · ext F
    change aeval (fun i => γ (y i)) F = 0 ↔ aeval y F = 0
    rw [show aeval (fun i => γ (y i)) F = ρ (aeval y F) from (comp_aeval_apply y ρ F).symm]
    exact map_eq_zero_iff ρ ρ.injective
  · refine ⟨γ (z j)/w j, div_ne_zero hzj hwj, ?_⟩
    funext i
    have hγ := (γ.commutes (⟨ratios z j i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ : D)).trans (hφ i)
    change γ (z i/z j) = w i/w j at hγ
    rw [map_div₀, div_eq_div_iff hzj hwj] at hγ
    have hA : γ (algebraMap k L (a i)) = algebraMap k N (a i) := ρ.commutes _
    have hi := congrArg γ (hz i)
    rw [map_sub, hA] at hi
    change γ (y i) = algebraMap k N (a i) + (γ (z j) / w j) * w i
    field_simp [hwj]
    linear_combination hγ - (w j)*hi
end Erdos1083.RadialFields
end File_RadialFields

section File_ApexLines
/-  # Testing forbidden directions on rational lines -/
noncomputable section
namespace Erdos1083.PencilDegree
open Polynomial IntermediateField
variable {K : Type*} [Field K] {d : ℕ}
theorem trdeg_ratFunc (K : Type*) [Field K] : Algebra.trdeg K (RatFunc K) = 1 := by
  have hloc : Algebra.IsAlgebraic K[X] (RatFunc K) := IsLocalization.isAlgebraic (M := nonZeroDivisors _) _
  rw [← trdeg_add_eq K K[X], trdeg_eq_zero_iff.mpr hloc, add_zero, Polynomial.trdeg_of_isDomain]
def lineTuple (v : Fin d → K) : Fin d → RatFunc K :=
  fun i ↦ v i • RatFunc.X
theorem lineTuple_generates {v : Fin d → K} (hv : v ≠ 0) :
    IntermediateField.adjoin K (Set.range (lineTuple v)) = ⊤ := by
  let A := IntermediateField.adjoin K (Set.range (lineTuple v))
  suffices hX : (RatFunc.X : RatFunc K) ∈ A by
    have hle : K⟮(RatFunc.X : RatFunc K)⟯ ≤ A := adjoin_simple_le_iff.mpr hX
    rw [RatFunc.adjoin_X] at hle
    exact top_unique hle
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have hmem : v i • (RatFunc.X : RatFunc K) ∈ A :=
    IntermediateField.subset_adjoin K _ ⟨i,rfl⟩
  simpa only [inv_smul_smul₀ hi] using A.smul_mem hmem (x := (v i)⁻¹)
theorem linear_lineTuple (c v : Fin d → K) :
    ∑ i, c i • lineTuple v i = (∑ i, c i * v i) • (RatFunc.X : RatFunc K) := by
  simp only [lineTuple, smul_smul, Finset.sum_smul]
end Erdos1083.PencilDegree
namespace Erdos1083.PencilDegree
open Polynomial IntermediateField
universe u
variable (K : Type u) [Field K] {J N : Type*} (F : J → Type u) [fl : ∀ j, Field (F j)]
    [al : ∀ j, Algebra K (F j)] {d : ℕ}
def lineFamily (i : J ⊕ N) : Type u := Sum.elim F (fun _ ↦ RatFunc K) i
instance joinedField (i : J ⊕ N) : Field (lineFamily K F i) := match i with
  | .inl j => fl j
  | .inr _ => inferInstanceAs (Field (RatFunc K))
instance joinedAlgebra (i : J ⊕ N) : Algebra K (lineFamily K F i) := match i with
  | .inl j => al j
  | .inr _ => inferInstanceAs (Algebra K (RatFunc K))
def joinedTuples (x : ∀ j, Fin d → F j) (v : N → Fin d → K) (i : J ⊕ N) :
    Fin d → lineFamily K F i := match i with
  | .inl j => x j
  | .inr l => lineTuple (v l)
theorem joined_gen (x : ∀ j, Fin d → F j) (v : N → Fin d → K)
    (hx : ∀ j, adjoin K (Set.range (x j)) = ⊤) (hv : ∀ l, v l ≠ 0) :
    ∀ i, adjoin K (Set.range (joinedTuples K F x v i)) = ⊤
  | .inl j => hx j
  | .inr l => lineTuple_generates (hv l)
theorem joined_dim (h : ∀ j, Algebra.trdeg K (F j) = 1) :
    ∀ i : J ⊕ N, Algebra.trdeg K (lineFamily K F i) = 1
  | .inl j => h j
  | .inr _ => trdeg_ratFunc K
end Erdos1083.PencilDegree
end
end File_ApexLines

section File_SeparatingNormalization
/-  # Simultaneous normalization separating finite apex sets -/
noncomputable section
namespace Erdos1083.PencilDegree
open Erdos1083.NormField IntermediateField
universe u
variable {K : Type u} [Field K] [Infinite K] {J N : Type*} {F : J → Type u}
    [∀ j, Field (F j)] [∀ j, Algebra K (F j)] {d : ℕ}
theorem exists_projection_avoiding [Finite J] [Nonempty J] [Finite N]
    (x : ∀ j, Fin d → F j) (hx : ∀ j, base K (x j) = ⊤)
    (hdim : ∀ j, Algebra.trdeg K (F j) = 1)
    (v : N → Fin d → K) (hv : ∀ l, v l ≠ 0) :
    ∃ c : Fin 1 → Fin d → K,
      (∀ j, FiniteProjection c (x j)) ∧ ∀ l, ∑ i, c 0 i * v l i ≠ 0 := by
  obtain ⟨r, -, c, h⟩ := exists_simultaneous (K := K) (joinedTuples K F x v)
    (joined_gen K F x v hx hv) (fun j k ↦ (joined_dim K F hdim j).trans (joined_dim K F hdim k).symm)
  have hr := (h (.inl (Classical.arbitrary J))).basis.lift_cardinalMk_eq_trdeg
  rw [joined_dim K F hdim] at hr
  have hr1 : r = 1 := by simpa using congrArg Cardinal.toNat hr
  subst r
  refine ⟨c,fun j ↦ h (.inl j),?_⟩
  intro l hzero
  apply (h (.inr l)).basis.1.transcendental 0
  change IsAlgebraic K (∑ i, c 0 i • lineTuple (v l) i)
  rw [linear_lineTuple, hzero, zero_smul]
  exact isAlgebraic_zero
theorem exists_projection_separating [Finite J] [Nonempty J]
    (x : ∀ j, Fin d → F j) (hx : ∀ j, base K (x j) = ⊤)
    (hdim : ∀ j, Algebra.trdeg K (F j) = 1) (A : Finset (Fin d → K)) :
    ∃ c : Fin 1 → Fin d → K,
      (∀ j, FiniteProjection c (x j)) ∧ Set.InjOn (fun a : Fin d → K ↦ linParam c a 0) (↑A) := by
  classical
  let N := {q : A × A // q.1 ≠ q.2}
  let v (l : N) := l.1.1.val - l.1.2.val
  have hv (l : N) : v l ≠ 0 := sub_ne_zero.mpr (fun he ↦ l.2 (Subtype.ext he))
  obtain ⟨c,hc,hn⟩ := exists_projection_avoiding x hx hdim v hv
  refine ⟨c,hc,?_⟩
  intro a ha b hb he
  by_contra hab
  let l : N := ⟨(⟨a,ha⟩,⟨b,hb⟩),fun h ↦ hab (congrArg Subtype.val h)⟩
  apply hn l
  change (∑ i, c 0 i * (a i - b i)) = 0
  change ∑ i, c 0 i * a i = ∑ i, c 0 i * b i at he
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using he
end Erdos1083.PencilDegree
namespace Erdos1083.PencilDegree
open Erdos1083.NormField IntermediateField
universe u
variable {K : Type u} [Field K] [Infinite K] {J : Type*} {F : J → Type u}
    [∀ j, Field (F j)] [∀ j, Algebra K (F j)] {d : ℕ}
private def rowHom {E : Type*} [AddCommMonoid E] [Module K E] (x : Fin d → E) :
    (Fin d → K) →ₗ[K] E where
  toFun c := ∑ i, c i • x i
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]
omit [Infinite K] in
private theorem rowHom_single {E : Type*} [AddCommMonoid E] [Module K E] (x : Fin d → E) (i : Fin d) :
    rowHom x (Pi.single i (1:K)) = x i := by simp [rowHom, Pi.single_apply, ite_smul]
theorem exists_common_primitive_row_avoiding [Finite J] (B : ∀ j, IntermediateField K (F j))
    [∀ j, FiniteDimensional (B j) (F j)] [∀ j, Algebra.IsSeparable (B j) (F j)]
    (x : ∀ j, Fin d → F j) (hx : ∀ j, base K (x j) = ⊤)
    (W : Finset (Submodule K (Fin d → K))) (hW : ∀ m ∈ W, m ≠ ⊤) :
    ∃ t : Fin d → K, (∀ j, (B j)⟮∑ i, t i • x j i⟯ = ⊤) ∧ ∀ m ∈ W, t ∉ m := by
  classical
  let H := Σ j, {p : IntermediateField (B j) (F j) // p ≠ ⊤}
  have fF : ∀ j, Finite (IntermediateField (B j) (F j)) :=
    fun j ↦ Field.finite_intermediateField_of_exists_primitive_element _ _
      (Field.exists_primitive_element (B j) (F j))
  let cut (q : H) : Submodule K (Fin d → K) :=
    (q.2.val.restrictScalars K).toSubalgebra.toSubmodule.comap (rowHom (x q.1))
  have proper (q : H) : cut q ≠ ⊤ := by
    intro ht
    have hle : base K (x q.1) ≤ q.2.val.restrictScalars K := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      have hv : Pi.single i (1:K) ∈ cut q := ht ▸ Submodule.mem_top
      exact (rowHom_single (K := K) (x q.1) i) ▸ hv
    rw [hx] at hle
    exact q.2.property (restrictScalars_eq_top_iff.mp (top_unique hle))
  let bad : H ⊕ W → Submodule K (Fin d → K) := Sum.elim cut Subtype.val
  have hn : (⋃ q, (bad q : Set (Fin d → K))) ≠ Set.univ := by
    intro hc
    obtain ⟨q,hq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
    cases q with
    | inl l => exact proper l hq
    | inr m => exact hW m m.2 hq
  obtain ⟨t, ht⟩ := not_forall.mp (mt Set.eq_univ_of_forall hn)
  refine ⟨t, fun j ↦ ?_,fun m hm htm ↦ ht (Set.mem_iUnion.mpr ⟨.inr ⟨m,hm⟩,htm⟩)⟩
  by_contra ha
  let p := (B j)⟮∑ i, t i • x j i⟯
  apply ht
  apply Set.mem_iUnion.mpr
  exact ⟨.inl ⟨j,⟨p,ha⟩⟩,mem_adjoin_simple_self (B j) (∑ i, t i • x j i)⟩
def rowCoord {E : Type*} [Field E] [Algebra K E] (c : Fin 3 → K) (x : Fin 3 → E) : E :=
  ∑ i, c i • x i
omit [Infinite K] in
theorem base_one_eq {E : Type*} [Field E] [Algebra K E] (y : Fin 1 → E) :
    base K y = K⟮y 0⟯ := by
  apply congrArg (adjoin K)
  exact Set.range_eq_singleton (fun i ↦ congrArg y (Subsingleton.elim i 0))
theorem exists_joint_frame [CharZero K] [Finite J] [Nonempty J]
    (x : ∀ j, Fin 3 → F j) (hx : ∀ j, base K (x j) = ⊤)
    (hdim : ∀ j, Algebra.trdeg K (F j) = 1) (A : Finset (Fin 3 → K)) :
    ∃ M : Matrix (Fin 3) (Fin 3) K, IsUnit M ∧
      Set.InjOn (fun a : Fin 3 → K ↦ rowCoord (M 0) a) ↑A ∧
      ∀ j, FiniteProjection (fun _ : Fin 1 ↦ M 0) (x j) ∧
        K⟮rowCoord (M 0) (x j),rowCoord (M 1) (x j)⟯ = ⊤ := by
  classical
  obtain ⟨c,hc,hsep⟩ := exists_projection_separating x hx hdim A
  let B (j : J) := base K (linParam c (x j))
  have hfin : ∀ j, FiniteDimensional (B j) (F j) := fun j ↦ (hc j).finite
  have hchar : ∀ j, CharZero (B j) := fun j ↦ charZero_of_injective_algebraMap
    ((algebraMap K (B j)).injective)
  have hsepar : ∀ j, Algebra.IsSeparable (B j) (F j) := fun j ↦ inferInstance
  have hn : c 0 ≠ 0 := by
    intro h0
    let j := Classical.arbitrary J
    apply (hc j).basis.1.transcendental 0
    change IsAlgebraic K (∑ i, c 0 i • x j i)
    simpa [h0] using (isAlgebraic_zero (R := K) (A := F j))
  let V : Submodule K (Fin 3 → K) := K ∙ (c 0)
  have hV : V ≠ ⊤ := by
    have hr : Module.finrank K V = 1 := finrank_span_singleton hn
    intro htop
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
    omega
  obtain ⟨t,ht,hout⟩ := exists_common_primitive_row_avoiding B x hx {V} (by simpa using hV)
  have htc (r : K) : r • c 0 ≠ t := fun he ↦ hout V (Finset.mem_singleton_self V)
      (Submodule.mem_span_singleton.mpr ⟨r,he⟩)
  have hpair : LinearIndependent K ![t,c 0] := linearIndependent_fin2.mpr ⟨hn,htc⟩
  obtain ⟨u,hu⟩ := exists_linearIndependent_cons_of_lt_finrank hpair (by simp)
  let M : Matrix (Fin 3) (Fin 3) K := (Fin.cons u ![t,c 0] : Fin 3 → Fin 3 → K) ∘ Fin.rev
  have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp (hu.comp Fin.rev Fin.rev_injective)
  have hc0 : (fun _ : Fin 1 ↦ M 0) = c := funext (fun i ↦ congrArg c (Subsingleton.elim 0 i))
  refine ⟨M,hM,hsep,fun j ↦ ⟨hc0 ▸ hc j,?_⟩⟩
  change K⟮linParam c (x j) 0, ∑ i,t i • x j i⟯ = ⊤
  rw [← adjoin_simple_adjoin_simple, restrictScalars_eq_top_iff,
    ← base_one_eq (linParam c (x j))]
  exact ht j
end Erdos1083.PencilDegree
end
end File_SeparatingNormalization

section File_PencilBirelation
/-  # Birelations for two generators of a function field -/
namespace Erdos1083.PencilDegree
open Polynomial IntermediateField
open scoped Polynomial.Bivariate nonZeroDivisors
noncomputable section
variable {R : Type*} [CommSemiring R]
private theorem coeff_coeff_swap (H : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap H).coeff j).coeff i = (H.coeff i).coeff j := by
  induction H using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : n = i <;> by_cases hj : m = j <;> simp [coeff_monomial, hi, hj]
theorem natDegree_coeff_le_natDegree_swap (H : R[X][Y]) (i : ℕ) :
    (H.coeff i).natDegree ≤ (Bivariate.swap H).natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
@[instance_reducible, local instance] private def genAlgebra (f : E) : Algebra K[X] K⟮f⟯ :=
  (aeval (R := K) (AdjoinSimple.gen K f)).toRingHom.toAlgebra
open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem isFractionRing_gen {f : E} (hf : Transcendental K f) :
    IsFractionRing K[X] K⟮f⟯ := by
  refine IsFractionRing.of_ringEquiv_left
    (Polynomial.algEquivOfTranscendental K f hf).toRingEquiv ?_
  intro p
  apply Subtype.ext
  change (aeval (AdjoinSimple.gen K f) p : E) = (Polynomial.algEquivOfTranscendental K f hf p : E)
  simp
private theorem aeval_map_gen (f g : E) (P : K[X][Y]) :
    aeval g (P.map (algebraMap K[X] K⟮f⟯)) = P.aevalAeval f g := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
  | monomial i p =>
    rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial,
      map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    exact congrArg (· * g ^ i) (AdjoinSimple.coe_aeval_gen_apply K f p)
private theorem irreducible_factor_vanishing {f g : E} {P : K[X][Y]} (h0 : P ≠ 0)
    (hv : P.aevalAeval f g = 0) : ∃ H : K[X][Y], Irreducible H ∧ H.aevalAeval f g = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (h0 rfl).elim
  | unit u hu => exact ((hu.map (aevalAeval f g)).ne_zero hv).elim
  | mul p i hp hi ih =>
    rcases mul_eq_zero.mp ((map_mul (aevalAeval f g) i p).symm.trans hv) with h | h
    · exact ⟨i, hi, h⟩
    · exact ih hp h
private theorem irreducible_relation {f g : E} (hf : Transcendental K f)
    (hgi : IsIntegral K⟮f⟯ g) : ∃ H : K[X][Y], Irreducible H ∧ H.aevalAeval f g = 0 := by
  let := isFractionRing_gen hf
  let p := minpoly K⟮f⟯ g
  let q := IsLocalization.integerNormalization K[X]⁰ p
  apply irreducible_factor_vanishing (P := q)
  · exact fun h => minpoly.ne_zero hgi (IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  · rw [← aeval_map_gen, aeval_def, eval₂_map]
    exact IsLocalization.integerNormalization_eval₂_eq_zero K[X]⁰ (algebraMap K⟮f⟯ E) p
      (minpoly.aeval _ _)
private theorem natDegree_relation {f g : E} (hf : Transcendental K f)
    (hgi : IsIntegral K⟮f⟯ g) {H : K[X][Y]} (hi : Irreducible H) (hv : H.aevalAeval f g = 0) :
    H.natDegree = Module.finrank K⟮f⟯ K⟮f⟯⟮g⟯ := by
  let := isFractionRing_gen hf
  have hdeg : H.natDegree ≠ 0 := by
    intro h
    have hc := eq_C_of_natDegree_eq_zero h
    have he := (congrArg (aevalAeval f g) hc).symm.trans hv
    rw [aevalAeval_C] at he
    exact hi.ne_zero (hc.trans (by rw [transcendental_iff.mp hf _ he, C_0]))
  let Q := H.map (algebraMap K[X] K⟮f⟯)
  have hiQ : Irreducible Q :=
    (hi.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map.mp hi
  have hQ : aeval g Q = 0 := (aeval_map_gen f g H).trans hv
  calc
    H.natDegree = Q.natDegree :=
      (natDegree_map_eq_of_injective (IsFractionRing.injective _ _) H).symm
    _ = (minpoly K⟮f⟯ g).natDegree := by
      rw [← minpoly.eq_of_irreducible hiQ hQ,
        natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hiQ.ne_zero))]
    _ = _ := (adjoin.finrank hgi).symm
theorem exists_irreducible_birelation {f g : E} [FiniteDimensional K⟮f⟯ E]
    [FiniteDimensional K⟮g⟯ E] (hf : Transcendental K f) (hg : Transcendental K g) :
    ∃ H : K[X][Y], Irreducible H ∧ H.aevalAeval f g = 0 ∧
      H.natDegree = Module.finrank K⟮f⟯ K⟮f⟯⟮g⟯ ∧
      (Bivariate.swap H).natDegree = Module.finrank K⟮g⟯ K⟮g⟯⟮f⟯ := by
  have hgi : IsIntegral K⟮f⟯ g := Algebra.IsIntegral.isIntegral g
  obtain ⟨H, hi, hv⟩ := irreducible_relation hf hgi
  exact ⟨H, hi, hv, natDegree_relation hf hgi hi hv,
    natDegree_relation hg (Algebra.IsIntegral.isIntegral f) (hi.map Bivariate.swap)
      ((Bivariate.aevalAeval_swap g f H).trans hv)⟩
theorem exists_birelation {f g : E} [FiniteDimensional K⟮f⟯ E]
    [FiniteDimensional K⟮g⟯ E] (hf : Transcendental K f) (hg : Transcendental K g) :
    ∃ H : K[X][Y], H ≠ 0 ∧ H.aevalAeval f g = 0 ∧
      H.natDegree ≤ Module.finrank K⟮f⟯ K⟮f⟯⟮g⟯ ∧
      ∀ i : ℕ, (H.coeff i).natDegree ≤ Module.finrank K⟮g⟯ K⟮g⟯⟮f⟯ := by
  obtain ⟨H, hi, hv, hY, hX⟩ := exists_irreducible_birelation hf hg
  exact ⟨H, hi.ne_zero, hv, hY.le, fun i => (natDegree_coeff_le_natDegree_swap H i).trans hX.le⟩
end
end Erdos1083.PencilDegree
end File_PencilBirelation

section File_PencilSlice
/-  # Specialization along two pencils on a curve -/
noncomputable section
namespace Erdos1083.PencilDegree
open Polynomial IntermediateField
open scoped Polynomial.Bivariate
variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L]
def lineSlice (m : K) (α : L) (H : K[X][Y]) : L[X] :=
  H.eval₂ (mapRingHom (algebraMap K L))
    (C (algebraMap K L m) + C α * (X-C (algebraMap K L m)))
private theorem evalSliceScalar (m r : K) (α : L) (H : K[X][Y]) :
    (lineSlice m α H).eval (algebraMap K L r) =
    aeval (algebraMap K L m + α * (algebraMap K L r - algebraMap K L m))
       (H.map (evalRingHom r)) := by
  unfold lineSlice
  change evalRingHom _ (eval₂ _ _ _) = _
  rw [hom_eval₂, aeval_def, eval₂_map]
  have hcoeff : (evalRingHom (algebraMap K L r)).comp (mapRingHom (algebraMap K L)) =
      (algebraMap K L).comp (evalRingHom r) := by ext <;> simp
  rw [hcoeff]
  simp
theorem lineSlice_ne_zero [Infinite K] (m : K) {α : L} (hα : Transcendental K α)
    {H : K[X][Y]} (hH : H ≠ 0) : lineSlice m α H ≠ 0 := by
  intro h
  apply hH
  have hr (r : K) (hr : r ≠ m) : H.map (evalRingHom r) = 0 := by
    have hc : Transcendental K
        (algebraMap K L m + α * (algebraMap K L r - algebraMap K L m)) := by
      intro ha
      apply hα
      have ha' := (ha.sub (isAlgebraic_algebraMap (A := L) m)).mul
        (isAlgebraic_algebraMap (A := L) (r-m)⁻¹)
      rw [add_sub_cancel_left, ← map_sub, map_inv₀, mul_inv_cancel_right₀] at ha'
      · exact ha'
      · exact (_root_.map_ne_zero (algebraMap K L)).mpr (sub_ne_zero.mpr hr)
    apply (transcendental_iff.mp hc)
    rw [← evalSliceScalar, h, eval_zero]
  ext1 i
  rw [coeff_zero]
  apply eq_zero_of_infinite_isRoot
  apply ((Set.finite_singleton m).infinite_compl).mono
  intro r hne
  have hi := congrArg (fun Q : K[X] ↦ Q.coeff i) (hr r hne)
  change (H.coeff i).eval r = 0
  simpa only [coeff_map, coeff_zero, coe_evalRingHom] using hi
theorem lineSlice_natDegree_le (m : K) (α : L) {H : K[X][Y]} {A B : ℕ}
    (hA : ∀ i, (H.coeff i).natDegree ≤ A) (hB : H.natDegree ≤ B) :
    (lineSlice m α H).natDegree ≤ A+B := by
  have hl : (C (algebraMap K L m) + C α * (X - C (algebraMap K L m))).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans (natDegree_X_sub_C_le _))
  rw [lineSlice, eval₂_eq_sum, sum_def]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  apply add_le_add (natDegree_map_le.trans (hA i))
  exact natDegree_pow_le.trans <| (Nat.mul_le_mul_left i hl).trans <|
    by rw [Nat.mul_one]; exact (le_natDegree_of_mem_supp _ hi).trans hB
variable [Algebra K E] [Algebra L E] [IsScalarTower K L E]
theorem aeval_lineSlice (m : K) (α : L) (H : K[X][Y]) (f : E) :
    aeval f (lineSlice m α H) = H.aevalAeval f
      (algebraMap K E m + algebraMap L E α * (f - algebraMap K E m)) := by
  have hcoeff : ((aeval (R := L) f).toRingHom.comp (mapRingHom (algebraMap K L)))
      = (aeval (R := K) f).toRingHom := by ext <;> simp [IsScalarTower.algebraMap_apply K L E]
  let w := algebraMap K E m + algebraMap L E α * (f - algebraMap K E m)
  have hv : eval₂RingHom (aeval (R := K) f).toRingHom w = (aevalAeval f w).toRingHom := by
    ext <;> simp
  unfold lineSlice
  change (aeval f).toRingHom _ = _
  rw [hom_eval₂, hcoeff]
  change eval₂ _ ((aeval f) _) _ = _
  simp only [map_add, map_mul, map_sub, aeval_X, aeval_C]
  rw [← IsScalarTower.algebraMap_apply K L E]
  exact DFunLike.congr_fun hv H
theorem degree_le_of_line [Infinite K] (m : K) {α : L} (hα : Transcendental K α)
    {f g : E} [FiniteDimensional K⟮f⟯ E] [FiniteDimensional K⟮g⟯ E]
    (hf : Transcendental K f) (hg : Transcendental K g) (hgen : L⟮f⟯ = ⊤)
    (hline : g = algebraMap K E m + algebraMap L E α * (f - algebraMap K E m)) :
    Module.finrank L E ≤ Module.finrank K⟮f⟯ E + Module.finrank K⟮g⟯ E := by
  obtain ⟨H, hne, hvan, hY, hX⟩ := exists_birelation hf hg
  let Q := lineSlice m α H
  have hQ : Q ≠ 0 := lineSlice_ne_zero m hα hne
  have hv : aeval f Q = 0 := (aeval_lineSlice m α H f).trans (hline ▸ hvan)
  have hi : IsIntegral L f := (show IsAlgebraic L f from ⟨Q,hQ,hv⟩).isIntegral
  have h₁ : Module.finrank K⟮f⟯ K⟮f⟯⟮g⟯ ≤ Module.finrank K⟮f⟯ E := by
    rw [← finrank_top' (F := K⟮f⟯) (E := E)]
    exact finrank_le_of_le_right le_top
  have h₂ : Module.finrank K⟮g⟯ K⟮g⟯⟮f⟯ ≤ Module.finrank K⟮g⟯ E := by
    rw [← finrank_top' (F := K⟮g⟯) (E := E)]
    exact finrank_le_of_le_right le_top
  calc Module.finrank L E = Module.finrank L L⟮f⟯ := by rw [hgen, finrank_top']
       _ = (minpoly L f).natDegree := adjoin.finrank hi
       _ ≤ Q.natDegree := natDegree_le_of_dvd (minpoly.dvd _ _ hv) hQ
       _ ≤ _ := (lineSlice_natDegree_le m α hX hY).trans (by omega)
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
private theorem ne_const {s : E} (hs : Transcendental K s) (a : K) :
    s ≠ algebraMap K E a := fun h ↦ hs (h ▸ isAlgebraic_algebraMap _)
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
private theorem transcendental_of_finite_pencil {s f : E} (hs : Transcendental K s)
    [FiniteDimensional K⟮f⟯ E] : Transcendental K f := by
  intro hf
  let : FiniteDimensional K K⟮f⟯ := adjoin.finiteDimensional hf.isIntegral
  let : FiniteDimensional K E := Module.Finite.trans K⟮f⟯ E
  exact hs (Algebra.IsAlgebraic.isAlgebraic s)
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
theorem transcendental_secantSlope {s : E} (hs : Transcendental K s)
    {a b : K} (hab : a ≠ b) :
    Transcendental K ((s-algebraMap K E a)/(s-algebraMap K E b)) := by
  let α := (s-algebraMap K E a)/(s-algebraMap K E b)
  intro h
  change IsAlgebraic K α at h
  have hd := sub_ne_zero.mpr (ne_const hs b)
  have hp : α * (s-algebraMap K E b) = s-algebraMap K E a := div_mul_cancel₀ _ hd
  have hn : α - 1 ≠ 0 := by
    intro hn
    rw [sub_eq_zero.mp hn, one_mul] at hp
    exact hab ((algebraMap K E).injective (sub_right_inj.mp hp.symm))
  have hv : algebraMap K E b + algebraMap K E (b-a) * (α-1)⁻¹ = s := by
    rw [map_sub, ← div_eq_mul_inv, add_comm, ← eq_sub_iff_add_eq, div_eq_iff hn]
    linear_combination -hp
  apply hs
  rw [← hv]
  exact (isAlgebraic_algebraMap b).add ((isAlgebraic_algebraMap (b-a)).mul
    ((h.sub isAlgebraic_one).inv))
def pencilCoord (s t : E) (a b : K) := (t-algebraMap K E b)/(s-algebraMap K E a)
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
theorem pencilCoord_generates {s t : E} (hs : Transcendental K s) (a b : K)
    (hgen : K⟮s,t⟯ = ⊤) : K⟮s⟯⟮pencilCoord s t a b⟯ = ⊤ := by
  let f := pencilCoord s t a b
  let A := K⟮s⟯⟮f⟯.restrictScalars K
  have he : f * (s - algebraMap K E a) = t - algebraMap K E b :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_const hs _))
  have hsA : s ∈ A := K⟮s⟯⟮f⟯.algebraMap_mem ⟨s,mem_adjoin_simple_self K s⟩
  have hfA : f ∈ A := mem_adjoin_simple_self K⟮s⟯ f
  have htA : t ∈ A := (eq_sub_iff_add_eq.mp he) ▸
    A.add_mem (A.mul_mem hfA (A.sub_mem hsA (A.algebraMap_mem _))) (A.algebraMap_mem _)
  apply restrictScalars_injective K
  rw [restrictScalars_top]
  apply top_unique
  rw [← hgen, adjoin_le_iff]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hsA, htA⟩
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
theorem two_pencil_degree [Infinite K] {s t : E} (hs : Transcendental K s)
    {a c : K} (hac : a ≠ c) (b d : K) (hgen : K⟮s,t⟯ = ⊤)
    [FiniteDimensional K⟮pencilCoord s t a b⟯ E]
    [FiniteDimensional K⟮pencilCoord s t c d⟯ E] :
    Module.finrank K⟮s⟯ E ≤ Module.finrank K⟮pencilCoord s t a b⟯ E +
      Module.finrank K⟮pencilCoord s t c d⟯ E := by
  let m := (d-b)/(c-a)
  let S : K⟮s⟯ := ⟨s,mem_adjoin_simple_self K s⟩
  have hS : Transcendental K S :=
    (transcendental_algebraMap_iff ((algebraMap K⟮s⟯ E).injective)).mp hs
  let α := (S-algebraMap K K⟮s⟯ a)/(S-algebraMap K K⟮s⟯ c)
  refine degree_le_of_line m (α := α) (transcendental_secantSlope hS hac)
      (transcendental_of_finite_pencil hs) (transcendental_of_finite_pencil hs)
      (pencilCoord_generates hs a b hgen) ?_
  change pencilCoord s t c d = algebraMap K E m +
    (s-algebraMap K E a)/(s-algebraMap K E c)*(pencilCoord s t a b - algebraMap K E m)
  have had := sub_ne_zero.mpr (ne_const hs a)
  have hcd := sub_ne_zero.mpr (ne_const hs c)
  have hac' : algebraMap K E c - algebraMap K E a ≠ 0 := by
    rw [← map_sub]; exact (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hac.symm)
  simp only [pencilCoord, m, map_div₀, map_sub]
  field_simp [had, hcd, hac']
  ring
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
theorem pencilCoord_transcendental [IsAlgClosed K] {s t : E} (hs : Transcendental K s)
    (a b : K) (hgen : K⟮s,t⟯ = ⊤) (h₂ : 1 < Module.finrank K⟮s⟯ E) :
    Transcendental K (pencilCoord s t a b) := by
  let f := pencilCoord s t a b
  intro hf
  have halg : Algebra.IsAlgebraic K K⟮f⟯ := isAlgebraic_adjoin_simple hf.isIntegral
  have hbot := eq_bot_of_isAlgClosed_of_isAlgebraic K⟮f⟯
  obtain ⟨r, hr⟩ := mem_bot.mp (adjoin_simple_eq_bot_iff.mp hbot)
  have hf' : f ∈ (⊥ : IntermediateField K⟮s⟯ E) := by
    exact mem_bot.mpr ⟨algebraMap K K⟮s⟯ r, hr⟩
  have hc := adjoin_simple_eq_bot_iff.mpr hf'
  have ht : K⟮s⟯⟮f⟯ = ⊤ := pencilCoord_generates hs a b hgen
  exact (Nat.ne_of_gt h₂) (bot_eq_top_iff_finrank_eq_one.mp (hc.symm.trans ht))
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
theorem finiteDimensional_of_curve [Algebra.EssFiniteType K E]
    (hcurve : Algebra.trdeg K E ≤ 1) {f : E} (hf : Transcendental K f) :
    FiniteDimensional K⟮f⟯ E := by
  let x := fun _ : {e : E // e = f} ↦ f
  have ind : AlgebraicIndependent K x := algebraicIndependent_unique_type_iff.mpr hf
  have hb := ind.isTranscendenceBasis_of_trdeg_le
    (hcurve.trans_lt Cardinal.one_lt_aleph0) (by simpa using hcurve)
  have hx : Set.range x = {f} := Set.range_const
  have hA := hb.isAlgebraic_field
  rw [hx] at hA
  have hft : Algebra.EssFiniteType K⟮f⟯ E := Algebra.EssFiniteType.of_comp K K⟮f⟯ E
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
theorem degree_factor (f u : E) : Module.finrank K⟮f⟯ E =
    Module.finrank K⟮f⟯ K⟮f⟯⟮u⟯ * Module.finrank K⟮f,u⟯ E := by
  rw [← adjoin_simple_adjoin_simple K f u]
  exact (Module.finrank_mul_finrank K⟮f⟯ K⟮f⟯⟮u⟯ E).symm
omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
theorem two_pencil_sheets [Infinite K] {s t : E} (hs : Transcendental K s)
    {a c : K} (hac : a ≠ c) (b d : K) (hgen : K⟮s,t⟯ = ⊤)
    (u v : E) {h : ℕ} {f g : E}
    (hf : f = pencilCoord s t a b) (hg : g = pencilCoord s t c d)
    [FiniteDimensional K⟮f⟯ E] [FiniteDimensional K⟮g⟯ E]
    (hfu : Module.finrank K⟮f⟯ K⟮f⟯⟮u⟯ ≤ h) (hgv : Module.finrank K⟮g⟯ K⟮g⟯⟮v⟯ ≤ h) :
    Module.finrank K⟮s⟯ E ≤ h * (Module.finrank K⟮f,u⟯ E + Module.finrank K⟮g,v⟯ E) := by
  subst f g
  have he := two_pencil_degree hs hac b d hgen
  rw [degree_factor (K := K) (pencilCoord s t a b) u,
      degree_factor (K := K) (pencilCoord s t c d) v] at he
  rw [Nat.mul_add]
  exact he.trans (add_le_add (Nat.mul_le_mul_right _ hfu) (Nat.mul_le_mul_right _ hgv))
end Erdos1083.PencilDegree
end
end File_PencilSlice

section File_ConeCoordinate
/-  # Coordinate changes for affine apexes of homogeneous cones -/
namespace Erdos1083.ConeCoordinate
open Matrix MvPolynomial
variable {ι K E : Type*} [Fintype ι] [DecidableEq ι] [Field K]
noncomputable def pull (M : Matrix ι ι K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  bind₁ M.toMvPolynomial
omit [DecidableEq ι] in
lemma pull_comp (A B : Matrix ι ι K) : (pull B).comp (pull A) = pull (A*B) := by
  unfold pull; simp_rw [bind₁_comp_bind₁, ← Matrix.toMvPolynomial_mul]
lemma pull_one : pull (1 : Matrix ι ι K) = AlgHom.id K _ := by simp [pull]
noncomputable def reframe (M : Matrix ι ι K) (hM : IsUnit M.det) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (pull M⁻¹) (pull M) (by rw [pull_comp, M.mul_nonsing_inv hM, pull_one])
    (by rw [pull_comp, M.nonsing_inv_mul hM, pull_one])
lemma reframe_homogeneous (M : Matrix ι ι K) (hM : IsUnit M.det)
    {F : MvPolynomial ι K} {h : ℕ} (hF : F.IsHomogeneous h) :
    (reframe M hM F).IsHomogeneous h := by
  change (aeval M⁻¹.toMvPolynomial F).IsHomogeneous h
  simpa only [one_mul] using hF.aeval M⁻¹.toMvPolynomial M⁻¹.toMvPolynomial_isHomogeneous
lemma reframe_ne_zero (M : Matrix ι ι K) (hM : IsUnit M.det)
    {F : MvPolynomial ι K} (hF : F ≠ 0) : reframe M hM F ≠ 0 := by
  exact ((reframe M hM).map_ne_zero_iff).mpr hF
variable [CommRing E] [Algebra K E]
noncomputable def coords (M : Matrix ι ι K) (x : ι → E) : ι → E :=
  M.map (algebraMap K E) *ᵥ x
omit [DecidableEq ι] in
lemma coords_apply (M : Matrix ι ι K) (x : ι → E) (i : ι) :
    coords M x i = ∑ j, M i j • x j := by
  simp [coords, Matrix.mulVec, dotProduct, Algebra.smul_def]
omit [DecidableEq ι] in
lemma eval_pull (M : Matrix ι ι K) (x : ι → E) (F : MvPolynomial ι K) :
    aeval x (pull M F) = aeval (coords M x) F := by
  rw [pull, aeval_bind₁]
  congr 2
  funext i
  change eval₂ (algebraMap K E) x _ = _
  rw [eval₂_eq_eval_map, ← M.toMvPolynomial_map, Matrix.toMvPolynomial_eval_eq_apply]
  rfl
omit [DecidableEq ι] in
lemma coords_comp (A B : Matrix ι ι K) (x : ι → E) :
    coords A (coords B x) = coords (A*B) x := by
  simp only [coords, Matrix.mulVec_mulVec, Matrix.map_mul]
lemma coords_one (x : ι → E) : coords (1 : Matrix ι ι K) x = x := by
  simp only [coords, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
lemma eval_reframe (M : Matrix ι ι K) (hM : IsUnit M.det) (x : ι → E)
    (F : MvPolynomial ι K) : aeval (coords M x) (reframe M hM F) = aeval x F := by
  change aeval (coords M x) (pull M⁻¹ F) = _
  rw [eval_pull, coords_comp, M.nonsing_inv_mul hM, coords_one]
omit [DecidableEq ι] in
lemma coords_apex (M : Matrix ι ι K) (x : ι → E) (a : ι → K) :
    coords M (fun j => x j - algebraMap K E (a j)) =
      fun i => coords M x i - algebraMap K E ((M *ᵥ a) i) := by
  change M.map _ *ᵥ (x - (algebraMap K E) ∘ a) = _
  funext i
  rw [Matrix.mulVec_sub, RingHom.map_mulVec]
  rfl
theorem eval_reframe_apex (M : Matrix ι ι K) (hM : IsUnit M.det)
    (x : ι → E) (a : ι → K) (F : MvPolynomial ι K) :
    aeval (fun i => coords M x i - algebraMap K E ((M *ᵥ a) i)) (reframe M hM F) =
      aeval (fun j => x j - algebraMap K E (a j)) F := by
  rw [← coords_apex, eval_reframe]
end Erdos1083.ConeCoordinate
end File_ConeCoordinate

section File_ConeDirection
/-  # Equivariance of the function field of directions -/
namespace Erdos1083.ConeCoordinate
open Matrix IntermediateField
variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]
noncomputable abbrev ratioField (K : Type*) [Field K] [Algebra K E]
    (z : ι → E) (p : ι) : IntermediateField K E :=
  IntermediateField.adjoin K (Set.range fun i => z i / z p)
variable [Fintype ι]
lemma coords_div_mem (M : Matrix ι ι K) (z : ι → E) (p i : ι) :
    coords M z i / z p ∈ ratioField K z p := by
  have hi (j : ι) : z j / z p ∈ ratioField K z p :=
    subset_adjoin K _ (Set.mem_range_self j)
  have he : coords M z i / z p = ∑ j, M i j • (z j / z p) := by
    simp only [coords_apply, Algebra.smul_def, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [he]
  exact sum_mem (fun j _ => IntermediateField.smul_mem _ (hi j))
lemma ratioField_coords_le (M : Matrix ι ι K) {z : ι → E} {p : ι} (q : ι) (hp : z p ≠ 0) :
    ratioField K (coords M z) q ≤ ratioField K z p := by
  apply adjoin_le_iff.mpr
  rintro x ⟨i,rfl⟩
  change coords M z i / coords M z q ∈ ratioField K z p
  rw [← div_div_div_cancel_right₀ hp (coords M z i) (coords M z q)]
  exact div_mem (coords_div_mem M z p i) (coords_div_mem M z p q)
variable [DecidableEq ι]
theorem ratioField_coords (M : Matrix ι ι K) (hM : IsUnit M.det)
    {z : ι → E} {p q : ι} (hp : z p ≠ 0) (hq : coords M z q ≠ 0) :
    ratioField K z p = ratioField K (coords M z) q := by
  apply le_antisymm _ (ratioField_coords_le M q hp)
  have ht := ratioField_coords_le M⁻¹ p hq
  rwa [coords_comp, M.nonsing_inv_mul hM, coords_one] at ht
theorem ratioField_apex (M : Matrix ι ι K) (hM : IsUnit M.det)
    (x : ι → E) (a : ι → K) {p q : ι} (hp : x p - algebraMap K E (a p) ≠ 0)
    (hq : coords M x q - algebraMap K E ((M *ᵥ a) q) ≠ 0) :
    ratioField K (fun i => x i - algebraMap K E (a i)) p =
      ratioField K (fun i => coords M x i - algebraMap K E ((M *ᵥ a) i)) q := by
  rw [← coords_apex]
  exact ratioField_coords M hM hp (by simpa only [coords_apex] using hq)
end Erdos1083.ConeCoordinate
end File_ConeDirection

section File_PairSheets
/-  # Original-coordinate pairwise bound for cone sheets over a curve -/
noncomputable section
namespace Erdos1083.PencilDegree
open MvPolynomial IntermediateField RadialFields ConeCoordinate NormField Matrix
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
def displaced (x : Fin 3 → E) (a : Fin 3 → k) : Fin 3 → E :=
  fun i ↦ x i - algebraMap k E (a i)
abbrev origSheets (x : Fin 3 → E) (a : Fin 3 → k) : ℕ :=
  Module.finrank (DirField k (displaced x a) 0) E
private theorem chart_field (z : Fin 3 → E) (hz : z 0 ≠ 0) :
    DirField k z 0 = k⟮z 1 / z 0, z 2 / z 0⟯ := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have h (i : Fin 3) (hi : i = 1 ∨ i = 2) : ratios z 0 i ∈ k⟮z 1 / z 0, z 2 / z 0⟯ :=
      subset_adjoin _ _ (by rcases hi with rfl|rfl <;> simp [ratios])
    fin_cases i
    · simp [ratios, hz]
    · exact h _ (.inl rfl)
    · exact h _ (.inr rfl)
  · apply adjoin_le_iff.mpr
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨subset_adjoin _ _ ⟨1,rfl⟩,subset_adjoin _ _ ⟨2,rfl⟩⟩
private theorem chart_bound [Infinite k] (z : Fin 3 → E) (hz : z 0 ≠ 0)
    (ht : Transcendental k (z 1 / z 0)) {Q : MvPolynomial (Fin 3) k} {d : ℕ}
    (hQ : Q ≠ 0) (hh : Q.IsHomogeneous d) (hev : aeval z Q = 0) :
    Module.finrank k⟮z 1/z 0⟯ k⟮z 1/z 0⟯⟮z 2/z 0⟯ ≤ d := by
  let u : k⟮z 1/z 0⟯ := ⟨z 1/z 0,mem_adjoin_simple_self k _⟩
  have hu : Transcendental k u := (transcendental_algebraMap_iff
    ((algebraMap k⟮z 1/z 0⟯ E).injective)).mp ht
  refine (direction_finrank_le u (z 2/z 0) hu hQ hh ?_).2
  have hz' : (![1,(u:E), z 2/z 0] : Fin 3 → E) = fun i ↦ algebraMap E E (z i) * (z 0)⁻¹ := by
    funext i; fin_cases i <;> simp [u, div_eq_mul_inv, hz]
  change aeval (![1,(u:E), z 2/z 0] : Fin 3 → E) Q = 0
  rw [hz', aeval_scale hh, hev, map_zero, zero_mul]
private theorem ess_of_generators (x : Fin 3 → E) (hx : base k x = ⊤) : Algebra.EssFiniteType k E := by
  classical
  apply fg_top_iff.mp
  exact ⟨Finset.univ.image x,by simpa using hx⟩
private theorem orig_pivot [IsAlgClosed k] (M : Matrix (Fin 3) (Fin 3) k) (hM : IsUnit M.det)
    (z : Fin 3 → E) (hw : coords M z 0 ≠ 0)
    (ht : Transcendental k (coords M z 1 / coords M z 0))
    {Q : MvPolynomial (Fin 3) k} (hirr : Irreducible Q) {d : ℕ}
    (hh : Q.IsHomogeneous d) (hbig : 1 < d) (hev : aeval z Q = 0) : z 0 ≠ 0 := by
  classical
  have hz : z ≠ 0 := by rintro rfl; exact hw (by simp [coords])
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have hnc : ¬∃ r : Fin 3 → k, ∀ i, ratios z j i = algebraMap k E (r i) := by
    rintro ⟨r,hr⟩
    have hle : DirField k z j ≤ ⊥ := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩; exact mem_bot.mpr ⟨r i,(hr i).symm⟩
    have htField : coords M z 1 / coords M z 0 ∈ ratioField k (coords M z) 0 :=
      subset_adjoin _ _ ⟨1,rfl⟩
    rw [← ratioField_coords M hM hj hw] at htField
    obtain ⟨c,hc⟩ := mem_bot.mp (hle htField)
    exact ht (hc ▸ isAlgebraic_algebraMap c)
  intro h0
  have hcut : X (0 : Fin 3) ∈ RingHom.ker (coneMap k z) := by
    simp [coneMap, RingHom.mem_ker, h0]
  rw [ray_kernel_eq_span z j hj hnc Q hirr hh hev, Ideal.mem_span_singleton] at hcut
  have hle := totalDegree_le_of_dvd_of_isDomain hcut (X_ne_zero (R := k) (0 : Fin 3))
  rw [hh.totalDegree hirr.ne_zero, totalDegree_X] at hle
  omega
theorem pair_sheet_finrank [Infinite k] [IsAlgClosed k]
    (x : Fin 3 → E) (hx : base k x = ⊤) (hdim : Algebra.trdeg k E = 1)
    (A : Finset (Fin 3 → k)) (M : Matrix (Fin 3) (Fin 3) k) (hM : IsUnit M)
    (hsep : Set.InjOn (fun a : Fin 3 → k ↦ rowCoord (M 0) a) ↑A)
    (hs : Transcendental k (rowCoord (M 0) x))
    (hgen : k⟮rowCoord (M 0) x, rowCoord (M 1) x⟯ = ⊤)
    (h₂ : 1 < Module.finrank k⟮rowCoord (M 0) x⟯ E) {h : ℕ}
    (hq : ∀ a ∈ A, ∃ (Q : MvPolynomial (Fin 3) k) (d : ℕ),
      Irreducible Q ∧ Q.IsHomogeneous d ∧ 1 < d ∧ d ≤ h ∧ aeval (displaced x a) Q = 0) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Module.finrank k⟮rowCoord (M 0) x⟯ E ≤
      h * (origSheets x a + origSheets x b) := by
  classical
  intro a ha b hb hab
  let m := fun i (c : Fin 3 → k) ↦ (M *ᵥ c) i
  let s := coords M x 0
  let t := coords M x 1
  have hsr : s = rowCoord (M 0) x := coords_apply M x 0
  have htr : t = rowCoord (M 1) x := coords_apply M x 1
  have hS : Transcendental k s := by rw [hsr]; exact hs
  have hst : k⟮s,t⟯ = ⊤ := by rw [hsr,htr]; exact hgen
  have h₂' : 1 < Module.finrank k⟮s⟯ E := by rw [hsr]; exact h₂
  have hdet := M.isUnit_iff_isUnit_det.mp hM
  let w (c : Fin 3 → k) := displaced (coords M x) (M *ᵥ c)
  let f c := w c 1 / w c 0
  let v c := w c 2 / w c 0
  have hw (c) : w c 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    change s ≠ algebraMap k E (m 0 c)
    intro he
    exact hS (he ▸ isAlgebraic_algebraMap (m 0 c))
  have ht (c) : Transcendental k (f c) := pencilCoord_transcendental hS (m 0 c) (m 1 c) hst h₂'
  have eT := ess_of_generators x hx
  have hFin (c) : FiniteDimensional k⟮f c⟯ E := finiteDimensional_of_curve hdim.le (ht c)
  have hBound (c) (hc : c ∈ A) : Module.finrank k⟮f c⟯ k⟮f c⟯⟮v c⟯ ≤ h := by
    obtain ⟨Q,d,hirr,hhom,-,hle,hvan⟩ := hq c hc
    have he : aeval (w c) (reframe M hdet Q) = 0 := (eval_reframe_apex M hdet x c Q).trans hvan
    exact (chart_bound (w c) (hw c) (ht c) (reframe_ne_zero M hdet hirr.ne_zero)
      (reframe_homogeneous M hdet hhom) he).trans hle
  have hpiv (c) (hc : c ∈ A) : displaced x c 0 ≠ 0 := by
    obtain ⟨Q,d,hirr,hhom,hbig,-,hvan⟩ := hq c hc
    have he : coords M (displaced x c) = w c := coords_apex M x c
    apply orig_pivot M hdet (displaced x c) (he ▸ hw c) ?_ hirr hhom hbig hvan
    rw [he]; exact ht c
  have hField (c) (hc : c ∈ A) : DirField k (displaced x c) 0 = k⟮f c,v c⟯ :=
    (ratioField_apex M hdet x c (hpiv c hc) (hw c)).trans (chart_field (w c) (hw c))
  have hne : m 0 a ≠ m 0 b := fun he ↦ hab (hsep ha hb he)
  have H := two_pencil_sheets hS hne (m 1 a) (m 1 b) hst (v a) (v b)
    (f := f a) (g := f b) rfl rfl (hBound a ha) (hBound b hb)
  rw [← hField a ha, ← hField b hb] at H
  rw [hsr] at H
  exact H
private theorem dim_one_functionField {σ : Type*} (I : Ideal (MvPolynomial σ k))
    [I.IsPrime] (hd : Affine.dim k I = 1) : Algebra.trdeg k (funcField k I) = 1 := by
  let R := MvPolynomial σ k ⧸ I
  let L := funcField k I
  let : FaithfulSMul k R := (faithfulSMul_iff_algebraMap_injective k R).mpr (algebraMap k R).injective
  let : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr (IsFractionRing.injective R L)
  have ht := trdeg_add_eq k R (A := L)
  rw [trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic L (nonZeroDivisors R)), add_zero] at ht
  exact ht.symm.trans (Cardinal.toNat_eq_one.mp hd)
theorem pair_sheet_degree [CharZero k] [IsAlgClosed k]
    (I : Ideal (MvPolynomial (Fin 3) k)) [I.IsPrime] (hd : Affine.dim k I = 1)
    (hbig : 1 < Affine.degree I) (A : Finset (Fin 3 → k)) {h : ℕ}
    (hq : ∀ a ∈ A, ∃ (Q : MvPolynomial (Fin 3) k) (d : ℕ), Irreducible Q ∧
      Q.IsHomogeneous d ∧ 1 < d ∧ d ≤ h ∧ aeval (displaced (fracCoord k I) a) Q = 0) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Affine.degree I ≤
      h * (origSheets (fracCoord k I) a + origSheets (fracCoord k I) b) := by
  let x := fracCoord k I
  have hx := fracCoord_gen k I
  have hdim := dim_one_functionField I hd
  obtain ⟨M, hM, hsep, h⟩ := exists_joint_frame (F := fun _ : Unit ↦ funcField k I)
    (fun _ ↦ x) (fun _ ↦ hx) (fun _ ↦ hdim) A
  obtain ⟨hp,hgen⟩ := h ()
  have hs : Transcendental k (rowCoord (M 0) x) := hp.basis.1.transcendental 0
  have he := hp.degree_eq I
  rw [base_one_eq] at he
  rw [he] at hbig ⊢
  exact pair_sheet_finrank x hx hdim A M hM hsep hs hgen hbig hq
private lemma eval_center_eq (x : Fin 3 → E) (a : Fin 3 → k) (Q : MvPolynomial (Fin 3) k) :
    aeval x (aeval (fun i => X i - C (a i)) Q) = aeval (displaced x a) Q := by
  change ((aeval (R := k) x).comp (aeval (fun i => X i - C (a i)))) Q = _
  rw [comp_aeval]
  simp only [map_sub, aeval_X, aeval_C]
  rfl
theorem pair_sheet_degree_of_mem [CharZero k] [IsAlgClosed k]
    (I : Ideal (MvPolynomial (Fin 3) k)) [I.IsPrime] (hd : Affine.dim k I = 1)
    (hbig : 1 < Affine.degree I) (A : Finset (Fin 3 → k)) {h : ℕ}
    (cones : ∀ a ∈ A, ∃ Q : MvPolynomial (Fin 3) k, Irreducible Q ∧
      Q.IsHomogeneous Q.totalDegree ∧ 1 < Q.totalDegree ∧ Q.totalDegree ≤ h ∧
      aeval (fun j => X j - C (a j)) Q ∈ I) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Affine.degree I ≤
      h * (origSheets (fracCoord k I) a + origSheets (fracCoord k I) b) := by
  refine pair_sheet_degree I hd hbig A (h := h) ?_
  intro a ha
  obtain ⟨Q,hirr,hh,hn,hle,hm⟩ := cones a ha
  refine ⟨Q,Q.totalDegree,hirr,hh,hn,hle,?_⟩
  exact (eval_center_eq (fracCoord k I) a Q).symm.trans ((fracCoord_eval_eq_zero k I _).mpr hm)
end Erdos1083.PencilDegree
end
end File_PairSheets

