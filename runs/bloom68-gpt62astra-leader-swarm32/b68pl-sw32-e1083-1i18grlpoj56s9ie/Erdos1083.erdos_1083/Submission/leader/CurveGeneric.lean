import Submission.PrimeBaseChange
import Submission.CurveZeros
import Submission.CoordinateDerivations
import Submission.StationarySecant

/-! # The scalar extension of a generically presented affine curve

Take the fraction field after extending the coefficient ideal, *not* a compositum
of the two fields in a chosen ambient algebraically closed field. This preserves
linear independence, the degree bound, and the correct specialization property.
-/

noncomputable section
namespace Erdos1083.CurveGeneric
open MvPolynomial Module StationarySecant

variable (k K : Type*) {E : Type*} [Field k] [Field K] [Field E] [Algebra k E] [Algebra k K]

/-- Ideal of the curve before scalar extension. -/
abbrev baseIdeal (y : V E) : Ideal (P k) := RingHom.ker (aeval (R := k) y)

/-- Extended ideal of the same abstract curve over `K`. -/
def extendedIdeal (y : V E) : Ideal (P K) := (baseIdeal k y).map (BaseChange.newCoeffs K)

instance extendedIdeal_isPrime [IsAlgClosed k] (y : V E) : (extendedIdeal k K y).IsPrime := by
  let : (baseIdeal k y).IsPrime := RingHom.ker_isPrime _
  exact BaseChange.extension_prime (E := K) (baseIdeal k y)

abbrev CoordRing (y : V E) := P K ⧸ extendedIdeal k K y
abbrev FuncField (y : V E) := FractionRing (CoordRing k K y)

/-- Generic affine coordinates in the new fraction field. -/
def generic (y : V E) : V (FuncField k K y) := fun i =>
  algebraMap (CoordRing k K y) _ (Ideal.Quotient.mk (extendedIdeal k K y) (X i))

theorem aeval_generic (y : V E) (p : P K) :
    aeval (generic k K y) p = algebraMap (CoordRing k K y) _ (Ideal.Quotient.mk _ p) := by
  let φ := (IsScalarTower.toAlgHom K (CoordRing k K y) (FuncField k K y)).comp
    (Ideal.Quotient.mkₐ K (extendedIdeal k K y))
  have h : aeval (generic k K y) = φ := by ext i; rw [aeval_X]; rfl
  exact DFunLike.congr_fun h p

@[simp] theorem generic_ker (y : V E) :
    RingHom.ker (aeval (R := K) (generic k K y)) = extendedIdeal k K y := by
  ext p
  rw [RingHom.mem_ker, aeval_generic, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

/-- Preservation of independence for arbitrary finite tuples of polynomials. -/
theorem independent_evals {ι : Type*} [Fintype ι] (y : V E) (q : ι → P k)
    (h : LinearIndependent k (fun i => aeval y (q i))) :
    LinearIndependent K (fun i => aeval (R := K) (generic k K y) (BaseChange.newCoeffs K (q i))) := by
  let φ := Ideal.Quotient.liftₐ (baseIdeal k y) (aeval y) (fun _ h => h)
  have hq : LinearIndependent k (fun i => Ideal.Quotient.mkₐ k (baseIdeal k y) (q i)) :=
    LinearIndependent.of_comp φ.toLinearMap h
  have hK := BaseChange.independent_on_extension (E := K) q hq
  let ψ := IsScalarTower.toAlgHom K (CoordRing k K y) (FuncField k K y)
  simp_rw [aeval_generic]
  exact hK.map' ψ.toLinearMap (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective (CoordRing k K y) (FuncField k K y)))

/-- A base-field polynomial vanishes at the new generic point precisely if
it already vanished at the old one. -/
theorem base_vanish_iff (y : V E) (f : P k) :
    aeval (generic k K y) f = 0 ↔ aeval y f = 0 := by
  rw [← aeval_map_algebraMap K]
  constructor
  · contrapose!
    intro hn
    have h := independent_evals k K y (fun _ : Unit => f)
      (linearIndependent_unique_iff.mpr hn)
    exact h.ne_zero ()
  · intro h
    change BaseChange.newCoeffs K f ∈ RingHom.ker (aeval (R := K) (generic k K y))
    rw [generic_ker]; exact Ideal.mem_map_of_mem _ h

/-- The usual no-line condition supplies the moving coordinate used by `curve_kit`. -/
theorem moving_of_noLine (a : V k) (y : V E)
    (h : ∀ n : V k, ∀ t : E, y - liftV E a ≠ t • liftV E n) :
    ∃ i, ∀ c : k, algebraMap k E c ≠ y i := by
  by_contra! hh
  choose v hv using hh
  apply h (v-a) 1
  ext i
  simp [liftV,hv]

/-- The new generic coordinates generate the entire new fraction field. -/
theorem adjoin_generic_eq_top [IsAlgClosed k] (y : V E) :
    IntermediateField.adjoin K (Set.range (generic k K y)) = ⊤ := by
  let F := IntermediateField.adjoin K (Set.range (generic k K y))
  have hr (r : CoordRing k K y) : algebraMap (CoordRing k K y) (FuncField k K y) r ∈ F := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← aeval_generic]
    have hle : Algebra.adjoin K (Set.range (generic k K y)) ≤ F.toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin _ _)
    apply hle; rw [← aeval_range]; exact ⟨p, rfl⟩
  apply top_unique
  intro z _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (CoordRing k K y) z
  exact F.div_mem (hr a) (hr b)

variable [IsAlgClosed k]

/-- Strict independence of translated generic coordinates after base change. -/
theorem independent_translates (y : V E) (a : V k)
    (h : LinearIndependent k (y - liftV E a)) :
    LinearIndependent K (generic k K y - liftV (FuncField k K y) (liftV K a)) := by
  let q : Fin 3 → P k := fun i => X i - C (a i)
  have hq : LinearIndependent k (fun i => aeval y (q i)) := by simpa [q, liftV, Pi.sub_def] using h
  have he := independent_evals k K y q hq
  simpa [BaseChange.newCoeffs, q, liftV, Pi.sub_def] using he

omit [IsAlgClosed k] in
/-- Specializations over `K` are detected by the original ideal over `k`. -/
theorem specializes (y : V E) (z : V K) (hz : baseIdeal k y ≤ RingHom.ker (aeval (R := k) z))
    (G : P K) (hG : aeval (generic k K y) G = 0) : eval z G = 0 := by
  have hsub : extendedIdeal k K y ≤ RingHom.ker (eval z) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change eval z (MvPolynomial.map (algebraMap k K) p) = 0
    rw [← eval₂_eq_eval_map]; exact hz hp
  apply hsub
  rw [← generic_ker]; exact hG

omit [IsAlgClosed k] in
/-- Exact invariance of each filtered Hilbert value for the generic model. -/
theorem generic_finrank (y : V E) (n : ℕ) :
    finrank K ((restrictTotalDegree (Fin 3) K n).map (aeval (R := K) (generic k K y)).toLinearMap) =
      finrank k (BaseChange.filt (baseIdeal k y) n) := by
  rw [← BezoutCut.hilb_ker_eq, generic_ker]
  exact BaseChange.finrank_filt_extension (E := K) _ _

theorem root_bound (y : V E) {e : ℕ}
    (hcurve : ∀ n, finrank k (BaseChange.filt (baseIdeal k y) n) ≤ e * (n+1)) :
    RootBound (K := K) (generic k K y) e := by
  intro F W hF hz
  exact BezoutCut.card_curve_zeros (aeval (R := K) (generic k K y)) W (fun w hw => (hz w hw).1)
    (fun n => (generic_finrank k K y n).trans_le (hcurve n)) F hF (fun w hw => (hz w hw).2)

section Growth

variable {σ ι : Type*} [Finite σ]

/-- In a polynomial quotient with only linear filtered growth, an
algebraically independent family has at most one member. -/
theorem subsingleton_of_hilbert_upper (J : Ideal (MvPolynomial σ K)) {e : ℕ}
    (hcurve : ∀ n, finrank K (BaseChange.filt J n) ≤ e * (n+1))
    {b : ι → MvPolynomial σ K ⧸ J} (hb : AlgebraicIndependent K b) : Subsingleton ι := by
  classical
  constructor
  intro i j
  by_contra hij
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (b i)
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (b j)
  let d := p.totalDegree + q.totalDegree
  let n := e * (d+1) + 1
  let m (r : Fin n × Fin n) := Finsupp.single i (r.1:ℕ) + Finsupp.single j (r.2:ℕ)
  have hmi : Function.Injective m := by
    intro r s h
    exact Prod.ext (Fin.ext (by simpa [m,hij] using DFunLike.congr_fun h i))
      (Fin.ext (by simpa [m,Ne.symm hij] using DFunLike.congr_fun h j))
  have hmon := ((basisMonomials ι K).linearIndependent.comp m hmi).map'
    (aeval (R := K) b).toLinearMap (LinearMap.ker_eq_bot.mpr hb)
  have he (r : Fin n × Fin n) : (basisMonomials ι K) (m r) = (X i)^(r.1:ℕ) * (X j)^(r.2:ℕ) := by
    rw [coe_basisMonomials, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  let v (r : Fin n × Fin n) := b i ^ (r.1:ℕ) * b j ^ (r.2:ℕ)
  have hli : LinearIndependent K v := by
    simpa only [Function.comp_def, he, AlgHom.toLinearMap_apply, map_mul, map_pow, aeval_X] using hmon
  let B := BaseChange.filt J (n*d)
  have hmem (r : Fin n × Fin n) : v r ∈ B := by
    refine ⟨p^(r.1:ℕ) * q^(r.2:ℕ), (mem_restrictTotalDegree ..).2 ?_, ?_⟩
    · calc
        _ ≤ _ := totalDegree_mul ..
        _ ≤ _ := Nat.add_le_add (totalDegree_pow ..) (totalDegree_pow ..)
        _ ≤ n*p.totalDegree + n*q.totalDegree := Nat.add_le_add (Nat.mul_le_mul_right _ r.1.isLt.le)
          (Nat.mul_le_mul_right _ r.2.isLt.le)
        _ = _ := (Nat.mul_add ..).symm
    · change Ideal.Quotient.mk J _ = _
      simp only [map_mul, map_pow, hp, hq, v]
  let w (r : Fin n × Fin n) : B := ⟨v r,hmem r⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp B.subtype hli
  have hle := hw.fintype_card_le_finrank.trans (hcurve (n*d))
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hlt : e * (n*d+1) < n*n := calc
    _ ≤ e * (n*d+n) := Nat.mul_le_mul_left e (by omega)
    _ = n * (e*(d+1)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by dsimp [n]; omega) hn
  exact hlt.not_ge hle

end Growth

variable [IsAlgClosed K]
open scoped Matrix

/-- A moving affine coordinate stays transcendental after scalar extension. -/
theorem generic_transcendental (y : V E) (i : Fin 3) (hmoving : ∀ c : k, algebraMap k E c ≠ y i) :
    Transcendental K (generic k K y i) := by
  let p : Fin 2 → P k := ![X i, 1]
  have h : LinearIndependent k (fun j => aeval y (p j)) := by
    apply linearIndependent_fin2.mpr
    simpa [p, Algebra.smul_def] using And.intro (one_ne_zero : (1:E) ≠ 0) hmoving
  have hn := (linearIndependent_fin2.mp (independent_evals k K y p h)).2
  intro halg
  have hm : generic k K y i ∈ algebraicClosure K (FuncField k K y) := mem_algebraicClosure_iff.mpr halg
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K (FuncField k K y)),
    IntermediateField.mem_bot] at hm
  obtain ⟨c,hc⟩ := hm
  apply hn c
  simpa [p, BaseChange.newCoeffs, Algebra.smul_def] using hc

/-- Every moving coordinate is itself a singleton transcendence basis of the
extended function field. The upper bound alone excludes an independent pair;
the given moving coordinate excludes transcendence degree zero. -/
theorem generic_coordinate_basis (y : V E) {e : ℕ}
    (hcurve : ∀ n, finrank k (BaseChange.filt (baseIdeal k y) n) ≤ e * (n+1))
    (i : Fin 3) (hmoving : ∀ c : k, algebraMap k E c ≠ y i) :
    IsTranscendenceBasis K (fun _ : Unit => generic k K y i) := by
  let Q := CoordRing k K y
  let L := FuncField k K y
  let t : Q := Ideal.Quotient.mk (extendedIdeal k K y) (X i)
  have ht : Transcendental K t := fun h => generic_transcendental k K y i hmoving
    (IsAlgebraic.algHom (IsScalarTower.toAlgHom K Q L) h)
  have hbt : IsTranscendenceBasis K (fun _ : Unit => t) := by
    refine ⟨(algebraicIndependent_singleton_iff ()).2 ht,?_⟩
    intro s hs hin
    have : Subsingleton s := subsingleton_of_hilbert_upper K (extendedIdeal k K y)
      (fun n => (BaseChange.finrank_filt_extension (E := K) (baseIdeal k y) n).trans_le (hcurve n)) hs
    apply hin.antisymm
    intro z hz
    refine ⟨(), congrArg Subtype.val (Subsingleton.elim (⟨t,hin ⟨(),rfl⟩⟩ : s) ⟨z,hz⟩)⟩
  have : Algebra.IsAlgebraic Q L := (IsFractionRing.isAlgebraic_iff' Q Q L).mp inferInstance
  exact hbt.algebraMap_comp (A := L)


/-- A coordinate derivation corresponding to a singleton basis has exactly the
base field as its constants. -/
theorem singleton_constants [CharZero K] {F : Type*} [Field F] [Algebra K F] {t : F}
    (hb : IsTranscendenceBasis K (fun _ : Unit => t)) (z : F) :
    CoordinateDerivations.coordDer hb () z = 0 ↔ ∃ c : K, algebraMap K F c = z :=
  ⟨fun hz => (CoordinateDerivations.constants_iff hb z).mp (fun () => hz),
   fun hz => (CoordinateDerivations.constants_iff hb z).mpr hz ()⟩

/-- Canonical scalar-extended curve data. The ambient field is `FuncField k K y`
and its tuple is `generic k K y`; all field, algebra and tower structures are
ordinary instances, not existentially chosen fields or maps. -/
structure Kit (y : V E) (e : ℕ) where
  ker_eq : RingHom.ker (aeval (R := K) (generic k K y)) = extendedIdeal k K y
  root : RootBound (K := K) (generic k K y) e
  pivot : Fin 3
  basis : IsTranscendenceBasis K (fun _ : Unit => generic k K y pivot)
  trdeg_eq_one : Algebra.trdeg K (FuncField k K y) = 1
  D : Derivation K (FuncField k K y) (FuncField k K y)
  D_pivot : D (generic k K y pivot) = 1
  constants : ∀ z, D z = 0 ↔ ∃ c : K, algebraMap K (FuncField k K y) c = z
  independent : ∀ a : V k, LinearIndependent k (y - liftV E a) →
    LinearIndependent K (generic k K y - liftV (FuncField k K y) (liftV K a))
  base_vanish : ∀ f : P k, aeval (generic k K y) f = 0 ↔ aeval y f = 0
  specializes : ∀ z : V K, baseIdeal k y ≤ RingHom.ker (aeval (R := k) z) →
    ∀ G : P K, aeval (generic k K y) G = 0 → eval z G = 0
  generates : IntermediateField.adjoin K (Set.range (generic k K y)) = ⊤

/-- A linear Hilbert upper bound and one moving coordinate suffice for the
field, root-count, differential, independence, and specialization kit. There
is no assumption about generation of the original ambient extension `E`, and
no prior dimension or transcendence-degree hypothesis. -/
noncomputable def curve_kit [CharZero k] (y : V E) {e : ℕ}
    (hcurve : ∀ n, finrank k (BaseChange.filt (baseIdeal k y) n) ≤ e * (n+1))
    (hmoving : ∃ i, ∀ c : k, algebraMap k E c ≠ y i) : Kit k K y e := by
  let i := hmoving.choose
  have hb := generic_coordinate_basis k K y hcurve i hmoving.choose_spec
  have : CharZero K := Algebra.charZero_of_charZero k K
  exact {
    ker_eq := generic_ker k K y
    root := root_bound k K y hcurve
    pivot := i
    basis := hb
    trdeg_eq_one := by simpa using hb.lift_cardinalMk_eq_trdeg.symm
    D := CoordinateDerivations.coordDer hb ()
    D_pivot := by simpa using CoordinateDerivations.coordDer_apply_coord hb () ()
    constants := singleton_constants K hb
    independent := independent_translates k K y
    base_vanish := base_vanish_iff k K y
    specializes := specializes k K y
    generates := adjoin_generic_eq_top k K y }

end Erdos1083.CurveGeneric
