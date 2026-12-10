import Submission.RadialFields
import Submission.CurveGeneric

/-! # Secant packing for pencils of common cones

This ties the degree and field part of the cone argument to the differential
part. In particular there is no smoothness or plane-position test to perform
on the finite branches.
-/

namespace Erdos1083.CurveCones
open MvPolynomial Matrix StationarySecant RadialFields
open scoped Matrix Polynomial

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

noncomputable def lin (n : V k) : P k := ∑ i, C (n i) * X i

lemma linHom (n : V k) : (lin n).IsHomogeneous 1 :=
  by apply IsHomogeneous.sum; exact fun _ _ => isHomogeneous_C_mul_X _ _

@[simp] lemma aeval_lin (n : V k) (z : V E) : aeval z (lin n) = liftV E n ⬝ᵥ z := by
  simp [lin,dotProduct,liftV]

@[simp] lemma lin_is_zero (n : V k) : lin n = 0 ↔ n = 0 := by
  constructor
  · intro h
    ext i
    have hz := congrArg (aeval (Pi.single i (1:k) : V k)) h
    simpa [liftV,dotProduct,Pi.single_apply] using hz
  · rintro rfl; simp [lin]

/-- Positive-dimensional radial projection onto a nonplane cone forbids
smaller-degree homogeneous relations, in particular any plane through the
apex containing the entire generic curve. -/
theorem no_smaller_relation [IsAlgClosed k] (z : V E) (j : Fin 3) (hz : z j ≠ 0)
    (hne : ¬ ∃ w : V k, ∀ i, ratios z j i = algebraMap k E (w i))
    (f : P k) {h : ℕ} (hf : Irreducible f) (hfhom : f.IsHomogeneous h) (hfz : aeval z f = 0)
    (g : P k) {r : ℕ} (hghom : g.IsHomogeneous r) (hr : r<h) (hgz : aeval z g = 0) : g = 0 := by
  have hk := ray_kernel_eq_span z j hz hne f hf hfhom hfz
  have hmem : g ∈ RingHom.ker (coneMap k z) :=
    (aeval_scale (S := E[X]) hghom z Polynomial.X).trans (by simp [hgz])
  rw [hk, Ideal.mem_span_singleton] at hmem
  by_contra hg
  have hh := totalDegree_le_of_dvd_of_isDomain hmem hg
  rw [hfhom.totalDegree hf.ne_zero, hghom.totalDegree hg] at hh
  omega

/-- The three translated coordinates are independent over the original
coefficient field; ordinary scalar extension of the coordinate ideal will
preserve this finite independence when the second curve is base-changed. -/
theorem independent_translates [IsAlgClosed k] (z : V E) (j : Fin 3) (hz : z j ≠ 0)
    (hne : ¬ ∃ w : V k, ∀ i, ratios z j i = algebraMap k E (w i))
    (f : P k) {h : ℕ} (hf : Irreducible f) (hfhom : f.IsHomogeneous h) (hfz : aeval z f = 0)
    (hh : 1 < h) : LinearIndependent k z := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hg : aeval z (lin c) = 0 := by simpa [liftV,dotProduct,Algebra.smul_def] using hc
  exact congrFun (lin_is_zero c |>.mp (no_smaller_relation z j hz hne f hf hfhom hfz _ (linHom c) hh hg)) i

/-- Any scalar-independent triple cannot lie in a plane through the apex;
this works over scalar extensions, not just for constant normal vectors. -/
theorem no_plane_of_independent (z : V E) (hz : LinearIndependent k z) (n : V k) (hn : n ≠ 0) :
    liftV E n ⬝ᵥ z ≠ 0 := by
  intro h; apply hn
  have h' := (Fintype.linearIndependent_iff.mp hz) n (by simpa [liftV,dotProduct,Algebra.smul_def] using h)
  exact funext h'

/-- If any nontrivial sheet is on the `x`-ray, a plane through `x` containing
the generic point would contain the apex. Thus there is no coplanarity
exception to check in the nontrivial part of the budget. -/
theorem noPlane_of_sheet (a x z u : V k) (y : V E)
    (h : LinearIndependent k (y-liftV E a)) (hzx : z ≠ x) (r : k) (hr : z=a+r • (x-a))
    (hsp : ∀ f : P k, aeval y f=0 → eval z f=0) : NoPlane x u y := by
  intro n hn _ hy
  have haf : aeval y (centered x (lin n)) = 0 := by simpa using hy
  have hzf := hsp _ haf
  change aeval z (centered x (lin n)) = 0 at hzf
  have hz : n ⬝ᵥ (z-x) = 0 := by
    rw [aeval_centered, aeval_lin] at hzf; exact hzf
  have hr' : r-1 ≠ 0 := by
    intro hh; have he : r=1 := sub_eq_zero.mp hh
    exact hzx (by rw [hr, he, one_smul]; abel)
  have hdir : n ⬝ᵥ (x-a) = 0 := by
    have he : z-x=(r-1) • (x-a) := by rw [hr]; module
    rw [he,dotProduct_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left hr'
  apply no_plane_of_independent _ h n hn
  have hs : y-liftV E a=(y-liftV E x)+liftV E (x-a) := by
    ext i; change y i-algebraMap k E (a i) = (y i-algebraMap k E (x i))+algebraMap k E (x i-a i); rw [map_sub]; ring
  rw [hs, dotProduct_add, hy, liftV_dot, hdir, map_zero, zero_add]


section

variable {K L : Type*} [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

/-- No affine line over the ground field contains this curve generic point. -/
def Nonlinear (x : V E) : Prop := ∀ (a n : V k) (r : E), x-liftV E a ≠ r • liftV E n

lemma no_const_ratios (a : V k) (x : V E) (j : Fin 3) (hx : Nonlinear (k:=k) x)
    (hj : (x-liftV E a) j ≠ 0) :
    ¬ ∃ n : V k, ∀ i, ratios (x-liftV E a) j i = algebraMap k E (n i) := by
  rintro ⟨n,hn⟩
  apply hx a n ((x-liftV E a) j)
  ext i
  change (x-liftV E a) i = (x-liftV E a) j * algebraMap k E (n i)
  rw [← hn]; change _ = _ * (_ / _); field_simp

/-- Being off all ground-field lines makes the directions of two different
apices disjoint at the generic point. -/
lemma distinct_directions (x : V E) (hx : Nonlinear (k:=k) x) (a b : V k) (hne : a ≠ b) :
    (x-liftV E a) ⨯₃ (x-liftV E b) ≠ 0 := by
  intro hc
  have id : x-liftV E b=(x-liftV E a)+liftV E (a-b) := by ext i; simp [liftV]
  rw [id, map_add, cross_self, zero_add] at hc

  have hu : liftV E (a-b) ≠ 0 := fun he => hne (sub_eq_zero.mp ((liftV_eq_zero _).mp he))
  have hn := (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hu).mpr (fun r hr => hx a _ r hr.symm)))
  exact hn (by rw [← cross_anticomm, hc, neg_zero])

/-- Homogeneous cone containing *both* generic points after centering at an apex. -/
structure Cone (a : V k) (x : V K) (y : V E) (h : ℕ) where
  f : P k
  d : ℕ
  nonplane : 1 < d
  bound : d ≤ h
  irred : Irreducible f
  hom : f.IsHomogeneous d
  first : aeval (x-liftV K a) f = 0
  second : aeval (y-liftV E a) f = 0

/-- A common irreducible nonplane cone and a nonlinear generic imply that
*every* coordinate can serve as pivot; no generic chart choice is necessary. -/
lemma cone_independent [IsAlgClosed k] (x : V E) (hx : Nonlinear (k:=k) x) (a : V k)
    {f : P k} {d : ℕ} (hf : Irreducible f) (hh : f.IsHomogeneous d) (hn : 1<d)
    (he : aeval (x-liftV E a) f = 0) : LinearIndependent k (x-liftV E a) := by
  have hne : x-liftV E a ≠ 0 := by simpa using hx a 0 0
  obtain ⟨j,hj⟩ : ∃ j, (x-liftV E a) j ≠ 0 := by simpa [funext_iff] using hne
  exact independent_translates _ j hj (no_const_ratios a x j hx hj) _ hf hh he hn

lemma lift_tower (a : V k) : liftV L (liftV K a) = liftV L a := by
  ext i; simp [liftV, ← IsScalarTower.algebraMap_apply k K L]

lemma tangent_normal (D : Derivation K L L) (y : V L) (f : P k) (hf : aeval y f=0) :
    grad f y ⬝ᵥ (fun i => D (y i)) = 0 := by
  change (∑ i, aeval y (pderiv i f) * D (y i)) = 0
  exact (derive_aeval (D.restrictScalars k) f y).symm.trans (by rw [hf, map_zero])


lemma transcendental_of_not_const [IsAlgClosed k] {t : E}
    (ht : ∀ c : k, algebraMap k E c ≠ t) : Transcendental k t := by
  intro h
  have hm := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k E),
    IntermediateField.mem_bot] at hm
  obtain ⟨c,hc⟩ := hm; exact ht c hc

lemma basis_of_transcendental (hdim : Algebra.trdeg k E = 1) {t : E} (h : Transcendental k t) :
    IsTranscendenceBasis k (fun _ : Unit => t) := by
  apply ((algebraicIndependent_singleton_iff ()).mpr h).isTranscendenceBasis_of_lift_trdeg_le_of_finite
  simp [hdim]

/-- A nonlinear curve is finite over the ray direction field at a nonconstant pivot. -/
lemma finite_over_ratios [IsAlgClosed k] (y : V E) (hy : Nonlinear (k:=k) y) (a : V k)
    (j : Fin 3) (hj : (y-liftV E a) j ≠ 0) (hdim : Algebra.trdeg k E=1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤) :
    FiniteDimensional (DirField k (y-liftV E a) j) E := by
  classical
  let q := ratios (y-liftV E a) j
  let B := DirField k (y-liftV E a) j
  obtain ⟨i,hi⟩ : ∃ i, ∀ c : k, algebraMap k E c ≠ q i := by
    by_contra! he; choose v hv using he
    exact no_const_ratios a y j hy hj ⟨v,fun l => (hv l).symm⟩
  have hb := basis_of_transcendental hdim (transcendental_of_not_const hi)
  let C' := IntermediateField.adjoin k (Set.range (fun _ : Unit => q i))
  have hin : C' ≤ B := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨_,rfl⟩; exact IntermediateField.subset_adjoin k _ ⟨i,rfl⟩)
  have halg : Algebra.IsAlgebraic C' E := hb.isAlgebraic_field
  let : Algebra C' B := (IntermediateField.inclusion hin).toRingHom.toAlgebra
  let : IsScalarTower C' B E := IsScalarTower.of_algebraMap_eq' rfl
  let S := Set.range y
  have : FiniteDimensional B (IntermediateField.adjoin B S) := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨l,rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R:=C') (y l)).isIntegral).tower_top
  have ht : IntermediateField.adjoin B S = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    simp [IntermediateField.restrictScalars_adjoin_eq_sup, S, hgen]
  have : FiniteDimensional B (⊤ : IntermediateField B E) := ht ▸ this
  exact FiniteDimensional.of_surjective IntermediateField.topEquiv.toLinearMap IntermediateField.topEquiv.surjective

/-- Intrinsic differential in the first curve field (or its algebraic closure). -/
lemma derivation_of_dimension [IsAlgClosed k] [CharZero k]
    (x : V K) (hx : Nonlinear (k:=k) x) (hdim : Algebra.trdeg k K=1) :
    ∃ D : Derivation k K K, ∀ z, D z=0 → ∃ c:k, algebraMap k K c=z := by
  obtain ⟨i,hi⟩ := CurveGeneric.moving_of_noLine k 0 x (hx 0)
  have hb := basis_of_transcendental hdim (transcendental_of_not_const hi)
  exact ⟨CoordinateDerivations.coordDer hb (), fun z hz => (CoordinateDerivations.constants_iff hb z).mp fun () => hz⟩

/-- Degree of the generic curve over its direction field in the fixed
coordinate chart, not the degree of a field extended by unrelated constants. -/
noncomputable abbrev sheets (y : V E) (a : V k) : ℕ :=
  Module.finrank (DirField k (y-liftV E a) 0) E

/-- Exact distinct root sites over one apex. Always use the same chart `0`;
for irreducible nonplane cones and nonlinear curve germs it is automatically
admissible on both curves. -/
theorem exists_sheets [IsAlgClosed k] [IsAlgClosed K] [CharZero k] {x : V K} {y : V E}
    (hx : Nonlinear (k:=k) x) (hy : Nonlinear (k:=k) y) (a : V k) {h : ℕ} (C : Cone a x y h)
    (hdim : Algebra.trdeg k E=1) (hgen : IntermediateField.adjoin k (Set.range y) = ⊤) :
    ∃ W : Finset (V K), W.card = sheets y a ∧ ∀ z ∈ W,
      CurveGeneric.baseIdeal k z = CurveGeneric.baseIdeal k y ∧
      ∃ r : K, r ≠ 0 ∧ z = liftV K a + r • (x-liftV K a) := by
  have : CharZero E := Algebra.charZero_of_charZero k E
  have hI := cone_independent x hx a C.irred C.hom C.nonplane C.first
  have hJ := cone_independent y hy a C.irred C.hom C.nonplane C.second
  have hj := hJ.ne_zero 0
  have hk := hI.ne_zero 0
  obtain ⟨φ,hφ⟩ := exists_field_map_of_cone (k:=k) (y-liftV E a) (x-liftV K a) 0 hj hk
    (no_const_ratios a y _ hy hj) (no_const_ratios a x _ hx hk) C.irred C.hom C.second C.first
  exact exists_ray_sheets (k:=k) a y (x-liftV K a) 0 hj hk (y-liftV E a) (fun _ => rfl)
    hgen (finite_over_ratios y hy a 0 hj hdim hgen) φ hφ

omit [Algebra K L] [IsScalarTower k K L] in
/-- The cone gradient is nonzero at the generic point of the base-changed
second curve. This uses minimality only for homogeneous equations over the
*original* field, so no assumption of absolute irreducibility is needed at
the level of this argument. -/
lemma cone_normal [IsAlgClosed k] [CharZero k] {x : V K} {y : V E} (hy : Nonlinear (k:=k) y)
    (a : V k) {h : ℕ} (C : Cone a x y h) (Y : V L)
    (hbase : ∀ f : P k, aeval Y f=0 ↔ aeval y f=0) : grad (centered a C.f) Y ≠ 0 := by
  have hJ := cone_independent y hy a C.irred C.hom C.nonplane C.second
  have hj := hJ.ne_zero 0
  have hdpos : 0 < C.d := lt_trans Nat.zero_lt_one C.nonplane
  have hn := normal_ne_zero_of_minimal (a:=a) (y:=y) hdpos C.irred.ne_zero C.hom
    (fun g hg hv => no_smaller_relation _ 0 hj (no_const_ratios a y 0 hy hj) _ C.irred C.hom C.second g hg
      (Nat.sub_lt hdpos (by decide)) hv)
  intro hz; apply hn
  ext i
  exact (hbase (pderiv i (centered a C.f))).mp (congrFun hz i)

/-- All conjugate sheets at a family of common vertices, with only the
possible identity sheet at each vertex omitted, satisfy a single Bézout
budget. The first curve is already in an algebraic closure of its own
function field; both transcendence degrees are exactly one. -/
theorem budget [IsAlgClosed k] [IsAlgClosed K] [CharZero k] (x : V K) (y : V E)
    (hx : Nonlinear (k:=k) x) (hy : Nonlinear (k:=k) y)
    (hdx : Algebra.trdeg k K=1) (hdy : Algebra.trdeg k E=1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    {e h : ℕ} (hHilb : ∀ n, Module.finrank k (BaseChange.filt (CurveGeneric.baseIdeal k y) n) ≤ e*(n+1))
    (A : Finset (V k)) (hA : 1<A.card) (cones : ∀ a ∈ A, Nonempty (Cone a x y h)) :
    (∑ a ∈ A, (sheets y a - (if CurveGeneric.baseIdeal k x = CurveGeneric.baseIdeal k y then 1 else 0))) ≤ (2*h-1)*e := by
  classical
  let L' := CurveGeneric.FuncField k K y
  let Y := CurveGeneric.generic k K y
  let T := CurveGeneric.curve_kit k K y hHilb (CurveGeneric.moving_of_noLine k 0 y (hy 0))
  obtain ⟨D,hD⟩ := derivation_of_dimension x hx hdx
  obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp hA
  let F (a : V k) (ha : a∈A) := Classical.choice (cones a ha)
  let Z (a : V k) : Finset (V K) := if ha : a∈A then
    (exists_sheets hx hy a (F a ha) hdy hgen).choose else ∅
  have hZ (a) (ha : a ∈ A) : (Z a).card = sheets y a ∧ ∀ z ∈ Z a,
      CurveGeneric.baseIdeal k z = CurveGeneric.baseIdeal k y ∧
      ∃ r:K, r ≠ 0 ∧ z = liftV K a + r • (x-liftV K a) := by
    simp only [Z,dif_pos ha]
    exact (exists_sheets hx hy a (F a ha) hdy hgen).choose_spec
  let W (a : V k) := (Z a).erase x
  have hW (a) (ha : a∈A) (z) (hz : z∈W a) : z≠x ∧ CurveGeneric.baseIdeal k z=CurveGeneric.baseIdeal k y ∧
      ∃ r:K, r≠0 ∧ z=liftV K a+r • (x-liftV K a) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hz
    exact ⟨h₁, (hZ a ha).2 z h₂⟩
  suffices hs : ∑ a ∈ A, (W a).card ≤ (2*h-1)*e by
    apply le_trans _ hs
    apply Finset.sum_le_sum
    intro a ha
    rw [← (hZ a ha).1]
    by_cases hxy : CurveGeneric.baseIdeal k x = CurveGeneric.baseIdeal k y
    · rw [if_pos hxy]; exact Finset.pred_card_le_card_erase
    · have hn : x ∉ Z a := fun he => hxy ((hZ a ha).2 _ he).1
      simp [W,hxy,Finset.erase_eq_of_notMem hn]
  by_cases htest : ∃ a ∈ A, ∃ z ∈ W a, True
  swap
  · have hn (a) (ha : a∈A) : W a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => htest ⟨a,ha,z,hz,trivial⟩
    exact (Finset.sum_eq_zero (fun i hi => by simp [hn i hi])).trans_le (Nat.zero_le _)
  obtain ⟨a,ha,z,hz,-⟩ := htest
  let u : V K := fun i => D (x i)
  let v : V L' := fun i => T.D (Y i)
  let B := F b hb
  let C := F c hc
  let f := centered b B.f
  let g := centered c C.f
  have hmove (a : V k) : (x-liftV K a) ⨯₃ u ≠ 0 := nonradial_of_noLine D hD a x (hx a)
  have hu : u≠0 := fun hh => hmove a (by rw [hh,map_zero])
  have hspec (a : V k) (ha : a∈A) (z : V K) (hz : z∈W a) :
      ∀ q : P K, aeval Y q=0 → eval z q=0 :=
    T.specializes z (hW a ha z hz).2.1.symm.le
  have hInd (a : V k) (ha : a∈A) := T.independent a (cone_independent y hy a
    (F a ha).irred (F a ha).hom (F a ha).nonplane (F a ha).second)
  obtain ⟨hzx, -, r, -,hr⟩ := hW a ha z hz
  have hskew := skew_of_noPlane T.D (fun w hw => (T.constants w).mp hw) x u Y hu
    (noPlane_of_sheet (liftV K a) x z u Y (hInd _ ha) hzx r hr (hspec a ha z hz))
  have hf : aeval Y f = 0 := (T.base_vanish f).mpr (by simpa [f] using B.second)
  have hg : aeval Y g = 0 := (T.base_vanish g).mpr (by simpa [g] using C.second)
  have hfv : grad f Y ⬝ᵥ v = 0 := tangent_normal T.D Y f hf
  have hgv : grad g Y ⬝ᵥ v = 0 := tangent_normal T.D Y g hg
  have nB := cone_normal hy b B Y T.base_vanish
  have nC := cone_normal hy c C Y T.base_vanish
  have hbc' : liftV K b ≠ liftV K c := by
    intro hh; exact hbc (funext fun i => (algebraMap k K).injective (congrFun hh i))
  have hplane : NoPlane (liftV K b) (liftV K c-liftV K b) Y :=
    fun n hn _ => no_plane_of_independent _ (hInd b hb) n hn
  have hnormal := normal_cross_ne_zero hbc' Y (grad f Y) (grad g Y) T.D
    (fun w hw => (T.constants w).mp hw) hplane nB nC (by
      rw [lift_tower]; exact normal_radial b Y B.hom hf) (by
      rw [lift_tower]; exact normal_radial c Y C.hom hg) hfv
  have degB : f.totalDegree ≤ h := (degree_centered b B.f).trans ((B.hom.totalDegree B.irred.ne_zero).le.trans B.bound)
  have degC : g.totalDegree ≤ h := (degree_centered c C.f).trans ((C.hom.totalDegree C.irred.ne_zero).le.trans C.bound)
  exact secant_sheet_budget (k:=k) (K:=K) (by have := B.nonplane; have := B.bound; omega)
    Y T.root D f g degB degC x v ⟨hf,hg⟩ hfv hgv hnormal hskew A W (fun i _ => hmove i)
    (fun i _ j _ hij => distinct_directions x hx i j hij) hspec
    (fun i hi w hw => ⟨(hW i hi w hw).1,(hW i hi w hw).2.2⟩)


/-- Quadratic bound for common apices, including those lying on one or both
curves. Either the curve ideals are different, or the second curve is of
large degree, permitting the identity sheet at each apex to be discarded. -/
theorem card_common [IsAlgClosed k] [IsAlgClosed K] [CharZero k] (x : V K) (y : V E)
    (hx : Nonlinear (k:=k) x) (hy : Nonlinear (k:=k) y)
    (hdx : Algebra.trdeg k K=1) (hdy : Algebra.trdeg k E=1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    {e h : ℕ} (he : 0 < e)
    (hHilb : ∀ n, Module.finrank k (BaseChange.filt (CurveGeneric.baseIdeal k y) n) ≤ e*(n+1))
    (A : Finset (V k)) (cones : ∀ a ∈ A, Nonempty (Cone a x y h))
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≤ h*(sheets y a + sheets y b))
    (hsep : CurveGeneric.baseIdeal k x ≠ CurveGeneric.baseIdeal k y ∨ 4*h ≤ e) :
    A.card ≤ 1+4*h*(2*h-1) := by
  classical
  by_cases hA : 1 < A.card
  · have hs := budget x y hx hy hdx hdy hgen hHilb A hA cones
    by_cases heq : CurveGeneric.baseIdeal k x = CurveGeneric.baseIdeal k y
    · simp only [if_pos heq] at hs
      exact card_vertices_of_other_sheets A _ e h he (hsep.resolve_left (Classical.not_not.mpr heq)) hpair hs
    · simp only [if_neg heq,Nat.sub_zero] at hs
      apply (card_vertices_of_sheets A _ e h he hpair hs).trans
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right h (by decide : 2 ≤ 4))) _
  · omega

end

end Erdos1083.CurveCones

#print axioms Erdos1083.CurveCones.card_common
