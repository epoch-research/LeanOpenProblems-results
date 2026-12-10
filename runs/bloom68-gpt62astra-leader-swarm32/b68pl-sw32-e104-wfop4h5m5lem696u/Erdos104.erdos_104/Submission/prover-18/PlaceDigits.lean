import FormalConjecturesUtil

/-! # Digit expansion at a split discrete place

For a local domain with split residue map, principal maximal ideal and separated uniformizer
filtration, extracting successive residue digits gives an injective algebra map to formal
series. It extends by fractions to the field, with the prescribed uniformizer sent to `X`.
-/

noncomputable section
open scoped PowerSeries LaurentSeries

namespace Erdos104.PlaceDigits

variable (K R : Type*) [Field K] [CommRing R] [IsDomain R] [Algebra K R]

structure Chart where
  π : R
  nonzero : π ≠ 0
  res : R →ₐ[K] K
  ker_iff : ∀ a, res a = 0 ↔ π ∣ a
  separated : ∀ a, (∀ n : ℕ, π^n ∣ a) → a=0

namespace Chart
variable {K R} (s : Chart K R)

omit [IsDomain R] in
lemma div_rem (x : R) : s.π ∣ x - algebraMap K R (s.res x) :=
  (s.ker_iff _).mp (by simp)

/-- Integral tail after one digit is removed. -/
def cut (x : R) := Classical.choose (s.div_rem x)

omit [IsDomain R] in
lemma coe_res_add_cut (x : R) : algebraMap K R (s.res x) + s.π * s.cut x = x := by
  unfold cut
  rw [←Classical.choose_spec (s.div_rem x)]; abel

lemma cut_unique {x y : R} (h : algebraMap K R (s.res x) + s.π*y = x) : s.cut x=y :=
  mul_left_cancel₀ s.nonzero <| add_left_cancel <| (s.coe_res_add_cut x).trans h.symm

lemma cut_zero : s.cut 0=0 := s.cut_unique (by simp)

lemma cut_const (c : K) : s.cut (algebraMap K R c)=0 := s.cut_unique (by simp)

lemma cut_add (x y : R) : s.cut (x+y)=s.cut x + s.cut y := by
  apply s.cut_unique; simp only [map_add]; linear_combination s.coe_res_add_cut x + s.coe_res_add_cut y

lemma cut_mul_const (c : K) (x : R) : s.cut ((algebraMap K R c)*x)= (algebraMap K R c)*s.cut x := by
  apply s.cut_unique; simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply]
  linear_combination algebraMap K R c * s.coe_res_add_cut x

lemma cut_mul (x y : R) : s.cut (x*y)= s.cut x*y + algebraMap K R (s.res x)*s.cut y := by
  apply s.cut_unique; simp only [map_mul]
  linear_combination y * s.coe_res_add_cut x + algebraMap K R (s.res x) * s.coe_res_add_cut y

omit [IsDomain R] in
lemma res_pi : s.res s.π=0 := (s.ker_iff _).mpr dvd_rfl

lemma cut_pi : s.cut s.π = 1 := s.cut_unique (by simp [s.res_pi])

/-- Formal expansion in the uniformizer. -/
def expansion (x : R) : K⟦X⟧ := PowerSeries.mk (fun n => s.res ((s.cut)^[n] x))

omit [IsDomain R] in
lemma expansion_coeff_zero (x : R) : PowerSeries.coeff 0 (s.expansion x) = s.res x := by
  simp [expansion]

omit [IsDomain R] in
lemma expansion_constantCoeff (x : R) : PowerSeries.constantCoeff (s.expansion x) = s.res x := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply, s.expansion_coeff_zero]

omit [IsDomain R] in
lemma expansion_coeff_succ (x : R) (n : ℕ) :
    PowerSeries.coeff (n+1) (s.expansion x) = PowerSeries.coeff n (s.expansion (s.cut x)) := by
  simp [expansion, Function.iterate_succ_apply]

omit [IsDomain R] in
lemma expansion_eq (x : R) : s.expansion x = PowerSeries.C (s.res x) + PowerSeries.X * s.expansion (s.cut x) := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, s.expansion_constantCoeff]
  | succ n => simp [s.expansion_coeff_succ]

lemma expansion_zero : s.expansion 0 = 0 := by
  ext n; simp [expansion, Function.iterate_fixed s.cut_zero]

lemma expansion_const (c : K) : s.expansion (algebraMap K R c) = PowerSeries.C c := by
  rw [s.expansion_eq (algebraMap K R c)]; simp [s.cut_const, s.expansion_zero]

lemma expansion_pi : s.expansion s.π = PowerSeries.X := by
  have h : s.expansion 1 = 1 := by simpa using s.expansion_const 1
  rw [s.expansion_eq s.π, s.cut_pi, s.res_pi, h]; simp

lemma expansion_add (x y : R) : s.expansion (x+y) = s.expansion x + s.expansion y := by
  ext n; induction n generalizing x y with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, s.expansion_constantCoeff]
  | succ n ih => simp only [map_add, s.expansion_coeff_succ, s.cut_add] at *; exact ih _ _

lemma expansion_mul_const (c : K) (x : R) :
    s.expansion (algebraMap K R c * x) = PowerSeries.C c * s.expansion x := by
  ext n; induction n generalizing x with
  | zero => simp [PowerSeries.coeff_C_mul, s.expansion_coeff_zero]
  | succ n ih => simp only [PowerSeries.coeff_C_mul, s.expansion_coeff_succ, s.cut_mul_const] at *; exact ih _

lemma expansion_mul (x y : R) : s.expansion (x*y) = s.expansion x * s.expansion y := by
  ext n; induction n generalizing x y with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, s.expansion_constantCoeff]
  | succ n ih =>
    conv_rhs => rw [s.expansion_eq x, add_mul, mul_assoc]
    rw [s.expansion_coeff_succ, s.cut_mul, s.expansion_add, s.expansion_mul_const,
      map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, s.expansion_coeff_succ, ih]; exact add_comm _ _

/-- Digit extraction, bundled as an algebra homomorphism. -/
def toSeries : R →ₐ[K] K⟦X⟧ where
  toFun := s.expansion
  map_add' := s.expansion_add
  map_mul' := s.expansion_mul
  map_zero' := s.expansion_zero
  map_one' := by simpa using s.expansion_const 1
  commutes' := fun c => by simpa [PowerSeries.algebraMap_apply] using s.expansion_const c

omit [IsDomain R] in
lemma expansion_eq_zero {x : R} (h : s.expansion x=0) : x=0 := by
  apply s.separated; intro n
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hh := congrArg (PowerSeries.coeff 0) h
    simp [s.expansion_coeff_zero] at hh
    have hd := s.expansion_eq x
    simp only [hh, map_zero, zero_add, h] at hd
    have hc := (mul_eq_zero.mp hd.symm).resolve_left PowerSeries.X_ne_zero
    obtain ⟨w,hw⟩ := ih hc
    have h' := s.coe_res_add_cut x
    rw [hh, map_zero, zero_add, hw] at h'
    exact ⟨w, by rw [←h', pow_succ']; ring⟩

lemma toSeries_injective : Function.Injective s.toSeries :=
  (injective_iff_map_eq_zero' _).mpr fun x => ⟨s.expansion_eq_zero (x:=x), fun h => h ▸ s.toSeries.map_zero⟩

variable (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]

/-- Embedding of the fraction field determined by the chosen uniformizer and coefficient field. -/
def toLaurent : L →+* K⸨X⸩ :=
  IsFractionRing.lift (g := (HahnSeries.ofPowerSeries ℤ K).comp s.toSeries.toRingHom)
    (HahnSeries.ofPowerSeries_injective.comp s.toSeries_injective)

@[simp] lemma toLaurent_map (x : R) :
    s.toLaurent L (algebraMap R L x) = HahnSeries.ofPowerSeries ℤ K (s.toSeries x) :=
  IsFractionRing.lift_algebraMap _ _

lemma toLaurent_pi : s.toLaurent L (algebraMap R L s.π) = HahnSeries.single 1 1 := by
  rw [s.toLaurent_map]; change HahnSeries.ofPowerSeries ℤ K (s.expansion s.π) = _
  rw [s.expansion_pi, HahnSeries.ofPowerSeries_X]

variable [Algebra K L] [IsScalarTower K R L]

lemma toLaurent_const (c : K) : s.toLaurent L (algebraMap K L c) = HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply K R L, s.toLaurent_map]
  change HahnSeries.ofPowerSeries ℤ K (s.expansion _)=_
  rw [s.expansion_const,HahnSeries.ofPowerSeries_C]

/-- The field embedding also preserves the constant field. -/
def toLaurentAlg : L →ₐ[K] K⸨X⸩ where
  __ := s.toLaurent L
  commutes' c := by
    change s.toLaurent L (algebraMap K L c) = _
    rw [s.toLaurent_const, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
    simp [HahnSeries.ofPowerSeries_C]

end Chart

/-- The chart from the standard DVR assumptions. For an algebraic function field over ℂ the
residue coefficient map is surjective at every place. -/
def chartOfDVR [IsDiscreteValuationRing R] (pi : R) (hp : Irreducible pi)
    (e : IsLocalRing.ResidueField R ≃ₐ[K] K) : Chart K R where
  π := pi
  nonzero := hp.ne_zero
  res := e.toAlgHom.comp (IsScalarTower.toAlgHom K R (IsLocalRing.ResidueField R))
  ker_iff x := by
    change e ((IsLocalRing.residue R) x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, IsLocalRing.residue_eq_zero_iff, hp.maximalIdeal_eq, Ideal.mem_span_singleton]
  separated x hx := by
    apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal R)
    simpa [← Ideal.one_eq_top, smul_eq_mul, SModEq.zero, hp.maximalIdeal_eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hx

end Erdos104.PlaceDigits
