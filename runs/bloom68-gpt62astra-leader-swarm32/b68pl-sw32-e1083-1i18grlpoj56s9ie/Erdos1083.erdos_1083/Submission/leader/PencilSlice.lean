import Submission.PencilBirelation
import Mathlib

/-!
# Specialization along two pencils on a curve
-/

noncomputable section

namespace Erdos1083.PencilDegree

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L]

/-- Restriction to the line `Y = m + α(X-m)`, with slope in an extension. -/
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

/-- Bound the degree of `E/L` using two projections whose values lie on an
`L`-line through `(m,m)` with transcendental slope. -/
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
/-- The fractional linear slope of a nonconstant coordinate at distinct
apex-values is transcendental. -/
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

/-- Slope observed from the constant apex with coordinates `(a,b)`. -/
def pencilCoord (s t : E) (a b : K) := (t-algebraMap K E b)/(s-algebraMap K E a)

omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
/-- Replacing the primitive second coordinate by one observed slope preserves
the generated field over `K(s)`. -/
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
/-- For distinct apices, the sum of the degrees of their slope functions is
at least the normalization degree `[E:K(s)]`. -/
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
/-- On a plane model of normalization degree at least two over an algebraically
closed constants field, every pencil slope is nonconstant. -/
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
/-- Any transcendental coordinate on a finitely generated function field of
transcendence degree one gives a finite normalization. -/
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
/-- Degree of a slope function factors as its degree on the two-coordinate
direction field times the number of sheets over that direction field. -/
theorem degree_factor (f u : E) : Module.finrank K⟮f⟯ E =
    Module.finrank K⟮f⟯ K⟮f⟯⟮u⟯ * Module.finrank K⟮f,u⟯ E := by
  rw [← adjoin_simple_adjoin_simple K f u]
  exact (Module.finrank_mul_finrank K⟮f⟯ K⟮f⟯⟮u⟯ E).symm

omit [Algebra K L] [Algebra L E] [IsScalarTower K L E] in
/-- Two-pencils sheet bound: a common upper bound `h` for the degrees of
the residual direction coordinates gives `e ≤ h(δ_a + δ_c)`. -/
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
