import Submission.UnaryCurve
import Submission.PencilMatroid
set_option autoImplicit false
namespace Erdos104.ContactCount
open Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type*} [Field k]
def xDegree (f : k[X][X]) : ℕ := (Bivariate.swap f).natDegree
section PolynomialConstruction
variable {A : Type*} [CommRing A] [Algebra k A]
private def shift (Q : A) (p : k[X]) : A[X] := taylor Q (p.map (algebraMap k A))
private def weight (R : A) (j n : ℕ) : A[X] := (C R * X + 1) ^ j * X ^ n
def W (f : k[X][X]) (Q R : A) : A[X] :=
  ∑ j ∈ Finset.range (f.natDegree + 1), shift Q (f.coeff j) * weight R j (f.natDegree - j)
private theorem eval_shift (Q h : A) (p : k[X]) : (shift Q p).eval h = aeval (Q + h) p := by
  rw [shift, taylor_eval, add_comm h Q, eval_map_algebraMap]
theorem map_W {M : Type*} [CommRing M] [Algebra k M] (i : A →ₐ[k] M) (f : k[X][X]) (Q R : A) :
    (W f Q R).map (i : A →+* M) = W f (i Q) (i R) := by
  simp [W, shift, weight, Polynomial.map_sum, map_taylor, map_map, i.comp_algebraMap]
def universalW (f : k[X][X]) : k[X][X][X] := W f (C X : k[X][X]) X
theorem specialize_universalW (f : k[X][X]) (Q R : A) :
    (universalW f).map (aevalAeval Q R).toRingHom = W f Q R := by
  have e := map_W (aevalAeval (R := k) Q R) f (C X) X
  rw [aevalAeval_X, aevalAeval_Y] at e
  exact e
theorem coeff_zero_W (f : k[X][X]) (Q R : A) :
    (W f Q R).coeff 0 = aeval Q f.leadingCoeff := by
  rw [coeff_zero_eq_eval_zero, W, eval_finsetSum, Finset.sum_eq_single f.natDegree]
  · simp [eval_shift, weight, coeff_natDegree]
  · intro j hj hne
    have hj' : j < f.natDegree := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hne
    simp [weight, zero_pow (Nat.sub_pos_of_lt hj').ne']
  · simp
private theorem swap_coeff (f : k[X][X]) (i j : ℕ) :
    ((Bivariate.swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul, coeff_X_pow, coeff_monomial]
    split <;> simp_all [eq_comm]
private theorem coeff_degree_le (f : k[X][X]) (j : ℕ) : (f.coeff j).natDegree ≤ xDegree f := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← swap_coeff, coeff_eq_zero_of_natDegree_lt (show (Bivariate.swap f).natDegree < i from hi)]
  simp
private theorem natDegree_shift [Nontrivial A] (Q : A) (p : k[X]) :
    (shift Q p).natDegree = p.natDegree := by
  simp [shift]
private theorem coeff_shift [Nontrivial A] {p : k[X]} {d : ℕ} (hd : p.natDegree ≤ d) (Q : A) :
    (shift Q p).coeff d = algebraMap k A (p.coeff d) := by
  rcases hd.eq_or_lt with rfl | h
  · have e := coeff_taylor_natDegree Q (p.map (algebraMap k A))
    simpa [shift, leadingCoeff_map] using e
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_shift Q p) ▸ h), coeff_eq_zero_of_natDegree_lt h,
      map_zero]
private theorem weight_data (R : A) (j n : ℕ) :
    (weight R j n).natDegree ≤ j + n ∧ (weight R j n).coeff (j + n) = R ^ j := by
  have h₁ : (C R * X + 1).natDegree ≤ 1 := natDegree_linear_le
  have h₂ : ((C R * X + 1) ^ j).natDegree ≤ j := by
    simpa using (natDegree_pow_le (p := C R * X + 1) (n := j)).trans (Nat.mul_le_mul_left j h₁)
  have h₃ : ((C R * X + 1) ^ j).coeff j = R ^ j := by
    simpa [coeff_one] using (coeff_pow_of_natDegree_le (m := j) h₁)
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add h₂ (natDegree_X_pow_le n)), by
    rw [weight, coeff_mul_add_eq_of_natDegree_le h₂ (natDegree_X_pow_le n), h₃]; simp⟩
theorem natDegree_W_le [Nontrivial A] (f : k[X][X]) (Q R : A) :
    (W f Q R).natDegree ≤ xDegree f + f.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h := (weight_data R j (f.natDegree - j)).1
  rw [Nat.add_sub_of_le hj'] at h
  exact natDegree_mul_le.trans <| Nat.add_le_add
    ((natDegree_shift Q _).le.trans (coeff_degree_le f j)) h
theorem coeff_top_W [Nontrivial A] (f : k[X][X]) (Q R : A) :
    (W f Q R).coeff (xDegree f + f.natDegree) = aeval R (Bivariate.swap f).leadingCoeff := by
  have hd := coeff_degree_le (Bivariate.swap f) (xDegree f)
  change _ ≤ (Bivariate.swap (Bivariate.swap f)).natDegree at hd
  rw [Bivariate.swap_swap_apply] at hd
  rw [show (Bivariate.swap f).leadingCoeff = (Bivariate.swap f).coeff (xDegree f) from rfl,
    aeval_eq_sum_range' (Nat.lt_succ_of_le hd), W, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have data := weight_data R j (f.natDegree - j)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at data
  rw [coeff_mul_add_eq_of_natDegree_le ((natDegree_shift Q _).le.trans (coeff_degree_le f j)) data.1,
    coeff_shift (coeff_degree_le f j), data.2, swap_coeff, Algebra.smul_def]
theorem natDegree_W [Nontrivial A] {f : k[X][X]} (hf : f ≠ 0) (Q : A) {R : A}
    (hR : Transcendental k R) : (W f Q R).natDegree = xDegree f + f.natDegree := by
  refine (natDegree_W_le f Q R).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff_top_W]
  have hswap : Bivariate.swap f ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).2 hf
  exact fun he ↦ hR ⟨_, leadingCoeff_ne_zero.mpr hswap, he⟩
theorem coeff_zero_W_ne {f : k[X][X]} (hf : f ≠ 0) {Q : A} (hQ : Transcendental k Q) (R : A) :
    (W f Q R).coeff 0 ≠ 0 := by
  rw [coeff_zero_W]
  exact fun he ↦ hQ ⟨_, leadingCoeff_ne_zero.mpr hf, he⟩
end PolynomialConstruction
variable {L : Type*} [Field L] [Algebra k L]
private theorem eval_weight (R : L) {h : L} (hh : h ≠ 0) (j n : ℕ) :
    (weight R j n).eval h = h ^ (j + n) * (R + h⁻¹) ^ j := by
  have e : R * h + 1 = h * (R + h⁻¹) := by field_simp
  simp only [weight, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one, e, mul_pow, pow_add]
  ring
theorem eval_W (f : k[X][X]) (Q R : L) {h : L} (hh : h ≠ 0) :
    (W f Q R).eval h = h ^ f.natDegree * f.eval₂ (aeval (Q + h)).toRingHom (R + h⁻¹) := by
  rw [eval₂_eq_sum_range, Finset.mul_sum, W, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ f.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [eval_mul, eval_shift, eval_weight _ hh, Nat.add_sub_of_le hj']
  change _ = _ * (aeval _ _ * _)
  ring
def Contact (f : k[X][X]) (Q R h : L) : Prop :=
  h ≠ 0 ∧ UnaryCurve.OnCurve f (Q + h) (R + h⁻¹)
theorem isRoot_W_iff {f : k[X][X]} (hf : f ≠ 0) {Q : L} (hQ : Transcendental k Q) (R h : L) :
    (W f Q R).IsRoot h ↔ Contact f Q R h := by
  by_cases hh : h = 0
  · subst h
    simpa [IsRoot, ← coeff_zero_eq_eval_zero, Contact] using coeff_zero_W_ne hf hQ R
  · simp [IsRoot, Contact, UnaryCurve.OnCurve, hh, eval_W]
theorem independent_site_offset {f : k[X][X]} (hf : Irreducible f) (hd : 0 < f.natDegree)
    {Q R h : L} (hi : AlgebraicIndependent k ![Q, R]) (hc : Contact f Q R h) :
    AlgebraicIndependent k ![Q + h, h] := by
  let z := Q + h
  let w := R + h⁻¹
  let E := IntermediateField.adjoin k (Set.range ![z, h])
  have hz : z ∈ E := IntermediateField.subset_adjoin k _ ⟨0, rfl⟩
  have hh : h ∈ E := IntermediateField.subset_adjoin k _ ⟨1, rfl⟩
  have le : k⟮z⟯ ≤ E := IntermediateField.adjoin_simple_le_iff.mpr hz
  have hw : IsAlgebraic k⟮z⟯ w := UnaryCurve.isAlgebraic_of_onCurve hf hd hc.2
  have hw' : IsAlgebraic E w := hw.tower_top_of_subalgebra_le
    (show k⟮z⟯.toSubalgebra ≤ E.toSubalgebra from le)
  apply Pencil.replace_tuple hi (y := ![z, h])
  intro i
  fin_cases i
  · change IsAlgebraic E Q
    rw [show Q = z - h by simp [z]]
    exact isAlgebraic_algebraMap (A := L) (⟨_, E.sub_mem hz hh⟩ : E)
  · change IsAlgebraic E R
    rw [show R = w - h⁻¹ by simp [w]]
    exact hw'.sub (isAlgebraic_algebraMap (A := L) (⟨_, E.inv_mem hh⟩ : E))
private theorem deriv_shift (Q h : L) (p : k[X]) :
    (shift Q p).derivative.eval h = aeval (Q + h) p.derivative := by
  simp [shift, taylor_apply, derivative_comp, eval_comp, derivative_map, eval_map_algebraMap,
    add_comm h Q]
private theorem deriv_weight (R : L) {h : L} (hh : h ≠ 0) (j n : ℕ) :
    h ^ 2 * (weight R j n).derivative.eval h = h ^ (j + n) *
      (((j + n : ℕ) : L) * h * (R + h⁻¹) ^ j - (j : L) * (R + h⁻¹) ^ (j - 1)) := by
  set w := R + h⁻¹ with ew
  have e : R * h + 1 = h * w := by rw [ew]; field_simp
  have er : R = w - h⁻¹ := by simp [ew]
  simp only [weight, derivative_mul, derivative_pow, derivative_add,
    derivative_one, add_zero, derivative_X, mul_one, eval_add, eval_mul, eval_C, eval_X,
    eval_pow, eval_one, e, mul_pow, pow_add, Nat.cast_add]
  rw [er]
  cases j <;> cases n <;> simp [pow_succ] <;> field_simp
  all_goals ring
private theorem deriv_y_sum (f : k[X][X]) (z w : L) :
    f.derivative.eval₂ (aeval z).toRingHom w = ∑ j ∈ Finset.range (f.natDegree + 1),
      aeval z (f.coeff j) * (j : L) * w ^ (j - 1) := by
  conv_lhs => rw [f.as_sum_range]
  simp [derivative_monomial, eval₂_finsetSum, eval₂_monomial]
private def dx (f : k[X][X]) (z w : L) : L :=
  ∑ j ∈ Finset.range (f.natDegree + 1), aeval z (f.coeff j).derivative * w ^ j
private theorem tangent_eq {f : k[X][X]} {Q R h : L} (hc : Contact f Q R h)
    (ht : (W f Q R).derivative.eval h = 0) :
    h ^ 2 * dx f (Q + h) (R + h⁻¹) = f.derivative.eval₂ (aeval (Q + h)).toRingHom (R + h⁻¹) := by
  let m := f.natDegree
  let z := Q + h
  let w := R + h⁻¹
  let fy := f.derivative.eval₂ (aeval z).toRingHom w
  have E : h ^ 2 * (W f Q R).derivative.eval h =
      h ^ m * (h ^ 2 * dx f z w + (m : L) * h * f.eval₂ (aeval z).toRingHom w - fy) := by
    dsimp only [fy]
    rw [deriv_y_sum, eval₂_eq_sum_range]
    simp only [W, derivative_sum, derivative_mul, eval_finsetSum, eval_add, eval_mul, dx,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have H := deriv_weight R hc.1 j (m - j)
    rw [Nat.add_sub_of_le hj'] at H
    rw [mul_add, mul_left_comm (h ^ 2) _ ((weight R j (m - j)).derivative.eval h), H, deriv_shift,
      eval_shift, eval_weight _ hc.1, Nat.add_sub_of_le hj']
    change _ = h ^ m * (h ^ 2 * (aeval z (f.coeff j).derivative * w ^ j) +
      (m : L) * h * (aeval z (f.coeff j) * w ^ j) - aeval z (f.coeff j) * (j : L) * w ^ (j - 1))
    dsimp only [z, w, m]
    ring
  rw [ht, mul_zero, (show f.eval₂ (aeval z).toRingHom w = 0 from hc.2), mul_zero, add_zero] at E
  exact sub_eq_zero.mp ((mul_eq_zero.mp E.symm).resolve_left (pow_ne_zero _ hc.1))
theorem derivative_W_ne_zero [CharZero k] {f : k[X][X]} (hf : Irreducible f)
    (hd : 0 < f.natDegree) {Q R h : L} (hi : AlgebraicIndependent k ![Q, R])
    (hc : Contact f Q R h) : (W f Q R).derivative.eval h ≠ 0 := by
  intro ht
  let z := Q + h
  let w := R + h⁻¹
  have ind : AlgebraicIndependent k ![z, h] := independent_site_offset hf hd hi hc
  have hz : Transcendental k z := ind.transcendental 0
  have hh : Transcendental k⟮z⟯ h := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    have he : ![z, h] '' ({0} : Set (Fin 2)) = {z} := Set.image_singleton
    rw [← he]
    exact ind.transcendental_adjoin (i := 1) (by decide)
  let fy := f.derivative.eval₂ (aeval z).toRingHom w
  have hy : fy ≠ 0 := fun e ↦ derivative_ne_zero.mpr hd.ne' <| dvd_derivative_iff.mp <|
    (UnaryCurve.onCurve_iff_dvd f hf hd hz hc.2 _).mp e
  have eqn : h ^ 2 * dx f z w = fy := tangent_eq hc ht
  have hx : dx f z w ≠ 0 := right_ne_zero_of_mul (eqn ▸ hy)
  let E := algebraicClosure k⟮z⟯ L
  have wmem : w ∈ E := mem_algebraicClosure_iff.mpr (UnaryCurve.isAlgebraic_of_onCurve hf hd hc.2)
  have cmem (p : k[X]) : aeval z p ∈ E := E.algebraMap_mem <|
    (⟨_, IntermediateField.algebra_adjoin_le_adjoin k {z} (p.aeval_mem_adjoin_singleton k z)⟩ : k⟮z⟯)
  have xmem : dx f z w ∈ E := E.sum_mem fun j _ ↦ E.mul_mem (cmem _) (pow_mem wmem j)
  have ymem : fy ∈ E := by
    unfold fy
    rw [eval₂_eq_sum_range]
    exact E.sum_mem fun j _ ↦ E.mul_mem (cmem _) (pow_mem wmem j)
  apply hh (IsAlgebraic.of_pow (n := 2) (by decide) (mem_algebraicClosure_iff.mp ?_))
  rw [(eq_div_iff hx).mpr eqn]
  exact E.div_mem ymem xmem
private theorem independent_map_pair {M : Type*} [Field M] [Algebra k M] (i : L →ₐ[k] M)
    {Q R : L} (hi : AlgebraicIndependent k ![Q, R]) : AlgebraicIndependent k ![i Q, i R] := by
  have he : i ∘ ![Q, R] = ![i Q, i R] := by funext j; fin_cases j <;> rfl
  exact he ▸ hi.map' i.injective
theorem separable_W [CharZero k] {f : k[X][X]} (hf : Irreducible f) (hd : 0 < f.natDegree)
    {Q R : L} (hi : AlgebraicIndependent k ![Q, R]) : (W f Q R).Separable := by
  let M := AlgebraicClosure L
  let i : L →ₐ[k] M := IsScalarTower.toAlgHom k L M
  have H := independent_map_pair i hi
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed L M _ _).mpr
  intro h
  simp only [← eval_map_algebraMap]
  change ((W f Q R).map (i : L →+* M)).eval h ≠ 0 ∨ _
  rw [map_W]
  change _ ∨ ((W f Q R).derivative.map (i : L →+* M)).eval h ≠ 0
  rw [← derivative_map, map_W]
  exact or_iff_not_imp_left.mpr fun e ↦ derivative_W_ne_zero hf hd H
    ((isRoot_W_iff hf.ne_zero (H.transcendental 0) _ _).mp (not_ne_iff.mp e))
def offsets (f : k[X][X]) (Q R : L) : Finset L := by
  classical exact (W f Q R).roots.toFinset
theorem mem_offsets {f : k[X][X]} (hf : f ≠ 0) {Q : L} (hQ : Transcendental k Q) (R h : L) :
    h ∈ offsets f Q R ↔ Contact f Q R h := by
  classical
  have hn : W f Q R ≠ 0 := fun he ↦ coeff_zero_W_ne hf hQ R (by rw [he, coeff_zero])
  rw [offsets, Multiset.mem_toFinset, mem_roots hn, isRoot_W_iff hf hQ]
def site (Q R h : L) : L × L := (Q + h, R + h⁻¹)
theorem site_injective (Q R : L) : Function.Injective (site Q R) :=
  fun _ _ he ↦ add_left_cancel (congrArg Prod.fst he)
def sites (f : k[X][X]) (Q R : L) : Finset (L × L) :=
  (offsets f Q R).map ⟨site Q R, site_injective Q R⟩
theorem card_offsets_of_splits [CharZero k] {f : k[X][X]} (hf : Irreducible f)
    (hd : 0 < f.natDegree) {Q R : L} (hi : AlgebraicIndependent k ![Q, R]) (hs : (W f Q R).Splits) :
    (offsets f Q R).card = xDegree f + f.natDegree := by
  classical
  rw [offsets, Multiset.toFinset_card_of_nodup (nodup_roots (separable_W hf hd hi)),
    ← hs.natDegree_eq_card_roots]
  exact natDegree_W hf.ne_zero Q (hi.transcendental 1)
theorem exists_offset_outside_three_of_splits [CharZero k] {f : k[X][X]} (hf : Irreducible f)
    {m : ℕ} (hm : 2 ≤ m) (hz : xDegree f = m) (hw : f.natDegree = m)
    {Q R : L} (hi : AlgebraicIndependent k ![Q, R]) (hs : (W f Q R).Splits) (used : Fin 3 → L) :
    ∃ h, (W f Q R).IsRoot h ∧ Contact f Q R h ∧ ∀ i, h ≠ used i := by
  classical
  have hcount := card_offsets_of_splits hf (by omega) hi hs
  have hused : (Finset.univ.image used).card ≤ 3 := Finset.card_image_le.trans (by simp)
  obtain ⟨h, hr, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.image used).card < (offsets f Q R).card by omega)
  have hc := (mem_offsets hf.ne_zero (hi.transcendental 0) R h).mp hr
  exact ⟨h, (isRoot_W_iff hf.ne_zero (hi.transcendental 0) R h).mpr hc, hc,
    fun i he ↦ hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)⟩
end
end Erdos104.ContactCount
