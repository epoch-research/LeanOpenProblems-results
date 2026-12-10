import Submission.DistanceEstimateImports
import Submission.ReducedUnion
import Submission.QuaternionMotions
import Submission.SimultaneousNormalization
import Submission.FiberAmbient31
import Submission.KummerFrameCut

/-! # Ordinary Cut Family31 and its supporting estimates -/

section File_CoordinateKoszul
/-  # First syzygies of the coordinate functions -/
namespace Erdos1083.Jets
open MvPolynomial
variable {σ : Type*} {k : Type*} [CommRing k] [DecidableEq σ]
noncomputable def coordinateKoszulRow (k : Type*) [CommRing k] (i j : σ) :
    σ → MvPolynomial σ k :=
  (X j : MvPolynomial σ k) • Pi.single i 1 - (X i : MvPolynomial σ k) • Pi.single j 1
noncomputable abbrev coordinateKoszulSpan (σ k : Type*) [CommRing k] [DecidableEq σ] :
    Submodule (MvPolynomial σ k) (σ → MvPolynomial σ k) :=
  Submodule.span _ (Set.range (fun ij : σ × σ ↦ coordinateKoszulRow k ij.1 ij.2))
theorem coordinateKoszulRow_mem (i j : σ) :
    coordinateKoszulRow k i j ∈ coordinateKoszulSpan σ k :=
  Submodule.subset_span ⟨(i,j), rfl⟩
@[simp] theorem coordinateKoszulRow_dotProduct [Fintype σ] (i j : σ) :
    coordinateKoszulRow k i j ⬝ᵥ (X : σ → MvPolynomial σ k) = 0 := by
  simp [coordinateKoszulRow, sub_dotProduct, smul_dotProduct, single_dotProduct, mul_comm]
omit [DecidableEq σ] in
theorem mem_span_X_of_mul_X_mem {s : Set σ} {i : σ} (hi : i ∉ s) {c : MvPolynomial σ k}
    (h : c * X i ∈ Ideal.span (X '' s)) : c ∈ Ideal.span (X '' s) := by
  refine mem_ideal_span_X_image.mpr fun a ha ↦ ?_
  have ha' : a + Finsupp.single i 1 ∈ (c * X i).support := by
    simpa only [mem_support_iff, coeff_mul_X] using ha
  obtain ⟨j,hj,hja⟩ := mem_ideal_span_X_image.mp h _ ha'
  have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
  exact ⟨j,hj, by simpa [Finsupp.single_eq_of_ne hne] using hja⟩
private theorem coordinateSyzygy_aux [Fintype σ] (s : Finset σ) (c : σ → MvPolynomial σ k)
    (hs : ∀ x, x ∉ s → c x = 0) (hc : c ⬝ᵥ X = 0) : c ∈ coordinateKoszulSpan σ k := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    have h0 : c = 0 := funext fun x ↦ hs _ (Finset.notMem_empty x)
    rw [h0]; exact Submodule.zero_mem _
  | @insert i s hi ih =>
    have hc' : c i * X i + ∑ j ∈ s, c j * X j = 0 := by
      rw [← Finset.sum_insert (f := fun j ↦ c j * X j) hi]
      exact (Finset.sum_subset (Finset.subset_univ _) (by
        intro j _ hj; simp [hs j hj])).trans hc
    let I : Ideal (MvPolynomial σ k) := Ideal.span (X '' (s : Set σ))
    have hI : c i * X i ∈ I := by
      rw [eq_neg_of_add_eq_zero_left hc']
      exact I.neg_mem (I.sum_mem fun j hj ↦ I.mul_mem_left _ (Ideal.subset_span ⟨j,hj,rfl⟩))
    have hci := mem_span_X_of_mul_X_mem (s := (s : Set σ)) hi hI
    obtain ⟨w,hw⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (MvPolynomial σ k)).mp hci
    let v : σ → MvPolynomial σ k := ∑ j ∈ s, w j • coordinateKoszulRow k i j
    have hv : v ∈ coordinateKoszulSpan σ k := (coordinateKoszulSpan σ k).sum_mem fun j _ ↦
      (coordinateKoszulSpan σ k).smul_mem _ (coordinateKoszulRow_mem i j)
    have hv0 : v ⬝ᵥ X = 0 := by simp [v, sum_dotProduct, smul_dotProduct]
    have hvi : v i = c i := by
      rw [← hw]
      unfold v
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j hj
      have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simp [coordinateKoszulRow, Pi.single_eq_of_ne hij]
    have hcs : ∀ j, j ∉ s → (c - v) j = 0 := by
      intro j hj
      by_cases hji : j = i
      · subst j; simp [hvi]
      · have hci0 := hs j (by simp [hji,hj])
        have hvj : v j = 0 := by
          unfold v
          rw [Finset.sum_apply]
          apply Finset.sum_eq_zero
          intro l hl
          have hjl : j ≠ l := fun h ↦ hj (h.symm ▸ hl)
          simp [coordinateKoszulRow, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hjl]
        simp [hci0, hvj]
    have hsub := ih (c - v) hcs (by simp [sub_dotProduct, hv0, hc])
    simpa using (coordinateKoszulSpan σ k).add_mem hsub hv
theorem coordinateSyzygy_mem_span [Fintype σ] (c : σ → MvPolynomial σ k)
    (hc : ∑ i, c i * X i = 0) : c ∈ coordinateKoszulSpan σ k :=
  coordinateSyzygy_aux Finset.univ c (by simp) hc
end Erdos1083.Jets
end File_CoordinateKoszul

section File_JetDeterminant
/-  # Transition determinants of systems of parameters -/
namespace Erdos1083.Jets
open Matrix
section Comparison
variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
def koszulRows (x : ι → R) : Submodule R (ι → R) :=
  Submodule.span R {r | ∃ i j : ι, r = x j • Pi.single i 1 - x i • Pi.single j 1}
private theorem cofactor_cross_zero (M : Matrix ι ι R) (x : ι → R) (a i j : ι)
    (hz : ∀ b, b ≠ a → (M *ᵥ x) b = 0) :
    x j * M.adjugate i a - x i * M.adjugate j a = 0 := by
  let T := M.updateRow a (Pi.single j 1)
  have hT : T *ᵥ x = Pi.single a (x j) := by
    ext b
    by_cases hb : b = a
    · subst b
      simp [T, Matrix.mulVec, dotProduct, Pi.single_apply]
    · simpa [Matrix.mulVec, T, Matrix.updateRow_ne hb, Pi.single_eq_of_ne hb] using hz b hb
  have h := congrArg (fun v => T.adjugate *ᵥ v) hT
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_single] at h
  have hp := congrFun h i
  simpa [T, Matrix.adjugate_apply, Matrix.col, Pi.smul_apply, mul_comm, sub_eq_zero] using hp.symm
private theorem det_koszul_row (M : Matrix ι ι R) (x : ι → R) (a : ι)
    (hz : ∀ b, b ≠ a → (M *ᵥ x) b = 0) (g : ι → R) (hg : g ∈ koszulRows x) :
    (M.updateRow a g).det = 0 := by
  change g ∈ Submodule.span R _ at hg
  rw [← Matrix.cramer_transpose_apply]
  induction hg using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,j,rfl⟩ := hw
    rw [map_sub, map_smul, map_smul]
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
      ← Matrix.adjugate_apply] using cofactor_cross_zero M x a i j hz
  | zero => simp
  | add u v _ _ hu hv => simp [hu,hv]
  | smul c v _ hv => simp [hv]
theorem det_eq_of_koszul_rows (M D : Matrix ι ι R) (x : ι → R)
    (hM : M *ᵥ x = 0) (hD : D *ᵥ x = 0) (hdiff : ∀ a, M a - D a ∈ koszulRows x) :
    M.det = D.det := by
  classical
  let mix (U : Finset ι) : Matrix ι ι R := Matrix.of fun i => if i ∈ U then M i else D i
  have hmix (U : Finset ι) (b : ι) : (mix U *ᵥ x) b = 0 := by
    simp only [Matrix.mulVec, mix, Matrix.of_apply]
    split
    · exact congrFun hM b
    · exact congrFun hD b
  have h (U : Finset ι) : (mix U).det = D.det := by
    induction U using Finset.induction_on with
    | empty => simp [mix]; rfl
    | @insert a U ha ih =>
      have e : mix (insert a U) = (mix U).updateRow a (M a) := by
        ext i j
        by_cases hai : i = a
        · subst i; simp [mix]
        · simp [mix, hai]
      have ea : (mix U).updateRow a (D a) = mix U := by
        have : D a = mix U a := by change D a = if a ∈ U then M a else D a; simp [ha]
        rw [this, Matrix.updateRow_eq_self]
      have hz := det_koszul_row (mix U) x a (fun b _ => hmix U b) _ (hdiff a)
      rw [← Matrix.cramer_transpose_apply, map_sub] at hz
      rw [Pi.sub_apply, sub_eq_zero, Matrix.cramer_transpose_apply, Matrix.cramer_transpose_apply, ea] at hz
      exact e ▸ hz.trans ih
  have hu : mix Finset.univ = M := by ext i j; simp [mix]
  exact hu ▸ h Finset.univ
omit [Fintype ι] in
theorem map_mem_koszulRows (φ : R →+* S) (x g : ι → R) (hg : g ∈ koszulRows x) :
    φ ∘ g ∈ koszulRows (φ ∘ x) := by
  change g ∈ Submodule.span R _ at hg
  induction hg using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,j,rfl⟩ := hw
    apply Submodule.subset_span
    refine ⟨i,j,?_⟩
    ext k
    simp [Pi.single_apply, mul_ite, apply_ite φ]
  | zero =>
    have h0 : φ ∘ (0 : ι → R) = 0 := by ext; simp
    rw [h0]; exact (koszulRows (φ ∘ x)).zero_mem
  | add u v _ _ hu hv =>
    convert (koszulRows (φ ∘ x)).add_mem hu hv using 1
    ext i; simp
  | smul c v _ hv =>
    convert (koszulRows (φ ∘ x)).smul_mem (φ c) hv using 1
    ext i; simp
theorem map_det_eq_of_parameter_system (φ : R →+* S) (x : ι → R) (M D : Matrix ι ι R)
    (hM : ∀ i, φ ((M *ᵥ x) i) = 0) (hMD : M *ᵥ x = D *ᵥ x)
    (hs : ∀ g : ι → R, g ⬝ᵥ x = 0 → g ∈ koszulRows x) :
    φ M.det = φ D.det := by
  rw [φ.map_det, φ.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  refine det_eq_of_koszul_rows _ _ (φ ∘ x) ?_ ?_ ?_
  · ext i; simpa [← φ.map_mulVec] using hM i
  · ext i; simpa [← φ.map_mulVec, ← hMD] using hM i
  · intro i
    have hrow : (M i - D i) ⬝ᵥ x = 0 := by
      rw [sub_dotProduct, sub_eq_zero]
      exact congrFun hMD i
    have he : φ ∘ (M i - D i) = M.map (⇑φ) i - D.map (⇑φ) i := by ext j; simp
    exact he ▸ map_mem_koszulRows φ x (M i - D i) (hs _ hrow)
end Comparison
section Socle
open MvPolynomial
variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
local notation "P" => MvPolynomial ι k
noncomputable def powerBox (e : ι → ℕ) : Ideal P := Ideal.span (Set.range (fun i => X (R:=k) i ^ (e i + 1)))
theorem corner_mul_not_mem_powerBox (e : ι → ℕ) (v : P) (hv : constantCoeff v ≠ 0) :
    v * ∏ i, X i ^ e i ∉ powerBox e := by
  classical
  let τ : ι →₀ ℕ := ∑ i, Finsupp.single i (e i)
  have hτ (i : ι) : τ i = e i := by simp [τ, Finsupp.single_apply]
  have he : ∏ i, (X i ^ e i : P) = monomial τ 1 := by
    simp_rw [X_pow_eq_monomial]
    exact (monomial_sum_one _ _).symm
  let U : Set (ι →₀ ℕ) := Set.range fun i => Finsupp.single i (e i + 1)
  have hU : powerBox (k:=k) e = Ideal.span ((fun p => monomial p (1:k)) '' U) := by
    unfold powerBox U
    simp_rw [X_pow_eq_monomial]
    rw [← Set.range_comp]
    rfl
  rw [hU, he, mem_ideal_span_monomial_image]
  intro h
  have hmem : τ ∈ (v * monomial τ 1).support := by
    rw [mem_support_iff]
    simpa [constantCoeff_eq] using (show coeff ((0 : ι →₀ ℕ) + τ) (v * monomial τ 1) ≠ 0 by
      rw [coeff_mul_monomial, mul_one]
      exact hv)
  obtain ⟨p,⟨i,rfl⟩,hi⟩ := h τ hmem
  have := hi i
  simp [hτ] at this
theorem det_mul_entry_mem {R : Type*} [CommRing R] (C : Matrix ι ι R) (f : ι → R)
    (J : Ideal R) (hJ : ∀ i, (C *ᵥ f) i ∈ J) (i : ι) : C.det * f i ∈ J := by
  have hh : ∑ j, C.adjugate i j * (C *ᵥ f) j ∈ J :=
    J.sum_mem fun j _ => J.mul_mem_left _ (hJ j)
  change (C.adjugate *ᵥ (C *ᵥ f)) i ∈ J at hh
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
theorem transition_det_survives (f : ι → P) (A : Matrix ι ι P)
    (hf : A *ᵥ X = f)
    (hisol : ∀ i, ∃ (e : ℕ) (u : P), constantCoeff u ≠ 0 ∧
      u * X i ^ (e + 1) ∈ Ideal.span (Set.range f))
    (v : P) (hv : constantCoeff v ≠ 0) : v * A.det ∉ Ideal.span (Set.range f) := by
  classical
  have hs (g : ι → P) (hg : g ⬝ᵥ X = 0) : g ∈ koszulRows X := by
    apply (Submodule.span_le.mpr (fun w hw => ?_) : coordinateKoszulSpan ι k ≤ koszulRows X) (coordinateSyzygy_mem_span g hg)
    obtain ⟨⟨i,j⟩,rfl⟩ := hw
    exact Submodule.subset_span ⟨i,j,rfl⟩
  choose e u hu he using hisol
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (he i)
  let C : Matrix ι ι P := Matrix.of c
  let J := powerBox (k:=k) e
  let φ := Ideal.Quotient.mk J
  let D : Matrix ι ι P := Matrix.diagonal fun i => u i * X i ^ e i
  have hC (i : ι) : (C *ᵥ f) i = u i * X i ^ (e i + 1) := by exact hc i
  have hJ (i : ι) : (C *ᵥ f) i ∈ J := by
    rw [hC]
    apply J.mul_mem_left
    exact Ideal.subset_span (Set.mem_range_self i)
  have hCA : (C * A) *ᵥ X = D *ᵥ X := by
    rw [← mulVec_mulVec, hf]
    funext i
    rw [hC]
    simp [D, Matrix.mulVec_diagonal, pow_succ, mul_assoc]
  have hdet := map_det_eq_of_parameter_system φ (X : ι → P) (C * A) D
    (fun i => (Ideal.Quotient.eq_zero_iff_mem).mpr (by simpa [← mulVec_mulVec, hf] using hJ i)) hCA hs
  intro hbad
  obtain ⟨t,ht⟩ := Ideal.mem_span_range_iff_exists_fun.mp hbad
  have hvca : v * (C * A).det ∈ J := by
    rw [Matrix.det_mul, mul_left_comm v, ← ht, Finset.mul_sum]
    exact J.sum_mem fun i _ => by
      rw [mul_left_comm]
      exact J.mul_mem_left _ (det_mul_entry_mem C f J hJ i)
  have hD : v * D.det ∈ J := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change φ (v * D.det) = 0
    rw [map_mul, ← hdet, ← map_mul]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hvca
  rw [show D.det = (∏ i, u i) * (∏ i, X i ^ e i) by simp [D, Finset.prod_mul_distrib], ← mul_assoc] at hD
  exact corner_mul_not_mem_powerBox e _ (by rw [map_mul, map_prod]; exact mul_ne_zero hv (Finset.prod_ne_zero_iff.mpr (fun i _ => hu i))) hD
end Socle
section Separation
open MvPolynomial
variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
local notation "P" => MvPolynomial ι k
noncomputable def originSaturation (I : Ideal P) : Ideal P where
  carrier := {p | ∃ u : P, constantCoeff u ≠ 0 ∧ u * p ∈ I}
  zero_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨u,hu,hp⟩ ⟨v,hv,hq⟩
    refine ⟨u*v, by simpa using mul_ne_zero hu hv, ?_⟩
    have hyd : (u*v)*(p+q) = v*(u*p) + u*(v*q) := by ring
    rw [hyd]; exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hq)
  smul_mem' := by
    rintro a p ⟨u,hu,hp⟩
    exact ⟨u,hu,by rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left _ hp⟩
end Separation
end Erdos1083.Jets
end File_JetDeterminant

section File_Bezoutian
/-  # Bounded-degree divided differences and determinant separators -/
namespace Erdos1083.Bezoutian
open MvPolynomial Finset
variable {ι : Type*} [Fintype ι] {L : Type*} [CommRing L]
private lemma mono_diff (y : ι → L) (c : L) (d : ι →₀ ℕ) :
    ∃ h : ι → MvPolynomial ι L,
      (∀ i, (h i).totalDegree ≤ d.sum (fun _ n ↦ n)) ∧
      monomial d c - C ((eval y) (monomial d c)) = ∑ i, h i * (X i - C (y i)) := by
  classical
  rcases subsingleton_or_nontrivial L with hL | hL
  · exact ⟨0, by simp, Subsingleton.elim _ _⟩
  suffices aux : ∀ (s : ι →₀ ℕ) (k : ℕ), s.sum (fun _ n ↦ n) = k →
      ∃ h : ι → MvPolynomial ι L, (∀ i, (h i).totalDegree ≤ k) ∧
        monomial s c - C ((eval y) (monomial s c)) = ∑ i, h i * (X i - C (y i)) by
    exact aux d _ rfl
  intro s k
  induction k generalizing s with
  | zero =>
    intro hs
    have hm : s = 0 := by
      have hm : Finsupp.toMultiset s = 0 := Multiset.card_eq_zero.mp ((Finsupp.card_toMultiset s).trans hs)
      ext j
      simp [← Finsupp.count_toMultiset s j, hm]
    subst s
    exact ⟨0, by simp, by simp [← C_apply]⟩
  | succ k ih =>
    intro hs
    have hne : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp hne
    have hj' : s j ≠ 0 := by simpa using hj
    let s' := s - Finsupp.single j 1
    have hadd : s' + Finsupp.single j 1 = s := Finsupp.sub_add_single_one_cancel hj'
    have hs' : s'.sum (fun _ n ↦ n) = k := by
      rw [← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hs
      simpa using hs
    obtain ⟨h,hdeg,heq⟩ := ih s' hs'
    refine ⟨fun i => h i * X j + if i = j then C ((eval y) (monomial s' c)) else 0, ?_, ?_⟩
    · intro i
      apply (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simpa [Nat.succ_eq_add_one] using hdeg i)
      · split <;> simp
    · simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' _ j, if_pos (Finset.mem_univ _), ← hadd, monomial_add_single, pow_one,
        map_mul, eval_X, map_mul]
      have he : (∑ i, h i * X j * (X i - C (y i))) =
          (monomial s' c - C ((eval y) (monomial s' c))) * X j := by
        rw [heq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi; ring
      rw [he]; ring
lemma exists_dividedDifference (y : ι → L) (f : MvPolynomial ι L) :
    ∃ h : ι → MvPolynomial ι L,
      (∀ i, (h i).totalDegree ≤ f.totalDegree) ∧
      f - C ((eval y) f) = ∑ i, h i * (X i - C (y i)) := by
  classical
  choose H hdeg heq using fun s : ι →₀ ℕ => mono_diff y (coeff s f) s
  refine ⟨fun i => ∑ s ∈ f.support, H s i, ?_, ?_⟩
  · intro i
    exact (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun s hs =>
      (hdeg s i).trans (le_totalDegree hs)
  · calc
      f - C ((eval y) f) = ∑ s ∈ f.support, (monomial s (coeff s f) -
            C ((eval y) (monomial s (coeff s f)))) := by
        rw [Finset.sum_sub_distrib, support_sum_monomial_coeff, ← map_sum, ← map_sum,
          support_sum_monomial_coeff]
      _ = _ := by simp_rw [heq, Finset.sum_mul]; rw [Finset.sum_comm]
lemma totalDegree_det_le [DecidableEq ι] {σ : Type*} (A : Matrix ι ι (MvPolynomial σ L)) (D : ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ D) : A.det.totalDegree ≤ Fintype.card ι * D := by
  classical
  rw [Matrix.det_apply]
  apply (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hh : (∏ i, A (π i) i).totalDegree ≤ Fintype.card ι * D :=
    (totalDegree_finsetProd _ _).trans <| calc
      _ ≤ ∑ _i : ι, D := Finset.sum_le_sum (fun i _ => hA (π i) i)
      _ = _ := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simpa [h] using hh
noncomputable def coeffPost {K : Type*} [Field K] [Algebra K L] {σ : Type*}
    (φ : L →ₗ[K] K) (p : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ d ∈ p.support, monomial d (φ (p.coeff d))
lemma coeffPost_totalDegree_le {K : Type*} [Field K] [Algebra K L] {σ : Type*}
    (φ : L →ₗ[K] K) (p : MvPolynomial σ L) : (coeffPost φ p).totalDegree ≤ p.totalDegree := by
  apply (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun d hd =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
lemma eval_coeffPost {K : Type*} [Field K] [Algebra K L] {σ : Type*}
    (q : σ → K) (φ : L →ₗ[K] K) (p : MvPolynomial σ L) :
    eval q (coeffPost φ p) = φ (eval (algebraMap K L ∘ q) p) := by
  classical
  unfold coeffPost
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro d hd
  change φ (coeff d p) * (∏ j ∈ d.support, q j ^ d j) =
      φ ((coeff d p) * (∏ j ∈ d.support, algebraMap K L (q j) ^ d j))
  simp only [← map_pow, ← map_prod]
  rw [mul_comm (coeff d p), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end Erdos1083.Bezoutian
end File_Bezoutian

section File_IsolatedLocalizer
/-  # Separating an isolated component in an affine fiber -/
namespace Erdos1083.Jets
theorem exists_minimalPrime_separator {R : Type*} [CommSemiring R] [IsNoetherianRing R]
    {I P : Ideal R} (hP : P ∈ I.minimalPrimes) :
    ∃ u ∉ P, ∀ Q ∈ I.minimalPrimes, Q ≠ P → u ∈ Q := by
  classical
  let S : Set (Ideal R) := I.minimalPrimes \ {P}
  let _ : Fintype S := (I.finite_minimalPrimes_of_isNoetherianRing R).sdiff.fintype
  have he (Q : S) : ∃ u ∈ Q.val, u ∉ P := by
    apply SetLike.not_le_iff_exists.mp
    intro h
    have hm : Q.val ∈ I.minimalPrimes := Q.property.1
    exact Q.property.2 (le_antisymm h (hP.2 hm.1 h))
  choose f hmem hnmem using he
  have : P.IsPrime := hP.isPrime
  refine ⟨∏ Q : S, f Q, ?_, ?_⟩
  · intro h
    obtain ⟨Q,_,hq⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hnmem Q hq
  · intro Q hq hne
    let q : S := ⟨Q,hq,hne⟩
    exact Q.mem_of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_univ q)) (hmem q)
open MvPolynomial
theorem exists_common_power_mem {R ι : Type*} [CommSemiring R] [Finite ι]
    (I : Ideal R) (x : ι → R) (hx : ∀ i, x i ∈ I.radical) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, x i ^ m ∈ I := by
  classical
  let _ := Fintype.ofFinite ι
  have he : ∀ i, ∃ e : ℕ, x i ^ e ∈ I := hx
  choose e he using he
  refine ⟨(∑ i, e i) + 1, Nat.succ_pos _, fun i ↦ I.pow_mem_of_pow_mem (he i) ?_⟩
  exact (Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_succ _)
theorem exists_cleared_powers_of_minimalPrime {R ι : Type*} [CommSemiring R] [Finite ι]
    [IsNoetherianRing R] {I P : Ideal R} (hP : P ∈ I.minimalPrimes)
    (x : ι → R) (hx : ∀ i, x i ∈ P) :
    ∃ (m : ℕ) (v : R), 0 < m ∧ v ∉ P ∧ ∀ i, v * x i ^ m ∈ I := by
  obtain ⟨u,hu,hs⟩ := exists_minimalPrime_separator hP
  have hu' (i : ι) : u * x i ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    by_cases h : Q = P
    · subst Q; exact P.mul_mem_left _ (hx i)
    · exact Q.mul_mem_right _ (hs _ hQ h)
  obtain ⟨m,hm,hm'⟩ := exists_common_power_mem I _ hu'
  refine ⟨m,u^m,hm,fun h ↦ hu (hP.isPrime.mem_of_pow_mem _ h),fun i ↦ ?_⟩
  simpa [mul_pow] using hm' i
theorem exists_cleared_coordinate_powers_of_minimalPrime {k σ : Type*} [Field k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} {p : σ → k}
    (hp : vanishingIdeal k {p} ∈ I.minimalPrimes) :
    ∃ (m : ℕ) (v : MvPolynomial σ k), 0 < m ∧ eval p v ≠ 0 ∧
      ∀ i, v * (X i - C (p i)) ^ m ∈ I := by
  have h (i : σ) : X i - C (p i) ∈ vanishingIdeal k {p} := by simp
  obtain ⟨m,v,hm,hn,hmem⟩ := exists_cleared_powers_of_minimalPrime hp _ h
  exact ⟨m,v,hm, by simpa only [mem_vanishingIdeal_singleton_iff, aeval_eq_eval] using hn, hmem⟩
end Erdos1083.Jets
end File_IsolatedLocalizer

section File_JetSeparator
/-  # Bounded-degree separators from the local Bézoutian -/
namespace Erdos1083.Jets
open Matrix MvPolynomial
variable {ι k τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [Field k]
local notation "P" => MvPolynomial ι k
omit [Fintype τ] in
theorem exists_separator_functional_on (f : ι → P) (F : (ι → k) → Matrix ι ι P)
    (S : Set (ι → k)) (hS : 0 ∈ S)
    (hF : ∀ q ∈ S, F q *ᵥ (fun j => C (q j) - X j) = -f)
    (hisol : ∀ i, ∃ (e : ℕ) (u : P), constantCoeff u ≠ 0 ∧
      u * X i ^ (e+1) ∈ Ideal.span (Set.range f)) :
    ∃ L : P →ₗ[k] k, L (F 0).det = 1 ∧
      ∀ q ∈ S, q ≠ 0 → L (F q).det = 0 := by
  classical
  let I := Ideal.span (Set.range f)
  let J := originSaturation I
  have h0 : F 0 *ᵥ X = f := by
    have h0F := hF 0 hS
    have e : (fun j => C ((0 : ι → k) j) - X (R:=k) j) = -X := by ext1 j; simp
    rw [e, Matrix.mulVec_neg] at h0F
    exact neg_injective h0F
  have hn : (F 0).det ∉ J := by
    rintro ⟨u,hu,hi⟩
    exact transition_det_survives f (F 0) h0 hisol u hu hi
  let π := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hp : π (F 0).det ≠ 0 := (Ideal.Quotient.eq_zero_iff_mem).not.mpr hn
  obtain ⟨ell,hell⟩ := Module.Projective.exists_dual_eq_one k hp
  refine ⟨ell.comp π, hell, ?_⟩
  intro q hz hq
  obtain ⟨j,hj⟩ : ∃ j, q j ≠ 0 := by contrapose! hq; exact funext hq
  let v : ι → P := fun i => C (q i) - X i
  have hIv (i : ι) : (F q *ᵥ v) i ∈ I := by
    have := congrFun (hF q hz) i
    change (F q *ᵥ (fun j => C (q j) - X j)) i ∈ I
    rw [this]; exact I.neg_mem (Ideal.subset_span (Set.mem_range_self _))
  have hj' : constantCoeff (v j) ≠ 0 := by simpa [v] using hj
  have hvan : (F q).det ∈ J :=
    ⟨v j, hj', by rw [mul_comm]; exact det_mul_entry_mem (F q) v I hIv j⟩
  have hp' : π (F q).det = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hvan
  simp [LinearMap.comp_apply, hp']
theorem exists_rectangular_functional
    (f : τ → P) (F : (ι → k) → Matrix τ ι P) (S : Set (ι → k)) (p : ι → k) (hp : p ∈ S)
    (hF : ∀ q ∈ S, F q *ᵥ (fun j => C (q j) - X j) = -f)
    (B : Matrix ι τ P) (m : ℕ) (u : P) (hu : eval p u ≠ 0)
    (hB : ∀ i, (B *ᵥ f) i = u * (X i - C (p i)) ^ (m + 1)) :
    ∃ L : P →ₗ[k] k, L (B * F p).det = 1 ∧ ∀ q ∈ S, q ≠ p → L (B * F q).det = 0 := by
  classical
  let φ : P →ₐ[k] P := aeval fun i => X i + C (p i)
  let ψ : P →+* P := φ.toRingHom
  have hφX (i : ι) : ψ (X i) = X i + C (p i) := aeval_X _ _
  have hφC (c : k) : ψ (C c) = C c := aeval_C _ _
  let f' : ι → P := fun i => ψ ((B *ᵥ f) i)
  have hclr (i : ι) : f' i = ψ u * X i ^ (m+1) := by
    simp only [f', hB, map_mul, map_pow, map_sub, hφX, hφC, add_sub_cancel_right]
  have hφu : constantCoeff (ψ u) ≠ 0 := by
    have hf : eval 0 (ψ u) = eval p u := by
      change aeval (R:=k) (0 : ι → k) (aeval (fun i => X (R:=k) i + C (p i)) u) = _
      rw [comp_aeval_apply]
      simp only [map_add, aeval_X, Pi.zero_apply, aeval_C, Algebra.algebraMap_self_apply, zero_add]
      rfl
    simpa only [eval_zero, RingHom.comp_apply] using hf.trans_ne hu
  let T : Set (ι → k) := {y | y + p ∈ S}
  let G (y : ι → k) : Matrix ι ι P := ψ.mapMatrix (B * F (y+p))
  have hg (y : ι → k) (hy : y ∈ T) : G y *ᵥ (fun j => C (y j) - X j) = -f' := by
    let z : ι → P := fun j => C ((y+p) j) - X j
    have hz : ψ ∘ z = fun j => C (y j) - X j := by
      ext1 j; simp only [Function.comp_apply,z,map_sub,hφX,hφC,Pi.add_apply,map_add]; ring
    have hh : (B * F (y+p)) *ᵥ z = -(B *ᵥ f) := by
      rw [← mulVec_mulVec, show F (y+p) *ᵥ z = -f from hF _ hy, mulVec_neg]
    rw [← hz]
    ext1 i
    rw [show G y = (B * F (y+p)).map ψ from ψ.mapMatrix_apply _, ← ψ.map_mulVec, hh]
    simp [f']
  have hpow (i : ι) : ∃ (e : ℕ) (v : P), constantCoeff v ≠ 0 ∧
      v * X i ^ (e+1) ∈ Ideal.span (Set.range f') :=
    ⟨m,ψ u,hφu,hclr i ▸ Ideal.subset_span (Set.mem_range_self i)⟩
  obtain ⟨L,hp',hs'⟩ := exists_separator_functional_on f' G T
    (show 0 ∈ T by change 0+p ∈ S; simpa using hp) hg hpow
  refine ⟨L.comp φ.toLinearMap, ?_, ?_⟩
  · change L (ψ _) = 1
    simpa only [G, zero_add, ← RingHom.map_det] using hp'
  · intro q hq hn
    have hT : q-p ∈ T := by change q-p+p ∈ S; simpa using hq
    change L (ψ _) = 0
    simpa only [G, sub_add_cancel, ← RingHom.map_det] using hs' _ hT (sub_ne_zero.mpr hn)
open Erdos1083.Bezoutian
theorem bounded_separator_of_isolated (f : τ → P) (D : ℕ) (hD : ∀ i, (f i).totalDegree ≤ D)
    {p : ι → k} (hp : vanishingIdeal k {p} ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ∃ g : P, g.totalDegree ≤ Fintype.card ι * D ∧ eval p g = 1 ∧
      ∀ q ∈ zeroLocus k (Ideal.span (Set.range f)), q ≠ p → eval q g = 0 := by
  classical
  obtain ⟨m,u,hm,hu,hpow⟩ := exists_cleared_coordinate_powers_of_minimalPrime hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  choose B hB using fun i => Ideal.mem_span_range_iff_exists_fun.mp (hpow i)
  let BG : Matrix ι τ P := Matrix.of B
  let S := zeroLocus k (Ideal.span (Set.range f))
  have hS : p ∈ S := fun h hh => (mem_vanishingIdeal_singleton_iff p h).mp (hp.le hh)
  let A := MvPolynomial ι P
  choose H degH eqH using fun i => exists_dividedDifference (X : ι → P) (MvPolynomial.map C (f i))
  let F (q : ι → k) : Matrix τ ι P := Matrix.of fun i j => eval (C ∘ q) (H i j)
  have hF (q) (hq : q ∈ S) : F q *ᵥ (fun j => C (q j) - X j) = -f := by
    funext i
    have hq' : eval q (f i) = 0 := hq (f i) (Ideal.subset_span (Set.mem_range_self i))
    have hh := congrArg (eval (C ∘ q)) (eqH i)
    have hy : eval (X : ι → P) (MvPolynomial.map C (f i)) = f i := by
      rw [eval_map]; exact aeval_X_left_apply _
    change (∑ j, eval (C ∘ q) (H i j) * (C (q j) - X j)) = -(f i)
    simpa only [hy, map_sub, eval_C, ← map_eval, hq', map_zero, zero_sub, map_sum,
      map_mul, eval_X, Function.comp_apply] using hh.symm
  obtain ⟨L,hL,hq⟩ := exists_rectangular_functional f F S p hS hF BG m u hu (fun i => hB i)
  let M : Matrix ι ι A := (BG.map (C : P →+* A)) * (Matrix.of H)
  have hM (i j) : (M i j).totalDegree ≤ D := by
    change (∑ l, C (B i l) * H l j).totalDegree ≤ D
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (degH l j).trans ((Finset.sup_mono (MvPolynomial.support_map_subset C (f l))).trans (hD l))
  have heval (q : ι → k) : eval (algebraMap k P ∘ q) M.det = (BG * F q).det := by
    rw [RingHom.map_det]
    congr 1
    ext1 i j
    change eval (C ∘ q) (∑ l, C (B i l) * H l j) = ∑ l, B i l * eval (C ∘ q) (H l j)
    simp only [map_sum, map_mul, eval_C]
  refine ⟨coeffPost L M.det, (coeffPost_totalDegree_le _ _).trans (totalDegree_det_le _ D hM),?_,?_⟩
  · rw [eval_coeffPost, heval, hL]
  · intro q hqs hn
    rw [eval_coeffPost,heval,hq q hqs hn]
end Erdos1083.Jets
end File_JetSeparator

section File_PlaneCISelectors
/-  # Interpolation on a plane complete intersection -/
namespace Erdos1083.PlaneCISelectors
open MvPolynomial
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial (Fin 2) k
private lemma no_three (p q r s : PrimeSpectrum R) (ha : p<q) (hb : q<r) (hc : r<s) : False := by
  let A : LTSeries (PrimeSpectrum R) := RelSeries.singleton _ p
  let B : LTSeries (PrimeSpectrum R) := A.snoc q ha
  have eB : B.last = q := RelSeries.last_snoc A q ha
  let C : LTSeries (PrimeSpectrum R) := B.snoc r (show B.last < r from eB ▸ hb)
  have eC : C.last = r := RelSeries.last_snoc _ _ _
  let D : LTSeries (PrimeSpectrum R) := C.snoc s (show C.last < s from eC ▸ hc)
  have hh := Order.LTSeries.length_le_krullDim D
  change ((3:ℕ) : WithBot ℕ∞) ≤ ringKrullDim R at hh
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field] at hh
  norm_num at hh
theorem minimalPrime_of_no_common_factor (f g : R) (hf : f ≠ 0)
    (hc : ∀h : R, Irreducible h → h ∣ f → ¬h ∣ g) {p : Fin 2 → k}
    (hfp : eval p f = 0) (hgp : eval p g = 0) :
    vanishingIdeal k {p} ∈ (Ideal.span ({f,g} : Set R)).minimalPrimes := by
  classical
  let m : Ideal R := vanishingIdeal k {p}
  have hm : m.IsPrime := (inferInstance : (vanishingIdeal k {p}).IsPrime)
  have hI : Ideal.span ({f,g} : Set R) ≤ m := by
    apply Ideal.span_le.mpr
    intro a ha
    rcases ha with rfl | ha
    · exact (mem_vanishingIdeal_singleton_iff _ _).mpr hfp
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact (mem_vanishingIdeal_singleton_iff _ _).mpr hgp
  refine ⟨⟨hm,hI⟩,?_⟩
  rintro Q ⟨hQ,hIQ⟩ hQm
  by_contra hn
  have hlt : Q < m := lt_of_le_not_ge hQm hn
  obtain ⟨t,hti,hta⟩ := WfDvdMonoid.exists_factors f hf
  have hh' := Q.mem_of_dvd hta.dvd' (hIQ (Ideal.subset_span (by simp : f ∈ ({f,g} : Set R))))
  obtain ⟨h,hmem,hhQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).mp hh'
  have hhi := hti h hmem
  have hpr : (Ideal.span {h}).IsPrime := (Ideal.span_singleton_prime hhi.ne_zero).mpr hhi.prime
  have hp0 : (⊥ : Ideal R) < Ideal.span {h} := bot_lt_iff_ne_bot.mpr
    (fun he => hhi.ne_zero (Ideal.span_singleton_eq_bot.mp he))
  have hpQ : Ideal.span {h} < Q := by
    refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem Q).mpr hhQ) (fun he => ?_)
    exact hc h hhi ((Multiset.dvd_prod hmem).trans hta.dvd) (Ideal.mem_span_singleton.mp
      (he (hIQ (Ideal.subset_span (by simp : g ∈ ({f,g}:Set R))))))
  exact no_three ⟨⊥,Ideal.isPrime_bot⟩ ⟨_,hpr⟩ ⟨Q,hQ⟩ ⟨m,hm⟩ hp0 hpQ hlt
theorem exists_selector (f g : R) (hf : f ≠ 0) (hc : ∀h : R, Irreducible h → h ∣ f → ¬h ∣ g)
    {D : ℕ} (hdf : f.totalDegree ≤ D) (hdg : g.totalDegree ≤ D) {p : Fin 2 → k}
    (hfp : eval p f = 0) (hgp : eval p g = 0) :
    ∃ T : R, T.totalDegree ≤ 2*D ∧ eval p T = 1 ∧
      ∀ q : Fin 2 → k, eval q f = 0 → eval q g = 0 → q ≠ p → eval q T = 0 := by
  classical
  let F : Fin 2 → R := ![f,g]
  have hr : Set.range F = ({f,g} : Set R) := Matrix.range_cons_cons_empty f g ![]
  have hp := minimalPrime_of_no_common_factor f g hf hc hfp hgp
  have hD (i : Fin 2) : (F i).totalDegree ≤ D := by fin_cases i <;> assumption
  obtain ⟨T,hT,h1,h0⟩ := Jets.bounded_separator_of_isolated F D hD (p:=p) (hr.symm ▸ hp)
  refine ⟨T,by simpa using hT,h1,fun q hqf hqg hne => h0 q ?_ hne⟩
  rw [hr,zeroLocus_span]; intro h hh
  rcases hh with rfl | hh
  · exact hqf
  · obtain rfl := Set.mem_singleton_iff.mp hh; exact hqg
end Erdos1083.PlaneCISelectors
end File_PlaneCISelectors

section File_PhysicalRank
/-  # Physical rank from a curve occupancy bound -/
namespace Erdos1083.PhysicalRank
open MvPolynomial Finset Module Erdos1083.BaseSupport Erdos1083.Hilbert
variable {K σ α : Type*} [Field K] [Fintype σ]
local notation "Pols" => MvPolynomial σ K
noncomputable def pointIdeal (x : σ → K) : Ideal Pols := RingHom.ker (aeval x)
omit [Fintype σ] in
lemma pointIdeal_prime (x : σ → K) : (pointIdeal x).IsPrime := RingHom.ker_isPrime (aeval x)
omit [Fintype σ] in
lemma eq_of_pointIdeal_le {x y : σ → K} (h : pointIdeal x ≤ pointIdeal y) : x = y := by
  funext i
  have h0 : X i - C (x i) ∈ pointIdeal x := by change aeval x _ = _; simp
  have h1 : aeval y (X i - C (x i)) = 0 := h h0
  exact (sub_eq_zero.mp (by simpa using h1 : y i - x i = 0)).symm
noncomputable def sites (z : α → σ → K) (P : Finset α) (Q : Ideal Pols) : Finset α := by
  classical
  exact P.filter fun a ↦ Q ≤ pointIdeal (z a)
omit [Fintype σ] in
@[simp] lemma mem_sites {z : α → σ → K} {P : Finset α} {Q : Ideal Pols} {a : α} :
    a ∈ sites z P Q ↔ a ∈ P ∧ Q ≤ pointIdeal (z a) := by
  classical
  exact Finset.mem_filter
def CurveCap (z : α → σ → K) (P : Finset α) (B : ℕ) : Prop :=
  ∀ Q : Ideal Pols, Q.IsPrime → Erdos1083.Affine.dim K Q = 1 →
    (sites z P Q).card ≤ B * Erdos1083.Affine.degree Q
def SliceBound (K σ : Type*) [Field K] [Fintype σ] (D C : ℕ) : Prop :=
  ∀ (I : Ideal (MvPolynomial σ K)) (F : Finset (MvPolynomial σ K)),
    I = Ideal.span (F : Set (MvPolynomial σ K)) → (∀ f ∈ F, f.totalDegree ≤ D) →
    ∀ (U : Finset (Ideal (MvPolynomial σ K))) (j : ℕ),
    (∀ Q ∈ U, Q ∈ I.minimalPrimes ∧ Erdos1083.Affine.dim K Q = j) →
    (∑ Q ∈ U, Erdos1083.Affine.degree Q) * (D+j).choose j ≤
      Erdos1083.BezoutCut.hilb (⨅ q : U, q.val) (C*D)
lemma dim_le (Q : Ideal Pols) : Erdos1083.Affine.dim K Q ≤ Fintype.card σ := by
  have h := trdeg_le_of_surjective (Ideal.Quotient.mkₐ K Q) (Ideal.Quotient.mkₐ_surjective K Q)
  have h' := Cardinal.toNat_le_toNat h (trdeg_lt_aleph0_of_finiteType (R := K) (S := Pols))
  simpa [Erdos1083.Affine.dim] using h'
lemma maximal_of_dim_zero {Q : Ideal Pols} [Q.IsPrime] (h : Erdos1083.Affine.dim K Q = 0) :
    Q.IsMaximal := by
  let R := Pols ⧸ Q
  have hnat : (Algebra.trdeg K R).toNat = 0 := h
  have hdeg := (Cardinal.toNat_eq_zero.mp hnat).resolve_right
    (not_le_of_gt (trdeg_lt_aleph0_of_finiteType (R := K) (S := R)))
  let : Algebra.IsAlgebraic K R := trdeg_eq_zero_iff.mp hdeg
  let : Algebra.IsIntegral K R := Algebra.isAlgebraic_iff_isIntegral.mp ‹_›
  exact Ideal.Quotient.maximal_of_isField Q (isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K))
lemma degree_pos {Q : Ideal Pols} [Q.IsPrime] (hu : Erdos1083.Affine.Upper Q (Erdos1083.Affine.degree Q)) :
    0 < Erdos1083.Affine.degree Q := by
  let U := filteredImage (Ideal.Quotient.mkₐ K Q) 0
  have h1 : (1 : Pols ⧸ Q) ∈ U :=
    ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp), map_one (Ideal.Quotient.mkₐ K _)⟩
  let : Module.Free K U := Module.Free.of_divisionRing K U
  have hr : 0 < finrank K U := (Module.finrank_pos_iff_of_free K U).mpr <| (nontrivial_iff_exists_ne (0 : U)).mpr
    ⟨⟨1,h1⟩, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩
  have h := hu 0
  change finrank K U ≤ _ at h
  simpa using hr.trans_le h
lemma zero_sites_le [DecidableEq α] (z : α → σ → K) (P : Finset α) (Q : Ideal Pols) [Q.IsPrime]
    (hd : Erdos1083.Affine.dim K Q = 0) (m : ℕ)
    (hm : ∀ a ∈ P, ((sites z P (pointIdeal (z a))).card ≤ m)) :
    (sites z P Q).card ≤ m := by
  classical
  by_cases he : (sites z P Q).Nonempty
  · obtain ⟨a,ha⟩ := he
    obtain ⟨hp,hQ⟩ := mem_sites.mp ha
    have h := (maximal_of_dim_zero hd).eq_of_le (pointIdeal_prime (z a)).ne_top hQ
    rw [h]; exact hm a hp
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]
lemma hilb_mono_ideal {I Q : Ideal Pols} (h : I ≤ Q) (n : ℕ) :
    Erdos1083.BezoutCut.hilb Q n ≤ Erdos1083.BezoutCut.hilb I n := by
  apply imageHilbert_le_of_ker_le (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K Q) n
  intro f _
  simpa only [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] using (@h f)
def rankConstant (d C : ℕ) : ℕ := 2 * (d+1) * d.factorial * (C*(d+1)+1)^d
theorem rank_le (z : α → σ → K) (P T : Finset α) (hTP : T ⊆ P)
    {D k B C : ℕ} (hD : 0 < D) (hk : 0 < k) (hB : B ≤ k*D) (hsize : T.card ≤ 2*k*D^2)
    (hcurve : CurveCap z P B) (hfib : ∀ a ∈ P, (sites z P (pointIdeal (z a))).card ≤ 2)
    (hu : ∀ Q : Ideal Pols, Q.IsPrime → Erdos1083.Affine.Upper Q (Erdos1083.Affine.degree Q))
    (hslice : SliceBound K σ D C) :
    T.card ≤ (rankConstant (Fintype.card σ) C * k) *
      finrank K (Submodule.span K ((fun a ↦ row D (z a)) '' (T : Set α))) := by
  classical
  let d := Fintype.card σ
  let φ := cloud (fun a : T ↦ z a.val)
  let I := baseIdeal φ D
  let m := fun a ↦ pointIdeal (z a)
  let j := Erdos1083.Affine.dim K (S := Pols)
  let deg := Erdos1083.Affine.degree (k := K) (σ := σ)
  have hcar (a) (ha : a ∈ T) : RingHom.ker φ ≤ m a := by
    intro f hf; exact congr_fun (show φ f = 0 from hf) ⟨a,ha⟩
  have hdim (Q) (_ : Q ∈ components I) : j Q ≤ d := dim_le Q
  obtain ⟨F,hF,hI⟩ := baseIdeal_generators φ D
  have hbudget (r) (_ : r ≤ d) : (∑ Q ∈ components I with j Q = r, deg Q) *
      (D+r).choose r ≤ imageHilbert (Ideal.Quotient.mkₐ K I) (C*D) := by
    let U := (components I).filter (fun Q ↦ j Q = r)
    have hU (Q) (h : Q ∈ U) : Q ∈ I.minimalPrimes ∧ j Q = r :=
      ⟨(mem_components I Q).mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    have hb := hslice I F hI (fun f hf ↦ (hF f hf).1) U r hU
    exact hb.trans (hilb_mono_ideal (le_iInf fun q : U ↦ (hU q.val q.property).1.le) _)
  have hocc (Q) (hQ : Q ∈ components I) : (eligible I j T m Q).card * 1 ≤
      2*k * (deg Q * D^j Q) := by
    rw [mul_one]
    have hprime := ((mem_components ..).mp hQ).isPrime
    have epos := degree_pos (hu Q hprime)
    have hsub : eligible I j T m Q ⊆ sites z P Q := fun a ha ↦
      mem_sites.mpr ⟨hTP ((mem_eligible ..).mp ha).1, ((mem_eligible ..).mp ha).2.1⟩
    by_cases h0 : j Q = 0
    · have h := (Finset.card_le_card hsub).trans (zero_sites_le z P Q h0 2 hfib)
      rw [h0, pow_zero, mul_one]
      have hp : 0 < k * deg Q := Nat.mul_pos hk epos
      rw [Nat.mul_assoc]
      omega
    by_cases h1 : j Q = 1
    · have h := (Finset.card_le_card hsub).trans (hcurve Q hprime h1)
      rw [h1, pow_one]
      exact h.trans <| (Nat.mul_le_mul_right _ hB).trans <| by
        dsimp only [deg]; nlinarith
    · have h2 : 2 ≤ j Q := by omega
      have hs : eligible I j T m Q ⊆ T := fun a ha ↦ ((mem_eligible ..).mp ha).1
      refine ((Finset.card_le_card hs).trans hsize).trans <| Nat.mul_le_mul_left _ ?_
      exact (Nat.pow_le_pow_right hD h2).trans (Nat.le_mul_of_pos_left _ epos)
  have h := base_rank_bound φ D C d (2*k) 1 j deg T m (fun a _ ↦ pointIdeal_prime (z a))
    hcar hdim hbudget hocc
  rw [mul_one, cloud_hilbert_eq_row_rank] at h
  rw [Set.image_eq_range]
  refine h.trans_eq ?_
  congr 1
  unfold rankConstant
  dsimp only [d]
  ring
end Erdos1083.PhysicalRank
end File_PhysicalRank

section File_PhysicalReal
/-  # Real physical packets and scalar extension of evaluation rank -/
namespace Erdos1083.PhysicalRank
open MvPolynomial Module Finset Erdos1083.Hilbert Erdos1083.BaseSupport
variable {K L σ α : Type*} [Field K] [Field L] [Algebra K L] [Fintype σ]
theorem cloud_base_change_le (z : α → σ → K) (D : ℕ) :
    imageHilbert (cloud (fun a ↦ algebraMap K L ∘ z a)) D ≤ imageHilbert (cloud z) D := by
  classical
  let U := filteredImage (cloud z) D
  let b := Module.finBasis K U
  let g : U →ₗ[K] (α → L) := (LinearMap.pi fun a : α ↦
    (Algebra.linearMap K L).comp (LinearMap.proj a)).comp U.subtype
  let v := fun i ↦ g (b i)
  let W := Submodule.span L (Set.range v)
  have hg (x : U) : g x ∈ W := by
    rw [← b.sum_repr x, map_sum]
    refine W.sum_mem (fun i _ ↦ ?_)
    rw [map_smul, ← IsScalarTower.algebraMap_smul L]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hle : filteredImage (cloud (fun a ↦ algebraMap K L ∘ z a)) D ≤ W := by
    unfold filteredImage
    rw [Submodule.map_le_iff_le_comap, restrictTotalDegree, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    change cloud (fun a ↦ algebraMap K L ∘ z a) (monomial m 1) ∈ W
    have hmk : monomial m (1 : K) ∈ restrictTotalDegree σ K D := by
      rw [restrictTotalDegree, monomial_mem_restrictSupport]; exact Or.inl hm
    let u : U := ⟨cloud z (monomial m 1), ⟨monomial m 1, hmk, rfl⟩⟩
    have he : cloud (fun a ↦ algebraMap K L ∘ z a) (monomial m 1) = g u := by
      funext a
      change aeval (algebraMap K L ∘ z a) (monomial m (1:L)) = algebraMap K L (aeval (z a) (monomial m (1:K)))
      simp only [aeval_monomial, map_one, one_mul, Finsupp.prod, Function.comp_apply, map_prod, map_pow]
    rw [he]; exact hg u
  let : Module.Finite L W := Module.Finite.span_of_finite L (Set.finite_range v)
  have hv := finrank_range_le_card (R := L) v
  change finrank L W ≤ Fintype.card (Fin (finrank K U)) at hv
  rw [Fintype.card_fin] at hv
  exact (Submodule.finrank_mono hle).trans hv
def RealCurveCap (K : Type*) [Field K] [Algebra ℝ K]
    (z : α → σ → ℝ) (P : Finset α) (B : ℝ) : Prop :=
  ∀ Q : Ideal (MvPolynomial σ K), Q.IsPrime → Erdos1083.Affine.dim K Q = 1 →
    ((sites (fun a ↦ algebraMap ℝ K ∘ z a) P Q).card : ℝ) ≤ B * (Erdos1083.Affine.degree Q : ℝ)
theorem rank_real (L : Type*) [Field L] [Algebra ℝ L] (z : α → σ → ℝ) (P T : Finset α) (hTP : T ⊆ P)
    {D k C : ℕ} {B : ℝ} (hD : 0 < D) (hk : 0 < k) (hB : B ≤ (k : ℝ)*D) (hsize : T.card ≤ 2*k*D^2)
    (hcurve : RealCurveCap L z P B) (hfib : ∀ a ∈ P, (sites z P (pointIdeal (z a))).card ≤ 2)
    (hu : ∀ Q : Ideal (MvPolynomial σ L), Q.IsPrime → Erdos1083.Affine.Upper Q (Erdos1083.Affine.degree Q))
    (hslice : SliceBound L σ D C) :
    T.card ≤ (rankConstant (Fintype.card σ) C*k) * finrank ℝ (Submodule.span ℝ ((fun a ↦ row D (z a)) '' (T : Set α))) := by
  classical
  let x := fun a ↦ algebraMap ℝ L ∘ z a
  have hcurve' : CurveCap x P (k*D) := by
    intro Q hQ h1
    have h := (hcurve Q hQ h1).trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))
    exact_mod_cast h
  have hfib' (a) (ha : a ∈ P) : (sites x P (pointIdeal (x a))).card ≤ 2 := by
    refine (card_le_card (t := sites z P (pointIdeal (z a))) ?_).trans (hfib a ha)
    intro b hb
    obtain ⟨hb,e⟩ := mem_sites.mp hb
    have eab := eq_of_pointIdeal_le e
    have ez : z a = z b := funext fun j ↦ (algebraMap ℝ L).injective (congrFun eab j)
    exact mem_sites.mpr ⟨hb, ez ▸ le_rfl⟩
  have h := rank_le x P T hTP hD hk (le_rfl : k*D ≤ k*D) hsize hcurve' hfib' hu hslice
  rw [Set.image_eq_range] at h ⊢
  have hLift := cloud_base_change_le (L := L) (fun i:T ↦ z i) D
  rw [cloud_hilbert_eq_row_rank, cloud_hilbert_eq_row_rank] at hLift
  exact h.trans (Nat.mul_le_mul_left _ hLift)
end Erdos1083.PhysicalRank
end File_PhysicalReal

section File_PhysicalCharts
/-  # Exact physical chart rank bounds on Euclidean space and the unit sphere -/
namespace Erdos1083.PhysicalRank
open MvPolynomial Finset Module Erdos1083.BaseSupport
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def gnomonic {d : ℕ} (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (p : E (d+1)) : Fin d → ℝ :=
  ((R p) 0)⁻¹ • fun i ↦ (R p) i.succ
lemma gnomonic_eq_or_neg {d : ℕ} (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) {p q : E (d+1)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hp' : (R p) 0 ≠ 0) (hq' : (R q) 0 ≠ 0)
    (he : gnomonic R p = gnomonic R q) : p = q ∨ p = -q := by
  let t := (R p) 0 / (R q) 0
  have ht : R p = t • R q := by
    apply PiLp.ext
    intro i; induction i using Fin.cases with
    | zero => change _ = ((R p) 0 / (R q) 0) * _; field_simp; rfl
    | succ j =>
      have := congrFun he j
      change ((R p) 0)⁻¹ * (R p) j.succ = ((R q) 0)⁻¹ * (R q) j.succ at this
      change _ = ((R p) 0 / (R q) 0) * (R q) j.succ
      field_simp at this ⊢; nlinarith
  have hn := congrArg norm ht
  rw [norm_smul, R.norm_map, R.norm_map, hp, hq, Real.norm_eq_abs, mul_one] at hn
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn.symm with h|h
  · exact Or.inl (R.injective (by simpa [h] using ht))
  · exact Or.inr (R.injective (by simpa [h] using ht))
theorem euclidean_rank {d : ℕ} (L : Type*) [Field L] [Algebra ℝ L]
    (P T : Finset (E d)) (hTP : T ⊆ P) {D k C : ℕ} {B : ℝ}
    (hD : 0 < D) (hk : 0 < k) (hB : B ≤ (k : ℝ)*D) (hsize : T.card ≤ 2*k*D^2)
    (hcurve : RealCurveCap L (fun a : E d ↦ a.ofLp) P B)
    (hu : ∀ Q : Ideal (MvPolynomial (Fin d) L), Q.IsPrime → Erdos1083.Affine.Upper Q (Erdos1083.Affine.degree Q))
    (hslice : SliceBound L (Fin d) D C) :
    T.card ≤ (rankConstant d C * k) *
      finrank ℝ (Submodule.span ℝ ((fun a : E d ↦ row D a.ofLp) '' (T : Set (E d)))) := by
  classical
  have hf (a : E d) (_ : a ∈ P) : (sites (fun p : E d ↦ p.ofLp) P (pointIdeal a.ofLp)).card ≤ 2 := by
    apply (le_trans · (by decide : 1 ≤ 2))
    apply card_le_one.mpr
    intro x hx y hy
    have h1 := eq_of_pointIdeal_le (mem_sites.mp hx).2
    have h2 := eq_of_pointIdeal_le (mem_sites.mp hy).2
    exact WithLp.ext_iff _ |>.mpr (h1.symm.trans h2)
  simpa only [Fintype.card_fin] using rank_real L _ P T hTP hD hk hB hsize hcurve hf hu hslice
theorem gnomonic_rank {d : ℕ} (L : Type*) [Field L] [Algebra ℝ L]
    (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (P T : Finset (E (d+1)))
    (hP : ∀ p ∈ P, ‖p‖ = 1) (hR : ∀ p ∈ P, (R p) 0 ≠ 0) (hTP : T ⊆ P)
    {D k C : ℕ} {B : ℝ} (hD : 0 < D) (hk : 0 < k) (hB : B ≤ (k : ℝ)*D) (hsize : T.card ≤ 2*k*D^2)
    (hcurve : RealCurveCap L (gnomonic R) P B)
    (hu : ∀ Q : Ideal (MvPolynomial (Fin d) L), Q.IsPrime → Erdos1083.Affine.Upper Q (Erdos1083.Affine.degree Q))
    (hslice : SliceBound L (Fin d) D C) :
    T.card ≤ (rankConstant d C * k) *
      finrank ℝ (Submodule.span ℝ ((fun a ↦ row D (gnomonic R a)) '' (T : Set (E (d+1))))) := by
  classical
  have hf (a) (ha : a ∈ P) : (sites (gnomonic R) P (pointIdeal (gnomonic R a))).card ≤ 2 := by
    have hs : sites (gnomonic R) P (pointIdeal (gnomonic R a)) ⊆ ({a,-a} : Finset _) := by
      intro b hb
      obtain ⟨hp,he⟩ := mem_sites.mp hb
      rcases gnomonic_eq_or_neg R (hP _ hp) (hP _ ha) (hR _ hp) (hR _ ha) (eq_of_pointIdeal_le he).symm with rfl|rfl <;> simp
    exact (card_le_card hs).trans ((card_insert_le a {-a}).trans (by simp))
  simpa only [Fintype.card_fin] using rank_real L _ P T hTP hD hk hB hsize hcurve hf hu hslice
end Erdos1083.PhysicalRank
end File_PhysicalCharts

section File_NormalizedSheets
/-  # Sheets of a simultaneous finite projection -/
namespace Erdos1083.GenericFiber
open MvPolynomial NormField
variable {K J : Type*} [Field K] {d r : ℕ}
noncomputable def projectionDegree (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (c : Fin r → Fin d → K) : ℕ :=
  Module.finrank (base K (linParam c (fracCoord K I))) (funcField K I)
variable [Fintype J] (P : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (P j).IsPrime]
variable (c : Fin r → Fin d → K)
noncomputable def sumDegree : ℕ := ∑ j, projectionDegree (P j) c
theorem sumDegree_pos_of_nonempty [Nonempty J]
    (hp : ∀ j, FiniteProjection c (fracCoord K (P j))) : 0 < sumDegree P c := by
  unfold sumDegree
  refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
  let := (hp j).finite
  exact Module.finrank_pos
local notation "F" => rational (Fin r) K
theorem exists_normalized_sheets [CharZero K] (hP : Function.Injective P)
    (hp : ∀ j, FiniteProjection c (fracCoord K (P j)))
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] [IsAlgClosed Ω] :
    ∃ component : Fin (sumDegree P c) → J,
    ∃ e : ∀ l, funcField K (P (component l)) →ₐ[K] Ω,
      let pts := fun l => e l ∘ fracCoord K (P (component l))
      Function.Injective pts ∧ ∀ l j, linParam c (pts l) j =
        algebraMap F Ω (algebraMap (MvPolynomial (Fin r) K) F (X j)) := by
  classical
  let L (j : J) := funcField K (P j)
  let y (j : J) := linParam c (fracCoord K (P j))
  let (j : J) : Algebra F (L j) := ratAlgebra K (y j) (hp j).basis.1
  let (j : J) : IsScalarTower K F (L j) := ratTower K (y j) (hp j).basis.1
  let (j : J) : FiniteDimensional (base K (y j)) (L j) := (hp j).finite
  have hfin (j : J) := ratFinite K (y j) (hp j).basis.1
  let (j : J) : FiniteDimensional F (L j) := (hfin j).1
  let E (j : J) := L j →ₐ[F] Ω
  let (j : J) : Fintype (E j) := minpoly.AlgHom.fintype F (L j) Ω
  have hcard : Fintype.card (Σ j, E j) = sumDegree P c := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.card_eq_nat_card]
    exact (card_embeddings F Ω (L := L j)).trans (hfin j).2
  let sheets := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun l => (sheets l).1, fun l => (sheets l).2.restrictScalars K, ?_, ?_⟩
  ·
    have hinj : Function.Injective (Sigma.map id (fun j (φ : E j) => φ.restrictScalars K) :
        (Σ j, E j) → Σ j, L j →ₐ[K] Ω) :=
      Function.injective_id.sigma_map fun _ => AlgHom.restrictScalars_injective K
    intro l k hlk
    apply sheets.injective
    apply hinj
    apply injective_union_sheets K P hP (Ω := Ω)
    exact hlk
  · intro l j
    exact sheet_params (hp (sheets l).1) (sheets l).2 j
end Erdos1083.GenericFiber
end File_NormalizedSheets

section File_FamilySheets
/-  # Uniformly bounded interpolation on the isolated sheets of an affine system -/
noncomputable section
namespace Erdos1083.FamilyInterpolation
open Module MvPolynomial NormField GenericFiber
variable {K J : Type*} [Field K] {d r : ℕ}
variable [Fintype J] (P : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (P j).IsPrime]
variable (c : Fin r → Fin d → K)
private theorem exists_basis (hc : LinearIndependent K c) :
    ∃ b : Basis (Fin r ⊕ Fin (d-r)) K (Fin d → K), ∀ j, b (.inl j) = c j := by
  classical
  let H := Basis.sumExtendIndex hc
  let b := Basis.sumExtend hc
  have : Finite H := finite_hidden_index c hc
  let := Fintype.ofFinite H
  have hd := card_complement b
  simp only [Fintype.card_fin] at hd
  change d = r + Fintype.card H at hd
  let e : H ≃ Fin (d-r) := Fintype.equivFinOfCardEq (by omega)
  refine ⟨b.reindex (Equiv.sumCongr (Equiv.refl _) e), ?_⟩
  intro j
  simp [b]
local notation "Fpar" => rational (Fin r) K
local notation "Param" => MvPolynomial (Fin r) K
variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra (rational (Fin r) K) Ω]
variable [IsScalarTower K (rational (Fin r) K) Ω]
abbrev params := rationalBaseMap (F := Fpar) (G := Ω) (ι := Fin r) (K := K)
theorem params_independent : AlgebraicIndependent K (params (K := K) (r := r) Ω ∘ X) := by
  apply (algebraicIndependent_X _ K).map'
  exact (algebraMap Fpar Ω).injective.comp (IsFractionRing.injective Param Fpar)
local notation "β" => params (r := r) (K := K) Ω
structure SheetData (m : ℕ) where
  b : Basis (Fin r ⊕ Fin (d-r)) K (Fin d → K)
  visibleRow : ∀ j, b (.inl j) = c j
  component : Fin (sumDegree P c) → J
  e : ∀ i, funcField K (P (component i)) →ₐ[K] Ω
  visible : ∀ i j, rowValue (e i ∘ fracCoord K (P (component i))) (b (.inl j)) = β (X j)
  δ : Fin (sumDegree P c) → MvPolynomial (Fin (d-r)) Ω
  degree : ∀ i, (δ i).totalDegree ≤ m
  self : ∀ i, aeval (fiberPoint b (e i ∘ fracCoord K (P (component i)))) (δ i) = 1
  other : ∀ i j, i ≠ j → aeval (fiberPoint b (e j ∘ fracCoord K (P (component j)))) (δ i) = 0
theorem nonempty_sheetData {γ : Type*} [Fintype γ] [Nonempty J] [CharZero K]
    [IsAlgClosed Ω] [Algebra.IsIntegral Fpar Ω]
    (hinj : Function.Injective P) (hp : ∀ j, FiniteProjection c (fracCoord K (P j)))
    (G : γ → MvPolynomial (Fin d) K) (D : ℕ) (hD : ∀ i, (G i).totalDegree ≤ D)
    (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes) :
    Nonempty (SheetData P c Ω (d*D)) := by
  classical
  let j : J := Classical.arbitrary _
  have hci := independent_rows c (fracCoord K (P j)) (hp j).basis.1
  obtain ⟨b,hb⟩ := exists_basis c hci
  obtain ⟨Cpt,e,inj,hbase⟩ := exists_normalized_sheets P c hinj hp Ω
  let x i := e i ∘ fracCoord K (P (Cpt i))
  let z i := fiberPoint b (x i)
  have vis i j' : rowValue (x i) (b (.inl j')) = β (X j') := by
    rw [hb, rowValue_eq_sum]; exact hbase _ _
  have iz : Function.Injective z := fun i l h ↦
    inj (fiberPoint_injectiveOn b β (vis i) (vis l) h)
  let G' := chart b β ∘ G
  let I' := Ideal.span (Set.range G')
  have hi i : vanishingIdeal Ω {z i} ∈ I'.minimalPrimes := by
    have h := genericChart_point_minimalPrime b β Fpar rfl (x i) (vis i)
      (I := Ideal.span (Set.range G)) (by rw [sheetKernel K _ (e i)]; exact hmin _)
    have hm : (Ideal.span (Set.range G)).map (chart b β).toRingHom = I' := by
      rw [Ideal.map_span]
      change Ideal.span _ = Ideal.span (Set.range _)
      congr 1
      exact (Set.range_comp _ _).symm
    rw [hm] at h
    exact h
  have hz (i) : z i ∈ zeroLocus Ω I' := by
    exact mem_zeroLocus_iff.mpr (fun p hp' ↦ (mem_vanishingIdeal_singleton_iff _ _).mp ((hi i).le hp'))
  have hd (i) : (G' i).totalDegree ≤ D := (chart_degree b β _).trans (hD i)
  choose δ hδ hself hoth using fun i ↦ Jets.bounded_separator_of_isolated G' D hd (hi i)
  refine ⟨⟨b,hb,Cpt,e,vis,δ,fun i ↦ ?_,fun i ↦ ?_,fun i l h ↦ ?_⟩⟩
  · simpa using (hδ i).trans <| Nat.mul_le_mul_right D (by simp)
  · simpa only [aeval_eq_eval] using hself i
  · simpa only [aeval_eq_eval] using hoth i _ (hz l) (iz.ne h.symm)
end Erdos1083.FamilyInterpolation
end
end File_FamilySheets

section File_FamilyRank
/-  # Bounded-shift Hilbert lower bound for an arbitrary isolated equal-dimensional family -/
noncomputable section
namespace Erdos1083.FamilyInterpolation
open Module MvPolynomial NormField GenericFiber
variable {K : Type*} [Field K] [CharZero K]
variable {d r : ℕ} {J γ : Type*} [Fintype J] [Fintype γ]
variable {V : Type*} [AddCommGroup V] [Module K V]
theorem filtered_family_lower [Nonempty J]
    (P : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (P j).IsPrime]
    (c : Fin r → Fin d → K) (hinj : Function.Injective P)
    (hp : ∀ j, FiniteProjection c (fracCoord K (P j)))
    (G : γ → MvPolynomial (Fin d) K) (D : ℕ) (hD : ∀ i, (G i).totalDegree ≤ D)
    (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (φ : MvPolynomial (Fin d) K →ₗ[K] V) (n : ℕ)
    (hφ : ∀ f, f.totalDegree ≤ d*D+n → φ f = 0 → ∀ j, f ∈ P j) :
    (∑ j, Affine.degree (P j)) * (n+r).choose r ≤
      Module.finrank K ((restrictTotalDegree (Fin d) K (d*D+n)).map φ) := by
  classical
  let F := rational (Fin r) K
  let Ω := AlgebraicClosure F
  let S := (nonempty_sheetData P c Ω hinj hp G D hD hmin).some
  let β := params (K := K) (r := r) Ω
  let x i := S.e i ∘ fracCoord K (P (S.component i))
  let z i := fiberPoint S.b (x i)
  have val (f : MvPolynomial (Fin d) K) (hdeg : f.totalDegree ≤ d*D+n) (hf : φ f = 0) (i) :
      aeval (z i) (chart S.b β f) = 0 := by
    have he := DFunLike.congr_fun (eval_chart_eq S.b β (x i) (S.visible i)) f
    apply he.trans
    change f ∈ RingHom.ker (aeval (x i) : MvPolynomial (Fin d) K →ₐ[K] Ω).toRingHom
    rw [sheetKernel K _ _]
    exact hφ f hdeg hf _
  have h := FiberRank.choose_of_separators φ (chart S.b β) (fun j ↦ rowForm (S.b (.inl j)))
    (fun _ ↦ rowForm_degree _) (β ∘ X) (params_independent Ω) (chart_visible S.b β)
    (fun j ↦ rowForm (S.b (.inr j))) (fun _ ↦ rowForm_degree _) (chart_hidden S.b β)
    z (d*D) n S.δ S.degree S.self S.other val
  have hs : sumDegree P c = ∑ j, Affine.degree (P j) :=
    Finset.sum_congr rfl fun j _ ↦ ((hp j).degree_eq (P j)).symm
  simpa only [Fintype.card_fin, hs, Nat.add_comm r n, Nat.choose_symm_add (a := n)] using h
private theorem trdeg_fracCoord (Q : Ideal (MvPolynomial (Fin d) K)) [Q.IsPrime] :
    Algebra.trdeg K (funcField K Q) = (Affine.dim K Q : Cardinal) := by
  obtain ⟨r, _, c, hc⟩ := exists_projection Q
  rw [hc.quot_dim Q]
  have h := hc.basis.lift_cardinalMk_eq_trdeg
  simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using h.symm
theorem hilb_family_lower_fin {k D : ℕ} (f : γ → MvPolynomial (Fin d) K)
    (hD : ∀ i, (f i).totalDegree ≤ D) (U : Finset (Ideal (MvPolynomial (Fin d) K)))
    (hU : ∀ Q ∈ U, Q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ Affine.dim K Q = k)
    (n : ℕ) : (∑ Q ∈ U, Affine.degree Q) * (n+k).choose k ≤
      BezoutCut.hilb (⨅ Q : U, Q.val) (d*D+n) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hn
  · simp
  have : Nonempty U := Finset.nonempty_coe_sort.mpr hn
  let P (j : U) := j.val
  have hmin j := (hU (P j) j.property).1
  have hdim j := (hU (P j) j.property).2
  have (j : U) : (P j).IsPrime := (hmin j).isPrime
  obtain ⟨r,_,c,hp⟩ := exists_simultaneous_primes P (fun i j ↦ by rw [trdeg_fracCoord, trdeg_fracCoord, hdim i, hdim j])
  let I := ⨅ j, P j
  have h := filtered_family_lower (V := MvPolynomial (Fin d) K ⧸ I) P c Subtype.val_injective hp f D hD hmin
    (Ideal.Quotient.mkₐ K I).toLinearMap n (fun g _ hg ↦ Ideal.mem_iInf.mp <| Ideal.Quotient.eq_zero_iff_mem.mp hg)
  have eqk : k = r := (hdim (Classical.arbitrary U)).symm.trans ((hp _).quot_dim _)
  simp only [← eqk] at h
  let φ := Ideal.Quotient.mkₐ K I
  have hker : RingHom.ker φ = I := by
    ext g; exact Ideal.Quotient.eq_zero_iff_mem
  change _ ≤ BezoutCut.hilb I _
  rw [← hker, BezoutCut.hilb_ker_eq φ]
  simpa only [P, Finset.sum_coe_sort] using h
end Erdos1083.FamilyInterpolation
end
end File_FamilyRank

section File_PhysicalFamilySlice
/-  # Bounded-shift interpolation for the physical rank estimate -/
namespace Erdos1083.PhysicalRank
open MvPolynomial
theorem sliceBound_fin (L : Type*) [Field L] [CharZero L] (d D : ℕ) :
    SliceBound L (Fin d) D (d+1) := by
  classical
  rintro _ F rfl hD U j hU
  have hh := FamilyInterpolation.hilb_family_lower_fin (d := d) (k := j)
    (fun f : F ↦ f.val) (fun f ↦ hD _ f.property) U (by simpa using hU) D
  simpa only [Nat.add_mul, one_mul] using hh
end Erdos1083.PhysicalRank
end File_PhysicalFamilySlice

section File_FamilyConormal
/-  # Bounded conormal witnesses for selected affine components -/
noncomputable section
namespace Erdos1083.FamilyInterpolation
open MvPolynomial Module NormField GenericFiber
variable {K J V γ : Type*} [Field K] [CharZero K] {d r : ℕ}
variable [Fintype J] [Nonempty J] (P : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (P j).IsPrime]
variable [Fintype γ] [AddCommGroup V] [Module K V]
local notation "Pol" => MvPolynomial (Fin d) K
theorem exists_conormal_witness (c : Fin r → Fin d → K) (hinj : Function.Injective P)
    (hp : ∀ j, FiniteProjection c (fracCoord K (P j)))
    (G : γ → Pol) (D : ℕ) (hD : ∀ a, (G a).totalDegree ≤ D)
    (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (φ : Pol →ₗ[K] V) (hker : ∀ f, φ f = 0 → ∀ j, f ∈ P j)
    (t : ℕ) (ht : 5 * r * (2 * d * D + 1 + r) ≤ t)
    (hupper : finrank K ((restrictTotalDegree (Fin d) K (2 * d * D + 1 + t)).map φ) ≤
      sumDegree P c * (2 * d * D + 1 + t + r).choose r)
    (u : ∀ j, Fin d → funcField K (P j)) (hne : ∀ j, u j ≠ 0)
    (hvert : ∀ j a, rowValue (u j) (c a) = 0) :
    ∃ f : Pol, f.totalDegree ≤ 2 * d * D + 1 + t ∧ φ f = 0 ∧
      ∃ j, (∑ i, u j i * aeval (fracCoord K (P j)) (pderiv i f)) ≠ 0 := by
  classical
  let Ω := AlgebraicClosure (rational (Fin r) K)
  let β := params (K := K) (r := r) Ω
  obtain ⟨S⟩ := nonempty_sheetData P c Ω hinj hp G D hD hmin
  let : Nonempty (Fin (sumDegree P c)) := ⟨⟨0, sumDegree_pos_of_nonempty P c hp⟩⟩
  let x (l : Fin (sumDegree P c)) := S.e l ∘ fracCoord K (P (S.component l))
  let v (l : Fin (sumDegree P c)) := S.e l ∘ u (S.component l)
  have hv (l a) : rowValue (v l) (S.b (.inl a)) = 0 := by
    rw [S.visibleRow, ← map_rowValue, hvert, map_zero]
  have hnv (l) : v l ≠ 0 := by
    intro h
    apply hne (S.component l)
    funext i
    exact (S.e l).injective ((congrFun h i).trans (map_zero _).symm)
  have hval (f : Pol) (hf : φ f = 0) (l) :
      aeval (fiberPoint S.b (x l)) (chart S.b β f) = 0 := calc
    _ = aeval (x l) f := DFunLike.congr_fun (eval_chart_eq S.b β (x l) (S.visible l)) f
    _ = S.e l (aeval (fracCoord K (P (S.component l))) f) := (comp_aeval_apply ..).symm
    _ = 0 := by rw [(fracCoord_eval_eq_zero K _ f).mpr (hker f hf _), map_zero]
  have hchoose (B : ℕ) : (r + B).choose B = (B + r).choose r := by
    rw [Nat.add_comm r B]; exact Nat.choose_symm_add
  obtain ⟨f, hdeg, hf, l, hjet⟩ := FiberRank.exists_firstJet_witness φ (chart S.b β)
    (fun a ↦ rowForm (S.b (.inl a))) (fun _ ↦ rowForm_degree _) (β ∘ X)
    (params_independent Ω) (chart_visible S.b β)
    (fun a ↦ rowForm (S.b (.inr a))) (fun _ ↦ rowForm_degree _) (chart_hidden S.b β)
    (fun l ↦ fiberPoint S.b (x l)) (fun l ↦ fiberPoint S.b (v l))
    (fun l ↦ exists_fiberPoint_ne_zero S.b (v l) (hnv l) (hv l))
    (d * D) t S.δ S.degree S.self S.other hval
    (by simpa only [Fintype.card_fin, ← Nat.mul_assoc] using ht)
    (by rw [Nat.mul_assoc 2 d D] at hupper; simpa only [Fintype.card_fin, hchoose] using hupper)
  refine ⟨f, by simpa only [← Nat.mul_assoc] using hdeg, hf, S.component l, fun h ↦ hjet ?_⟩
  rw [firstDeriv_chart S.b β (x l) (v l) (S.visible l) (hv l)]
  exact (map_jet (S.e l) _ (u (S.component l)) f).symm.trans ((congrArg (S.e l) h).trans (map_zero _))
section ProjectionFree
variable {k : ℕ} (hinj : Function.Injective P) (hdim : ∀ j, Affine.dim K (P j) = k)
variable (G : γ → MvPolynomial (Fin d) K) (D : ℕ) (hD : ∀ a, (G a).totalDegree ≤ D)
variable (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
variable (φ : MvPolynomial (Fin d) K →ₗ[K] V) (hker : ∀ f, φ f = 0 → ∀ j, f ∈ P j)
variable (t : ℕ) (ht : 5 * k * (2 * d * D + 1 + k) ≤ t)
variable (hupper : finrank K ((restrictTotalDegree (Fin d) K (2 * d * D + 1 + t)).map φ) ≤
  (∑ j, Affine.degree (P j)) * (2 * d * D + 1 + t + k).choose k)
include hinj hdim hD hmin hker ht hupper
local notation "B" => 2 * d * D + 1 + t
theorem exists_projection_conormal_witness :
    ∃ c : Fin k → Fin d → K, (∀ j, FiniteProjection c (fracCoord K (P j))) ∧
      ∀ u : ∀ j, Fin d → funcField K (P j), (∀ j, u j ≠ 0) →
        (∀ j a, rowValue (u j) (c a) = 0) →
        ∃ f : Pol, f.totalDegree ≤ B ∧ φ f = 0 ∧
          ∃ j, (∑ i, u j i * aeval (fracCoord K (P j)) (pderiv i f)) ≠ 0 := by
  have htr (j : J) : Algebra.trdeg K (funcField K (P j)) = (k : Cardinal) := by
    obtain ⟨s, _, c, hc⟩ := exists_projection (P j)
    have hs : s = k := (hc.quot_dim (P j)).symm.trans (hdim j)
    simpa [← hs] using hc.basis.lift_cardinalMk_eq_trdeg.symm
  obtain ⟨s, _, c, hp⟩ := exists_simultaneous_primes P (fun i j ↦ (htr i).trans (htr j).symm)
  let j : J := Classical.arbitrary _
  have hs : s = k := ((hp j).quot_dim (P j)).symm.trans (hdim j)
  subst s
  have hsum : sumDegree P c = ∑ j, Affine.degree (P j) :=
    Finset.sum_congr rfl fun j _ ↦ ((hp j).degree_eq (P j)).symm
  exact ⟨c, hp, exists_conormal_witness P c hinj hp G D hD hmin φ hker t ht (by rwa [hsum])⟩
theorem exists_conormal_witness_of_realize_vertical (Test : J → Pol → Prop)
    (realize_vertical : ∀ c : Fin k → Fin d → K, (∀ j, FiniteProjection c (fracCoord K (P j))) →
      ∀ j, ∃ u : Fin d → funcField K (P j), u ≠ 0 ∧ (∀ a, rowValue u (c a) = 0) ∧
        ∀ f : Pol, f ∈ P j → (∑ i, u i * aeval (fracCoord K (P j)) (pderiv i f)) ≠ 0 →
          Test j f) :
    ∃ f : Pol, f.totalDegree ≤ B ∧ φ f = 0 ∧ ∃ j, Test j f := by
  obtain ⟨c, hp, hw⟩ := exists_projection_conormal_witness P hinj hdim G D hD hmin φ hker t ht hupper
  choose u hne hvert htest using realize_vertical c hp
  obtain ⟨f, hdeg, hf, j, hj⟩ := hw u hne hvert
  exact ⟨f, hdeg, hf, j, htest j f (hker f hf j) hj⟩
end ProjectionFree
end Erdos1083.FamilyInterpolation
end
end File_FamilyConormal

section File_VerticalFrameCut
/-  Detect a frame-transverse cut by a vertical jet on a generic component. -/
namespace Erdos1083.VerticalFrameCut
open MvPolynomial
open Erdos1083.FrameDerivation
noncomputable section
variable {k K L σ ι : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L]
theorem exists_extension [CharZero k] (d : Derivation k K K) {y : ι → L}
    (hy : IsTranscendenceBasis K y) (w : ι → L) :
    ∃ D : Derivation k L L, (∀ a : K, D (algebraMap K L a) = algebraMap K L (d a)) ∧
      (∀ i, D (y i) = w i) := by
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis k K
  let x : T → K := Subtype.val
  obtain ⟨D,hD,_⟩ := CoordinateDerivations.existsUnique_derivation (hT.sumElim_comp hy)
    (Sum.elim w (fun i : T ↦ algebraMap K L (d (x i))))
  refine ⟨D, ?_, fun i ↦ hD (.inl i)⟩
  have h : D.compAlgebraMap K = (Algebra.linearMap K L).compDer d := by
    apply CoordinateDerivations.ext hT
    exact fun i ↦ hD (.inr i)
  intro a
  exact congrArg (fun E : Derivation k K L ↦ E a) h
variable [Fintype σ]
def jet (x u : σ → L) (p : MvPolynomial σ K) : L :=
  ∑ i, u i * aeval x (pderiv i p)
@[simp] theorem jet_zero_vec (x : σ → L) (p : MvPolynomial σ K) :
    jet x 0 p = 0 := by simp [jet]
@[simp] theorem jet_C (x u : σ → L) (a : K) : jet x u (C a) = 0 := by simp [jet]
@[simp] theorem jet_X (x u : σ → L) (i : σ) : jet (K := K) x u (X i) = u i := by
  classical
  simp [jet, pderiv_X, Pi.single_apply, apply_ite]
@[simp] theorem jet_add (x u : σ → L) (p q : MvPolynomial σ K) :
    jet x u (p + q) = jet x u p + jet x u q := by simp [jet, mul_add, Finset.sum_add_distrib]
theorem jet_mul (x u : σ → L) (p q : MvPolynomial σ K) :
    jet x u (p*q) = aeval x p * jet x u q + aeval x q * jet x u p := by
  simp only [jet, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by ring)
omit [IsScalarTower k K L] in
theorem eval_lift_sub_deriv (d : Derivation k K K) (D : Derivation k L L)
    (hd : ∀ a : K, D (algebraMap K L a) = algebraMap K L (d a))
    (v : σ → MvPolynomial σ K) (x : σ → L) (p : MvPolynomial σ K) :
    aeval x (lift d v p) - D (aeval x p) = jet x (fun i ↦ aeval x (v i) - D (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, jet_add]; rw [← hp, ← hq]; ring
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, lift_X,
      jet_mul, jet_X, ← hp]
    ring
theorem exists_vertical [CharZero k] (d : Derivation k K K) (v : σ → MvPolynomial σ K)
    (x : σ → L) (t : ι → MvPolynomial σ K) (ht : IsTranscendenceBasis K (fun j ↦ aeval x (t j)))
    (h : ∃ f : MvPolynomial σ K, aeval x f = 0 ∧ aeval x (lift d v f) ≠ 0) :
    ∃ u : σ → L, u ≠ 0 ∧ (∀ j, jet x u (t j) = 0) ∧
      (∀ f : MvPolynomial σ K, aeval x f = 0 → jet x u f = aeval x (lift d v f)) := by
  obtain ⟨D,hD,hDt⟩ := exists_extension d ht (fun j ↦ aeval x (lift d v (t j)))
  let u := fun i ↦ aeval x (v i) - D (x i)
  have hjet (f : MvPolynomial σ K) (hf : aeval x f = 0) : jet x u f = aeval x (lift d v f) := by
    simpa [u, hf] using (eval_lift_sub_deriv d D hD v x f).symm
  refine ⟨u, ?_, ?_, hjet⟩
  · intro hu
    obtain ⟨f,hf,hdf⟩ := h
    exact hdf ((hjet f hf).symm.trans (hu ▸ jet_zero_vec x f))
  · intro j
    rw [show jet x u (t j) = _ from (eval_lift_sub_deriv d D hD v x (t j)).symm]
    rw [hDt j, sub_self]
end
end Erdos1083.VerticalFrameCut
end File_VerticalFrameCut

section File_FamilyTransfer
/-  # Transfer of an isolated-component Hilbert bound under finite variable changes -/
namespace Erdos1083.FamilyInterpolation
open Erdos1083.Affine BezoutCut MvPolynomial
variable {K σ τ γ : Type*} [Field K] [Infinite K]
theorem map_mem_minimalPrimes {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I P : Ideal R} (h : P ∈ I.minimalPrimes) : P.map e ∈ (I.map e).minimalPrimes := by
  change P.map e.toRingHom ∈ (I.map e.toRingHom).minimalPrimes
  rw [Ideal.minimalPrimes_map_of_surjective e.surjective, (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective, sup_bot_eq]
  exact Set.mem_image_of_mem _ h
theorem map_iInf_family {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (U : Finset (Ideal R)) [DecidableEq (Ideal S)] :
    (⨅ Q : U, Q.val).map e = ⨅ Q : U.image (Ideal.map e), Q.val := by
  let O := e.idealComapOrderIso.symm
  have H (q : Ideal R) : O q = q.map e := e.idealComapOrderIso_symm_apply _
  rw [← H, O.map_iInf]
  apply le_antisymm
  · refine le_iInf fun q => ?_
    obtain ⟨p,hp,e'⟩ := Finset.mem_image.mp q.property
    rw [← e']
    exact (iInf_le (fun t : U => O t.val) (⟨p,hp⟩ : U)).trans_eq (H p)
  · refine le_iInf fun p => ?_
    exact (iInf_le _ (⟨p.val.map e, Finset.mem_image_of_mem _ p.property⟩ : U.image (Ideal.map e))).trans_eq (H p.val).symm
theorem degree_map_eq [Finite σ] (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    degree (P.map e.toRingEquiv) = degree P :=
  degree_eq_of_bounds ((hasDegree_iff_of_filteredEquiv e he P).1 (hasDegree_of_prime P))
theorem hilb_family_lower_of_fin [Fintype σ] [Fintype γ] {r D : ℕ}
    (hfin : ∀ (f : γ → MvPolynomial (Fin (Fintype.card σ)) K), (∀ i, (f i).totalDegree ≤ D) →
      ∀ U : Finset (Ideal (MvPolynomial (Fin (Fintype.card σ)) K)),
      (∀ q ∈ U, q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ dim K q = r) →
      ∀ n, (∑ q ∈ U, degree q) * (n+r).choose r ≤
        hilb (⨅ q : U, q.val) (Fintype.card σ * D+n))
    (f : γ → MvPolynomial σ K) (hD : ∀ i, (f i).totalDegree ≤ D) (U : Finset (Ideal (MvPolynomial σ K)))
    (hU : ∀ q ∈ U, q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ dim K q = r) (n : ℕ) :
    (∑ q ∈ U, degree q) * (n+r).choose r ≤ hilb (⨅ q : U, q.val) (Fintype.card σ * D+n) := by
  classical
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let pmap : Ideal (MvPolynomial σ K) → Ideal (MvPolynomial (Fin (Fintype.card σ)) K) := Ideal.map e.toRingEquiv
  let T := U.image pmap
  have hold (q : Ideal (MvPolynomial σ K)) (hq : q ∈ U) := (hU q hq).1
  have hnew (q) (hq : q ∈ T) : q ∈ (Ideal.span (Set.range (e ∘ f))).minimalPrimes ∧ dim K q = r := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    constructor
    · have H := map_mem_minimalPrimes e.toRingEquiv (hold p hp)
      rw [Ideal.map_span] at H
      rw [Set.range_comp]
      exact H
    · exact (dim_eq_of_equiv e p).symm.trans (hU p hp).2
  have he (p) : (e p).totalDegree = p.totalDegree := totalDegree_renameEquiv E p
  have HH := hfin (e ∘ f) (fun i => (he (f i)).trans_le (hD i)) T hnew n
  have hin : Function.Injective pmap := by
    intro p q h
    have hh := congrArg (Ideal.comap e.toRingEquiv) h
    simpa only [pmap, Ideal.comap_map_of_bijective e.toRingEquiv e.bijective] using hh
  have hdeg (p : Ideal (MvPolynomial σ K)) (hp : p ∈ U) : degree (pmap p) = degree p := by
    have := (hold p hp).isPrime
    exact degree_map_eq e he p
  rw [show (∑ q ∈ T, degree q) = ∑ p ∈ U, degree p by rw [Finset.sum_image hin.injOn]; exact Finset.sum_congr rfl hdeg] at HH
  rw [hilb_eq_of_filteredEquiv e he, map_iInf_family]
  exact HH
end Erdos1083.FamilyInterpolation
end File_FamilyTransfer

section File_FrameTransfer
/-  # Renaming variables in a polynomial frame derivation -/
namespace Erdos1083.FrameDerivation
open MvPolynomial
variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]
theorem rename_lift (e : σ ≃ τ) (d : Derivation k K K) (v : σ → MvPolynomial σ K)
    (f : MvPolynomial σ K) :
    renameEquiv K e (lift d v f) =
      lift d (fun j => renameEquiv K e (v (e.symm j))) (renameEquiv K e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [lift_C, renameEquiv_apply, rename_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : renameEquiv K e (X i) = X (e i) := rename_X e i
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hX, lift_X,
      e.symm_apply_apply, hp]
end Erdos1083.FrameDerivation
end File_FrameTransfer

section File_FamilyFrame
/-  # A bounded frame-transverse equation for a family of isolated components -/
namespace Erdos1083.FamilyInterpolation
open MvPolynomial Module NormField GenericFiber
variable {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
theorem exists_vertical_frame_jet {σ ι : Type*} [Fintype σ] (P : Ideal (MvPolynomial σ K))
    [P.IsPrime] (δ : Derivation k K K) (v : σ → MvPolynomial σ K) (T : ι → MvPolynomial σ K)
    (hb : IsTranscendenceBasis K (fun a ↦ aeval (fracCoord K P) (T a)))
    (hnon : ∃ f ∈ P, FrameDerivation.lift δ v f ∉ P) :
    ∃ u : σ → funcField K P, u ≠ 0 ∧ (∀ a, FiberRank.dotGrad (fracCoord K P) u (T a) = 0) ∧
      ∀ f ∈ P, FiberRank.dotGrad (fracCoord K P) u f =
        aeval (fracCoord K P) (FrameDerivation.lift δ v f) := by
  obtain ⟨f, hf, hδ⟩ := hnon
  obtain ⟨u, hu, hT, hrel⟩ := VerticalFrameCut.exists_vertical δ v (fracCoord K P) T hb
    ⟨f, (fracCoord_eval_eq_zero K P f).2 hf, fun h ↦ hδ ((fracCoord_eval_eq_zero K P _).1 h)⟩
  exact ⟨u, hu, hT, fun g hg ↦ hrel g ((fracCoord_eval_eq_zero K P g).2 hg)⟩
variable {J γ V : Type*} [Fintype J] [Nonempty J] [Fintype γ] [AddCommGroup V] [Module K V]
variable {r : ℕ}
section Fin
variable {d : ℕ}
local notation "Pol" => MvPolynomial (Fin d) K
theorem exists_low_degree_nonstable_fin (P : J → Ideal Pol) (hinj : Function.Injective P)
    (hdim : ∀ j, Affine.dim K (P j) = r) (G : γ → Pol) (D : ℕ)
    (hD : ∀ a, (G a).totalDegree ≤ D) (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (φ : Pol →ₗ[K] V) (hker : ∀ f, φ f = 0 → ∀ j, f ∈ P j)
    (t : ℕ) (ht : 5 * r * (2 * d * D + 1 + r) ≤ t)
    (hupper : finrank K ((restrictTotalDegree (Fin d) K (2 * d * D + 1 + t)).map φ) ≤
      (∑ j, Affine.degree (P j)) * (2 * d * D + 1 + t + r).choose r)
    (δ : J → Derivation k K K) (v : J → Fin d → Pol)
    (hnon : ∀ j, ∃ f ∈ P j, FrameDerivation.lift (δ j) (v j) f ∉ P j) :
    ∃ f : Pol, f.totalDegree ≤ 2 * d * D + 1 + t ∧ φ f = 0 ∧
      ∃ j, FrameDerivation.lift (δ j) (v j) f ∉ P j := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  have (j : J) : (P j).IsPrime := (hmin j).isPrime
  apply exists_conormal_witness_of_realize_vertical P hinj hdim G D hD hmin φ hker t ht hupper
    (fun j f ↦ FrameDerivation.lift (δ j) (v j) f ∉ P j)
  intro c hp j
  let x := fracCoord K (P j)
  have hb : IsTranscendenceBasis K (fun a ↦ aeval x (rowForm (c a))) := by
    change IsTranscendenceBasis K (fun a ↦ rowValue x (c a))
    simpa only [rowValue_eq_sum] using (hp j).basis
  obtain ⟨u, hu, hrow, hrel⟩ := exists_vertical_frame_jet (P j) (δ j) (v j)
    (fun a ↦ rowForm (c a)) hb (hnon j)
  refine ⟨u, hu, fun a ↦ (jet_rowForm x u (c a)).symm.trans (hrow a), ?_⟩
  intro f hf hj hδf
  exact hj ((hrel f hf).trans ((fracCoord_eval_eq_zero K (P j) _).2 hδf))
end Fin
section Arbitrary
variable {σ : Type*} [Fintype σ]
local notation "Pol" => MvPolynomial σ K
local notation "d" => Fintype.card σ
theorem exists_low_degree_nonstable (P : J → Ideal Pol) (hinj : Function.Injective P)
    (hdim : ∀ j, Affine.dim K (P j) = r) (G : γ → Pol) (D : ℕ)
    (hD : ∀ a, (G a).totalDegree ≤ D) (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (φ : Pol →ₗ[K] V) (hker : ∀ f, φ f = 0 → ∀ j, f ∈ P j)
    (t : ℕ) (ht : 5 * r * (2 * d * D + 1 + r) ≤ t)
    (hupper : finrank K ((restrictTotalDegree σ K (2 * d * D + 1 + t)).map φ) ≤
      (∑ j, Affine.degree (P j)) * (2 * d * D + 1 + t + r).choose r)
    (δ : J → Derivation k K K) (v : J → σ → Pol)
    (hnon : ∀ j, ∃ f ∈ P j, FrameDerivation.lift (δ j) (v j) f ∉ P j) :
    ∃ f : Pol, f.totalDegree ≤ 2 * d * D + 1 + t ∧ φ f = 0 ∧
      ∃ j, FrameDerivation.lift (δ j) (v j) f ∉ P j := by
  classical
  let : CharZero K := Algebra.charZero_of_charZero k K
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let Q (j : J) := (P j).map e.toRingEquiv
  let ψ := φ.comp e.symm.toLinearMap
  let w (j : J) (i : Fin d) := e (v j (E.symm i))
  have he (p) : (e p).totalDegree = p.totalDegree := totalDegree_renameEquiv E p
  have hψ (p) : ψ (e p) = φ p := by simp [ψ]
  have hmem (j p) : e p ∈ Q j ↔ p ∈ P j := Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)
  have hlift (j p) : e (FrameDerivation.lift (δ j) (v j) p) =
      FrameDerivation.lift (δ j) (w j) (e p) := FrameDerivation.rename_lift E (δ j) (v j) p
  have hinj' : Function.Injective Q := by
    intro i j hij
    apply hinj
    ext p
    rw [← hmem i, hij, hmem j]
  have hmin' (j) : Q j ∈ (Ideal.span (Set.range (e ∘ G))).minimalPrimes := by
    have h := map_mem_minimalPrimes e.toRingEquiv (hmin j)
    rw [Ideal.map_span] at h
    rwa [Set.range_comp]
  have hker' (p) (hp : ψ p = 0) (j) : p ∈ Q j := by
    obtain ⟨g, rfl⟩ := e.surjective p
    exact (hmem j g).2 (hker g ((hψ g).symm.trans hp) j)
  have hmap (B : ℕ) : (restrictTotalDegree (Fin d) K B).map ψ = (restrictTotalDegree σ K B).map φ := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨p, rfl⟩ := e.surjective g
      exact ⟨p, (mem_restrictTotalDegree ..).2 ((he p).symm.trans_le ((mem_restrictTotalDegree ..).1 hg)),
        (hψ p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e p, (mem_restrictTotalDegree ..).2 ((he p).trans_le ((mem_restrictTotalDegree ..).1 hp)), hψ p⟩
  have hdeg (j) : Affine.degree (Q j) = Affine.degree (P j) := by
    have := (hmin j).isPrime
    exact degree_map_eq e he (P j)
  obtain ⟨g, hgB, hg, j, hj⟩ := exists_low_degree_nonstable_fin Q hinj'
    (fun j ↦ (Affine.dim_eq_of_equiv e (P j)).symm.trans (hdim j)) (e ∘ G) D
    (fun a ↦ (he _).trans_le (hD a)) hmin' ψ hker' t ht
    (by
      rw [hmap (2 * d * D + 1 + t)]
      simpa only [hdeg] using hupper) δ w (fun j ↦ by
      obtain ⟨p, hp, hδ⟩ := hnon j
      exact ⟨e p, (hmem j p).2 hp, fun h ↦ hδ ((hmem j _).1 ((hlift j p).symm ▸ h))⟩)
  obtain ⟨f, rfl⟩ := e.surjective g
  exact ⟨f, (he f).symm.trans_le hgB, (hψ f).symm.trans hg, j,
    fun h ↦ hj ((hlift j f) ▸ (hmem j _).2 h)⟩
theorem exists_low_degree_nonstable_on_union (P : J → Ideal Pol) (hinj : Function.Injective P)
    (hdim : ∀ j, Affine.dim K (P j) = r) (G : γ → Pol) (D : ℕ)
    (hD : ∀ a, (G a).totalDegree ≤ D) (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (t : ℕ) (ht : 5 * r * (2 * d * D + 1 + r) ≤ t)
    (δ : J → Derivation k K K) (v : J → σ → Pol)
    (hnon : ∀ j, ∃ f ∈ P j, FrameDerivation.lift (δ j) (v j) f ∉ P j) :
    ∃ f : Pol, f.totalDegree ≤ 2 * d * D + 1 + t ∧ (∀ j, f ∈ P j) ∧
      ∃ j, FrameDerivation.lift (δ j) (v j) f ∉ P j := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  let I := ⨅ j, P j
  let φ := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hker (f : Pol) (hf : φ f = 0) : ∀ j, f ∈ P j :=
    Ideal.mem_iInf.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf : f ∈ I)
  let B := 2 * d * D + 1 + t
  have hupper : BezoutCut.hilb I B ≤ (∑ j, Affine.degree (P j)) * (B + r).choose r := by
    rw [Finset.sum_mul]
    apply (Affine.hilb_iInf_le_sum P B).trans (Finset.sum_le_sum ?_)
    intro j _
    have := (hmin j).isPrime
    simpa only [hdim j] using (Affine.hasDegree_of_prime (P j)).upper B
  obtain ⟨f, hB, hf, hj⟩ := exists_low_degree_nonstable P hinj hdim G D hD hmin φ hker t ht
    hupper δ v hnon
  exact ⟨f, hB, hker f hf, hj⟩
end Arbitrary
end Erdos1083.FamilyInterpolation
end File_FamilyFrame

section File_JetFamilyTransfer
/-  # Reindexing differential witnesses on a finite family of isolated components -/
namespace Erdos1083.FamilyInterpolation
open Erdos1083.Affine FrameDerivation MvPolynomial
variable {k K σ γ : Type*} [Field k] [Field K] [Algebra k K] [Fintype σ]
theorem jet_family_lower_of_fin {r L B : ℕ} (δ : Derivation k K K)
    (hfin : ∀ (v : Fin (Fintype.card σ) → MvPolynomial (Fin (Fintype.card σ)) K)
      (f : γ → MvPolynomial (Fin (Fintype.card σ)) K), (∀ i, (f i).totalDegree ≤ L) →
      ∀ U : Finset (Ideal (MvPolynomial (Fin (Fintype.card σ)) K)), U.Nonempty →
      (∀ q ∈ U, q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ dim K q = r) →
      (∀ q ∈ U, ∃ g ∈ q, lift δ v g ∉ q) →
      ∃ g, g.totalDegree ≤ B ∧ (∀ q ∈ U, g ∈ q) ∧ ∃ q ∈ U, lift δ v g ∉ q)
    (v : σ → MvPolynomial σ K) (f : γ → MvPolynomial σ K) (hL : ∀ i, (f i).totalDegree ≤ L)
    (U : Finset (Ideal (MvPolynomial σ K))) (hne : U.Nonempty)
    (hU : ∀ q ∈ U, q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ dim K q = r)
    (hnon : ∀ q ∈ U, ∃ g ∈ q, lift δ v g ∉ q) :
    ∃ g, g.totalDegree ≤ B ∧ (∀ q ∈ U, g ∈ q) ∧ ∃ q ∈ U, lift δ v g ∉ q := by
  classical
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let qmap (q : Ideal (MvPolynomial σ K)) := q.map e.toRingEquiv
  let U' := U.image qmap
  let v' (j : Fin (Fintype.card σ)) := e (v (E.symm j))
  have he (p) : (e p).totalDegree = p.totalDegree := totalDegree_renameEquiv E p
  have hd (g) : e (lift δ v g) = lift δ v' (e g) := rename_lift E δ v g
  have hmem (q : Ideal (MvPolynomial σ K)) (g) : e g ∈ qmap q ↔ g ∈ q :=
    Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)
  have hdim (q') (hq' : q' ∈ U') : q' ∈ (Ideal.span (Set.range (e ∘ f))).minimalPrimes ∧ dim K q' = r := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨hm,hr⟩ := hU q hq
    constructor
    · have H := map_mem_minimalPrimes e.toRingEquiv hm
      rw [Ideal.map_span] at H
      rw [Set.range_comp]
      exact H
    · exact (dim_eq_of_equiv e q).symm.trans hr
  have hns (q') (hq' : q' ∈ U') : ∃ g ∈ q', lift δ v' g ∉ q' := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨g,hg,hw⟩ := hnon q hq
    refine ⟨e g,(hmem q g).2 hg,?_⟩
    rwa [← hd, hmem]
  obtain ⟨g,hgB,hall,q',hq',hout⟩ := hfin v' (e ∘ f) (fun i => (he _).trans_le (hL i))
    U' (hne.image qmap) hdim hns
  obtain ⟨p,rfl⟩ := e.surjective g
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
  exact ⟨p, (he p).symm.trans_le hgB, fun t ht => (hmem t p).1 (hall (qmap t) (Finset.mem_image_of_mem _ ht)),
    q,hq, fun hp => hout ((hd p) ▸ (hmem q _).2 hp)⟩
end Erdos1083.FamilyInterpolation
end File_JetFamilyTransfer

section File_OrdinaryCutFamily31
/-  # Ordinary family cuts for a finite set of generators -/
namespace Erdos1083.KummerOrdinary
open FamilyInterpolation
theorem family_lower {K σ : Type*} [Fintype σ] [Field K] [CharZero K]
    (L : ℕ) (E : Finset (MvPolynomial σ K)) (_hL : 0 < L)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L) (k n : ℕ) (U : Finset (Ideal (MvPolynomial σ K)))
    (hU : ∀ q ∈ U, q ∈ (Ideal.span (E : Set _)).minimalPrimes ∧ Affine.dim K q = k) :
    (∑ q ∈ U, Affine.degree q) * (n + k).choose k ≤
      BezoutCut.hilb (⨅ q : U, q.val) (Fintype.card σ * L + n) := by
  exact hilb_family_lower_of_fin hilb_family_lower_fin (Subtype.val : E → MvPolynomial σ K)
    (fun f ↦ hE f.val f.property) U (by simpa using hU) n
theorem family_jet {k₀ K σ : Type*} [Field k₀] [Field K] [CharZero k₀] [CharZero K]
    [Algebra k₀ K] [Fintype σ] (d : Derivation k₀ K K) (v : σ → MvPolynomial σ K)
    (L : ℕ) (E : Finset (MvPolynomial σ K)) (_hL : 0 < L)
    (hE : ∀ f ∈ E, f.totalDegree ≤ L) (k t : ℕ) (U : Finset (Ideal (MvPolynomial σ K)))
    (hne : U.Nonempty)
    (hU : ∀ q ∈ U, q ∈ (Ideal.span (E : Set _)).minimalPrimes ∧ Affine.dim K q = k)
    (hn : ∀ q ∈ U, ∃ g ∈ q, FrameDerivation.lift d v g ∉ q)
    (ht : 5 * k * (2 * (Fintype.card σ * L) + 1 + k) ≤ t) :
    ∃ F : MvPolynomial σ K, F.totalDegree ≤ 2 * (Fintype.card σ * L) + 1 + t ∧
      (∀ q ∈ U, F ∈ q) ∧ ∃ q ∈ U, FrameDerivation.lift d v F ∉ q := by
  refine jet_family_lower_of_fin (r := k) d ?_ v (Subtype.val : E → MvPolynomial σ K)
    (fun f ↦ hE f.val f.property) U hne (by simpa using hU) hn
  intro w G hG S hS hs hnS
  have : Nonempty S := Finset.nonempty_coe_sort.mpr hS
  obtain ⟨F, hdeg, hall, j, hj⟩ := exists_low_degree_nonstable_on_union
    (fun j : S ↦ j.val) Subtype.val_injective (fun j ↦ (hs j.val j.property).2)
    G L hG (fun j ↦ (hs j.val j.property).1) t
    (by simpa only [Fintype.card_fin, Nat.mul_assoc] using ht)
    (fun _ ↦ d) (fun _ ↦ w) (fun j ↦ hnS j.val j.property)
  exact ⟨F, by simpa only [Fintype.card_fin, Nat.mul_assoc] using hdeg,
    fun q hq ↦ hall ⟨q, hq⟩, j.val, j.property, hj⟩
end Erdos1083.KummerOrdinary
end File_OrdinaryCutFamily31

