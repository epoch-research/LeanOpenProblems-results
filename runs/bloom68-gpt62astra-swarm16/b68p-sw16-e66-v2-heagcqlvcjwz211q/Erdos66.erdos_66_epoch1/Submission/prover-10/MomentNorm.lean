import Submission.Moment

/-! # Anisotropic homogeneous forms in `d²` variables over a number field -/

noncomputable section
namespace Erdos66.Moment
open Polynomial Finset Matrix WithZero IsLocalRing

def linMat {d : ℕ} {K : Type*} [CommRing K] (T : Fin d → Matrix (Fin d) (Fin d) K)
    (x : Fin d → K) : Matrix (Fin d) (Fin d) K := ∑ i, x i • T i

theorem linMat_add_smul {d : ℕ} {K : Type*} [CommRing K] (T : Fin d → Matrix (Fin d) (Fin d) K)
    (x y : Fin d → K) (a : K) : linMat T (x + a • y) = linMat T x + a • linMat T y := by
  simp [linMat, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

@[simp] theorem linMat_zero {d : ℕ} {K : Type*} [CommRing K] (T : Fin d → Matrix (Fin d) (Fin d) K) :
    linMat T 0 = 0 := by simp [linMat]

theorem linMat_smul {d : ℕ} {K : Type*} [CommRing K] (T : Fin d → Matrix (Fin d) (Fin d) K)
    (a : K) (x : Fin d → K) : linMat T (a • x) = a • linMat T x := by
  simpa using linMat_add_smul T 0 x a

theorem map_linMat {d : ℕ} {K S : Type*} [CommRing K] [CommRing S] (φ : K →+* S)
    (T : Fin d → Matrix (Fin d) (Fin d) K) (x : Fin d → K) :
    φ.mapMatrix (linMat T x) = linMat (fun i => φ.mapMatrix (T i)) (fun i => φ (x i)) := by
  ext i j
  simp [linMat, RingHom.mapMatrix_apply, Matrix.sum_apply]

theorem finite_pencil (k : Type*) [Field k] [Finite k] (d : ℕ) [NeZero d] :
    ∃ T : Fin d → Matrix (Fin d) (Fin d) k, ∀ x : Fin d → k, x ≠ 0 → (linMat T x).det ≠ 0 := by
  classical
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let L := FiniteField.Extension k p d
  let b := Module.finBasisOfFinrankEq k L (FiniteField.finrank_extension k p d)
  use fun i => Algebra.leftMulMatrix b (b i)
  intro x hx
  have hn : (∑ i, x i • b i) ≠ 0 := by
    intro h
    apply hx
    have hz := congrArg b.repr h
    funext i
    simpa [Finsupp.single_apply] using congrArg (fun f : Fin d →₀ k => f i) hz
  simpa [Algebra.norm_eq_matrix_det b, linMat] using ((Algebra.norm_eq_zero_iff (R := k)).not.mpr hn)

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

theorem exists_val_pencil [Finite (ResidueField v.valuationSubring)]
    (d : ℕ) [NeZero d] :
    ∃ T : Fin d → Matrix (Fin d) (Fin d) K, ∀ x : Fin d → K, x ≠ 0 →
      ∃ m : ℤ, v ((linMat T x).det) = WithZero.exp (m * d) := by
  classical
  let A := v.valuationSubring
  let k := ResidueField A
  let φ : A →+* k := residue A
  obtain ⟨S,hS⟩ := finite_pencil k d
  choose T' hT using fun i j l => (residue_surjective (S i j l))
  let T : Fin d → Matrix (Fin d) (Fin d) A := fun i => Matrix.of (T' i)
  let ι : A →+* K := v.valuationSubring.subtype
  use fun i => ι.mapMatrix (T i)
  intro x hx
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => v (x i)) Finset.univ_nonempty
  have hix : x i ≠ 0 := by
    intro hi0
    apply hx
    funext j
    have := hi j (Finset.mem_univ _)
    simpa [hi0] using this
  have hvi : v (x i) ≠ 0 := (_root_.map_ne_zero v).mpr hix
  let y (j : Fin d) : A := ⟨x j / x i, by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr hvi)]
    exact hi j (Finset.mem_univ _)⟩
  have hyi : y i = 1 := by ext; simp [y, hix]
  have hyr : (fun j => φ (y j)) ≠ 0 := by
    intro h
    have := congrFun h i
    simpa [hyi] using this
  have hs : ∀ i, φ.mapMatrix (T i) = S i := by intro i; ext j l; exact hT i j l
  have hdet : φ ((linMat T y).det) ≠ 0 := by
    rw [φ.map_det, map_linMat]
    simpa only [hs] using hS _ hyr
  have hunit : v (ι (linMat T y).det) = 1 := by
    refine le_antisymm ((linMat T y).det).property (not_lt.mp ?_)
    exact fun h => hdet ((residue_eq_zero_iff _).2 ((v.mem_maximalIdeal_iff).2 h))
  have heqx : x = x i • (fun j => ι (y j)) := by
    funext j
    change x j = x i * (x j / x i)
    field_simp
  have hlin : linMat (fun i => ι.mapMatrix (T i)) x = x i • ι.mapMatrix (linMat T y) := by
    conv_lhs => arg 2; rw [heqx]
    rw [linMat_smul, map_linMat]
  refine ⟨(v (x i)).log, ?_⟩
  rw [hlin, det_smul, Fintype.card_fin, ← ι.map_det, map_mul, hunit, mul_one, map_pow,
    ← WithZero.exp_log hvi]
  simp [mul_comm]

def weightedDet {d : ℕ} (T : Fin d → Matrix (Fin d) (Fin d) K) (u : K)
    (x : Fin d → Fin d → K) : K := ∑ i : Fin d, u ^ (i : ℕ) * (linMat T (x i)).det

theorem weightedDet_aniso {d : ℕ} [NeZero d] (T : Fin d → Matrix (Fin d) (Fin d) K)
    (hu : ∀ x : Fin d → K, x ≠ 0 → ∃ m : ℤ, v ((linMat T x).det) = WithZero.exp (m * d))
    (u : K) (hv : v u = WithZero.exp (-1 : ℤ)) (x : Fin d → Fin d → K) :
    weightedDet T u x = 0 → x = 0 := by
  classical
  contrapose!
  intro hx
  have hex (i : Fin d) (hi : x i ≠ 0) :
      ∃ a : ℤ, v (u ^ (i : ℕ) * (linMat T (x i)).det) = WithZero.exp (a * d - i.val) := by
    obtain ⟨a,ha⟩ := hu _ hi
    use a
    rw [map_mul, map_pow, hv, ha]
    simpa [sub_eq_add_neg, add_comm] using (WithZero.exp_add (↑(i:ℕ) * (-1:ℤ)) (a*d)).symm
  let V (i : Fin d) := v (u ^ (i : ℕ) * (linMat T (x i)).det)
  obtain ⟨j, _, hmax⟩ := Finset.univ.exists_max_image V Finset.univ_nonempty
  obtain ⟨j₀,hj₀⟩ : ∃ i, x i ≠ 0 := by contrapose! hx; ext i j; simp [hx]
  have hjpos : 0 < V j := by
    refine lt_of_lt_of_le ?_ (hmax j₀ (Finset.mem_univ _))
    obtain ⟨a,ha⟩ := hex j₀ hj₀
    change 0 < v _
    rw [ha]; exact WithZero.exp_pos
  have hV0 {i : Fin d} (h : x i = 0) : V i = 0 := by
    simp [V, h, Matrix.det_zero]
  have hj : x j ≠ 0 := fun h => (ne_of_gt hjpos) (hV0 h)
  have hneq (i : Fin d) (hi : i ≠ j) : V i < V j := by
    refine (hmax i (Finset.mem_univ _)).lt_of_ne ?_
    by_cases hx0 : x i = 0
    · simpa [hV0 hx0] using ne_of_lt hjpos
    obtain ⟨a,ha⟩ := hex i hx0
    obtain ⟨b,hb⟩ := hex j hj
    intro heq
    change v _ = v _ at heq
    rw [ha, hb] at heq
    have hab := (WithZero.exp_injective heq)
    apply hi
    apply Fin.ext
    have hp : 0 < (d : ℤ) := by exact_mod_cast (NeZero.pos d)
    have hia : (i : ℤ) % d = i := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)
    have hja : (j : ℤ) % d = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)
    have hmod' := congrArg (fun z : ℤ => -z % (d : ℤ)) hab
    simp [Int.sub_emod, hia, hja] at hmod'
    exact_mod_cast hmod'
  intro hz
  have hsm := v.map_sum_eq_of_lt (j := j) (f := fun i : Fin d => u ^ (i : ℕ) * (linMat T (x i)).det)
    (Finset.mem_univ _) (fun i hi => hneq _ (by simpa using hi))
  change v (weightedDet T u x) = V j at hsm
  rw [hz, map_zero] at hsm
  exact hjpos.ne hsm

def weightedDetForm {d : ℕ} (T : Fin d → Matrix (Fin d) (Fin d) K)
    (u : K) (h : ∀ x, weightedDet T u x = 0 → x = 0) : Form K (Fin d → Fin d → K) d where
  val := weightedDet T u
  line m w := ∑ i : Fin d, C (u ^ (i : ℕ)) * det ((X : K[X]) • (linMat T (w i)).map C + (linMat T (m i)).map C)
  eval_line := by
    intro m w a
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_C]
    congr 1
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    change _ = linMat T (m i + a • w i)
    rw [linMat_add_smul]
    ext i j
    simp [RingHom.mapMatrix_apply, add_comm]
    exact mul_comm _ _
  degree_line := by
    intro m w
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le ..).trans ((natDegree_det_X_add_C_le ..).trans_eq (Fintype.card_fin d))
  coeff_line := by
    intro m w
    rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul]
    congr 1
    simpa only [Fintype.card_fin] using coeff_det_X_add_C_card (linMat T (w i)) (linMat T (m i))
  neg_val := by
    intro x
    simp only [weightedDet, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change u ^ _ * (linMat T (-x i)).det = _
    rw [← neg_one_smul K (x i), linMat_smul, det_smul, Fintype.card_fin]
    ring
  aniso := h

theorem exists_weightedDetForm [Finite (ResidueField v.valuationSubring)]
    (d : ℕ) [NeZero d] (u : K) (hv : v u = WithZero.exp (-1 : ℤ)) :
    ∃ (T : Fin d → Matrix (Fin d) (Fin d) K) (F : Form K (Fin d → Fin d → K) d),
      F.val = weightedDet T u := by
  obtain ⟨T,hT⟩ := exists_val_pencil v d
  exact ⟨T, weightedDetForm _ _ (weightedDet_aniso v T hT u hv), rfl⟩

open IsDedekindDomain NumberField

theorem finite_adic_residue [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    Finite (ResidueField (p.valuation K).valuationSubring) := by
  classical
  let v := p.valuation K
  let A := v.valuationSubring
  let i : 𝓞 K →+* A := (algebraMap (𝓞 K) K).codRestrict A.toSubring (fun x => by
    change v (algebraMap _ _ x) ≤ 1
    simpa [v, p.valuation_of_algebraMap] using p.intValuation_le_one x)
  let f := (residue A).comp i
  have hf : ∀ x ∈ p.asIdeal, f x = 0 := by
    intro x hx
    apply (residue_eq_zero_iff _).2
    apply v.mem_maximalIdeal_iff.mpr
    exact (p.valuation_lt_one_iff_mem (K := K) x).2 hx
  let g := Ideal.Quotient.lift p.asIdeal f hf
  have : Finite (𝓞 K ⧸ p.asIdeal) := p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot
  apply Finite.of_surjective g
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective (R := A) z
  obtain ⟨y,hy⟩ := p.exists_valuation_sub_lt_of_integer (K := K) x.property 1
  refine ⟨Ideal.Quotient.mk _ y, ?_⟩
  change residue A (i y) = residue A x
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  exact hy

theorem numberField_exists_form (K : Type*) [Field K] [NumberField K] (d : ℕ) [NeZero d] :
    ∃ (T : Fin d → Matrix (Fin d) (Fin d) K) (u : K) (F : Form K (Fin d → Fin d → K) d),
      F.val = weightedDet T u := by
  classical
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (𝓞 K)
  let p : HeightOneSpectrum (𝓞 K) := ⟨I,hI.isPrime,(I.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'⟩
  let v := p.valuation K
  have : Finite (ResidueField v.valuationSubring) := finite_adic_residue p
  obtain ⟨u,hu⟩ := p.valuation_exists_uniformizer K
  obtain ⟨T,F,hF⟩ := exists_weightedDetForm v d u hu
  exact ⟨T,u,F,hF⟩

end Erdos66.Moment