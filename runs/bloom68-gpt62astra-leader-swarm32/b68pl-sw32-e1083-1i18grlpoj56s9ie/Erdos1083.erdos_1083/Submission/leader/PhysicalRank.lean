import Submission.AffineDegree
import Submission.BaseSupport

/-! # Physical rank from a curve occupancy bound

The ambient enumeration need not equal the polynomial coordinates. In particular,
the same statement applies to an affine chart of a projective physical cloud.
Only the rank on the queried subset occurs in the conclusion.
-/

namespace Erdos1083.PhysicalRank

open MvPolynomial Finset Module Erdos1083.BaseSupport Erdos1083.Hilbert

variable {K σ α : Type*} [Field K] [Fintype σ]
local notation "Pols" => MvPolynomial σ K

/-- The point ideal is taken in the polynomial chart, not in the index space. -/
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

/-- Point multiplicities up to two are allowed (e.g. two antipodes at the
same projective site). The following theorem is valid over any field. -/
def CurveCap (z : α → σ → K) (P : Finset α) (B : ℕ) : Prop :=
  ∀ Q : Ideal Pols, Q.IsPrime → Erdos1083.Affine.dim K Q = 1 →
    (sites z P Q).card ≤ B * Erdos1083.Affine.degree Q

/-- Bounded presentation Hilbert lower. The union here contains only one stratum of
components; no purity of the base ideal of the data is required. -/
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

/-- A zero-dimensional component can carry at most one distinct chart site. -/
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

/-- Numerical credit used for each independent-packet color palette. -/
def rankConstant (d C : ℕ) : ℕ := 2 * (d+1) * d.factorial * (C*(d+1)+1)^d

/-- Direct physical rank input for `RankColor.exists_independent_packets`. Only
unweighted section degrees and the geometric curve cap appear in the assumptions.
Each subset `T ⊆ P` gets its own evaluation span. -/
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
