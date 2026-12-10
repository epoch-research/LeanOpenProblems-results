import Submission.SeparatingNormalization
import Submission.PencilSlice
import Submission.ConeDirection
import Submission.RadialFields
import Submission.CommonDegree

/-!
# Original-coordinate pairwise bound for cone sheets over a curve
-/

noncomputable section
namespace Erdos1083.PencilDegree

open MvPolynomial IntermediateField RadialFields ConeCoordinate NormField Matrix

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- Generic translated point. No frame or choice of pivot. -/
def displaced (x : Fin 3 → E) (a : Fin 3 → k) : Fin 3 → E :=
  fun i ↦ x i - algebraMap k E (a i)

/-- The sheet count measured in the prescribed first-coordinate chart. -/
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

/-- A curve that projects nonconstantly in one frame cannot meet a nonplane
irreducible cone generically in a coordinate plane through its apex. -/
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

/-- In a common normalization frame, compare the rank over its first
parameter with direction fields in the ORIGINAL coordinates. -/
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

/-- Pair-of-apices degree bound on an actual spatial curve prime; pivots and
sheet counts are those in the prescribed ORIGINAL frame, without any assumptions
on the apices beyond the stated cone-containment hypotheses. -/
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

/-- Ideal-membership form of the pair-of-apices sheet bound. -/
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
