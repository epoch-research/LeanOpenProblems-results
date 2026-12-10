module
public import Submission.UpperExistence
public import Submission.PentagonSAT
public import Submission.PentagonProjection
public import Submission.PentagonHull

@[expose] public section

/-! New pentagon lemmas, independent of the two unfinished targets. -/
open EuclideanGeometry
namespace Erdos107Certificate.Pentagon
open BaseCases UpperExistence
set_option maxRecDepth 4000
set_option maxHeartbeats 0

/-- Determinant interpolation in an x-ordered quadruple. -/
theorem det_interpolate (a b c d : ℝ²) :
    (c 0 - a 0) * det a b d =
      (d 0 - a 0) * det a b c + (b 0 - a 0) * det a c d := by
  simp only [det]
  ring

/-- Interpolation between the consecutive triangles. -/
theorem det_interpolate_consecutive (a b c d : ℝ²) :
    (c 0 - b 0) * det a b d =
      (d 0 - b 0) * det a b c + (b 0 - a 0) * det b c d := by
  simp only [det]
  ring

/-- A positive linear interpolation preserves the common strict sign. -/
theorem sign_interpolate {x y z u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : u * z = v * x + w * y)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : decide (0 < x) = decide (0 < y)) :
    decide (0 < z) = decide (0 < x) := by
  by_cases h : 0 < x
  · have h' : 0 < y := by simpa [h] using hxy.symm
    have hz : 0 < z := (mul_pos_iff_of_pos_left hu).mp
      (he.symm ▸ add_pos (mul_pos hv h) (mul_pos hw h'))
    simp [h, hz]
  · have h' : ¬0 < y := by simpa [h] using hxy.symm
    have hx' : x < 0 := lt_of_le_of_ne (le_of_not_gt h) hx
    have hy' : y < 0 := lt_of_le_of_ne (le_of_not_gt h') hy
    have huz : u * z < 0 :=
      he.symm ▸ add_neg (mul_neg_of_pos_of_neg hv hx') (mul_neg_of_pos_of_neg hw hy')
    have hz : z < 0 := by nlinarith only [huz, hu]
    simp [h, not_lt_of_gt hz]

/-- The ordered determinant signs form a monotone four-packet. -/
theorem determinant_packet {a b c d : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (hA : det a b c ≠ 0) (hB : det a b d ≠ 0)
    (hC : det a c d ≠ 0) (hD : det b c d ≠ 0) :
    PentagonSAT.Packet (decide (0 < det a b c)) (decide (0 < det a b d))
      (decide (0 < det a c d)) (decide (0 < det b c d)) := by
  have h₁ : decide (0 < det a b c) = decide (0 < det a c d) →
      decide (0 < det a b d) = decide (0 < det a b c) :=
    sign_interpolate (sub_pos.mpr (hab.trans hbc))
      (sub_pos.mpr (hab.trans (hbc.trans hcd))) (sub_pos.mpr hab)
      (det_interpolate a b c d) hA hC
  have h₂ : decide (0 < det a b c) = decide (0 < det b c d) →
      decide (0 < det a b d) = decide (0 < det a b c) :=
    sign_interpolate (sub_pos.mpr hbc) (sub_pos.mpr (hbc.trans hcd))
      (sub_pos.mpr hab) (det_interpolate_consecutive a b c d) hA hD
  have he : (d 0 - b 0) * det a c d =
      (d 0 - c 0) * det a b d + (d 0 - a 0) * det b c d := by
    simp only [det]; ring
  have h₃ : decide (0 < det a b d) = decide (0 < det b c d) →
      decide (0 < det a c d) = decide (0 < det a b d) :=
    sign_interpolate (sub_pos.mpr (hbc.trans hcd)) (sub_pos.mpr hcd)
      (sub_pos.mpr (hab.trans (hbc.trans hcd))) he hB hD
  have rule : ∀ A B C D : Bool, (A = C → B = A) →
      (A = D → B = A) → (B = D → C = B) →
      PentagonSAT.Packet A B C D := by
    unfold PentagonSAT.Packet
    decide
  exact rule _ _ _ _ h₁ h₂ h₃

/-- A shear leaves signed triangle area unchanged. -/
noncomputable def shear (t : ℝ) (a : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![a 0 + t * a 1, a 1]

theorem det_shear (t : ℝ) (a b c : ℝ²) :
    det (shear t a) (shear t b) (shear t c) = det a b c := by
  dsimp [det, shear]
  ring

/-- The same packet condition when ordering by a generic shear projection. -/
theorem determinant_packet_shear (t : ℝ) {a b c d : ℝ²}
    (hab : a 0 + t * a 1 < b 0 + t * b 1)
    (hbc : b 0 + t * b 1 < c 0 + t * c 1)
    (hcd : c 0 + t * c 1 < d 0 + t * d 1)
    (hA : det a b c ≠ 0) (hB : det a b d ≠ 0)
    (hC : det a c d ≠ 0) (hD : det b c d ≠ 0) :
    PentagonSAT.Packet (decide (0 < det a b c)) (decide (0 < det a b d))
      (decide (0 < det a c d)) (decide (0 < det b c d)) := by
  simpa only [det_shear] using
    (determinant_packet (a := shear t a) (b := shear t b)
      (c := shear t c) (d := shear t d) hab hbc hcd
      (by simpa only [det_shear] using hA) (by simpa only [det_shear] using hB)
      (by simpa only [det_shear] using hC) (by simpa only [det_shear] using hD))

/-- Strict signs of a product, with zero factors excluded. -/
theorem sign_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    decide (0 < a * b) = !(decide (0 < a) ^^ decide (0 < b)) := by
  rcases lt_or_gt_of_ne ha with hA | hA <;>
    rcases lt_or_gt_of_ne hb with hB | hB
  · simp [not_lt_of_gt hA, not_lt_of_gt hB, mul_pos_of_neg_of_neg hA hB]
  · simp [not_lt_of_gt hA, hB, not_lt_of_gt (mul_neg_of_neg_of_pos hA hB)]
  · simp [hA, not_lt_of_gt hB, not_lt_of_gt (mul_neg_of_pos_of_neg hA hB)]
  · simp [hA, hB, mul_pos hA hB]

/-- Even parity of four nonzero signed areas makes their product positive. -/
theorem product_pos_of_even4 {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : PentagonSAT.Even4 (decide (0 < a)) (decide (0 < b))
      (decide (0 < c)) (decide (0 < d))) : 0 < a * b * c * d := by
  apply of_decide_eq_true
  rw [sign_mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd,
    sign_mul (mul_ne_zero ha hb) hc, sign_mul ha hb]
  have rule : ∀ A B C D : Bool, PentagonSAT.Even4 A B C D →
      Bool.not (Bool.xor (Bool.not (Bool.xor (Bool.not (Bool.xor A B)) C)) D) = true := by
    unfold PentagonSAT.Even4
    decide
  exact rule _ _ _ _ h

/-- Nine points ordered by a generic projection contain a convex pentagon. -/
theorem nine_points_have_convex_five (p : Fin 9 → ℝ²) (t : ℝ)
    (horder : StrictMono (fun i => (p i) 0 + t * (p i) 1))
    (hdet : ∀ i j k, i < j → j < k → det (p i) (p j) (p k) ≠ 0) :
    HasConvexNGon 5 (Set.range p) := by
  classical
  let s : Fin 9 → Fin 9 → Fin 9 → Bool := fun i j k => decide (0 < det (p i) (p j) (p k))
  have hs : PentagonSAT.Good s := by
    intro a b c d hab hbc hcd
    exact determinant_packet_shear t (horder hab) (horder hbc) (horder hcd)
      (hdet a b c hab hbc) (hdet a b d hab (hbc.trans hcd))
      (hdet a c d (hab.trans hbc) hcd) (hdet b c d hbc hcd)
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,hfive⟩ := PentagonSAT.nine_signotope s hs
  have hquad : ∀ i j k l, i < j → j < k → k < l →
      PentagonSAT.Even4 (s i j k) (s i j l) (s i k l) (s j k l) →
      0 < quadDet (p i) (p j) (p k) (p l) := by
    intro i j k l hij hjk hkl h
    exact product_pos_of_even4 (hdet i j k hij hjk)
      (hdet i j l hij (hjk.trans hkl)) (hdet i k l (hij.trans hjk) hkl)
      (hdet j k l hjk hkl) h
  exact hasConvexFive_of_quadDet_pos ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩ ⟨e,rfl⟩
    (hquad a b c d hab hbc hcd hfive.1)
    (hquad a b c e hab hbc (hcd.trans hde) hfive.2.1)
    (hquad a b d e hab (hbc.trans hcd) hde hfive.2.2.1)
    (hquad a c d e (hab.trans hbc) hcd hde hfive.2.2.2.1)
    (hquad b c d e hbc hcd hde hfive.2.2.2.2)

/-- The sharp five-gon upper bound in the original set-based definitions. -/
theorem nine_mem_cardSet : 9 ∈ Threshold.cardSet 5 := by
  classical
  intro P hP hGP
  obtain ⟨t,p,hp,hmem,horder⟩ := exists_projection_order hP
  have hdet : ∀ i j k, i < j → j < k → det (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hjk
    apply det_ne_zero_of_not_collinear
    exact hGP (hmem i) (hmem j) (hmem k)
      (hp.ne hij.ne) (hp.ne hjk.ne) (hp.ne (hij.trans hjk).ne)
  obtain ⟨Q,hQ,hQsub,hconv⟩ := nine_points_have_convex_five p t horder hdet
  exact ⟨Q,hQ,hQsub.trans (Set.range_subset_iff.mpr hmem),hconv⟩

/-- The exact threshold for a convex pentagon. This is only the n = 5 case. -/
theorem f_five : Threshold.f 5 = 9 := by
  have hlo : 9 ≤ Threshold.f 5 := by
    simpa using power_add_one_le_f 5 (by decide)
  exact le_antisymm (Nat.sInf_le nine_mem_cardSet) hlo

end Erdos107Certificate.Pentagon
