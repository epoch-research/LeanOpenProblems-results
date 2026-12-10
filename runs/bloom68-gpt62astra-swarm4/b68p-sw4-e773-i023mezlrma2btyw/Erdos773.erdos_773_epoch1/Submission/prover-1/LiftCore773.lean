import Submission.LiftSep773
import Submission.LiftEigen773

/-! # The two scalar replacements for a signed, normalized count
A bad test for either coordinate of a Hermitian four-linear counting form yields a signed atomic
test with the same sign, given the mixed-slot inverse. The bound in matching the old eigenvector
uses only the L¹ norm of the new test.
-/
namespace Erdos773.Native
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

structure Dict (H : Set (ι → ℝ)) : Prop where
  nonempty : H.Nonempty
  compact : IsCompact H
  convex : Convex ℝ H
  symm : ∀ h ∈ H, -h ∈ H
  bound : ∀ h ∈ H, Box h 1

/-- Both ways of opening two opposite-side slots in the scalar-centred form. -/
structure Slices (ι : Type*) [Fintype ι] where
  left : (ι → ℝ) → ι → ι → ℝ
  right : (ι → ℝ) → ι → ι → ℝ
  left_symm : ∀ z i j, left z i j = left z j i
  right_symm : ∀ z i j, right z i j = right z j i
  switch : ∀ x z, bil (left z) x x = bil (right x) z z

lemma Box.of_le {x : ι → ℝ} {Z Z' : ℝ} (h : Box x Z) (hh : Z ≤ Z') : Box x Z' :=
  fun i => (h i).trans hh
lemma box_mass {H : Set (ι → ℝ)} (hH : Dict H) {x : ι → ℝ} {J : ℝ} (hJ : 0 ≤ J)
    (hx : AtMass H J x) : Box x J := by
  obtain ⟨h, hh, rfl⟩ := hx
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hJ]
  exact (mul_le_mul_of_nonneg_left (hH.bound h hh i) hJ).trans_eq (mul_one _)
lemma ip_self_le_one {x : ι → ℝ} (hx : Box x 1) : ip x x ≤ 1 := by
  calc ip x x ≤ av (fun _ : ι => (1:ℝ)) := av_mono fun i => by
        rw [← sq]; exact (sq_le_one_iff_abs_le_one _).mpr (hx i)
       _ = 1 := av_const _

lemma L1_le_sub_add (x y : ι → ℝ) : L1 x ≤ L1 (x-y) + L1 y := by
  calc _ ≤ av (fun i => |x i-y i| + |y i|) := av_mono fun i => by
        conv_lhs => rw [← sub_add_cancel (x i) (y i)]
        exact abs_add_le _ _
       _ = _ := av_add _ _

/-- One signed atomic replacement. The test bound of `hInv` is needed only in the
open first slot, with the second slot no larger than the normalized eigenfunction bound. -/
theorem neg_replacement {H : Set (ι → ℝ)} (hH : Dict H) {k : ι → ι → ℝ}
    {K d t : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (hd₁ : d ≤ 1) (ht : 0 < t)
    (hsym : ∀ i j, k i j = k j i) (hbound : ∀ i j, |k i j| ≤ K)
    (hInv : ∀ y g : ι → ℝ, Box y 1 → BiasLe H y t → Box g (K/d) →
        |bil k y g| ≤ d * (d/(16*K)))
    {x : ι → ℝ} (hxx : ip x x ≤ 1) (hxk : bil k x x ≤ -d) :
    ∃ p, AtMass H (1/t) p ∧ Box p (1/t) ∧ bil k p p ≤ -(d/2) := by
  have hK₀ : 0 < K := by linarith
  obtain ⟨μ,g,hμ,hg,hg₁,hgBox,he⟩ := exists_neg_eigenfunction hsym hK hbound hd hxx hxk
  let τ := d/(16*K)
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 := by dsimp [τ]; apply (div_le_one (by positivity)).mpr; linarith
  have htest : ∀ y, Box y 1 → BiasLe H y t → |ip y g| ≤ τ := by
    intro y hy hb
    have h := hInv y g hy hb hgBox
    rw [bil, he, ip_smul_right, abs_mul] at h
    have hμ' : d ≤ |μ| := by rw [abs_of_nonpos (by linarith : μ ≤ 0)]; linarith
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hμ' (abs_nonneg _)).trans h) hd
  obtain ⟨p,hp,hep⟩ := exists_atMass_L1_sub_le hH.nonempty hH.compact hH.convex
    hH.symm hg₁ ht hτ htest
  have hsymL : L1 (p-g) = L1 (g-p) := av_congr fun i => abs_sub_comm (p i) (g i)
  rw [← hsymL] at hep
  have hp₁ : L1 p ≤ 2 := by linarith [L1_le_sub_add p g]
  have hsum : L1 p + L1 g ≤ 3 := by linarith
  have habs := abs_bil_sub_bil_le k hbound p g
  have hgg : bil k g g = μ := by rw [bil, he, ip_smul_right, hg, mul_one]
  rw [hgg] at habs
  have herr : K * L1 (p-g) * (L1 p + L1 g) ≤ (3/16:ℝ)*d := by
    calc _ ≤ K * τ * 3 := mul_le_mul (mul_le_mul_of_nonneg_left hep hK₀.le) hsum
             (add_nonneg (L1_nonneg _) (L1_nonneg _)) (mul_nonneg hK₀.le hτ)
         _ = _ := by dsimp [τ]; field_simp <;> ring
  refine ⟨p,hp,box_mass hH (by positivity) hp,?_⟩
  linarith [(le_abs_self _).trans (habs.trans herr)]

/-- Each slot inverse and the two-open-slot density bounds are independent of the
chosen inputs. All sup norms are explicit. -/
structure SliceBounds (D : Slices ι) (H : Set (ι → ℝ)) (K : ℝ) (Ω : ℝ → ℝ) : Prop where
  capL : ∀ z Z, 1 ≤ Z → Box z Z → ∀ i j, |D.left z i j| ≤ K*Z^2
  capR : ∀ z Z, 1 ≤ Z → Box z Z → ∀ i j, |D.right z i j| ≤ K*Z^2
  invL : ∀ t y g z G Z, 0 < t → t ≤ 1 → Box y 1 → BiasLe H y t →
    0 < G → Box g G → 0 < Z → Box z Z → |bil (D.left z) y g| ≤ (G*Z^2)*Ω t
  invR : ∀ t y g z G Z, 0 < t → t ≤ 1 → Box y 1 → BiasLe H y t →
    0 < G → Box g G → 0 < Z → Box z Z → |bil (D.right z) y g| ≤ (G*Z^2)*Ω t

/-- A negative scalar trial forces a negative product of two signed atomic polynomials.
Unlike a bounded primal regularity decomposition, this costs only two inverse calls. -/
theorem two_replacements {D : Slices ι} {H : Set (ι → ℝ)} (hH : Dict H)
    {K d J R : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hJ : 1 ≤ J) (hR : 1 ≤ R) {Ω : ℝ → ℝ} (hB : SliceBounds D H K Ω)
    (h₁ : (K/d) * Ω (1/J) ≤ d * (d/(16*K)))
    (h₂ : ((K*J^2)/(d/2) * J^2) * Ω (1/R) ≤ (d/2) * ((d/2)/(16*(K*J^2))))
    {x z : ι → ℝ} (hx : Box x 1) (hz : Box z 1) (hbad : bil (D.left z) x x ≤ -d) :
    ∃ p q, AtMass H J p ∧ AtMass H R q ∧ bil (D.left q) p p ≤ -(d/4) := by
  have hK₀ : 0 < K := by linarith
  have hJ₀ : 0 < J := by linarith
  have hR₀ : 0 < R := by linarith
  have h₁' (y g : ι → ℝ) (hy : Box y 1) (hb : BiasLe H y (1/J)) (hg : Box g (K/d)) :
      |bil (D.left z) y g| ≤ d * (d/(16*K)) := by
    refine le_trans ?_ h₁
    simpa using hB.invL (1/J) y g z (K/d) 1 (by positivity) (by simpa only [one_div] using (inv_le_one₀ hJ₀).2 hJ)
      hy hb (by positivity) hg zero_lt_one hz
  have hcap := hB.capL z 1 le_rfl hz
  simp only [one_pow, mul_one] at hcap
  obtain ⟨p,hp,hpbox,hbadp⟩ := neg_replacement hH hK hd hd₁ (show 0 < 1/J by positivity)
    (D.left_symm z) hcap h₁' (ip_self_le_one hx) hbad
  simp only [one_div, inv_inv] at hp hpbox
  rw [D.switch] at hbadp
  have hKJ : 1 ≤ K*J^2 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hJ)
  have h₂' (y g : ι → ℝ) (hy : Box y 1) (hb : BiasLe H y (1/R)) (hg : Box g ((K*J^2)/(d/2))) :
      |bil (D.right p) y g| ≤ (d/2)*((d/2)/(16*(K*J^2))) := by
    refine (hB.invR (1/R) y g p _ J (by positivity) (by simpa only [one_div] using (inv_le_one₀ hR₀).2 hR) hy hb
      (by positivity) hg hJ₀ hpbox).trans h₂
  obtain ⟨q,hq,_,hbadq⟩ := neg_replacement hH hKJ (by positivity : 0 < d/2)
    (by linarith) (show 0 < 1/R by positivity) (D.right_symm p) (hB.capR p J hJ hpbox) h₂'
    (ip_self_le_one hz) hbadp
  simp only [one_div, inv_inv] at hq
  rw [← D.switch] at hbadq
  exact ⟨p,q,hp,hq,by linarith⟩

end
end Erdos773.Native
