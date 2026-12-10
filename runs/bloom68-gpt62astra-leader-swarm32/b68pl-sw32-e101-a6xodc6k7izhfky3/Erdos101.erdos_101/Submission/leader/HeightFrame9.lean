import Submission.HeightContact9

/-! HeightFrame9. -/

namespace Erdos101.HeightContact9
noncomputable section
open Finset Real Matrix
open scoped Matrix
variable {K I : Type*} [Field K] [Fintype I]

def matBox (v : AbsoluteValue K ℝ) (A : Matrix I I K) :=
  box v fun ij : I × I => A ij.1 ij.2

lemma entry_le (v : AbsoluteValue K ℝ) (A : Matrix I I K) (i j : I) :
    v (A i j) ≤ matBox v A := coord_le v (fun ij : I × I => A ij.1 ij.2) (i,j)

section
variable (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)

include hn in
lemma box_mulVec [Nonempty I] (A : Matrix I I K) (x : I → K) :
    box v (A *ᵥ x) ≤ matBox v A * box v x := by
  refine ciSup_le (fun i => ?_)
  change v (∑ j, A i j * x j) ≤ _
  refine hn.apply_sum_univ_le.trans (ciSup_le fun j => ?_)
  rw [map_mul]
  exact mul_le_mul (entry_le v A i j) (coord_le v x j) (v.nonneg _) ((v.nonneg _).trans (entry_le v A i j))

lemma wedge_mulVec_entry (A : Matrix I I K) (x y : I → K) (r s : I) :
    wedge (A *ᵥ x) (A *ᵥ y) (r,s) = ∑ i, ∑ j,
      A r i * A s j * wedge x y (i,j) := by
  change (∑ i, A r i * x i) * (∑ j, A s j * y j) -
    (∑ j, A s j * x j) * (∑ i, A r i * y i) = _
  rw [mul_comm (∑ j, A s j * x j)]
  simp only [sum_mul, mul_sum, wedge, mul_sub, sum_sub_distrib]
  congr 1 <;> rw [sum_comm] <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring

include hn in
lemma box_wedge_mulVec [Nonempty I] (A : Matrix I I K) (x y : I → K) :
    box v (wedge (A *ᵥ x) (A *ᵥ y)) ≤ matBox v A ^ 2 * box v (wedge x y) := by
  refine ciSup_le (fun ⟨r,s⟩ => ?_)
  rw [wedge_mulVec_entry]
  refine hn.apply_sum_univ_le.trans (ciSup_le fun i => ?_)
  refine hn.apply_sum_univ_le.trans (ciSup_le fun j => ?_)
  simp only [map_mul, pow_two]
  have ha : 0 ≤ matBox v A := (v.nonneg _).trans (entry_le v A r i)
  exact mul_le_mul (mul_le_mul (entry_le v A r i) (entry_le v A s j) (v.nonneg _) ha)
    (coord_le v (wedge x y) (i,j)) (v.nonneg _) (mul_nonneg ha ha)

include hn in
theorem contact_frame_le [DecidableEq I] {A B : Matrix I I K} {x y : I → K}
    (hinv : B*A = 1) (hw : wedge x y ≠ 0) :
    contact v (A *ᵥ x) (A *ᵥ y) ≤ contact v x y + 2*(log (matBox v A) + log (matBox v B)) := by
  obtain ⟨hx,hy⟩ : x ≠ 0 ∧ y ≠ 0 := by
    constructor <;> rintro rfl <;> apply hw <;> ext <;> simp [wedge]
  have : Nonempty I := ⟨(Function.ne_iff.mp hx).choose⟩
  have hBA (z : I → K) : B *ᵥ A *ᵥ z = z := by rw [mulVec_mulVec, hinv, one_mulVec]
  have hA (z : I → K) (hz : z ≠ 0) : A *ᵥ z ≠ 0 := by
    intro hb; apply hz; rw [← hBA z, hb, mulVec_zero]
  have hpos (M : Matrix I I K) (h : M ≠ 0) : 0 < matBox v M := by
    apply box_pos v
    intro hz; apply h; ext i j; exact congrFun hz (i,j)
  have pa : 0 < matBox v A := hpos A (fun h => (hA x hx) (by simp [h]))
  have pb : 0 < matBox v B := hpos B (fun h => hx (by rw [← hBA x, h, zero_mulVec]))
  have hwed := box_wedge_mulVec v hn B (A *ᵥ x) (A *ᵥ y)
  rw [hBA, hBA] at hwed
  have wx : 0 < box v (wedge (A *ᵥ x) (A *ᵥ y)) :=
    pos_of_mul_pos_right ((box_pos v hw).trans_le hwed) (sq_nonneg _)
  have hlog := log_le_log (box_pos v hw) hwed
  rw [log_mul (pow_ne_zero _ pb.ne') wx.ne', log_pow] at hlog
  have hbound (z : I → K) (hz : z ≠ 0) : log (box v (A *ᵥ z)) ≤ log (matBox v A) + log (box v z) := by
    rw [← log_mul pa.ne' (box_pos v hz).ne']; exact log_le_log (box_pos v (hA z hz)) (box_mulVec v hn A z)
  norm_num at hlog
  unfold contact
  linarith [hbound x hx, hbound y hy]

end
section Determinant
variable [DecidableEq I] (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)

include hn in
lemma det_le_prod_envelope (A : Matrix I I K) (w : I → ℝ)
    (h : ∀ i j, v (A i j) ≤ w j) : v A.det ≤ ∏ j, w j := by
  rw [det_apply']
  apply hn.apply_sum_univ_le.trans
  apply ciSup_le
  intro σ
  have hs : v (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with H|H <;> simp [H]
  rw [map_mul, hs, one_mul, map_prod]
  exact prod_le_prod (fun _ _ => v.nonneg _) (fun j _ => h _ j)

def frameMatrix (U : Matrix I I K) (p : I → K) : Matrix I I K :=
  Matrix.of (fun i j => U i j * (U.updateCol j p).det)

lemma frameMatrix_apply (U : Matrix I I K) (p : I → K) (i j : I) :
    frameMatrix U p i j = U i j * (U.updateCol j p).det := rfl

include hn in
lemma frameMatrix_box [Nonempty I] (U : Matrix I I K) (p : I → K) :
    matBox v (frameMatrix U p) ≤ box v p * ∏ j, box v (fun i => U i j) := by
  refine ciSup_le (fun ⟨i,j⟩ => ?_)
  let w (k : I) : ℝ := box v (fun i => U i k)
  have hdet : v (U.updateCol j p).det ≤ (∏ k ∈ univ.erase j, w k) * box v p := by
    have h := det_le_prod_envelope v hn (U.updateCol j p) (fun k => if k = j then box v p else w k) (by
      intro a k; by_cases hk : k = j
      · subst k; simpa using coord_le v p a
      · simpa [Matrix.updateCol_apply, hk] using coord_le v (fun i => U i k) a)
    convert h using 1
    rw [← prod_erase_mul (s := univ) (a := j) _ (mem_univ _)]
    simp only [ite_true]
    congr 1
    exact prod_congr rfl (fun k hk => by simp [(mem_erase.mp hk).1])
  change v (U i j * (U.updateCol j p).det) ≤ box v p * ∏ k, w k
  rw [map_mul, ← prod_erase_mul (s := univ) (a := j) w (mem_univ _)]
  calc
    _ ≤ w j * ((∏ k ∈ univ.erase j, w k) * box v p) := mul_le_mul
      (coord_le v (fun i => U i j) i) hdet (v.nonneg _) ((v.nonneg _).trans (coord_le v (fun i => U i j) i))
    _ = _ := by ring

end Determinant

section Integrated
variable {n : ℕ}
local notation "B" => Fin (n+1)
variable (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)
include hn in
lemma adj_le (A : Matrix B B K) : matBox v A.adjugate ≤ matBox v A ^ n := by
  refine ciSup_le (fun ⟨i,j⟩ => ?_)
  change v (A.adjugate i j) ≤ _
  rw [adjugate_fin_succ_eq_det_submatrix, map_mul]
  simp only [map_pow, v.map_neg, map_one, one_pow, one_mul]
  simpa using det_le_prod_envelope v hn (A.submatrix j.succAbove i.succAbove) (fun _ => matBox v A)
    (fun _ _ => entry_le v A _ _)

def invFrame (A : Matrix B B K) : Matrix B B K := A.det⁻¹ • A.adjugate

lemma invFrame_mul {A : Matrix B B K} (hA : A.det ≠ 0) : invFrame A * A = 1 := by
  rw [invFrame, smul_mul, adjugate_mul, smul_smul, inv_mul_cancel₀ hA, one_smul]

include hn in
lemma distortion_det (A : Matrix B B K) (hA : A.det ≠ 0) :
    log (matBox v (invFrame A)) + log (matBox v A) ≤ (n+1 : ℝ) * log (matBox v A) - log (v A.det) := by
  have hapos {M : Matrix B B K} (h : M ≠ 0) : 0 < matBox v M := by
    apply box_pos v
    contrapose! h; ext i j; exact congrFun h (i,j)
  have ha := hapos (show A ≠ 0 by rintro rfl; exact hA (by simp))
  have hb := hapos (show invFrame A ≠ 0 by intro hz; simpa [hz] using invFrame_mul hA)
  have : matBox v (invFrame A) = v (A.det⁻¹) * matBox v A.adjugate :=
    box_scale v (fun ij : B × B => A.adjugate ij.1 ij.2) A.det⁻¹
  have hm : matBox v (invFrame A) ≤ (v A.det)⁻¹ * (matBox v A) ^ n := by
    rw [this, map_inv₀]; exact mul_le_mul_of_nonneg_left (adj_le v hn _) (inv_nonneg.mpr (v.nonneg _))
  have hlog := log_le_log hb hm
  rw [log_mul, log_inv, log_pow] at hlog
  · linarith
  · exact inv_ne_zero ((v.pos hA).ne')
  · exact pow_ne_zero _ ha.ne'

variable {V : Type*}
theorem frame_total_bound (P : Finset V) (m : V → ℝ) (vm : V → AbsoluteValue K ℝ)
    (hnm : ∀ w ∈ P, IsNonarchimedean (vm w)) (hm : ∀ w ∈ P, 0 ≤ m w)
    (U : Matrix B B K) (p : B → K) (hG : (frameMatrix U p).det ≠ 0)
    (hU : ∀ j, (fun i => U i j) ≠ 0) (hp : p ≠ 0)
    (hPF : ∑ w ∈ P, m w * log (vm w (frameMatrix U p).det) = 0) :
    ∑ w ∈ P, m w * (log (matBox (vm w) (invFrame (frameMatrix U p))) + log (matBox (vm w) (frameMatrix U p)))
    ≤ (n+1 : ℝ) * ((∑ w ∈ P, m w * log (box (vm w) p)) + ∑ j, ∑ w ∈ P, m w * log (box (vm w) (fun i => U i j))) := by
  let G := frameMatrix U p
  have hGpos (w : V) : 0 < matBox (vm w) G := by
    apply box_pos
    intro hz; apply hG
    have he : G = 0 := by ext i j; exact congrFun hz (i,j)
    change G.det = 0; simp [he]
  have hlog (w : V) (hw : w ∈ P) := log_le_log (hGpos w) (frameMatrix_box (vm w) (hnm w hw) U p)
  change (∑ w ∈ P, m w * (log (matBox (vm w) (invFrame G)) + log (matBox (vm w) G))) ≤ _
  calc
    _ ≤ ∑ w ∈ P, ((n+1 : ℝ) * (m w * log (box (vm w) p)) +
          ∑ j, (n+1 : ℝ) * (m w * log (box (vm w) (fun i => U i j))) -
          m w * log (vm w G.det)) := by
      apply sum_le_sum
      intro w hw
      have h := hlog w hw
      rw [log_mul (box_pos (vm w) hp).ne' (prod_ne_zero_iff.mpr fun j _ => (box_pos (vm w) (hU j)).ne'),
        log_prod (fun j _ => (box_pos (vm w) (hU j)).ne')] at h
      have hu := distortion_det (vm w) (hnm w hw) G hG
      change log (matBox (vm w) G) ≤ _ at h
      calc
        _ ≤ m w * ((n+1 : ℝ) * (log (box (vm w) p) + ∑ j, log (box (vm w) (fun i => U i j))) - log (vm w G.det)) :=
          mul_le_mul_of_nonneg_left (hu.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left h (by positivity)) _)) (hm w hw)
        _ = _ := by simp_rw [← mul_sum]; ring
    _ = _ := by
      change ∑ w ∈ P, m w * log (vm w G.det) = 0 at hPF
      rw [sum_sub_distrib, hPF, sub_zero, sum_add_distrib,
        ← mul_sum, sum_comm, mul_add]
      congr 1; simp_rw [← mul_sum]

end Integrated
section Restrict
variable {J : Type*} [Fintype J] [Nonempty J]
lemma contact_proj (v : AbsoluteValue K ℝ) (f : J → I) {x y : I → K}
    (hx : box v (x ∘ f) = box v x) (hy : box v (y ∘ f) = box v y)
    (hw : wedge (x ∘ f) (y ∘ f) ≠ 0) :
    contact v x y ≤ contact v (x ∘ f) (y ∘ f) := by
  have h : box v (wedge (x ∘ f) (y ∘ f)) ≤ box v (wedge x y) :=
    ciSup_le (fun ⟨i,j⟩ => coord_le v (wedge x y) (f i,f j))
  simp only [contact, hx, hy]
  linarith [Real.log_le_log (box_pos v hw) h]
end Restrict

section Averaging
variable {V F : Type*} [Fintype F] [Nonempty F]
theorem cost_of_many_frames (P : Finset V) (m c : V → ℝ) (g : V → Finset F) (d : F → V → ℝ)
    {p C : ℝ} (hp : 0 < p) (hm : ∀ i ∈ P, 0 ≤ m i) (hc : ∀ i ∈ P, 0 ≤ c i)
    (hd : ∀ j i, i ∈ P → 0 ≤ d j i) (hfreq : ∀ i ∈ P, p * Fintype.card F ≤ (g i).card)
    (hgood : ∀ i ∈ P, ∀ j ∈ g i, c i ≤ d j i)
    (htotal : ∀ j, ∑ i ∈ P, m i * d j i ≤ C) :
    ∑ i ∈ P, m i * c i ≤ C / p := by
  have hpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h1 (i : V) (hi : i ∈ P) : (p * Fintype.card F) * c i ≤ ∑ j, d j i := by
    calc
      _ ≤ ((g i).card : ℝ) * c i := mul_le_mul_of_nonneg_right (hfreq i hi) (hc i hi)
      _ = ∑ _j ∈ g i, c i := by simp
      _ ≤ ∑ j ∈ g i, d j i := sum_le_sum (hgood i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hd j i hi)
  have H : (p * Fintype.card F) * (∑ i ∈ P, m i * c i) ≤ Fintype.card F * C := by
    calc
      _ = ∑ i ∈ P, m i * ((p * Fintype.card F) * c i) := by
        rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
      _ ≤ ∑ i ∈ P, m i * (∑ j, d j i) := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h1 i hi) (hm i hi)
      _ = ∑ j, ∑ i ∈ P, m i * d j i := by simp only [mul_sum]; rw [sum_comm]
      _ ≤ _ := by simpa using sum_le_sum (s := univ) (fun j _ => htotal j)
  exact (le_div_iff₀ hp).mpr <| (mul_le_mul_iff_right₀ hpos).mp (by simpa only [mul_comm, mul_left_comm, mul_assoc] using H)
end Averaging

end
end Erdos101.HeightContact9
