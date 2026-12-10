import Mathlib

/-! A criterion for two sets of directions to lie in complementary projective intervals. -/

open Set Function
namespace Band19

/-- Determinant of two unit vectors given by angles measured in sixth-turns. -/
noncomputable def det (a b : ℝ) := Real.sin ((b-a) * Real.pi / 3)

noncomputable def rect (a₁ a₂ b₁ b₂ : ℝ) := det a₁ b₁ * det a₁ b₂ * det a₂ b₁ * det a₂ b₂

@[simp] theorem det_add_three_left (a b : ℝ) : det (a+3) b = -det a b := by
  unfold det
  rw [show (b-(a+3))*Real.pi/3 = (b-a)*Real.pi/3-Real.pi by ring, Real.sin_sub_pi]

@[simp] theorem det_add_three_right (a b : ℝ) : det a (b+3) = -det a b := by
  unfold det
  rw [show (b+3-a)*Real.pi/3 = (b-a)*Real.pi/3+Real.pi by ring, Real.sin_add_pi]

private theorem per₁ (a₂ b₁ b₂ : ℝ) : Periodic (fun x => rect x a₂ b₁ b₂) 3 := by
  intro t; simp [rect]
private theorem per₂ (a₁ b₁ b₂ : ℝ) : Periodic (fun x => rect a₁ x b₁ b₂) 3 := by
  intro t; simp [rect]
private theorem per₃ (a₁ a₂ b₂ : ℝ) : Periodic (fun x => rect a₁ a₂ x b₂) 3 := by
  intro t; simp [rect]
private theorem per₄ (a₁ a₂ b₁ : ℝ) : Periodic (fun x => rect a₁ a₂ b₁ x) 3 := by
  intro t; simp [rect]

private theorem per_red {f : ℝ → ℝ} (hf : Periodic f 3) (p x : ℝ) :
    f (toIcoMod (by norm_num : (0:ℝ)<3) p x) = f x := by
  rw [← self_sub_toIcoDiv_zsmul]; exact hf.sub_zsmul_eq _

noncomputable def red (p : ℝ) : ℝ → ℝ := toIcoMod (by norm_num : (0:ℝ)<3) p

private theorem rect_red (p x y z w : ℝ) : rect (red p x) (red p y) (red p z) (red p w) = rect x y z w := by
  exact (per_red (per₁ _ _ _) p x).trans ((per_red (per₂ _ _ _) p y).trans
    ((per_red (per₃ _ _ _) p z).trans (per_red (per₄ _ _ _) p w)))

private theorem det_pos {x y : ℝ} (h₁ : x < y) (h₂ : y < x+3) : 0 < det x y := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (sub_pos.mpr h₁) Real.pi_pos) (by norm_num)
  · have h : (y-x) * Real.pi < 3 * Real.pi := mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
    linarith

private theorem det_neg {x y : ℝ} (h₁ : x < y) (h₂ : y < x+3) : det y x < 0 := by
  calc det y x = - det x y := by
         unfold det; rw [← Real.sin_neg]; congr 1; ring
       _ < 0 := neg_neg_of_pos (det_pos h₁ h₂)

private theorem rect_neg_of_alternates {p x b y : ℝ} (hx : p<x) (hxb : x<b) (hby : b<y)
    (hy : y<p+3) : rect x y p b < 0 := by
  have h₁ := det_neg hx (show x<p+3 by linarith)
  have h₂ := det_pos hxb (show b<x+3 by linarith)
  have h₃ := det_neg (show p<y by linarith) hy
  have h₄ := det_neg hby (show y<b+3 by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h₁ h₂) h₃) h₄

/-- Membership in a projective angular interval repeated modulo three sixth-turns. -/
def Strip (l r : ℝ) : Set ℝ := {x | ∃ n : ℤ, x - n*3 ∈ Icc l r}

private theorem perturb {A : Set ℝ} (hA : IsOpen A) {p x q : ℝ} (hx : x ∈ A)
    (hxq : red p x < q) (hq : q ≤ p+3) : ∃ y ∈ A, p < red p y ∧ red p y < q := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hA x hx
  let t := min δ (q-red p x)/2
  have ht : 0 < t := half_pos (lt_min hδ (sub_pos.mpr hxq))
  have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ (q-red p x)]
  have htq : red p x + t < q := by dsimp [t]; linarith [min_le_right δ (q-red p x)]
  have hpx : p ≤ red p x := left_le_toIcoMod _ _ _
  have hr : red p (x+t) = red p x + t := by
    apply (toIcoMod_eq_iff (by norm_num : (0:ℝ)<3)).mpr
    refine ⟨⟨by linarith, lt_of_lt_of_le htq hq⟩,toIcoDiv (by norm_num : (0:ℝ)<3) p x,?_⟩
    have eq : red p x + toIcoDiv (by norm_num : (0:ℝ)<3) p x • (3:ℝ) = x :=
      toIcoMod_add_toIcoDiv_zsmul _ _ _
    linarith
  refine ⟨x+t,hball ?_,hr ▸ (show p < red p x+t by linarith),hr ▸ htq⟩
  simpa only [Metric.mem_ball, Real.dist_eq,add_sub_cancel_left,abs_of_pos ht] using htδ

/-- If each cross-determinant rectangle has nonnegative product, the projective sets
of directions lie in complementary angular intervals. No path-connectedness hypothesis
on either of the given sets is required. -/
theorem complementary_strips {A B : Set ℝ} (hAop : IsOpen A) (hA : A.Nonempty) (hB : B.Nonempty)
    (hc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ B, ∀ w ∈ B, 0 ≤ rect x y z w) :
    ∃ l r : ℝ, l ≤ r ∧ r ≤ l+3 ∧ A ⊆ Strip l r ∧ B ⊆ Strip r (l+3) := by
  obtain ⟨p,hp⟩ := hB
  let C := red p '' A
  have hn : C.Nonempty := hA.image (red p)
  have hlo : p ∈ lowerBounds C := by rintro _ ⟨x,_,rfl⟩; exact left_le_toIcoMod _ _ _
  have hup : p+3 ∈ upperBounds C := by rintro _ ⟨x,_,rfl⟩; exact (toIcoMod_lt_right _ _ _).le
  have hlo' := le_csInf hn hlo
  have hup' := csSup_le hn hup
  obtain ⟨z,hz⟩ := hn
  have hn : C.Nonempty := ⟨z,hz⟩
  have hnr := (csInf_le ⟨_,hlo⟩ hz).trans (le_csSup ⟨_,hup⟩ hz)
  have eqp : red p p = p := toIcoMod_apply_left _ p
  refine ⟨sInf C,sSup C,hnr,by linarith,?_,?_⟩
  · intro x hx
    refine ⟨toIcoDiv (by norm_num : (0:ℝ)<3) p x,?_⟩
    rw [self_sub_toIcoDiv_mul]
    exact ⟨csInf_le ⟨_,hlo⟩ ⟨x,hx,rfl⟩,le_csSup ⟨_,hup⟩ ⟨x,hx,rfl⟩⟩
  · intro b hb
    let k := toIcoDiv (by norm_num : (0:ℝ)<3) p b
    have hbk : b - k*3 = red p b := self_sub_toIcoDiv_mul _ _ _
    have hkℓ : p ≤ red p b := left_le_toIcoMod _ _ _
    have hkᵣ : red p b < p+3 := toIcoMod_lt_right _ _ _
    have no : ¬(sInf C < red p b ∧ red p b < sSup C) := by
      rintro ⟨hl,hr⟩
      obtain ⟨_,⟨x,hx,rfl⟩,hxb⟩ := exists_lt_of_csInf_lt hn hl
      obtain ⟨_,⟨y,hy,rfl⟩,hby⟩ := exists_lt_of_lt_csSup hn hr
      obtain ⟨x',hx',hpx,hx'b⟩ := perturb hAop hx hxb hkᵣ.le
      have nn : 0 ≤ rect (red p x') (red p y) p (red p b) := by
        simpa only [eqp] using (show 0 ≤ rect (red p x') (red p y) (red p p) (red p b) by
          rw [rect_red]; exact hc x' hx' y hy p hp b hb)
      exact (rect_neg_of_alternates hpx hx'b hby (toIcoMod_lt_right _ _ _)).not_ge nn
    by_cases he : sSup C ≤ red p b
    · exact ⟨k,by rw [hbk]; exact ⟨he, by linarith⟩⟩
    · have hble : red p b ≤ sInf C := by by_contra! h; exact no ⟨h,lt_of_not_ge he⟩
      refine ⟨k-1,?_⟩
      push_cast
      constructor <;> linarith

/-- A consistent orientation of the tangents of `B` puts `A` and `B` in complementary
bands provided no normal from `A` sees the tangents of `B` with opposite signs. -/
theorem strips_of_oriented {A B : Set ℝ} (hop : IsOpen A) (hA : A.Nonempty) (hB : B.Nonempty)
    (s : ℝ → ℝ) (hs : ∀ v ∈ B, s v ≠ 0)
    (hco : ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ B, 0 ≤ (s v * det u v) * (s w * det u w)) :
    ∃ l r : ℝ, l ≤ r ∧ r ≤ l+3 ∧ A ⊆ Strip l r ∧ B ⊆ Strip r (l+3) := by
  apply complementary_strips hop hA hB
  intro x hx y hy v hv w hw
  have h := mul_nonneg (hco x hx v hv w hw) (hco y hy v hv w hw)
  have hp := sq_pos_of_ne_zero (mul_ne_zero (hs v hv) (hs w hw))
  apply (mul_nonneg_iff_of_pos_left hp).1
  convert h using 1; unfold rect; ring

end Band19
