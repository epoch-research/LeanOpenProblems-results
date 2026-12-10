import FormalConjecturesUtil

/-! # Relative heights and diameter anchors for positive integers -/

namespace Erdos126

/-- Logarithmic projective height of the rational ratio of two positive integers. -/
noncomputable def height1 (a b : ℕ) : ℝ :=
  Real.log ((max a b : ℕ) / (a.gcd b : ℝ))

theorem height1_comm (a b : ℕ) : height1 a b = height1 b a := by
  simp [height1, Nat.gcd_comm b a, max_comm b a]

theorem height1_self {a : ℕ} (ha : 0 < a) : height1 a a = 0 := by
  simp [height1, ha.ne']

private theorem ratHeight_pos1 {a b : ℕ} (ha : 0 < a) :
    0 < (max a b : ℕ) / (a.gcd b : ℝ) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hm : 0 < max a b := lt_of_lt_of_le ha (le_max_left ..)
  positivity

theorem height1_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    height1 a c ≤ height1 a b + height1 b c := by
  have hg : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [mul_comm b a]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  have hgc := Nat.gcd_pos_of_pos_left c ha
  have hgg := Nat.le_of_dvd (Nat.mul_pos hb hgc) hg
  have hm : (max a c) * b ≤ (max a b) * (max b c) := by
    rcases le_total c a with w | w
    · rw [max_eq_left w]
      exact Nat.mul_le_mul (le_max_left ..) (le_max_left ..)
    · rw [max_eq_right w, mul_comm c b]
      exact Nat.mul_le_mul (le_max_right ..) (le_max_right ..)
  have h : (max a c) * (a.gcd b * b.gcd c) ≤ (max a b * max b c) * a.gcd c := by
    calc
      _ ≤ (max a c) * (b * a.gcd c) := Nat.mul_le_mul_left _ hgg
      _ = ((max a c) * b) * a.gcd c := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  unfold height1
  rw [← Real.log_mul (ratHeight_pos1 ha).ne' (ratHeight_pos1 hb).ne']
  apply Real.log_le_log (ratHeight_pos1 ha)
  rw [div_mul_div_comm, div_le_div_iff₀]
  · exact_mod_cast h
  · exact_mod_cast hgc
  · have := Nat.gcd_pos_of_pos_left b ha
    have := Nat.gcd_pos_of_pos_left c hb
    positivity

theorem height1_ge_logtwo {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 2 ≤ height1 a b := by
  have hm : (a.gcd b) < max a b := by
    rcases lt_or_gt_of_ne hab with w | w
    · exact (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)).trans_lt (w.trans_le (le_max_right ..))
    · exact (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)).trans_lt (w.trans_le (le_max_left ..))
  have hd : a.gcd b ∣ max a b := by
    rcases le_total a b with w|w
    · simpa only [max_eq_right w] using Nat.gcd_dvd_right a b
    · simpa only [max_eq_left w] using Nat.gcd_dvd_left a b
  have h : 2 * a.gcd b ≤ max a b := by
    obtain ⟨c, hh⟩ := hd
    have h2 : 2 ≤ c := by
      by_contra! H
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : c ≤ 1) with h|h <;>
        simp [hh,h] at hm
    calc
      _ ≤ c * a.gcd b := Nat.mul_le_mul_right _ h2
      _ = _ := (Nat.mul_comm ..).trans hh.symm
  apply Real.log_le_log (by norm_num)
  change 2 ≤ (max a b : ℕ) / (a.gcd b : ℝ)
  rw [le_div_iff₀ (by exact_mod_cast Nat.gcd_pos_of_pos_left b ha)]
  exact_mod_cast h

/-- A diametral pair of a finite set of positive integers: at least one endpoint
is far (and distinct) from any given member. -/
theorem height1_anchors {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hsiz : 2 ≤ A.card) :
    ∃ u ∈ A, ∃ v ∈ A, Real.log 2 ≤ height1 u v ∧
      (∀ a ∈ A, ∀ b ∈ A, height1 a b ≤ height1 u v) ∧
      (∀ b ∈ A, ∃ a ∈ ({u, v} : Finset ℕ), a ≠ b ∧ height1 u v ≤ 2 * height1 a b) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hsiz
  have hne : A.Nonempty := ⟨x,hx⟩
  obtain ⟨⟨u,v⟩, huv, hmax⟩ := Finset.exists_max_image (A ×ˢ A)
    (fun z : ℕ × ℕ => height1 z.1 z.2) (hne.product hne)
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  have HD : Real.log 2 ≤ height1 u v := (height1_ge_logtwo (hpos _ hx) (hpos _ hy) hxy).trans
    (hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩))
  have h0 : 0 < height1 u v := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le HD
  refine ⟨u,hu,v,hv,HD,fun a ha b hb => hmax (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩),?_⟩
  intro b hb
  have ht := height1_triangle (hpos _ hu) (hpos _ hb) (hpos _ hv)
  rw [height1_comm b v] at ht
  rcases le_total (height1 v b) (height1 u b) with h|h
  · refine ⟨u, by simp, ?_, by linarith⟩
    rintro rfl
    rw [height1_self (hpos _ hu)] at ht h
    linarith
  · refine ⟨v, by simp, ?_, by linarith⟩
    rintro rfl
    rw [height1_self (hpos _ hv)] at ht h
    linarith

end Erdos126
