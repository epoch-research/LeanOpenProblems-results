import FormalConjecturesUtil

/-! # A distance obtained from the height of reduced ratios -/

namespace E126Aux

noncomputable def ht (a b : ℕ) : ℝ := Real.log ((max a b / a.gcd b : ℕ) : ℝ)

lemma ht_self {a : ℕ} (ha : 0 < a) : ht a a = 0 := by simp [ht, Nat.div_self ha]

lemma ht_symm (a b : ℕ) : ht a b = ht b a := by rw [ht, ht, Nat.gcd_comm, max_comm]

private lemma gcd_dvd_big (a b : ℕ) : a.gcd b ∣ max a b := by
  rcases le_total a b with h | h
  · simpa [max_eq_right h] using Nat.gcd_dvd_right a b
  · simpa [max_eq_left h] using Nat.gcd_dvd_left a b

private def Q (a b : ℕ) := max a b / a.gcd b

private lemma Q_pos {a b : ℕ} (ha : 0 < a) : 0 < Q a b :=
  Nat.div_pos ((Nat.gcd_le_left b ha).trans (le_max_left _ _)) (Nat.gcd_pos_of_pos_left b ha)

private lemma Q_mul (a b : ℕ) : Q a b * a.gcd b = max a b := Nat.div_mul_cancel (gcd_dvd_big a b)

lemma ht_triangle {a b c : ℕ} (ha : 0<a) (hb : 0<b) (_hc : 0<c) :
    ht a c ≤ ht a b + ht b c := by
  have hg : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [Nat.mul_comm b a]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  have hn := Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left _ ha)) hg
  have hmax : max a c * b ≤ max a b * max b c := by
    rcases le_total a c with h | h
    · rw [max_eq_right h, Nat.mul_comm c b]
      exact Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)
    · rw [max_eq_left h]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
  have hq : Q a c ≤ Q a b * Q b c := by
    apply Nat.le_of_mul_le_mul_right (c := a.gcd b * b.gcd c) _
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hb))
    calc
      _ ≤ Q a c * (b * a.gcd c) := Nat.mul_le_mul_left _ hn
      _ = Q a c * a.gcd c * b := by ring
      _ ≤ max a b * max b c := by rwa [Q_mul]
      _ = _ := by rw [← Q_mul a b, ← Q_mul b c]; ring
  change Real.log (Q a c) ≤ Real.log (Q a b) + Real.log (Q b c)
  rw [← Real.log_mul (Nat.cast_ne_zero.mpr (Q_pos (b:=b) ha).ne')
    (Nat.cast_ne_zero.mpr (Q_pos (b:=c) hb).ne')]
  exact Real.log_le_log (Nat.cast_pos.mpr (Q_pos ha)) (by exact_mod_cast hq)

lemma card_le_of_small_ht {A : Finset ℕ} {u : ℕ} (hu : 0<u)
    (hA : ∀ x∈A, 0<x ∧ ht u x ≤ 4*Real.log 2) : A.card ≤ 256 := by
  let code (x : ℕ) := (u / u.gcd x, x / u.gcd x)
  let S := Finset.Icc 1 (16 : ℕ)
  have hmap : Set.MapsTo code (↑A) (↑(S ×ˢ S)) := by
    intro x hx
    obtain ⟨hxpos,h⟩ := hA x hx
    change Real.log (Q u x) ≤ 4 * Real.log 2 at h
    have hq : Q u x ≤ 16 := by
      have : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        convert Real.log_pow (2:ℝ) 4 using 1 <;> norm_num
      rw [←this] at h
      exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast Q_pos hu) (by norm_num)).mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨
      Nat.div_pos (Nat.gcd_le_left _ hu) (Nat.gcd_pos_of_pos_left _ hu),
      (Nat.div_le_div_right (le_max_left u x)).trans hq⟩, Finset.mem_Icc.mpr ⟨
      Nat.div_pos (Nat.gcd_le_right _ hxpos) (Nat.gcd_pos_of_pos_left _ hu),
      (Nat.div_le_div_right (le_max_right u x)).trans hq⟩⟩
  have hrec (x : ℕ) : (code x).2 * (u / (code x).1) = x := by
    dsimp only [code]
    rw [Nat.div_div_self (Nat.gcd_dvd_left ..) hu.ne', Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  have hcard := Finset.card_le_card_of_injOn code hmap (fun x _ y _ (h : code x = code y) =>
    (hrec x).symm.trans (h ▸ hrec y))
  simpa [S] using hcard

end E126Aux
