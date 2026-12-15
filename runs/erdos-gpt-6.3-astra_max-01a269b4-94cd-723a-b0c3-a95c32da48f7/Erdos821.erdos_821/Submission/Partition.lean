import Submission.Div
/-! Dyadic partition of the divisor sum and its local average. -/

namespace E821
open Finset

theorem dyads_unique (L x : ℕ) (hx : 0 < x) (hl : x < 2^L) :
    ∃! R, R ∈ dyads L ∧ x ∈ dy R := by
  have h (i : ℕ) : x ∈ dy (2^i) ↔ x.log2 = i := by
    rw [dy, mem_Ico, Nat.log2_eq_iff hx.ne', pow_succ, mul_comm (2^i)]
  have hi := mem_range.mpr ((Nat.log2_lt hx.ne').mpr hl)
  refine ⟨2^x.log2, ⟨mem_image.mpr ⟨_, hi, rfl⟩, (h _).mpr rfl⟩, ?_⟩
  rintro R ⟨hR, hxR⟩
  obtain ⟨i, _, rfl⟩ := mem_image.mp hR
  rw [(h i).mp hxR]

private lemma sum_by_blocks (T B : Finset ℕ) (U : ℕ → Finset ℕ)
    (hu : ∀ x ∈ T, ∃! i, i ∈ B ∧ x ∈ U i) (f : ℕ → ℂ) :
    ∑ x ∈ T, f x = ∑ i ∈ B, ∑ x ∈ T ∩ U i, f x := by
  simp_rw [← filter_mem_eq_inter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨i, ⟨hi, hxi⟩, uniq⟩ := hu x hx
  rw [sum_eq_single_of_mem i hi, if_pos hxi]
  exact fun j hj hji => if_neg fun hxj => hji (uniq j ⟨hj, hxj⟩)

private lemma mem_scaled_dy {m n H : ℕ} (hm : 0 < m) :
    n ∈ dy (m*H) ↔ n / m ∈ dy H := by
  simp only [dy, mem_Ico, Nat.le_div_iff_mul_le hm, Nat.div_lt_iff_lt_mul hm]
  rw [mul_assoc 2 H m, mul_comm H m]

-- Use the same slab for all n, whether or not d*j divides n.
private lemma slab_unique {L V R J d j n : ℕ} (hL : 16*V < 2^L)
    (hd : d ∈ dy R) (hj : j ∈ dy J) (hsz : 2*d*J ≤ V) (hn : n ∈ Icc V (16*V)) :
    ∃! H, H ∈ slabs L V R J ∧ n ∈ dy (d*j*H) := by
  have hm := Nat.mul_pos (dy_pos hd) (dy_pos hj)
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
  have hmn : d*j ≤ n := calc
    d*j ≤ d*(2*J) := Nat.mul_le_mul_left d (mem_Ico.mp hj).2.le
    _ = 2*d*J := by ac_rfl
    _ ≤ n := hsz.trans hlo
  obtain ⟨H, ⟨hH, hq⟩, uniq⟩ := dyads_unique L _ (Nat.div_pos hmn hm)
    ((Nat.div_le_self _ _).trans_lt (hhi.trans_lt hL))
  have hb := (mem_scaled_dy hm).mpr hq
  refine ⟨H, ⟨mem_filter.mpr ⟨hH, ?_, ?_⟩, hb⟩, fun K hk =>
    uniq K ⟨(mem_filter.mp hk.1).1, (mem_scaled_dy hm).mp hk.2⟩⟩
  · calc
      V ≤ 2*(d*j*H) := hlo.trans (mem_Ico.mp hb).2.le
      _ ≤ 2*(2*R*(2*J)*H) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (mem_Ico.mp hd).2.le (mem_Ico.mp hj).2.le))
      _ = 8*R*J*H := by ring
  · exact (Nat.mul_le_mul_right H (Nat.mul_le_mul (mem_Ico.mp hd).1 (mem_Ico.mp hj).1)).trans
      ((mem_Ico.mp hb).1.trans hhi)

private lemma sum_scaled_dy (m H : ℕ) (hm : 0 < m) (a : ℂ) (z : ℕ × ℕ) (v : ℕ → ℂ) :
    (∑ n ∈ dy (m*H), v n * (e ((n:ℝ)*ratf z) * (if m ∣ n then a else 0) -
      if z.1 ∣ m then a / (m:ℂ) else 0)) =
    a * ((∑ c ∈ dy H, e (((m*c:ℕ):ℝ) * ratf z) * v (m*c)) -
      if z.1 ∣ m then (m:ℂ)⁻¹ * ∑ n ∈ dy (m*H), v n else 0) := by
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · rw [mul_sum]
    symm
    have hmem (c : ℕ) : m*c ∈ dy (m*H) ↔ c ∈ dy H := by
      rw [mem_scaled_dy hm, Nat.mul_div_cancel_left _ hm]
    refine sum_of_injOn (m * ·) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hm h)
      (fun c hc => (hmem c).mpr hc) ?_ ?_
    · intro n hn hout
      have hnd : ¬ m ∣ n := by
        rintro ⟨c, rfl⟩
        exact hout ⟨c, (hmem c).mp hn, rfl⟩
      simp [hnd]
    · intro c _
      rw [if_pos (dvd_mul_right m c)]
      ac_rfl
  · by_cases hz : z.1 ∣ m
    · simp only [if_pos hz, ← sum_mul, div_eq_mul_inv]
      ac_rfl
    · simp [hz]

theorem partition_eq (L V J : ℕ) (hV : 1 ≤ V) (hL : 16*V < 2^L)
    (D S : Finset ℕ) (A : ℕ → ℂ) (hd : D ⊆ Icc 1 (16*V)) (hs : S ⊆ dy J)
    (hsz : ∀ d ∈ D, 2*d*J ≤ V) (z : ℕ × ℕ) (v : ℕ → ℂ)
    (hv : ∀ n ∉ Icc V (16*V), v n = 0) :
    (∑ n ∈ Icc V (16*V), v n * (e ((n:ℝ)*ratf z) * jdv D A S n - jden D A S z.1)) =
    ∑ R ∈ dyads L, ∑ H ∈ slabs L V R J, onbox (D ∩ dy R) A S z v H := by
  have _ := hV -- For each active pair, hsz already gives d*j ≤ V with d*j positive.
  have hR : ∀ d ∈ D, ∃! R, R ∈ dyads L ∧ d ∈ dy R := by
    intro d hdD
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hd hdD)
    exact dyads_unique L d hlo (hhi.trans_lt hL)
  conv_lhs => simp only [jdv, jden, mul_sum, ← sum_sub_distrib]
  rw [sum_comm, sum_by_blocks D (dyads L) dy hR]
  refine sum_congr rfl fun R _ => ?_
  unfold onbox
  rw [sum_comm (s := slabs L V R J)]
  refine sum_congr rfl fun d hd' => ?_
  obtain ⟨hdD, hdR⟩ := mem_inter.mp hd'
  rw [sum_comm, sum_comm (s := slabs L V R J)]
  refine sum_congr rfl fun j hj => ?_
  have hm := Nat.mul_pos (dy_pos hdR) (dy_pos (hs hj))
  rw [sum_by_blocks (Icc V (16*V)) (slabs L V R J) (fun H => dy (d*j*H))
    (fun _ hn => slab_unique hL hdR (hs hj) (hsz d hdD) hn)]
  refine sum_congr rfl fun H _ => ?_
  rw [← sum_scaled_dy _ H hm (A d) z v]
  refine sum_subset inter_subset_right fun n hn hout => ?_
  rw [hv n (fun h => hout (mem_inter.mpr ⟨h, hn⟩)), zero_mul]

end E821
