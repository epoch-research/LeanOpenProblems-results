import Submission.Blend

/-! The terminal scan splits into at most `K` dyadic pieces. -/
namespace E821.Blocks
open Finset Real
variable {a : Frame} {b : Blocks a} {N M : ℕ}

private lemma twice_dyad_dvd {K R P : ℕ} (hR : R ∈ dyads K) (hP : P ∈ dyads K)
    (hle : 2*R ≤ P) : 2*R ∣ P := by
  obtain ⟨r, _, rfl⟩ := mem_image.mp hR
  obtain ⟨p, _, rfl⟩ := mem_image.mp hP
  rw [← pow_succ'] at hle ⊢
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)

private lemma scan_piece {A E : Finset ℕ} {R : ℕ} (h : a.Tile N M) (hm : N ≤ M)
    (s : b.Scan N 0 A E) (hR : R ∈ dyads a.K) (hne : (A ∩ dy R).Nonempty) :
    a.Piece N M (A ∩ dy R) E := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxA, hxR⟩ := mem_inter.mp hx
  obtain ⟨hl, hu⟩ := mem_Ico.mp hxR
  have hr := dyads_pos hR
  have hk : 2 ≤ a.K^2000 :=
    (le_trans (by decide) a.kbig).trans (le_self_pow₀ a.kpos (by decide))
  have hlo : R*a.K^2000 ≤ N := (Nat.mul_le_mul_right _ hl).trans (s.upper x hxA)
  have hhi : N ≤ 2*R*a.K^10000 := by
    have hxN : N ≤ x*a.K^10000 := by simpa using s.lower x hxA
    exact hxN.trans (Nat.mul_le_mul_right _ hu.le)
  have h2 : 2*R ≤ N := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left R hk).trans hlo
  obtain ⟨H, hN⟩ := dvd_trans (dvd_mul_left R 2) (twice_dyad_dvd hR h.n h2)
  obtain ⟨c, hM⟩ := twice_dyad_dvd hR h.m (h2.trans hm)
  have hc : 1 ≤ c := Nat.pos_of_mul_pos_left (hM ▸ dyads_pos h.m)
  refine ⟨⟨R, H, c, ⟨hN, hM, hr, hc, hm, h.lo, h.hi, h.u, ?_, ?_⟩, inter_subset_right,
    ⟨s.right.good, ?_, ?_⟩⟩, fun z hz => s.left.good z (mem_inter.mp hz).1⟩
  · exact Nat.le_of_mul_le_mul_left (hlo.trans_eq hN) hr
  · apply Nat.le_of_mul_le_mul_left _ hr
    calc
      R*H = N := hN.symm
      _ ≤ 2*R*a.K^10000 := hhi
      _ = R*(2*a.K^10000) := by ac_rfl
      _ ≤ R*(a.K^2000*a.K^10000) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
      _ = R*a.K^12000 := by rw [← pow_add]
  · intro y hy
    have hxy := s.size x hxA y hy 1 (by simp [chain])
    rw [mul_one] at hxy
    have hU : 512*a.U ≤ a.U^20 := calc
      512*a.U ≤ a.U^2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (le_trans (by decide) a.ubig)
      _ ≤ a.U^20 := Nat.pow_le_pow_right a.upos (by decide)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 256*R by positivity)
    calc
      256*R*(2*N*y*a.U) = R*y*(512*a.U)*N := by ring
      _ ≤ x*y*a.U^20*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hl) hU)
      _ ≤ 128*N*M*N := Nat.mul_le_mul_right _ (hxy.trans h.lo)
      _ = 256*R*(c*N^2) := by rw [hM]; ring
  · intro y _
    rw [abs_one]
    exact one_le_pow₀ a.moments.pos

theorem scan_base (h : a.Tile N M) (hm : N ≤ M) (F : ℕ → ℝ) (T : ℝ) (ht : 0 ≤ T)
    (hf : ∀ A E, a.Piece N M A E → |∑ x ∈ A, ∑ y ∈ E, F (x*y)| ≤ T)
    (A E : Finset ℕ) (s : b.Scan N 0 A E) : |∑ x ∈ A, ∑ y ∈ E, F (x*y)| ≤ a.K*T := by
  have hpart : (∑ x ∈ A, ∑ y ∈ E, F (x*y)) =
      ∑ R ∈ dyads a.K, ∑ x ∈ A ∩ dy R, ∑ y ∈ E, F (x*y) := by
    simp_rw [← sum_ite_mem]
    rw [sum_comm (s := dyads a.K)]
    refine sum_congr rfl fun x hx => ?_
    have hxN := (Nat.le_mul_of_pos_right x (pow_pos a.kpos 2000)).trans (s.upper x hx)
    have hNX := (Nat.le_mul_of_pos_right N (dyads_pos h.m)).trans h.hi
    obtain ⟨R, ⟨hR, hxR⟩, uniq⟩ :=
      dyads_unique a.K x (s.left.good x hx).1.1 ((hxN.trans hNX).trans_lt a.xk)
    rw [sum_eq_single_of_mem R hR, if_pos hxR]
    exact fun S hS hne => if_neg fun hxS => hne (uniq S ⟨hS, hxS⟩)
  rw [hpart]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ T ?_).trans ?_)
  · intro R hR
    rcases (A ∩ dy R).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty, abs_zero]
      exact ht
    exact hf _ _ (scan_piece h hm s hR hne)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dyads_card a.K)) ht

end E821.Blocks
