import Submission.Cube

open Nat
namespace Erdos364

private lemma square_or_cube_factor {n : ℕ} (hn : Powerful n) :
    (∃ x : ℕ, n = x ^ 2) ∨ ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n := by
  obtain ⟨d,t,h⟩ := powerful_iff_cube_mul_square.mp hn
  by_cases hd : d = 1
  · exact Or.inl ⟨t, by simpa [hd] using h⟩
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  exact Or.inr ⟨p,hp, h.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpd 3) (t ^ 2)⟩

/-- This obstruction does not require the middle term to be a perfect power. -/
theorem Center.distinct_cubes {m : ℕ} (h : Center m) :
    ∃ q p : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ^ 3 ∣ m - 1 ∧ p.Prime ∧ p ≠ q ∧
      (p ^ 3 ∣ m ∨ p ^ 3 ∣ m + 1) := by
  have hpos := h.1
  have hm := h.2.2.1
  have h4 := four_dvd_of_even_powerful hm h.2.1
  have hne : Powerful (m - 1) ∧ Powerful (m + 1) := by
    cases m with
    | zero => omega
    | succ n => exact (neighbors_iff h.2.1).mp h.2.2.2
  obtain ⟨q,hq,h3,ho⟩ := Binary.three_prime (show (m - 1) % 4 = 3 by omega)
  have hn : m - 1 ≠ 0 := by omega
  rw [Nat.odd_iff] at ho
  have hd := (hq.dvd_iff_one_le_factorization hn).mpr (by omega)
  have h2 := powerful_iff_prime.mp hne.1 q hq hd
  have hc : q ^ 3 ∣ m - 1 := by
    rw [hq.pow_dvd_iff_le_factorization hn] at h2 ⊢
    omega
  have hex : ∃ p : ℕ, p.Prime ∧ (p ^ 3 ∣ m ∨ p ^ 3 ∣ m + 1) := by
    rcases square_or_cube_factor hm with ⟨x,hx⟩ | ⟨p,hp,hdp⟩
    · rcases square_or_cube_factor hne.2 with ⟨y,hy⟩ | ⟨p,hp,hdp⟩
      · have hxy : x < y := by
          by_contra! hle
          have := Nat.pow_le_pow_left hle 2
          omega
        have hle := Nat.pow_le_pow_left (show x + 1 ≤ y by omega) 2
        have hx0 : x ≠ 0 := by rintro rfl; simp at hx; omega
        rw [add_sq, one_pow] at hle
        omega
      · exact ⟨p,hp,Or.inr hdp⟩
    · exact ⟨p,hp,Or.inl hdp⟩
  obtain ⟨p,hp,hpd⟩ := hex
  refine ⟨q,p,hq,h3,hc,hp,?_,hpd⟩
  rintro rfl
  have hdiv : p ∣ p ^ 3 := dvd_pow_self _ (by decide)
  rcases hpd with hd1 | hd2
  · have := hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr
      (by rw [Nat.sub_add_cancel hpos]; exact hdiv.trans hd1))
    contradiction
  · have hh : p ∣ 2 := (Nat.dvd_add_iff_right hd).mpr
      (by rw [show m - 1 + 2 = m + 1 by omega]; exact hdiv.trans hd2)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega

end Erdos364
