import Submission.Reductions

/-!
# Bilinear Divisor-Pair and Kronecker Reductions for Erdős Problem 242
-/

namespace Erdos242

/-- Universal Type II bilinear divisor-pair theorem on `(n + k) / (4 * m₀)`:
For any `1 ≤ n, m₀, u, v, d₁, d₂` with `u ∣ m₀`, `v ∣ m₀` (not needing `u * v ∣ m₀`),
`4 * m₀ ∣ n + k`, `d₁ ∣ (n + k) / (4 * m₀)`, and `d₂ ∣ (n + k) / (4 * m₀)`, if
`k ∣ u * d₁ + v * d₂ ∨ k ∣ u * d₁ * n + v * d₂ ∨ k ∣ v * d₂ * n + u * d₁`,
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_div_four_m₀_X_pair {n m₀ k u v d₁ d₂ : ℕ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hu_dvd : u ∣ m₀) (hv_dvd : v ∣ m₀)
    (hdiv : 4 * m₀ ∣ n + k ∧ d₁ ∣ (n + k) / (4 * m₀) ∧ d₂ ∣ (n + k) / (4 * m₀))
    (hk : k ∣ u * d₁ + v * d₂ ∨ k ∣ u * d₁ * n + v * d₂ ∨ k ∣ v * d₂ * n + u * d₁) :
    HasPosSol n := by
  obtain ⟨u', hu'⟩ := hu_dvd
  obtain ⟨v', hv'⟩ := hv_dvd
  obtain ⟨hmod, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hdiv
  have h4m₀ : 4 * m₀ * ((n + k) / (4 * m₀)) = n + k := Nat.mul_div_cancel' hmod
  have h1 : 4 * (m₀ * (d₁ * q₁)) ∣ n + k := ⟨1, by
    calc n + k = 4 * m₀ * ((n + k) / (4 * m₀)) := h4m₀.symm
      _ = 4 * m₀ * (d₁ * q₁) := by rw [hq₁]
      _ = 4 * (m₀ * (d₁ * q₁)) * 1 := by ring⟩
  have hca : m₀ * (d₁ * q₁) = (u * d₁) * (u' * q₁) := by
    calc m₀ * (d₁ * q₁) = (u * u') * (d₁ * q₁) := by rw [← hu']
      _ = (u * d₁) * (u' * q₁) := by ring
  have hcb : m₀ * (d₁ * q₁) = (v * d₂) * (v' * q₂) := by
    calc m₀ * (d₁ * q₁) = m₀ * ((n + k) / (4 * m₀)) := by rw [hq₁]
      _ = m₀ * (d₂ * q₂) := by rw [hq₂]
      _ = (v * v') * (d₂ * q₂) := by rw [← hv']
      _ = (v * d₂) * (v' * q₂) := by ring
  rcases hk with h_add | h_dn | h_vn
  · exact hasPosSol_of_dvd_ab_master hn (Nat.mul_pos hu hd₁) (Nat.mul_pos hv hd₂)
      hca hcb h1 (Or.inr (Or.inr (Or.inr h_add)))
  · exact hasPosSol_of_dvd_ab_master hn (Nat.mul_pos hu hd₁) (Nat.mul_pos hv hd₂)
      hca hcb h1 (Or.inl h_dn)
  · exact hasPosSol_of_dvd_ab_master hn (Nat.mul_pos hu hd₁) (Nat.mul_pos hv hd₂)
      hca hcb h1 (Or.inr (Or.inl h_vn))

/-- Universal Type I bilinear divisor-pair theorem on `(k * n + 1) / (4 * m₀)`:
For any `1 ≤ n, m₀, u, v, d₁, d₂` with `u ∣ m₀`, `v ∣ m₀` (not needing `u * v ∣ m₀`),
`4 * m₀ ∣ k * n + 1`, `d₁ ∣ (k * n + 1) / (4 * m₀)`, and `d₂ ∣ (k * n + 1) / (4 * m₀)`,
if `k ∣ u * d₁ + v * d₂`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_div_four_m₀_Y_pair {n m₀ k u v d₁ d₂ : ℕ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hu_dvd : u ∣ m₀) (hv_dvd : v ∣ m₀)
    (hdiv : 4 * m₀ ∣ k * n + 1 ∧ d₁ ∣ (k * n + 1) / (4 * m₀) ∧ d₂ ∣ (k * n + 1) / (4 * m₀))
    (hk : k ∣ u * d₁ + v * d₂) :
    HasPosSol n := by
  obtain ⟨u', hu'⟩ := hu_dvd
  obtain ⟨v', hv'⟩ := hv_dvd
  obtain ⟨hmod, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hdiv
  have h4m₀ : 4 * m₀ * ((k * n + 1) / (4 * m₀)) = k * n + 1 := Nat.mul_div_cancel' hmod
  set N := m₀ * ((k * n + 1) / (4 * m₀))
  have hN_eq : 4 * N = k * n + 1 := by
    calc 4 * N = 4 * m₀ * ((k * n + 1) / (4 * m₀)) := by ring
      _ = k * n + 1 := h4m₀
  have hN_pos : 1 ≤ N := by omega
  have hd₁_N : u * d₁ ∣ N := ⟨u' * q₁, by
    calc N = m₀ * (d₁ * q₁) := by rw [← hq₁]
      _ = (u * u') * (d₁ * q₁) := by rw [← hu']
      _ = (u * d₁) * (u' * q₁) := by ring⟩
  have hd₂_N : v * d₂ ∣ N := ⟨v' * q₂, by
    calc N = m₀ * (d₂ * q₂) := by rw [← hq₂]
      _ = (v * v') * (d₂ * q₂) := by rw [← hv']
      _ = (v * d₂) * (v' * q₂) := by ring⟩
  exact hasPosSol_of_dvd_N_add hn hN_pos (Nat.mul_pos hu hd₁) (Nat.mul_pos hv hd₂)
    hN_eq hd₁_N hd₂_N hk

/-- Unified `k = 11` two-divisor theorem for `(n + 11) / 12` and `(11 * n + 1) / 12`:
If `n % 12 = 1` (`n % 11 ≠ 0`), and either `(n + 11) / 12` or `(11 * n + 1) / 12` has
a divisor `d₁` with `d₁ % 11 ∈ {2, 6}` and a divisor `d₂` with `d₂ % 11 ∉ {0, 1, 2, 6}`
(i.e. `d₂ % 11 ∈ {3, 4, 5, 7, 8, 9, 10}`), then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_eleven_pair {n d₁ d₂ : ℕ} (hn12 : n % 12 = 1) (hn11 : n % 11 ≠ 0)
    (hd : (d₁ ∣ (n + 11) / 12 ∧ d₂ ∣ (n + 11) / 12) ∨
          (d₁ ∣ (11 * n + 1) / 12 ∧ d₂ ∣ (11 * n + 1) / 12))
    (hm₁ : d₁ % 11 = 2 ∨ d₁ % 11 = 6)
    (hm₂ : d₂ % 11 = 3 ∨ d₂ % 11 = 4 ∨ d₂ % 11 = 5 ∨ d₂ % 11 = 7 ∨
           d₂ % 11 = 8 ∨ d₂ % 11 = 9 ∨ d₂ % 11 = 10) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd₁_pos : 1 ≤ d₁ := by omega
  have hd₂_pos : 1 ≤ d₂ := by omega
  have h12_1 : 4 * 3 ∣ n + 11 := ⟨(n + 11) / 12, by omega⟩
  have h12_2 : 4 * 3 ∣ 11 * n + 1 := ⟨(11 * n + 1) / 12, by omega⟩
  rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · have hn11_cases : (n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10) ∨
                      (n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 9) ∨
                      (n % 11 = 2 ∨ n % 11 = 6) ∨ n % 11 = 1 := by omega
    rcases hn11_cases with hmod11 | hqr11 | h26 | hn1
    · have hN_mod : ((n + 11) / 12) % 11 = 7 ∨ ((n + 11) / 12) % 11 = 8 ∨ ((n + 11) / 12) % 11 = 10 := by
        omega
      exact hasPosSol_of_dvd_eleven hn12 hN_mod (Or.inl dvd_rfl)
    · rcases hm₁ with h2 | h6
      · exact hasPosSol_of_dvd_eleven_of_qr hn12 hqr11 hd1 (Or.inl h2)
      · exact hasPosSol_of_dvd_eleven_of_qr hn12 hqr11 hd1 (Or.inr (Or.inl h6))
    · rcases h26 with hn2 | hn6
      · exact hasPosSol_of_dvd_eleven_of_mod_2_or_6 hn12 hd2
          (Or.inl ⟨hn2, by clear hd1 hd2 h12_1 h12_2; omega⟩)
      · exact hasPosSol_of_dvd_eleven_of_mod_2_or_6 hn12 hd2
          (Or.inr ⟨hn6, by clear hd1 hd2 h12_1 h12_2; omega⟩)
    · obtain ⟨q₁, hq₁⟩ := hd1
      have hq₁_pos : 1 ≤ q₁ := by rcases q₁ with _ | q₁ <;> omega
      have hq₁_dvd : q₁ ∣ (n + 11) / 12 := ⟨d₁, by linarith⟩
      have hdq₁_mod : ((d₁ % 11) * (q₁ % 11)) % 11 = 1 := by
        rw [← Nat.mul_mod]
        have hdq_eq : 12 * (d₁ * q₁) = n + 11 := by omega
        have : (12 * (d₁ * q₁)) % 11 = (n + 11) % 11 := by rw [hdq_eq]
        omega
      have hex : ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ∣ (n + 11) / 12 ∧ y ∣ (n + 11) / 12 ∧
          x % 11 = 2 ∧ y % 11 = 6 := by
        rcases hm₁ with h2 | h6
        · rw [h2] at hdq₁_mod
          exact ⟨d₁, q₁, hd₁_pos, hq₁_pos, ⟨q₁, hq₁⟩, hq₁_dvd, h2, by
            clear hq₁ hq₁_dvd h12_1 h12_2 hd2; omega⟩
        · rw [h6] at hdq₁_mod
          exact ⟨q₁, d₁, hq₁_pos, hd₁_pos, hq₁_dvd, ⟨q₁, hq₁⟩, by
            clear hq₁ hq₁_dvd h12_1 h12_2 hd2; omega, h6⟩
      obtain ⟨x, y, hx_pos, hy_pos, hx_dvd, hy_dvd, hx2, hy6⟩ := hex
      rcases hm₂ with h3 | h4 | h5 | h7 | h8 | h9 | h10
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 1) (v := 3)
          (by decide) (by decide) hx_pos hd₂_pos ⟨3, by ring⟩ ⟨1, by ring⟩
          ⟨h12_1, hx_dvd, hd2⟩ (Or.inl ⟨(1 * x + 3 * d₂) / 11, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 3) (v := 1)
          (by decide) (by decide) hy_pos hd₂_pos ⟨1, by ring⟩ ⟨3, by ring⟩
          ⟨h12_1, hy_dvd, hd2⟩ (Or.inl ⟨(3 * y + 1 * d₂) / 11, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 1) (v := 1)
          (by decide) (by decide) hy_pos hd₂_pos ⟨3, by ring⟩ ⟨3, by ring⟩
          ⟨h12_1, hy_dvd, hd2⟩ (Or.inl ⟨(1 * y + 1 * d₂) / 11, by omega⟩)
      · exact hasPosSol_of_dvd_eleven hn12 (Or.inl h7) (Or.inl hd2)
      · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl h8)) (Or.inl hd2)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 1) (v := 1)
          (by decide) (by decide) hx_pos hd₂_pos ⟨3, by ring⟩ ⟨3, by ring⟩
          ⟨h12_1, hx_dvd, hd2⟩ (Or.inl ⟨(1 * x + 1 * d₂) / 11, by omega⟩)
      · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr h10)) (Or.inl hd2)
  · obtain ⟨q₁, hq₁⟩ := hd1
    have hq₁_pos : 1 ≤ q₁ := by rcases q₁ with _ | q₁ <;> omega
    have hq₁_dvd : q₁ ∣ (11 * n + 1) / 12 := ⟨d₁, by linarith⟩
    have hdq₁_mod : ((d₁ % 11) * (q₁ % 11)) % 11 = 1 := by
      rw [← Nat.mul_mod]
      have hdq_eq : 12 * (d₁ * q₁) = 11 * n + 1 := by omega
      have : (12 * (d₁ * q₁)) % 11 = (11 * n + 1) % 11 := by rw [hdq_eq]
      omega
    have hex : ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ∣ (11 * n + 1) / 12 ∧ y ∣ (11 * n + 1) / 12 ∧
        x % 11 = 2 ∧ y % 11 = 6 := by
      rcases hm₁ with h2 | h6
      · rw [h2] at hdq₁_mod
        exact ⟨d₁, q₁, hd₁_pos, hq₁_pos, ⟨q₁, hq₁⟩, hq₁_dvd, h2, by
          clear hq₁ hq₁_dvd h12_1 h12_2 hd2; omega⟩
      · rw [h6] at hdq₁_mod
        exact ⟨q₁, d₁, hq₁_pos, hd₁_pos, hq₁_dvd, ⟨q₁, hq₁⟩, by
          clear hq₁ hq₁_dvd h12_1 h12_2 hd2; omega, h6⟩
    obtain ⟨x, y, hx_pos, hy_pos, hx_dvd, hy_dvd, hx2, hy6⟩ := hex
    rcases hm₂ with h3 | h4 | h5 | h7 | h8 | h9 | h10
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 1) (v := 3)
        (by decide) (by decide) hx_pos hd₂_pos ⟨3, by ring⟩ ⟨1, by ring⟩
        ⟨h12_2, hx_dvd, hd2⟩ ⟨(1 * x + 3 * d₂) / 11, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 3) (v := 1)
        (by decide) (by decide) hy_pos hd₂_pos ⟨1, by ring⟩ ⟨3, by ring⟩
        ⟨h12_2, hy_dvd, hd2⟩ ⟨(3 * y + 1 * d₂) / 11, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 1) (v := 1)
        (by decide) (by decide) hy_pos hd₂_pos ⟨3, by ring⟩ ⟨3, by ring⟩
        ⟨h12_2, hy_dvd, hd2⟩ ⟨(1 * y + 1 * d₂) / 11, by omega⟩
    · exact hasPosSol_of_dvd_eleven hn12 (Or.inl h7) (Or.inr hd2)
    · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl h8)) (Or.inr hd2)
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 1) (v := 1)
        (by decide) (by decide) hx_pos hd₂_pos ⟨3, by ring⟩ ⟨3, by ring⟩
        ⟨h12_2, hx_dvd, hd2⟩ ⟨(1 * x + 1 * d₂) / 11, by omega⟩
    · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr h10)) (Or.inr hd2)

/-- Unified `k = 23` two-divisor theorem for `(n + 23) / 24` and `(23 * n + 1) / 24`:
If `n % 24 = 1` (`n % 23 ≠ 0`), and either `(n + 23) / 24` or `(23 * n + 1) / 24` has
a divisor `d₁` with `d₁ % 23 ∈ {5, 14}` and a divisor `d₂` with `d₂ % 23 ∉ {0, 1, 5, 14}`
(covering 19 out of 22 non-zero classes mod 23), then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_twenty_three_pair {n d₁ d₂ : ℕ} (hn24 : n % 24 = 1) (hn23 : n % 23 ≠ 0)
    (hd : (d₁ ∣ (n + 23) / 24 ∧ d₂ ∣ (n + 23) / 24) ∨
          (d₁ ∣ (23 * n + 1) / 24 ∧ d₂ ∣ (23 * n + 1) / 24))
    (hm₁ : d₁ % 23 = 5 ∨ d₁ % 23 = 14)
    (hm₂0 : d₂ % 23 ≠ 0) (hm₂1 : d₂ % 23 ≠ 1) (hm₂5 : d₂ % 23 ≠ 5) (hm₂14 : d₂ % 23 ≠ 14) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd₁_pos : 1 ≤ d₁ := by omega
  have hd₂_pos : 1 ≤ d₂ := by omega
  have h24_1 : 4 * 6 ∣ n + 23 := ⟨(n + 23) / 24, by omega⟩
  have h24_2 : 4 * 6 ∣ 23 * n + 1 := ⟨(23 * n + 1) / 24, by omega⟩
  have hd₂_cases : (d₂ % 23 = 7 ∨ d₂ % 23 = 10 ∨ d₂ % 23 = 11 ∨ d₂ % 23 = 15 ∨ d₂ % 23 = 17 ∨
                    d₂ % 23 = 19 ∨ d₂ % 23 = 20 ∨ d₂ % 23 = 21 ∨ d₂ % 23 = 22) ∨
                   d₂ % 23 = 2 ∨ d₂ % 23 = 3 ∨ d₂ % 23 = 4 ∨ d₂ % 23 = 6 ∨ d₂ % 23 = 8 ∨
                   d₂ % 23 = 9 ∨ d₂ % 23 = 12 ∨ d₂ % 23 = 13 ∨ d₂ % 23 = 16 ∨ d₂ % 23 = 18 := by
    clear hd h24_1 h24_2; omega
  rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · have hn23_cases : (n % 23 = 7 ∨ n % 23 = 10 ∨ n % 23 = 11 ∨ n % 23 = 15 ∨ n % 23 = 17 ∨
                       n % 23 = 19 ∨ n % 23 = 20 ∨ n % 23 = 21 ∨ n % 23 = 22) ∨
                      (n % 23 = 2 ∨ n % 23 = 3 ∨ n % 23 = 4 ∨ n % 23 = 6 ∨ n % 23 = 8 ∨
                       n % 23 = 9 ∨ n % 23 = 12 ∨ n % 23 = 13 ∨ n % 23 = 16 ∨ n % 23 = 18) ∨
                      (n % 23 = 5 ∨ n % 23 = 14) ∨ n % 23 = 1 := by
      clear hd1 hd2 h24_1 h24_2 hd₂_cases; omega
    rcases hn23_cases with hmod23 | hqr23 | h5_14 | hn1
    · have hN_mod : ((n + 23) / 24) % 23 = 7 ∨ ((n + 23) / 24) % 23 = 10 ∨
                    ((n + 23) / 24) % 23 = 11 ∨ ((n + 23) / 24) % 23 = 15 ∨
                    ((n + 23) / 24) % 23 = 17 ∨ ((n + 23) / 24) % 23 = 19 ∨
                    ((n + 23) / 24) % 23 = 20 ∨ ((n + 23) / 24) % 23 = 21 ∨
                    ((n + 23) / 24) % 23 = 22 := by
        clear hd1 hd2 h24_1 h24_2 hd₂_cases; omega
      exact hasPosSol_of_dvd_twenty_three hn24 hN_mod (Or.inl dvd_rfl)
    · rcases hm₁ with h5 | h14
      · exact hasPosSol_of_dvd_twenty_three_of_qr hn24 hqr23 hd1 (Or.inl h5)
      · exact hasPosSol_of_dvd_twenty_three_of_qr hn24 hqr23 hd1
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14)))))
    · rcases h5_14 with hn5 | hn14
      · exact hasPosSol_of_dvd_twenty_three_of_mod_5_or_14 hn24 hd2 hm₂0 hm₂1 (Or.inl ⟨hn5, hm₂5⟩)
      · exact hasPosSol_of_dvd_twenty_three_of_mod_5_or_14 hn24 hd2 hm₂0 hm₂1 (Or.inr ⟨hn14, hm₂14⟩)
    · obtain ⟨q₁, hq₁⟩ := hd1
      have hq₁_pos : 1 ≤ q₁ := by rcases q₁ with _ | q₁ <;> omega
      have hq₁_dvd : q₁ ∣ (n + 23) / 24 := ⟨d₁, by linarith⟩
      have hdq₁_mod : ((d₁ % 23) * (q₁ % 23)) % 23 = 1 := by
        rw [← Nat.mul_mod]
        have hdq_eq : 24 * (d₁ * q₁) = n + 23 := by omega
        have : (24 * (d₁ * q₁)) % 23 = (n + 23) % 23 := by rw [hdq_eq]
        omega
      have hex : ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ∣ (n + 23) / 24 ∧ y ∣ (n + 23) / 24 ∧
          x % 23 = 5 ∧ y % 23 = 14 := by
        rcases hm₁ with h5 | h14
        · rw [h5] at hdq₁_mod
          exact ⟨d₁, q₁, hd₁_pos, hq₁_pos, ⟨q₁, hq₁⟩, hq₁_dvd, h5, by
            clear hq₁ hq₁_dvd h24_1 h24_2 hd2 hd₂_cases; omega⟩
        · rw [h14] at hdq₁_mod
          exact ⟨q₁, d₁, hq₁_pos, hd₁_pos, hq₁_dvd, ⟨q₁, hq₁⟩, by
            clear hq₁ hq₁_dvd h24_1 h24_2 hd2 hd₂_cases; omega, h14⟩
      obtain ⟨x, y, hx_pos, hy_pos, hx_dvd, hy_dvd, hx5, hy14⟩ := hex
      rcases hd₂_cases with hs0 | h2 | h3 | h4 | h6 | h8 | h9 | h12 | h13 | h16 | h18
      · exact hasPosSol_of_dvd_twenty_three hn24 hs0 (Or.inl hd2)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 3) (v := 2)
          (by decide) (by decide) hy_pos hd₂_pos ⟨2, by ring⟩ ⟨3, by ring⟩
          ⟨h24_1, hy_dvd, hd2⟩ (Or.inl ⟨(3 * y + 2 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 1) (v := 6)
          (by decide) (by decide) hx_pos hd₂_pos ⟨6, by ring⟩ ⟨1, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(1 * x + 6 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 3) (v := 2)
          (by decide) (by decide) hx_pos hd₂_pos ⟨2, by ring⟩ ⟨3, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(3 * x + 2 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 1) (v := 3)
          (by decide) (by decide) hx_pos hd₂_pos ⟨6, by ring⟩ ⟨2, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(1 * x + 3 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 3) (v := 1)
          (by decide) (by decide) hx_pos hd₂_pos ⟨2, by ring⟩ ⟨6, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(3 * x + 1 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 1) (v := 2)
          (by decide) (by decide) hx_pos hd₂_pos ⟨6, by ring⟩ ⟨3, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(1 * x + 2 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 2) (v := 3)
          (by decide) (by decide) hx_pos hd₂_pos ⟨3, by ring⟩ ⟨2, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(2 * x + 3 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 2) (v := 1)
          (by decide) (by decide) hx_pos hd₂_pos ⟨3, by ring⟩ ⟨6, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(2 * x + 1 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 6) (v := 1)
          (by decide) (by decide) hx_pos hd₂_pos ⟨1, by ring⟩ ⟨6, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(6 * x + 1 * d₂) / 23, by omega⟩)
      · exact hasPosSol_of_dvd_div_four_m₀_X_pair hn (u := 1) (v := 1)
          (by decide) (by decide) hx_pos hd₂_pos ⟨6, by ring⟩ ⟨6, by ring⟩
          ⟨h24_1, hx_dvd, hd2⟩ (Or.inl ⟨(1 * x + 1 * d₂) / 23, by omega⟩)
  · obtain ⟨q₁, hq₁⟩ := hd1
    have hq₁_pos : 1 ≤ q₁ := by rcases q₁ with _ | q₁ <;> omega
    have hq₁_dvd : q₁ ∣ (23 * n + 1) / 24 := ⟨d₁, by linarith⟩
    have hdq₁_mod : ((d₁ % 23) * (q₁ % 23)) % 23 = 1 := by
      rw [← Nat.mul_mod]
      have hdq_eq : 24 * (d₁ * q₁) = 23 * n + 1 := by omega
      have : (24 * (d₁ * q₁)) % 23 = (23 * n + 1) % 23 := by rw [hdq_eq]
      omega
    have hex : ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ∣ (23 * n + 1) / 24 ∧ y ∣ (23 * n + 1) / 24 ∧
        x % 23 = 5 ∧ y % 23 = 14 := by
      rcases hm₁ with h5 | h14
      · rw [h5] at hdq₁_mod
        exact ⟨d₁, q₁, hd₁_pos, hq₁_pos, ⟨q₁, hq₁⟩, hq₁_dvd, h5, by
          clear hq₁ hq₁_dvd h24_1 h24_2 hd2 hd₂_cases; omega⟩
      · rw [h14] at hdq₁_mod
        exact ⟨q₁, d₁, hq₁_pos, hd₁_pos, hq₁_dvd, ⟨q₁, hq₁⟩, by
          clear hq₁ hq₁_dvd h24_1 h24_2 hd2 hd₂_cases; omega, h14⟩
    obtain ⟨x, y, hx_pos, hy_pos, hx_dvd, hy_dvd, hx5, hy14⟩ := hex
    rcases hd₂_cases with hs0 | h2 | h3 | h4 | h6 | h8 | h9 | h12 | h13 | h16 | h18
    · exact hasPosSol_of_dvd_twenty_three hn24 hs0 (Or.inr hd2)
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 3) (v := 2)
        (by decide) (by decide) hy_pos hd₂_pos ⟨2, by ring⟩ ⟨3, by ring⟩
        ⟨h24_2, hy_dvd, hd2⟩ ⟨(3 * y + 2 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 1) (v := 6)
        (by decide) (by decide) hx_pos hd₂_pos ⟨6, by ring⟩ ⟨1, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(1 * x + 6 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 3) (v := 2)
        (by decide) (by decide) hx_pos hd₂_pos ⟨2, by ring⟩ ⟨3, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(3 * x + 2 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 1) (v := 3)
        (by decide) (by decide) hx_pos hd₂_pos ⟨6, by ring⟩ ⟨2, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(1 * x + 3 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 3) (v := 1)
        (by decide) (by decide) hx_pos hd₂_pos ⟨2, by ring⟩ ⟨6, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(3 * x + 1 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 1) (v := 2)
        (by decide) (by decide) hx_pos hd₂_pos ⟨6, by ring⟩ ⟨3, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(1 * x + 2 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 2) (v := 3)
        (by decide) (by decide) hx_pos hd₂_pos ⟨3, by ring⟩ ⟨2, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(2 * x + 3 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 2) (v := 1)
        (by decide) (by decide) hx_pos hd₂_pos ⟨3, by ring⟩ ⟨6, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(2 * x + 1 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 6) (v := 1)
        (by decide) (by decide) hx_pos hd₂_pos ⟨1, by ring⟩ ⟨6, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(6 * x + 1 * d₂) / 23, by omega⟩
    · exact hasPosSol_of_dvd_div_four_m₀_Y_pair hn (u := 1) (v := 1)
        (by decide) (by decide) hx_pos hd₂_pos ⟨6, by ring⟩ ⟨6, by ring⟩
        ⟨h24_2, hx_dvd, hd2⟩ ⟨(1 * x + 1 * d₂) / 23, by omega⟩

/-- Complete Kronecker and Bilinear Divisor-Pair Mordell Reduction for Erdős Problem 242:
Combines `hasStrictSol_of_kronecker_mordell_primes` with the full Kronecker symbol and
two-divisor pair theorems for `k ∈ {11, 15, 19, 23, 31}`. -/
theorem hasStrictSol_of_complete_kronecker_mordell_primes
    (h_ckm : ∀ p : ℕ, Nat.Prime p →
      (p % 120 = 1 ∨ p % 120 = 49) →
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
      (p % 120 = 49 → ¬(p % 11 = 2 ∨ p % 11 = 6)) →
      ¬((p % 9 = 7 ∧ p % 11 = 2) ∨ (p % 9 = 4 ∧ p % 11 = 6)) →
      ¬(p % 36 = 25 ∧ (p % 11 = 2 ∨ p % 11 = 6)) →
      ¬(p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 8 ∨ p % 13 = 11) →
      ¬((p % 7 = 1 ∧ (p % 17 = 3 ∨ p % 17 = 6 ∨ p % 17 = 11 ∨ p % 17 = 14)) ∨
        (p % 7 = 2 ∧ (p % 17 = 5 ∨ p % 17 = 7 ∨ p % 17 = 11 ∨ p % 17 = 12)) ∨
        (p % 7 = 4 ∧ (p % 17 = 5 ∨ p % 17 = 7 ∨ p % 17 = 10 ∨ p % 17 = 14))) →
      ¬(p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18) →
      (p % 120 = 1 → ¬(p % 19 = 8 ∨ p % 19 = 12)) →
      (p % 120 = 49 → ¬(p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 10 ∨ p % 19 = 13)) →
      (p % 28 = 9 → ¬(p % 19 = 8 ∨ p % 19 = 10 ∨ p % 19 = 12 ∨ p % 19 = 13)) →
      (p % 140 = 121 → ¬(p % 19 = 2 ∨ p % 19 = 3)) →
      (p % 23 = 1 ∨ p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 5 ∨ p % 23 = 6 ∨
       p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 14 ∨ p % 23 = 16 ∨ p % 23 = 18) →
      ¬(p % 16 = 9 ∧ (p % 23 = 5 ∨ p % 23 = 14)) →
      ¬(p % 72 = 49 ∧ (p % 23 = 5 ∨ p % 23 = 14)) →
      ¬(p % 31 = 15 ∨ p % 31 = 23 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30) →
      (p % 120 = 49 → ¬(p % 31 = 3 ∨ p % 31 = 6 ∨ p % 31 = 11 ∨ p % 31 = 12 ∨ p % 31 = 13 ∨
                        p % 31 = 15 ∨ p % 31 = 17 ∨ p % 31 = 21 ∨ p % 31 = 22 ∨ p % 31 = 23 ∨
                        p % 31 = 24 ∨ p % 31 = 26 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30)) →
      (∀ d : ℕ, (d ∣ p + 1 ∨ d ∣ p + 4 ∨ d ∣ 4 * p + 1) → d % 4 ≠ 3) →
      (∀ d : ℕ, (d ∣ (p + 3) / 4 ∨ d ∣ (3 * p + 1) / 4) → d % 3 ≠ 2) →
      (∀ d : ℕ, (d ∣ (p + 7) / 8 ∨ d ∣ (7 * p + 1) / 8) → ¬(d % 7 = 3 ∨ d % 7 = 5 ∨ d % 7 = 6)) →
      (∀ d : ℕ, (d ∣ (p + 11) / 12 ∨ d ∣ (11 * p + 1) / 12) → ¬(d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10)) →
      ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) →
        ∀ d : ℕ, d ∣ (p + 11) / 12 → ¬(d % 11 = 2 ∨ d % 11 = 6 ∨ d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10)) →
      (∀ d : ℕ, d ∣ (p + 11) / 12 →
        ¬((p % 11 = 2 ∧ (d % 11 = 3 ∨ d % 11 = 4 ∨ d % 11 = 5 ∨ d % 11 = 6 ∨
                         d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 9 ∨ d % 11 = 10)) ∨
          (p % 11 = 6 ∧ (d % 11 = 2 ∨ d % 11 = 3 ∨ d % 11 = 4 ∨ d % 11 = 5 ∨
                         d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 9 ∨ d % 11 = 10)))) →
      (p % 11 ≠ 0 → ∀ d₁ d₂ : ℕ,
        ((d₁ ∣ (p + 11) / 12 ∧ d₂ ∣ (p + 11) / 12) ∨ (d₁ ∣ (11 * p + 1) / 12 ∧ d₂ ∣ (11 * p + 1) / 12)) →
        (d₁ % 11 = 2 ∨ d₁ % 11 = 6) →
        ¬(d₂ % 11 = 3 ∨ d₂ % 11 = 4 ∨ d₂ % 11 = 5 ∨ d₂ % 11 = 7 ∨
          d₂ % 11 = 8 ∨ d₂ % 11 = 9 ∨ d₂ % 11 = 10)) →
      (∀ d : ℕ, (d ∣ (p + 15) / 8 ∨ d ∣ (15 * p + 1) / 8) →
        ¬(d % 15 = 7 ∨ d % 15 = 11 ∨ d % 15 = 13 ∨ d % 15 = 14)) →
      (p % 120 = 1 → ∀ d : ℕ, (d ∣ (p + 19) / 20 ∨ d ∣ (19 * p + 1) / 20) →
        ¬(d % 19 = 14 ∨ d % 19 = 15 ∨ d % 19 = 18)) →
      (∀ d : ℕ, (d ∣ (p + 23) / 24 ∨ d ∣ (23 * p + 1) / 24) →
        ¬(d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 15 ∨ d % 23 = 17 ∨
          d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22)) →
      (p % 16 = 9 → ∀ d : ℕ, (d ∣ (p + 23) / 48 ∨ d ∣ (23 * p + 1) / 48) →
        ¬(d % 23 = 5 ∨ d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 14 ∨ d % 23 = 15 ∨
          d % 23 = 17 ∨ d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22)) →
      ((p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 6 ∨ p % 23 = 8 ∨
        p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 16 ∨ p % 23 = 18) →
        ∀ d : ℕ, d ∣ (p + 23) / 24 →
          ¬(d % 23 = 5 ∨ d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 14 ∨ d % 23 = 15 ∨
            d % 23 = 17 ∨ d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22)) →
      (∀ d : ℕ, d ∣ (p + 23) / 24 → d % 23 ≠ 0 → d % 23 ≠ 1 →
        ¬((p % 23 = 5 ∧ d % 23 ≠ 5) ∨ (p % 23 = 14 ∧ d % 23 ≠ 14))) →
      (p % 23 ≠ 0 → ∀ d₁ d₂ : ℕ,
        ((d₁ ∣ (p + 23) / 24 ∧ d₂ ∣ (p + 23) / 24) ∨ (d₁ ∣ (23 * p + 1) / 24 ∧ d₂ ∣ (23 * p + 1) / 24)) →
        (d₁ % 23 = 5 ∨ d₁ % 23 = 14) → d₂ % 23 ≠ 0 → d₂ % 23 ≠ 1 → d₂ % 23 ≠ 5 → d₂ % 23 = 14) →
      (∀ d : ℕ, ¬(((d ∣ (p + 31) / 8 ∨ d ∣ (31 * p + 1) / 8) ∧
                    (d % 31 = 15 ∨ d % 31 = 29 ∨ d % 31 = 30)) ∨
                   (d ∣ (31 * p + 1) / 8 ∧ (d % 31 = 23 ∨ d % 31 = 27)))) →
      (∀ d : ℕ, (d ∣ p + 2 ∨ d ∣ 2 * p + 1) → ¬(d % 8 = 5 ∨ d % 8 = 7)) →
      (∀ d : ℕ, (d ∣ p + 2 ∨ d ∣ 2 * p + 1 ∨ d ∣ p + 8 ∨ d ∣ 8 * p + 1 ∨
                 d ∣ p + 16 ∨ d ∣ 16 * p + 1) → d % 8 ≠ 7) →
      (∀ d : ℕ, (d ∣ p + 3 ∨ d ∣ 3 * p + 1 ∨ d ∣ p + 12 ∨ d ∣ 12 * p + 1 ∨
                 d ∣ p + 36 ∨ d ∣ 36 * p + 1) → d % 12 ≠ 11) →
      (∀ d : ℕ, (d ∣ p + 32 ∨ d ∣ 32 * p + 1 ∨ d ∣ p + 64 ∨ d ∣ 64 * p + 1) → d % 16 ≠ 15) →
      (p % 16 = 9 → ∀ d : ℕ, (d ∣ p + 32 ∨ d ∣ p + 64) → d % 8 ≠ 7) →
      (∀ d : ℕ, (d ∣ p + 5 ∨ d ∣ 5 * p + 1 ∨ d ∣ p + 20 ∨ d ∣ 20 * p + 1 ∨
                 d ∣ p + 100 ∨ d ∣ 100 * p + 1) → d % 20 ≠ 19) →
      (∀ d : ℕ, (d ∣ (p + 5) / 2 ∨ d ∣ (5 * p + 1) / 2) → ¬(d % 20 = 17 ∨ d % 20 = 19)) →
      (p % 120 = 49 → ∀ d : ℕ, (d ∣ (p + 5) / 2 ∨ d ∣ (5 * p + 1) / 2) →
        ¬(d % 20 = 11 ∨ d % 20 = 13 ∨ d % 20 = 17 ∨ d % 20 = 19)) →
      (∀ d : ℕ, (d ∣ p + 6 ∨ d ∣ 6 * p + 1) → ¬(d % 24 = 17 ∨ d % 24 = 23)) →
      (∀ d : ℕ, (d ∣ 2 * p + 3 ∨ d ∣ 3 * p + 2) → ¬(d % 24 = 19 ∨ d % 24 = 23)) →
      (∀ d : ℕ, (d ∣ p + 6 ∨ d ∣ 6 * p + 1 ∨ d ∣ 2 * p + 3 ∨ d ∣ 3 * p + 2 ∨
                 d ∣ p + 24 ∨ d ∣ 24 * p + 1 ∨ d ∣ p + 48 ∨ d ∣ 48 * p + 1 ∨
                 d ∣ p + 72 ∨ d ∣ 72 * p + 1 ∨ d ∣ p + 144 ∨ d ∣ 144 * p + 1) → d % 24 ≠ 23) →
      HasPosSol p) :
    ∀ n : ℕ, 2 < n → HasStrictSol n := by
  apply hasStrictSol_of_kronecker_mordell_primes
  intro p hp hm120 hm7 hm11 h11_49 h11_9 h11_36 h13 h17_7 h19_gen h19_1 h19_49 h19_28 h19_140
    hm23 h23_16 h23_72 h31_8 h31_40 hc1 hs3 hs7 hs11 hs15 hs23 hc2_k hc2 hc3 hc4 hc4_9
    hc5 hc5_half hc5_49 hc6_1 hc6_2 hc6
  have hp24 : p % 24 = 1 := by
    clear h_ckm hm7 hm11 h11_49 h11_9 h11_36 h13 h17_7 h19_gen h19_1 h19_49 h19_28 h19_140
      hm23 h23_16 h23_72 h31_8 h31_40 hc1 hs3 hs7 hs11 hs15 hs23 hc2_k hc2 hc3 hc4 hc4_9
      hc5 hc5_half hc5_49 hc6_1 hc6_2 hc6
    omega
  have hp12 : p % 12 = 1 := by omega
  have hp8 : p % 8 = 1 := by omega
  by_cases hs11_qr : (p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧
      ∃ d : ℕ, d ∣ (p + 11) / 12 ∧ (d % 11 = 2 ∨ d % 11 = 6 ∨ d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10)
  · obtain ⟨hqr, d, hd, hmod⟩ := hs11_qr
    exact hasPosSol_of_dvd_eleven_of_qr hp12 hqr hd hmod
  by_cases hs11_26 : ∃ d : ℕ, d ∣ (p + 11) / 12 ∧
      ((p % 11 = 2 ∧ (d % 11 = 3 ∨ d % 11 = 4 ∨ d % 11 = 5 ∨ d % 11 = 6 ∨
                      d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 9 ∨ d % 11 = 10)) ∨
       (p % 11 = 6 ∧ (d % 11 = 2 ∨ d % 11 = 3 ∨ d % 11 = 4 ∨ d % 11 = 5 ∨
                      d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 9 ∨ d % 11 = 10)))
  · obtain ⟨d, hd, hmod⟩ := hs11_26
    exact hasPosSol_of_dvd_eleven_of_mod_2_or_6 hp12 hd hmod
  by_cases hs11_pair : p % 11 ≠ 0 ∧ ∃ d₁ d₂ : ℕ,
      ((d₁ ∣ (p + 11) / 12 ∧ d₂ ∣ (p + 11) / 12) ∨ (d₁ ∣ (11 * p + 1) / 12 ∧ d₂ ∣ (11 * p + 1) / 12)) ∧
      (d₁ % 11 = 2 ∨ d₁ % 11 = 6) ∧
      (d₂ % 11 = 3 ∨ d₂ % 11 = 4 ∨ d₂ % 11 = 5 ∨ d₂ % 11 = 7 ∨
       d₂ % 11 = 8 ∨ d₂ % 11 = 9 ∨ d₂ % 11 = 10)
  · obtain ⟨hp11, d₁, d₂, hd, hm₁, hm₂⟩ := hs11_pair
    exact hasPosSol_of_dvd_eleven_pair hp12 hp11 hd hm₁ hm₂
  by_cases hs15_k : ∃ d : ℕ, (d ∣ (p + 15) / 8 ∨ d ∣ (15 * p + 1) / 8) ∧
      (d % 15 = 7 ∨ d % 15 = 11 ∨ d % 15 = 13 ∨ d % 15 = 14)
  · obtain ⟨d, hd, hmod⟩ := hs15_k
    exact hasPosSol_of_dvd_fifteen_kronecker hm120 hd hmod
  by_cases hs19_20 : p % 120 = 1 ∧ ∃ d : ℕ, (d ∣ (p + 19) / 20 ∨ d ∣ (19 * p + 1) / 20) ∧
      (d % 19 = 14 ∨ d % 19 = 15 ∨ d % 19 = 18)
  · obtain ⟨hp120_1, d, hd, hmod⟩ := hs19_20
    have hp20 : p % 20 = 1 := by omega
    exact hasPosSol_of_dvd_nineteen_of_mod_20 hp20 hd hmod
  by_cases hs23_48 : p % 16 = 9 ∧ ∃ d : ℕ, (d ∣ (p + 23) / 48 ∨ d ∣ (23 * p + 1) / 48) ∧
      (d % 23 = 5 ∨ d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 14 ∨ d % 23 = 15 ∨
       d % 23 = 17 ∨ d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22)
  · obtain ⟨hp16, d, hd, hmod⟩ := hs23_48
    have hp48 : p % 48 = 25 := by omega
    exact hasPosSol_of_dvd_twenty_three_of_mod_48 hp48 hd hmod
  by_cases hs23_qr : (p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 6 ∨ p % 23 = 8 ∨
                      p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 16 ∨ p % 23 = 18) ∧
      ∃ d : ℕ, d ∣ (p + 23) / 24 ∧
        (d % 23 = 5 ∨ d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 14 ∨ d % 23 = 15 ∨
         d % 23 = 17 ∨ d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22)
  · obtain ⟨hqr, d, hd, hmod⟩ := hs23_qr
    exact hasPosSol_of_dvd_twenty_three_of_qr hp24 hqr hd hmod
  by_cases hs23_5_14 : ∃ d : ℕ, d ∣ (p + 23) / 24 ∧ d % 23 ≠ 0 ∧ d % 23 ≠ 1 ∧
      ((p % 23 = 5 ∧ d % 23 ≠ 5) ∨ (p % 23 = 14 ∧ d % 23 ≠ 14))
  · obtain ⟨d, hd, hd0, hd1, hmod⟩ := hs23_5_14
    exact hasPosSol_of_dvd_twenty_three_of_mod_5_or_14 hp24 hd hd0 hd1 hmod
  by_cases hs23_pair : p % 23 ≠ 0 ∧ ∃ d₁ d₂ : ℕ,
      ((d₁ ∣ (p + 23) / 24 ∧ d₂ ∣ (p + 23) / 24) ∨ (d₁ ∣ (23 * p + 1) / 24 ∧ d₂ ∣ (23 * p + 1) / 24)) ∧
      (d₁ % 23 = 5 ∨ d₁ % 23 = 14) ∧ d₂ % 23 ≠ 0 ∧ d₂ % 23 ≠ 1 ∧ d₂ % 23 ≠ 5 ∧ d₂ % 23 ≠ 14
  · obtain ⟨hp23, d₁, d₂, hd, hm₁, hm₂0, hm₂1, hm₂5, hm₂14⟩ := hs23_pair
    exact hasPosSol_of_dvd_twenty_three_pair hp24 hp23 hd hm₁ hm₂0 hm₂1 hm₂5 hm₂14
  by_cases hs31 : ∃ d : ℕ, (((d ∣ (p + 31) / 8 ∨ d ∣ (31 * p + 1) / 8) ∧
                              (d % 31 = 15 ∨ d % 31 = 29 ∨ d % 31 = 30)) ∨
                             (d ∣ (31 * p + 1) / 8 ∧ (d % 31 = 23 ∨ d % 31 = 27)))
  · obtain ⟨d, hd⟩ := hs31
    exact hasPosSol_of_dvd_thirty_one_of_mod_8 hp8 hd
  exact h_ckm p hp hm120 hm7 hm11 h11_49 h11_9 h11_36 h13 h17_7 h19_gen h19_1 h19_49 h19_28 h19_140
    hm23 h23_16 h23_72 h31_8 h31_40 hc1 hs3 hs7 hs11
    (fun hqr d hd hmod => hs11_qr ⟨hqr, d, hd, hmod⟩)
    (fun d hd hmod => hs11_26 ⟨d, hd, hmod⟩)
    (fun hp11 d₁ d₂ hd hm₁ hm₂ => hs11_pair ⟨hp11, d₁, d₂, hd, hm₁, hm₂⟩)
    (fun d hd hmod => hs15_k ⟨d, hd, hmod⟩)
    (fun hp120_1 d hd hmod => hs19_20 ⟨hp120_1, d, hd, hmod⟩)
    hs23
    (fun hp16 d hd hmod => hs23_48 ⟨hp16, d, hd, hmod⟩)
    (fun hqr d hd hmod => hs23_qr ⟨hqr, d, hd, hmod⟩)
    (fun d hd hd0 hd1 hmod => hs23_5_14 ⟨d, hd, hd0, hd1, hmod⟩)
    (fun hp23 d₁ d₂ hd hm₁ hm₂0 hm₂1 hm₂5 => Classical.byContradiction fun hm₂14 =>
      hs23_pair ⟨hp23, d₁, d₂, hd, hm₁, hm₂0, hm₂1, hm₂5, hm₂14⟩)
    (fun d hd => hs31 ⟨d, hd⟩)
    hc2_k hc2 hc3 hc4 hc4_9 hc5 hc5_half hc5_49 hc6_1 hc6_2 hc6

/-- Divisor-Set Sumset Characterization of `HasPosSol p` for prime `p % 4 = 1`:
`HasPosSol p` holds if and only if there exist `s % 4 = 3` and two divisors `a, b` of `(p + s) / 4`
or two divisors `a, b` of `(s * p + 1) / 4` such that `s ∣ a + b`. -/
theorem hasPosSol_iff_divisor_pair_sum_mod_four_eq_three {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    HasPosSol p ↔ ∃ s a b : ℕ, s % 4 = 3 ∧ s ∣ a + b ∧
      ((a ∣ (p + s) / 4 ∧ b ∣ (p + s) / 4) ∨ (a ∣ (s * p + 1) / 4 ∧ b ∣ (s * p + 1) / 4)) := by
  constructor
  · intro h
    rw [hasPosSol_iff_mod_four_eq_three_div_four hp hp4] at h
    obtain ⟨s, a, b, hs4, _, _, hs_dvd, hab⟩ := h
    refine ⟨s, a, b, hs4, hs_dvd, ?_⟩
    rcases hab with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨⟨b * q, by rw [hq]; ring⟩, ⟨a * q, by rw [hq]; ring⟩⟩
    · exact Or.inr ⟨⟨b * q, by rw [hq]; ring⟩, ⟨a * q, by rw [hq]; ring⟩⟩
  · rintro ⟨s, a, b, hs4, hs_dvd, ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ | ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩⟩
    · have hp_pos : 1 ≤ p := hp.pos
      have hx_pos : 1 ≤ (p + s) / 4 := by omega
      have hx_eq : 4 * ((p + s) / 4) = p + s := by omega
      have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
      have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      exact hasPosSol_of_dvd_nx_add hp_pos hx_pos ha_pos hb_pos hx_eq
        ⟨p * qa, by rw [hqa]; ring⟩ ⟨p * qb, by rw [hqb]; ring⟩ hs_dvd
    · have hp_pos : 1 ≤ p := hp.pos
      have hs_pos : 3 ≤ s := by omega
      have hsp_pos : 3 ≤ s * p := by nlinarith
      have hsp4 : (s * p) % 4 = 3 := by rw [Nat.mul_mod, hs4, hp4]
      have hN_pos : 1 ≤ (s * p + 1) / 4 := by omega
      have hN_eq : 4 * ((s * p + 1) / 4) = s * p + 1 := by omega
      have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
      have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      exact hasPosSol_of_dvd_N_add hp_pos hN_pos ha_pos hb_pos hN_eq
        ⟨qa, hqa⟩ ⟨qb, hqb⟩ hs_dvd

/-- Extended Divisor-Set Sumset Characterization of `HasPosSol p` for prime `p % 4 = 1`:
`HasPosSol p` holds if and only if there exist `s % 4 = 3` and `a, b` with `s ∣ a + b` such that
either `a, b ∣ p * ((p + s) / 4)` or `a, b ∣ (s * p + 1) / 4`. -/
theorem hasPosSol_iff_divisor_pair_nx_or_N {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    HasPosSol p ↔ ∃ s a b : ℕ, s % 4 = 3 ∧ 1 ≤ a ∧ 1 ≤ b ∧ s ∣ a + b ∧
      ((a ∣ p * ((p + s) / 4) ∧ b ∣ p * ((p + s) / 4)) ∨
       (a ∣ (s * p + 1) / 4 ∧ b ∣ (s * p + 1) / 4)) := by
  constructor
  · intro h
    rw [hasPosSol_iff_mod_four_eq_three_div_four hp hp4] at h
    obtain ⟨s, a, b, hs4, ha, hb, hs_dvd, hab⟩ := h
    refine ⟨s, a, b, hs4, ha, hb, hs_dvd, ?_⟩
    rcases hab with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨⟨p * b * q, by rw [hq]; ring⟩, ⟨p * a * q, by rw [hq]; ring⟩⟩
    · exact Or.inr ⟨⟨b * q, by rw [hq]; ring⟩, ⟨a * q, by rw [hq]; ring⟩⟩
  · rintro ⟨s, a, b, hs4, ha, hb, hs_dvd, ⟨ha_dvd, hb_dvd⟩ | ⟨ha_dvd, hb_dvd⟩⟩
    · have hp_pos : 1 ≤ p := hp.pos
      have hx_pos : 1 ≤ (p + s) / 4 := by omega
      have hx_eq : 4 * ((p + s) / 4) = p + s := by omega
      exact hasPosSol_of_dvd_nx_add hp_pos hx_pos ha hb hx_eq ha_dvd hb_dvd hs_dvd
    · have hp_pos : 1 ≤ p := hp.pos
      have hs_pos : 3 ≤ s := by omega
      have hsp_pos : 3 ≤ s * p := by nlinarith
      have hsp4 : (s * p) % 4 = 3 := by rw [Nat.mul_mod, hs4, hp4]
      have hN_pos : 1 ≤ (s * p + 1) / 4 := by omega
      have hN_eq : 4 * ((s * p + 1) / 4) = s * p + 1 := by omega
      exact hasPosSol_of_dvd_N_add hp_pos hN_pos ha hb hN_eq ha_dvd hb_dvd hs_dvd

/-- Universal Pointwise `(x, d₁, d₂)` Equivalence Theorem (valid for all `1 ≤ n`, prime or composite):
`HasPosSol n` holds if and only if there exist `x, d₁, d₂ ≥ 1` with `n < 4 * x`,
`d₁ ∣ n * x`, `d₂ ∣ n * x`, and `(4 * x - n) ∣ d₁ + d₂`. -/
theorem hasPosSol_iff_dvd_nx_add {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ x d₁ d₂ : ℕ, 1 ≤ x ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ ∧
      n < 4 * x ∧ d₁ ∣ n * x ∧ d₂ ∣ n * x ∧ (4 * x - n) ∣ d₁ + d₂ := by
  constructor
  · intro h
    rw [hasPosSol_iff_poly n hn] at h
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := h
    have hlt : n < 4 * x := by
      have hle : ¬(4 * x ≤ n) := by
        intro hle
        have h1 : 4 * x * y * z ≤ n * y * z := by
          calc 4 * x * y * z = (4 * x) * (y * z) := by ring
            _ ≤ n * (y * z) := Nat.mul_le_mul_right (y * z) hle
            _ = n * y * z := by ring
        have h2 : 1 ≤ n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
        have h3 : n * (x * y + x * z + y * z) = n * x * y + n * x * z + n * y * z := by ring
        omega
      omega
    set s := 4 * x - n
    have hs_pos : 1 ≤ s := by omega
    have hs_eq : 4 * x = n + s := by omega
    have hsyz : s * y * z = n * x * (y + z) := by
      have : (n + s) * y * z = n * (x * y + x * z + y * z) := by
        rw [← hs_eq, hpoly]
      linarith
    have hg_pos : 0 < Nat.gcd y z := Nat.gcd_pos_of_pos_left z hy
    obtain ⟨g, y₀, z₀, hg_pos', hc_yz, hy₀, hz₀⟩ := Nat.exists_coprime' hg_pos
    have hy₀_pos : 1 ≤ y₀ := by rcases y₀ with _ | y₀ <;> omega
    have hz₀_pos : 1 ≤ z₀ := by rcases z₀ with _ | z₀ <;> omega
    have hsyz₀ : g * (s * g * (y₀ * z₀)) = g * (n * x * (y₀ + z₀)) := by
      calc g * (s * g * (y₀ * z₀)) = s * (y₀ * g) * (z₀ * g) := by ring
        _ = s * y * z := by rw [← hy₀, ← hz₀]
        _ = n * x * (y + z) := hsyz
        _ = n * x * (y₀ * g + z₀ * g) := by rw [hy₀, hz₀]
        _ = g * (n * x * (y₀ + z₀)) := by ring
    have hsyz₁ : s * g * (y₀ * z₀) = n * x * (y₀ + z₀) :=
      Nat.eq_of_mul_eq_mul_left hg_pos' hsyz₀
    have hh_pos : 0 < Nat.gcd s (y₀ + z₀) := Nat.gcd_pos_of_pos_left (y₀ + z₀) hs_pos
    obtain ⟨h, s₀, w, hh_pos', hc_sw, hs₀, hw⟩ := Nat.exists_coprime' hh_pos
    have hs₀_pos : 1 ≤ s₀ := by rcases s₀ with _ | s₀ <;> omega
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hsyz₂ : h * (w * (n * x)) = h * (g * (s₀ * (y₀ * z₀))) := by
      calc h * (w * (n * x)) = n * x * (w * h) := by ring
        _ = n * x * (y₀ + z₀) := by rw [← hw]
        _ = s * g * (y₀ * z₀) := hsyz₁.symm
        _ = (s₀ * h) * g * (y₀ * z₀) := by rw [hs₀]
        _ = h * (g * (s₀ * (y₀ * z₀))) := by ring
    have hsyz₃ : w * (n * x) = g * (s₀ * (y₀ * z₀)) :=
      Nat.eq_of_mul_eq_mul_left hh_pos' hsyz₂
    have hc_y_sum : Nat.Coprime y₀ (y₀ + z₀) :=
      (Nat.coprime_self_add_right (m := y₀) (n := z₀)).mpr hc_yz
    have hc_z_sum : Nat.Coprime z₀ (y₀ + z₀) := by
      rw [add_comm]
      exact (Nat.coprime_self_add_right (m := z₀) (n := y₀)).mpr hc_yz.symm
    have hc_yz_sum : Nat.Coprime (y₀ * z₀) (y₀ + z₀) :=
      Nat.Coprime.mul_left hc_y_sum hc_z_sum
    have hw_dvd_sum : w ∣ y₀ + z₀ := ⟨h, by rw [hw]⟩
    have hc_yz_w : Nat.Coprime (y₀ * z₀) w :=
      Nat.Coprime.coprime_dvd_right hw_dvd_sum hc_yz_sum
    have hc_s₀yz_w : Nat.Coprime w (s₀ * (y₀ * z₀)) :=
      (Nat.Coprime.mul_left hc_sw hc_yz_w).symm
    have hw_dvd_prod : w ∣ g * (s₀ * (y₀ * z₀)) := ⟨n * x, hsyz₃.symm⟩
    have hw_dvd_g : w ∣ g := hc_s₀yz_w.dvd_of_dvd_mul_right hw_dvd_prod
    obtain ⟨k, hk⟩ := hw_dvd_g
    have hnx_eq : w * (n * x) = w * (k * s₀ * y₀ * z₀) := by
      calc w * (n * x) = g * (s₀ * (y₀ * z₀)) := hsyz₃
        _ = (w * k) * (s₀ * (y₀ * z₀)) := by rw [hk]
        _ = w * (k * s₀ * y₀ * z₀) := by ring
    have hnx_eq' : n * x = k * s₀ * y₀ * z₀ :=
      Nat.eq_of_mul_eq_mul_left hw_pos hnx_eq
    refine ⟨x, s₀ * y₀, s₀ * z₀, hx, Nat.mul_pos hs₀_pos hy₀_pos, Nat.mul_pos hs₀_pos hz₀_pos,
      hlt, ⟨k * z₀, by rw [hnx_eq']; ring⟩, ⟨k * y₀, by rw [hnx_eq']; ring⟩, ?_⟩
    refine ⟨w, ?_⟩
    calc s₀ * y₀ + s₀ * z₀ = s₀ * (y₀ + z₀) := by ring
      _ = s₀ * (w * h) := by rw [hw]
      _ = (s₀ * h) * w := by ring
      _ = s * w := by rw [← hs₀]
  · rintro ⟨x, d₁, d₂, hx, hd₁, hd₂, hlt, hd₁_dvd, hd₂_dvd, hs_dvd⟩
    have hx_eq : 4 * x = n + (4 * x - n) := by omega
    exact hasPosSol_of_dvd_nx_add hn hx hd₁ hd₂ hx_eq hd₁_dvd hd₂_dvd hs_dvd

/-- Universal Single-Branch Divisibility Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `s₀, h, a, b ≥ 1` such that
`h ∣ a + b` and `4 * s₀ * a * b ∣ n * (n + s₀ * h)`.
When `n = p` is prime, the three divisors `s₀ ∈ {1, p, p^2}` of `p^2` unify Type II (`p + h`),
Formulation 8 (`p * (h + 1)`), and Type I (`p * h + 1`) into a single divisibility relation. -/
theorem hasPosSol_iff_dvd_mul_add {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ s₀ h a b : ℕ, 1 ≤ s₀ ∧ 1 ≤ h ∧ 1 ≤ a ∧ 1 ≤ b ∧
      h ∣ a + b ∧ 4 * s₀ * a * b ∣ n * (n + s₀ * h) := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := hsol
    have hlt : n < 4 * x := by
      have hle : ¬(4 * x ≤ n) := by
        intro hle
        have h1 : 4 * x * y * z ≤ n * y * z := by
          calc 4 * x * y * z = (4 * x) * (y * z) := by ring
            _ ≤ n * (y * z) := Nat.mul_le_mul_right (y * z) hle
            _ = n * y * z := by ring
        have h2 : 1 ≤ n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
        have h3 : n * (x * y + x * z + y * z) = n * x * y + n * x * z + n * y * z := by ring
        omega
      omega
    set s := 4 * x - n
    have hs_pos : 1 ≤ s := by omega
    have hs_eq : 4 * x = n + s := by omega
    have hsyz : s * y * z = n * x * (y + z) := by
      have : (n + s) * y * z = n * (x * y + x * z + y * z) := by
        rw [← hs_eq, hpoly]
      linarith
    have hg_pos : 0 < Nat.gcd y z := Nat.gcd_pos_of_pos_left z hy
    obtain ⟨g, y₀, z₀, hg_pos', hc_yz, hy₀, hz₀⟩ := Nat.exists_coprime' hg_pos
    have hy₀_pos : 1 ≤ y₀ := by rcases y₀ with _ | y₀ <;> omega
    have hz₀_pos : 1 ≤ z₀ := by rcases z₀ with _ | z₀ <;> omega
    have hsyz₀ : g * (s * g * (y₀ * z₀)) = g * (n * x * (y₀ + z₀)) := by
      calc g * (s * g * (y₀ * z₀)) = s * (y₀ * g) * (z₀ * g) := by ring
        _ = s * y * z := by rw [← hy₀, ← hz₀]
        _ = n * x * (y + z) := hsyz
        _ = n * x * (y₀ * g + z₀ * g) := by rw [hy₀, hz₀]
        _ = g * (n * x * (y₀ + z₀)) := by ring
    have hsyz₁ : s * g * (y₀ * z₀) = n * x * (y₀ + z₀) :=
      Nat.eq_of_mul_eq_mul_left hg_pos' hsyz₀
    have hh_pos : 0 < Nat.gcd s (y₀ + z₀) := Nat.gcd_pos_of_pos_left (y₀ + z₀) hs_pos
    obtain ⟨h, s₀, w, hh_pos', hc_sw, hs₀, hw⟩ := Nat.exists_coprime' hh_pos
    have hs₀_pos : 1 ≤ s₀ := by rcases s₀ with _ | s₀ <;> omega
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hsyz₂ : h * (w * (n * x)) = h * (g * (s₀ * (y₀ * z₀))) := by
      calc h * (w * (n * x)) = n * x * (w * h) := by ring
        _ = n * x * (y₀ + z₀) := by rw [← hw]
        _ = s * g * (y₀ * z₀) := hsyz₁.symm
        _ = (s₀ * h) * g * (y₀ * z₀) := by rw [hs₀]
        _ = h * (g * (s₀ * (y₀ * z₀))) := by ring
    have hsyz₃ : w * (n * x) = g * (s₀ * (y₀ * z₀)) :=
      Nat.eq_of_mul_eq_mul_left hh_pos' hsyz₂
    have hc_y_sum : Nat.Coprime y₀ (y₀ + z₀) :=
      (Nat.coprime_self_add_right (m := y₀) (n := z₀)).mpr hc_yz
    have hc_z_sum : Nat.Coprime z₀ (y₀ + z₀) := by
      rw [add_comm]
      exact (Nat.coprime_self_add_right (m := z₀) (n := y₀)).mpr hc_yz.symm
    have hc_yz_sum : Nat.Coprime (y₀ * z₀) (y₀ + z₀) :=
      Nat.Coprime.mul_left hc_y_sum hc_z_sum
    have hw_dvd_sum : w ∣ y₀ + z₀ := ⟨h, by rw [hw]⟩
    have hc_yz_w : Nat.Coprime (y₀ * z₀) w :=
      Nat.Coprime.coprime_dvd_right hw_dvd_sum hc_yz_sum
    have hc_s₀yz_w : Nat.Coprime w (s₀ * (y₀ * z₀)) :=
      (Nat.Coprime.mul_left hc_sw hc_yz_w).symm
    have hw_dvd_prod : w ∣ g * (s₀ * (y₀ * z₀)) := ⟨n * x, hsyz₃.symm⟩
    have hw_dvd_g : w ∣ g := hc_s₀yz_w.dvd_of_dvd_mul_right hw_dvd_prod
    obtain ⟨k, hk⟩ := hw_dvd_g
    have hnx_eq : w * (n * x) = w * (k * s₀ * y₀ * z₀) := by
      calc w * (n * x) = g * (s₀ * (y₀ * z₀)) := hsyz₃
        _ = (w * k) * (s₀ * (y₀ * z₀)) := by rw [hk]
        _ = w * (k * s₀ * y₀ * z₀) := by ring
    have hnx_eq' : n * x = k * s₀ * y₀ * z₀ :=
      Nat.eq_of_mul_eq_mul_left hw_pos hnx_eq
    refine ⟨s₀, h, y₀, z₀, hs₀_pos, hh_pos', hy₀_pos, hz₀_pos, ⟨w, by rw [hw]; ring⟩, ?_⟩
    refine ⟨k, ?_⟩
    calc n * (n + s₀ * h) = n * (n + s) := by rw [← hs₀]
      _ = n * (4 * x) := by rw [← hs_eq]
      _ = 4 * (n * x) := by ring
      _ = 4 * (k * s₀ * y₀ * z₀) := by rw [hnx_eq']
      _ = 4 * s₀ * y₀ * z₀ * k := by ring
  · rintro ⟨s₀, h, a, b, hs₀, hh, ha, hb, ⟨w, hw⟩, ⟨k, hk⟩⟩
    have h4_dvd : 4 ∣ n + s₀ * h := by
      have h4_mul : 4 ∣ n * (n + s₀ * h) := ⟨s₀ * a * b * k, by linarith⟩
      have hc4 : Nat.Coprime 4 n := by
        rw [Nat.Coprime, Nat.gcd_rec]
        have : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases this with h1 | h3
        · simp [h1]
        · simp [h3]
      exact hc4.dvd_of_dvd_mul_left h4_mul
    obtain ⟨x, hx_eq⟩ := h4_dvd
    have hs₀h_pos : 1 ≤ s₀ * h := Nat.mul_pos hs₀ hh
    have hx_pos : 1 ≤ x := by omega
    have hlt : n < 4 * x := by omega
    have hsub : 4 * x - n = s₀ * h := by omega
    have hnx4 : 4 * (n * x) = 4 * (s₀ * a * b * k) := by
      calc 4 * (n * x) = n * (4 * x) := by ring
        _ = n * (n + s₀ * h) := by rw [← hx_eq]
        _ = 4 * s₀ * a * b * k := hk
        _ = 4 * (s₀ * a * b * k) := by ring
    have hnx : n * x = s₀ * a * b * k := by linarith
    rw [hasPosSol_iff_dvd_nx_add hn]
    refine ⟨x, s₀ * a, s₀ * b, hx_pos, Nat.mul_pos hs₀ ha, Nat.mul_pos hs₀ hb, hlt,
      ⟨b * k, by rw [hnx]; ring⟩, ⟨a * k, by rw [hnx]; ring⟩, ?_⟩
    rw [hsub]
    refine ⟨w, ?_⟩
    calc s₀ * a + s₀ * b = s₀ * (a + b) := by ring
      _ = s₀ * (h * w) := by rw [hw]
      _ = s₀ * h * w := by ring

/-- Master `t₀ ∣ n^2` Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `t₀, h, a, b ≥ 1` such that
`t₀ ∣ n * n`, `h ∣ a + b`, and `4 * a * b ∣ n * h + t₀`.
For prime `n = p`, `t₀ ∈ {1, p, p^2}` recovers `4 * a * b ∣ p * h + 1`, `4 * a * b ∣ p * (h + 1)`,
and `4 * a * b ∣ p * (p + h)`; for composite `n` (including odd squares `n = m^2`), `t₀` ranges
over all divisors of `n^2`. -/
theorem hasPosSol_iff_dvd_nh_add_t₀ {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ h a b : ℕ, 1 ≤ t₀ ∧ 1 ≤ h ∧ 1 ≤ a ∧ 1 ≤ b ∧
      t₀ ∣ n * n ∧ h ∣ a + b ∧ 4 * a * b ∣ n * h + t₀ := by
  rw [hasPosSol_iff_dvd_mul_add hn2]
  constructor
  · rintro ⟨s₀, h, a, b, hs₀, hh, ha, hb, h_add, ⟨k, hk⟩⟩
    have hn_pos : 1 ≤ n := by omega
    have hnn_pos : 1 ≤ n * n := Nat.mul_pos hn_pos hn_pos
    have hlin : n * n + s₀ * (n * h) = s₀ * (4 * a * b * k) := by linarith
    have hlt : n * h < 4 * a * b * k := by
      have : s₀ * (n * h) < s₀ * (4 * a * b * k) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set t₀ := 4 * a * b * k - n * h
    have ht₀_pos : 1 ≤ t₀ := by omega
    have ht₀_eq : n * h + t₀ = 4 * a * b * k := by omega
    have hs₀t₀ : t₀ * s₀ = n * n := by
      have : s₀ * (n * h + t₀) = s₀ * (4 * a * b * k) := by rw [ht₀_eq]
      linarith
    exact ⟨t₀, h, a, b, ht₀_pos, hh, ha, hb, ⟨s₀, hs₀t₀.symm⟩, h_add, ⟨k, ht₀_eq⟩⟩
  · rintro ⟨t₀, h, a, b, ht₀, hh, ha, hb, ⟨s₀, hs₀⟩, h_add, ⟨k, hk⟩⟩
    have hn_pos : 1 ≤ n := by omega
    have hnn_pos : 1 ≤ n * n := Nat.mul_pos hn_pos hn_pos
    have hs₀_pos : 1 ≤ s₀ := by rcases s₀ with _ | s₀ <;> omega
    refine ⟨s₀, h, a, b, hs₀_pos, hh, ha, hb, h_add, ⟨k, ?_⟩⟩
    calc n * (n + s₀ * h) = n * n + s₀ * (n * h) := by ring
      _ = t₀ * s₀ + s₀ * (n * h) := by rw [hs₀]
      _ = s₀ * (n * h + t₀) := by ring
      _ = s₀ * (4 * a * b * k) := by rw [hk]
      _ = 4 * s₀ * a * b * k := by ring

/-- Universal `(h, r, k, w, Δ, t₀)` Factor-Shift Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `t₀, h, r, k, w ≥ 1` and `Δ ≥ 0` such that
`t₀ ∣ n * n`, `(h * w + Δ) % 2 = 0`, `h * r = k * Δ * Δ + t₀`, and `k * w * w * h = n + r`.
Notice that the inequality `Δ < h * w` is completely automatic from `1 ≤ n, t₀`. -/
theorem hasPosSol_iff_hr_eq_k_sq_add_t₀ {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ h r k w Δ : ℕ, 1 ≤ t₀ ∧ 1 ≤ h ∧ 1 ≤ r ∧ 1 ≤ k ∧ 1 ≤ w ∧
      t₀ ∣ n * n ∧ (h * w + Δ) % 2 = 0 ∧
      h * r = k * Δ * Δ + t₀ ∧ k * w * w * h = n + r := by
  rw [hasPosSol_iff_dvd_nh_add_t₀ hn2]
  have hn_pos : 1 ≤ n := by omega
  constructor
  · rintro ⟨t₀, h, a, b, ht₀, hh, ha, hb, ht₀_dvd, ⟨w, hw⟩, ⟨k, hk⟩⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    have hab_symm : ∃ a' b' : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ b' ≤ a' ∧
        a' + b' = h * w ∧ n * h + t₀ = 4 * a' * b' * k := by
      rcases le_total b a with hba | hab
      · exact ⟨a, b, ha, hb, hba, hw, hk⟩
      · exact ⟨b, a, hb, ha, hab, by linarith, by linear_combination hk⟩
    obtain ⟨a', b', ha', hb', hba', hw', hk'⟩ := hab_symm
    set Δ := a' - b'
    have hΔ_add : a' + b' + Δ = 2 * a' := by omega
    have hpar : (h * w + Δ) % 2 = 0 := by omega
    have hsq : (h * w) * (h * w) = 4 * a' * b' + Δ * Δ := by
      have h1 : a' = b' + Δ := by omega
      have h2 : h * w = 2 * b' + Δ := by omega
      rw [h1, h2]; ring
    have hkh2 : h * (k * w * w * h) = h * n + (k * Δ * Δ + t₀) := by
      calc h * (k * w * w * h) = k * ((h * w) * (h * w)) := by ring
        _ = k * (4 * a' * b' + Δ * Δ) := by rw [hsq]
        _ = 4 * a' * b' * k + k * Δ * Δ := by ring
        _ = (n * h + t₀) + k * Δ * Δ := by rw [← hk']
        _ = h * n + (k * Δ * Δ + t₀) := by ring
    have hlt_n : n < k * w * w * h := by
      have : h * n < h * (k * w * w * h) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set r := k * w * w * h - n
    have hr_pos : 1 ≤ r := by omega
    have hr_eq : k * w * w * h = n + r := by omega
    have hhr : h * r = k * Δ * Δ + t₀ := by
      have : h * (n + r) = h * (k * w * w * h) := by rw [hr_eq]
      linarith
    exact ⟨t₀, h, r, k, w, Δ, ht₀, hh, hr_pos, hk_pos, hw_pos, ht₀_dvd, hpar, hhr, hr_eq⟩
  · rintro ⟨t₀, h, r, k, w, Δ, ht₀, hh, hr, hk, hw, ht₀_dvd, hpar, hhr, hr_eq⟩
    have hkh2 : k * ((h * w) * (h * w)) = n * h + k * Δ * Δ + t₀ := by
      calc k * ((h * w) * (h * w)) = (k * w * w * h) * h := by ring
        _ = (n + r) * h := by rw [hr_eq]
        _ = n * h + h * r := by ring
        _ = n * h + (k * Δ * Δ + t₀) := by rw [hhr]
        _ = n * h + k * Δ * Δ + t₀ := by ring
    have hnh_pos : 1 ≤ n * h := Nat.mul_pos hn_pos hh
    have hsq_lt : Δ * Δ < (h * w) * (h * w) := by
      have : k * (Δ * Δ) < k * ((h * w) * (h * w)) := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hΔ_lt : Δ < h * w := Nat.mul_self_lt_mul_self_iff.mp hsq_lt
    set a := (h * w + Δ) / 2
    set b := (h * w - Δ) / 2
    have ha_pos : 1 ≤ a := by omega
    have hb_pos : 1 ≤ b := by omega
    have hab_sum : a + b = h * w := by omega
    have h2a : 2 * a = h * w + Δ := by omega
    have h2b : 2 * b + Δ = h * w := by omega
    have h4ab : 4 * a * b + Δ * Δ = (h * w) * (h * w) := by
      calc 4 * a * b + Δ * Δ = (2 * a) * (2 * b) + Δ * Δ := by ring
        _ = (h * w + Δ) * (2 * b) + Δ * Δ := by rw [h2a]
        _ = (2 * b + Δ + Δ) * (2 * b) + Δ * Δ := by rw [← h2b]
        _ = (2 * b + Δ) * (2 * b + Δ) := by ring
        _ = (h * w) * (h * w) := by rw [h2b]
    have hnh_eq : n * h + t₀ = 4 * a * b * k := by
      have : k * (4 * a * b + Δ * Δ) = n * h + k * Δ * Δ + t₀ := by
        rw [h4ab, hkh2]
      linarith
    exact ⟨t₀, h, a, b, ht₀, hh, ha_pos, hb_pos, ht₀_dvd, ⟨w, hab_sum⟩, ⟨k, hnh_eq⟩⟩

/-- Universal Decoupled Two-Divisor Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `t₀, h, a, b ≥ 1` such that
`t₀ ∣ n * n`, `h ∣ a + b`, `4 * a ∣ n * h + t₀`, and `4 * b ∣ n * h + t₀`
(without needing the product `4 * a * b` to divide `n * h + t₀`). -/
theorem hasPosSol_iff_two_divisors_nh_add_t₀ {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ h a b : ℕ, 1 ≤ t₀ ∧ 1 ≤ h ∧ 1 ≤ a ∧ 1 ≤ b ∧
      t₀ ∣ n * n ∧ h ∣ a + b ∧ 4 * a ∣ n * h + t₀ ∧ 4 * b ∣ n * h + t₀ := by
  have hn_pos : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_nh_add_t₀ hn2] at hsol
    obtain ⟨t₀, h, a, b, ht₀, hh, ha, hb, ht₀_dvd, h_add, ⟨k, hk⟩⟩ := hsol
    exact ⟨t₀, h, a, b, ht₀, hh, ha, hb, ht₀_dvd, h_add,
      ⟨b * k, by rw [hk]; ring⟩, ⟨a * k, by rw [hk]; ring⟩⟩
  · rintro ⟨t₀, h, a, b, ht₀, hh, ha, hb, ⟨s₀, hs₀⟩, ⟨w, hw⟩, ⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
    have hnn_pos : 1 ≤ n * n := Nat.mul_pos hn_pos hn_pos
    have hs₀_pos : 1 ≤ s₀ := by rcases s₀ with _ | s₀ <;> omega
    have hmul_eq : n * (n + s₀ * h) = s₀ * (n * h + t₀) := by
      calc n * (n + s₀ * h) = n * n + s₀ * (n * h) := by ring
        _ = t₀ * s₀ + s₀ * (n * h) := by rw [hs₀]
        _ = s₀ * (n * h + t₀) := by ring
    have h4_dvd : 4 ∣ n + s₀ * h := by
      have h4_mul : 4 ∣ n * (n + s₀ * h) := ⟨s₀ * a * qa, by rw [hmul_eq, hqa]; ring⟩
      have hc4 : Nat.Coprime 4 n := by
        rw [Nat.Coprime, Nat.gcd_rec]
        have : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases this with h1 | h3
        · simp [h1]
        · simp [h3]
      exact hc4.dvd_of_dvd_mul_left h4_mul
    obtain ⟨x, hx_eq⟩ := h4_dvd
    have hs₀h_pos : 1 ≤ s₀ * h := Nat.mul_pos hs₀_pos hh
    have hx_pos : 1 ≤ x := by omega
    have hlt : n < 4 * x := by omega
    have hsub : 4 * x - n = s₀ * h := by omega
    have hnx_a : 4 * (n * x) = 4 * ((s₀ * a) * qa) := by
      calc 4 * (n * x) = n * (4 * x) := by ring
        _ = n * (n + s₀ * h) := by rw [← hx_eq]
        _ = s₀ * (n * h + t₀) := hmul_eq
        _ = s₀ * (4 * a * qa) := by rw [hqa]
        _ = 4 * ((s₀ * a) * qa) := by ring
    have hnx_b : 4 * (n * x) = 4 * ((s₀ * b) * qb) := by
      calc 4 * (n * x) = n * (4 * x) := by ring
        _ = n * (n + s₀ * h) := by rw [← hx_eq]
        _ = s₀ * (n * h + t₀) := hmul_eq
        _ = s₀ * (4 * b * qb) := by rw [hqb]
        _ = 4 * ((s₀ * b) * qb) := by ring
    rw [hasPosSol_iff_dvd_nx_add hn_pos]
    refine ⟨x, s₀ * a, s₀ * b, hx_pos, Nat.mul_pos hs₀_pos ha, Nat.mul_pos hs₀_pos hb, hlt,
      ⟨qa, by linarith⟩, ⟨qb, by linarith⟩, ?_⟩
    rw [hsub]
    refine ⟨w, ?_⟩
    calc s₀ * a + s₀ * b = s₀ * (a + b) := by ring
      _ = s₀ * (h * w) := by rw [hw]
      _ = s₀ * h * w := by ring

/-- Universal 3-Variable Two-Divisor Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `h, a, b ≥ 1` such that
`h ∣ a + b`, `4 * a ∣ n * (n + h)`, and `4 * b ∣ n * (n + h)`.
Remarkably, no auxiliary divisor `s₀` or `t₀` of `n^2` is needed! -/
theorem hasPosSol_iff_two_divisors_mul_add {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ h a b : ℕ, 1 ≤ h ∧ 1 ≤ a ∧ 1 ≤ b ∧
      h ∣ a + b ∧ 4 * a ∣ n * (n + h) ∧ 4 * b ∣ n * (n + h) := by
  have hn_pos : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_nx_add hn_pos] at hsol
    obtain ⟨x, d₁, d₂, hx, hd₁, hd₂, hlt, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, h_add⟩ := hsol
    set h := 4 * x - n
    have hh_pos : 1 ≤ h := by omega
    have hnh_eq : n + h = 4 * x := by omega
    refine ⟨h, d₁, d₂, hh_pos, hd₁, hd₂, h_add, ⟨q₁, ?_⟩, ⟨q₂, ?_⟩⟩
    · calc n * (n + h) = n * (4 * x) := by rw [hnh_eq]
        _ = 4 * (n * x) := by ring
        _ = 4 * (d₁ * q₁) := by rw [hq₁]
        _ = 4 * d₁ * q₁ := by ring
    · calc n * (n + h) = n * (4 * x) := by rw [hnh_eq]
        _ = 4 * (n * x) := by ring
        _ = 4 * (d₂ * q₂) := by rw [hq₂]
        _ = 4 * d₂ * q₂ := by ring
  · rintro ⟨h, a, b, hh, ha, hb, h_add, h4a, h4b⟩
    rw [hasPosSol_iff_two_divisors_nh_add_t₀ hn2]
    have hnn_pos : 1 ≤ n * n := Nat.mul_pos hn_pos hn_pos
    have hnh_eq : n * h + n * n = n * (n + h) := by ring
    exact ⟨n * n, h, a, b, hnn_pos, hh, ha, hb, dvd_refl (n * n), h_add,
      by rwa [hnh_eq], by rwa [hnh_eq]⟩

/-- Universal Bilinear Divisor-Pair Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `h ≥ 1` with `4 ∣ n + h`,
divisors `u₁, u₂ ∣ n`, and divisors `d₁, d₂ ∣ (n + h) / 4` such that
`h ∣ u₁ * d₁ + u₂ * d₂`. -/
theorem hasPosSol_iff_divisors_of_n_and_add_div_four {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ h u₁ u₂ d₁ d₂ : ℕ, 1 ≤ h ∧ 1 ≤ u₁ ∧ 1 ≤ u₂ ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ ∧
      4 ∣ n + h ∧ u₁ ∣ n ∧ u₂ ∣ n ∧ d₁ ∣ (n + h) / 4 ∧ d₂ ∣ (n + h) / 4 ∧
      h ∣ u₁ * d₁ + u₂ * d₂ := by
  have hn_pos : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_two_divisors_mul_add hn2] at hsol
    obtain ⟨h, a, b, hh, ha, hb, h_add, ⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ := hsol
    have h4_dvd : 4 ∣ n + h := by
      have h4_mul : 4 ∣ n * (n + h) := ⟨a * qa, by rw [hqa]; ring⟩
      have hc4 : Nat.Coprime 4 n := by
        rw [Nat.Coprime, Nat.gcd_rec]
        have : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases this with h1 | h3
        · simp [h1]
        · simp [h3]
      exact hc4.dvd_of_dvd_mul_left h4_mul
    set x := (n + h) / 4
    have hx_eq : n + h = 4 * x := by omega
    have hnx_a : 4 * (n * x) = 4 * (a * qa) := by
      calc 4 * (n * x) = n * (4 * x) := by ring
        _ = n * (n + h) := by rw [← hx_eq]
        _ = 4 * a * qa := hqa
        _ = 4 * (a * qa) := by ring
    have hnx_b : 4 * (n * x) = 4 * (b * qb) := by
      calc 4 * (n * x) = n * (4 * x) := by ring
        _ = n * (n + h) := by rw [← hx_eq]
        _ = 4 * b * qb := hqb
        _ = 4 * (b * qb) := by ring
    have ha_nx : n * x = a * qa := by linarith
    have hb_nx : n * x = b * qb := by linarith
    have hg1_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha
    obtain ⟨u₁, d₁, n₁, hu₁_pos, hc₁, hd₁_eq, hn₁_eq⟩ := Nat.exists_coprime' hg1_pos
    have hd₁_pos : 1 ≤ d₁ := by rcases d₁ with _ | d₁ <;> omega
    have hd₁_mul : u₁ * (n₁ * x) = u₁ * (d₁ * qa) := by
      calc u₁ * (n₁ * x) = (n₁ * u₁) * x := by ring
        _ = n * x := by rw [← hn₁_eq]
        _ = a * qa := ha_nx
        _ = (d₁ * u₁) * qa := by rw [← hd₁_eq]
        _ = u₁ * (d₁ * qa) := by ring
    have hd₁_dvd_nx : d₁ ∣ n₁ * x := ⟨qa, Nat.eq_of_mul_eq_mul_left hu₁_pos hd₁_mul⟩
    have hd₁_dvd_x : d₁ ∣ x := hc₁.dvd_of_dvd_mul_left hd₁_dvd_nx
    have hg2_pos : 0 < Nat.gcd b n := Nat.gcd_pos_of_pos_left n hb
    obtain ⟨u₂, d₂, n₂, hu₂_pos, hc₂, hd₂_eq, hn₂_eq⟩ := Nat.exists_coprime' hg2_pos
    have hd₂_pos : 1 ≤ d₂ := by rcases d₂ with _ | d₂ <;> omega
    have hd₂_mul : u₂ * (n₂ * x) = u₂ * (d₂ * qb) := by
      calc u₂ * (n₂ * x) = (n₂ * u₂) * x := by ring
        _ = n * x := by rw [← hn₂_eq]
        _ = b * qb := hb_nx
        _ = (d₂ * u₂) * qb := by rw [← hd₂_eq]
        _ = u₂ * (d₂ * qb) := by ring
    have hd₂_dvd_nx : d₂ ∣ n₂ * x := ⟨qb, Nat.eq_of_mul_eq_mul_left hu₂_pos hd₂_mul⟩
    have hd₂_dvd_x : d₂ ∣ x := hc₂.dvd_of_dvd_mul_left hd₂_dvd_nx
    refine ⟨h, u₁, u₂, d₁, d₂, hh, hu₁_pos, hu₂_pos, hd₁_pos, hd₂_pos, h4_dvd,
      ⟨n₁, by rw [hn₁_eq]; ring⟩, ⟨n₂, by rw [hn₂_eq]; ring⟩, hd₁_dvd_x, hd₂_dvd_x, ?_⟩
    have hab_eq : u₁ * d₁ + u₂ * d₂ = a + b := by
      rw [hd₁_eq, hd₂_eq]; ring
    rwa [hab_eq]
  · rintro ⟨h, u₁, u₂, d₁, d₂, hh, hu₁, hu₂, hd₁, hd₂, h4_dvd,
      ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, h_add⟩
    have hx_eq : n + h = 4 * ((n + h) / 4) := by omega
    rw [hasPosSol_iff_two_divisors_mul_add hn2]
    refine ⟨h, u₁ * d₁, u₂ * d₂, hh, Nat.mul_pos hu₁ hd₁, Nat.mul_pos hu₂ hd₂,
      h_add, ⟨n₁ * q₁, ?_⟩, ⟨n₂ * q₂, ?_⟩⟩
    · calc n * (n + h) = (u₁ * n₁) * (4 * ((n + h) / 4)) := by rw [← hn₁, ← hx_eq]
        _ = (u₁ * n₁) * (4 * (d₁ * q₁)) := by rw [hq₁]
        _ = 4 * (u₁ * d₁) * (n₁ * q₁) := by ring
    · calc n * (n + h) = (u₂ * n₂) * (4 * ((n + h) / 4)) := by rw [← hn₂, ← hx_eq]
        _ = (u₂ * n₂) * (4 * (d₂ * q₂)) := by rw [hq₂]
        _ = 4 * (u₂ * d₂) * (n₂ * q₂) := by ring

/-- Universal Symmetric 3-Divisor Linear Equation for all `n ≥ 1` (even or odd, prime or composite):
If `u, v, w ∣ n` and `4 * a * b * c * k = u * a + v * b + w * c` for `a, b, c, k ≥ 1`,
then `HasPosSol n` holds. -/
theorem hasPosSol_of_three_divisors_linear {n u v w a b c k : ℕ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hu_dvd : u ∣ n) (hv_dvd : v ∣ n) (hw_dvd : w ∣ n)
    (heq : 4 * a * b * c * k = u * a + v * b + w * c) :
    HasPosSol n := by
  obtain ⟨u', hu'⟩ := hu_dvd
  obtain ⟨v', hv'⟩ := hv_dvd
  obtain ⟨w', hw'⟩ := hw_dvd
  have hu'_pos : 1 ≤ u' := by rcases u' with _ | u' <;> omega
  have hv'_pos : 1 ≤ v' := by rcases v' with _ | v' <;> omega
  have hw'_pos : 1 ≤ w' := by rcases w' with _ | w' <;> omega
  set x := u' * b * c * k
  set y := v' * a * c * k
  set z := w' * a * b * k
  have hx_pos : 1 ≤ x := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu'_pos hb) hc) hk
  have hy_pos : 1 ≤ y := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hv'_pos ha) hc) hk
  have hz_pos : 1 ≤ z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hw'_pos ha) hb) hk
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, y, z, hx_pos, hy_pos, hz_pos, ?_⟩
  have h1 : n * (x * y) = w * c * (u' * v' * w' * a * b * c * k * k) := by
    calc n * (x * y) = (w * w') * ((u' * b * c * k) * (v' * a * c * k)) := by rw [← hw']
      _ = w * c * (u' * v' * w' * a * b * c * k * k) := by ring
  have h2 : n * (x * z) = v * b * (u' * v' * w' * a * b * c * k * k) := by
    calc n * (x * z) = (v * v') * ((u' * b * c * k) * (w' * a * b * k)) := by rw [← hv']
      _ = v * b * (u' * v' * w' * a * b * c * k * k) := by ring
  have h3 : n * (y * z) = u * a * (u' * v' * w' * a * b * c * k * k) := by
    calc n * (y * z) = (u * u') * ((v' * a * c * k) * (w' * a * b * k)) := by rw [← hu']
      _ = u * a * (u' * v' * w' * a * b * c * k * k) := by ring
  calc 4 * x * y * z
      = (4 * a * b * c * k) * (u' * v' * w' * a * b * c * k * k) := by ring
    _ = (u * a + v * b + w * c) * (u' * v' * w' * a * b * c * k * k) := by rw [heq]
    _ = n * (y * z) + n * (x * z) + n * (x * y) := by rw [h1, h2, h3]; ring
    _ = n * (x * y + x * z + y * z) := by ring

/-- Universal `4 * c₁ * c₂ * w - (u₁ * c₁ + u₂ * c₂) ∣ n * w` Equivalence for all `n ≥ 1`:
`HasPosSol n` holds if and only if there exist `u₁, u₂ ∣ n` and `c₁, c₂, w ≥ 1` such that
`u₁ * c₁ + u₂ * c₂ < 4 * c₁ * c₂ * w` and `(4 * c₁ * c₂ * w - (u₁ * c₁ + u₂ * c₂)) ∣ n * w`. -/
theorem hasPosSol_iff_four_mul_sub_dvd_nw {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ u₁ u₂ c₁ c₂ w : ℕ, 1 ≤ u₁ ∧ 1 ≤ u₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ w ∧
      u₁ ∣ n ∧ u₂ ∣ n ∧ u₁ * c₁ + u₂ * c₂ < 4 * c₁ * c₂ * w ∧
      (4 * c₁ * c₂ * w - (u₁ * c₁ + u₂ * c₂)) ∣ n * w := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_nx_add hn] at hsol
    obtain ⟨x, a, b, hx, ha, hb, hlt, ⟨qa, hqa⟩, ⟨qb, hqb⟩, ⟨w₀, hw₀⟩⟩ := hsol
    have hw₀_pos : 1 ≤ w₀ := by rcases w₀ with _ | w₀ <;> omega
    have hg1_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha
    obtain ⟨u₁, d₁, n₁, hu₁_pos, hc₁, hd₁_eq, hn₁_eq⟩ := Nat.exists_coprime' hg1_pos
    have hd₁_pos : 1 ≤ d₁ := by rcases d₁ with _ | d₁ <;> omega
    have hd₁_mul : u₁ * (n₁ * x) = u₁ * (d₁ * qa) := by
      calc u₁ * (n₁ * x) = (n₁ * u₁) * x := by ring
        _ = n * x := by rw [← hn₁_eq]
        _ = a * qa := hqa
        _ = (d₁ * u₁) * qa := by rw [← hd₁_eq]
        _ = u₁ * (d₁ * qa) := by ring
    have hd₁_dvd_nx : d₁ ∣ n₁ * x := ⟨qa, Nat.eq_of_mul_eq_mul_left hu₁_pos hd₁_mul⟩
    have hd₁_dvd_x : d₁ ∣ x := hc₁.dvd_of_dvd_mul_left hd₁_dvd_nx
    have hg2_pos : 0 < Nat.gcd b n := Nat.gcd_pos_of_pos_left n hb
    obtain ⟨u₂, d₂, n₂, hu₂_pos, hc₂, hd₂_eq, hn₂_eq⟩ := Nat.exists_coprime' hg2_pos
    have hd₂_pos : 1 ≤ d₂ := by rcases d₂ with _ | d₂ <;> omega
    have hd₂_mul : u₂ * (n₂ * x) = u₂ * (d₂ * qb) := by
      calc u₂ * (n₂ * x) = (n₂ * u₂) * x := by ring
        _ = n * x := by rw [← hn₂_eq]
        _ = b * qb := hqb
        _ = (d₂ * u₂) * qb := by rw [← hd₂_eq]
        _ = u₂ * (d₂ * qb) := by ring
    have hd₂_dvd_nx : d₂ ∣ n₂ * x := ⟨qb, Nat.eq_of_mul_eq_mul_left hu₂_pos hd₂_mul⟩
    have hd₂_dvd_x : d₂ ∣ x := hc₂.dvd_of_dvd_mul_left hd₂_dvd_nx
    have hgd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
    obtain ⟨g, c₁, c₂, hg_pos, hc₁₂, hc₁_eq, hc₂_eq⟩ := Nat.exists_coprime' hgd_pos
    have hc₁_pos : 1 ≤ c₁ := by rcases c₁ with _ | c₁ <;> omega
    have hc₂_pos : 1 ≤ c₂ := by rcases c₂ with _ | c₂ <;> omega
    obtain ⟨q₁, hq₁⟩ := hd₁_dvd_x
    obtain ⟨q₂, hq₂⟩ := hd₂_dvd_x
    have hq₁_pos : 1 ≤ q₁ := by rcases q₁ with _ | q₁ <;> omega
    have hgm_eq : g * (c₂ * q₂) = g * (c₁ * q₁) := by
      calc g * (c₂ * q₂) = (c₂ * g) * q₂ := by ring
        _ = d₂ * q₂ := by rw [← hc₂_eq]
        _ = x := hq₂.symm
        _ = d₁ * q₁ := hq₁
        _ = (c₁ * g) * q₁ := by rw [hc₁_eq]
        _ = g * (c₁ * q₁) := by ring
    have hc₂_dvd_c₁q₁ : c₂ ∣ c₁ * q₁ := ⟨q₂, (Nat.eq_of_mul_eq_mul_left hg_pos hgm_eq).symm⟩
    have hc₂_dvd_q₁ : c₂ ∣ q₁ := hc₁₂.symm.dvd_of_dvd_mul_left hc₂_dvd_c₁q₁
    obtain ⟨k, hk⟩ := hc₂_dvd_q₁
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    have hx_eq : x = g * k * c₁ * c₂ := by
      calc x = d₁ * q₁ := hq₁
        _ = (c₁ * g) * (c₂ * k) := by rw [hc₁_eq, hk]
        _ = g * k * c₁ * c₂ := by ring
    set m := g * k
    set w := k * w₀
    have hm_pos : 1 ≤ m := Nat.mul_pos hg_pos hk_pos
    have hw_pos : 1 ≤ w := Nat.mul_pos hk_pos hw₀_pos
    have hab_eq : a + b = g * (u₁ * c₁ + u₂ * c₂) := by
      rw [hd₁_eq, hd₂_eq, hc₁_eq, hc₂_eq]; ring
    have h4x_eq : 4 * x = 4 * m * c₁ * c₂ := by rw [hx_eq]; ring
    have hmw_eq : m * (u₁ * c₁ + u₂ * c₂) = (4 * m * c₁ * c₂ - n) * w := by
      calc m * (u₁ * c₁ + u₂ * c₂) = k * (g * (u₁ * c₁ + u₂ * c₂)) := by ring
        _ = k * (a + b) := by rw [← hab_eq]
        _ = k * ((4 * x - n) * w₀) := by rw [hw₀]
        _ = (4 * x - n) * (k * w₀) := by ring
        _ = (4 * m * c₁ * c₂ - n) * w := by rw [h4x_eq]
    have h4mc_eq : 4 * m * c₁ * c₂ = n + (4 * x - n) := by omega
    have hmul_id : m * (u₁ * c₁ + u₂ * c₂) + n * w = m * (4 * c₁ * c₂ * w) := by
      calc m * (u₁ * c₁ + u₂ * c₂) + n * w
          = (4 * m * c₁ * c₂ - n) * w + n * w := by rw [hmw_eq]
        _ = (4 * m * c₁ * c₂ - n + n) * w := by ring
        _ = (4 * m * c₁ * c₂) * w := by rw [Nat.sub_add_cancel (by omega)]
        _ = m * (4 * c₁ * c₂ * w) := by ring
    have hnw_pos : 1 ≤ n * w := Nat.mul_pos hn hw_pos
    have hlt_w : u₁ * c₁ + u₂ * c₂ < 4 * c₁ * c₂ * w := by
      have : m * (u₁ * c₁ + u₂ * c₂) < m * (4 * c₁ * c₂ * w) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hsub_dvd : (4 * c₁ * c₂ * w - (u₁ * c₁ + u₂ * c₂)) * m = n * w := by
      have h1 : m * (4 * c₁ * c₂ * w - (u₁ * c₁ + u₂ * c₂)) + m * (u₁ * c₁ + u₂ * c₂) =
          m * (4 * c₁ * c₂ * w) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      linarith
    exact ⟨u₁, u₂, c₁, c₂, w, hu₁_pos, hu₂_pos, hc₁_pos, hc₂_pos, hw_pos,
      ⟨n₁, by rw [hn₁_eq]; ring⟩, ⟨n₂, by rw [hn₂_eq]; ring⟩, hlt_w, ⟨m, hsub_dvd.symm⟩⟩
  · rintro ⟨u₁, u₂, c₁, c₂, w, hu₁, hu₂, hc₁, hc₂, hw, hu₁_dvd, hu₂_dvd, hlt, ⟨m, hm⟩⟩
    set q := 4 * c₁ * c₂ * w - (u₁ * c₁ + u₂ * c₂)
    have hq_pos : 1 ≤ q := by omega
    have hq_eq : q + u₁ * c₁ + u₂ * c₂ = 4 * c₁ * c₂ * w := by omega
    have hg_pos : 0 < Nat.gcd n q := Nat.gcd_pos_of_pos_left q hn
    obtain ⟨u, n₀, a, hu_pos, hc_na, hn₀_eq, ha_eq⟩ := Nat.exists_coprime' hg_pos
    have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
    have ha_mul : u * (n₀ * w) = u * (a * m) := by
      calc u * (n₀ * w) = (n₀ * u) * w := by ring
        _ = n * w := by rw [← hn₀_eq]
        _ = q * m := hm
        _ = (a * u) * m := by rw [← ha_eq]
        _ = u * (a * m) := by ring
    have ha_dvd_n₀w : a ∣ n₀ * w := ⟨m, Nat.eq_of_mul_eq_mul_left hu_pos ha_mul⟩
    have ha_dvd_w : a ∣ w := hc_na.symm.dvd_of_dvd_mul_left ha_dvd_n₀w
    obtain ⟨k, hk⟩ := ha_dvd_w
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    have hlin : 4 * a * c₁ * c₂ * k = u * a + u₁ * c₁ + u₂ * c₂ := by
      calc 4 * a * c₁ * c₂ * k = 4 * c₁ * c₂ * (a * k) := by ring
        _ = 4 * c₁ * c₂ * w := by rw [← hk]
        _ = q + u₁ * c₁ + u₂ * c₂ := hq_eq.symm
        _ = a * u + u₁ * c₁ + u₂ * c₂ := by rw [ha_eq]
        _ = u * a + u₁ * c₁ + u₂ * c₂ := by ring
    exact hasPosSol_of_three_divisors_linear hn ha_pos hc₁ hc₂ hk_pos
      ⟨n₀, by rw [hn₀_eq]; ring⟩ hu₁_dvd hu₂_dvd hlin

/-- Universal Symmetric 3-Divisor Classification (`4 * a * b * c * k = u * a + v * b + w * c`)
for all `n ≥ 1` (even or odd, prime or composite):
`HasPosSol n` holds if and only if there exist divisors `u, v, w ∣ n` and `a, b, c, k ≥ 1`
such that `4 * a * b * c * k = u * a + v * b + w * c`. -/
theorem hasPosSol_iff_three_divisors_linear {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ u v w a b c k : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧ 4 * a * b * c * k = u * a + v * b + w * c := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_four_mul_sub_dvd_nw hn] at hsol
    obtain ⟨u₁, u₂, c₁, c₂, w, hu₁, hu₂, hc₁, hc₂, hw, hu₁_dvd, hu₂_dvd, hlt, ⟨m, hm⟩⟩ := hsol
    set q := 4 * c₁ * c₂ * w - (u₁ * c₁ + u₂ * c₂)
    have hq_pos : 1 ≤ q := by omega
    have hq_eq : q + u₁ * c₁ + u₂ * c₂ = 4 * c₁ * c₂ * w := by omega
    have hg_pos : 0 < Nat.gcd n q := Nat.gcd_pos_of_pos_left q hn
    obtain ⟨u, n₀, a, hu_pos, hc_na, hn₀_eq, ha_eq⟩ := Nat.exists_coprime' hg_pos
    have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
    have ha_mul : u * (n₀ * w) = u * (a * m) := by
      calc u * (n₀ * w) = (n₀ * u) * w := by ring
        _ = n * w := by rw [← hn₀_eq]
        _ = q * m := hm
        _ = (a * u) * m := by rw [← ha_eq]
        _ = u * (a * m) := by ring
    have ha_dvd_n₀w : a ∣ n₀ * w := ⟨m, Nat.eq_of_mul_eq_mul_left hu_pos ha_mul⟩
    have ha_dvd_w : a ∣ w := hc_na.symm.dvd_of_dvd_mul_left ha_dvd_n₀w
    obtain ⟨k, hk⟩ := ha_dvd_w
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    refine ⟨u, u₁, u₂, a, c₁, c₂, k, hu_pos, hu₁, hu₂, ha_pos, hc₁, hc₂, hk_pos,
      ⟨n₀, by rw [hn₀_eq]; ring⟩, hu₁_dvd, hu₂_dvd, ?_⟩
    calc 4 * a * c₁ * c₂ * k = 4 * c₁ * c₂ * (a * k) := by ring
      _ = 4 * c₁ * c₂ * w := by rw [← hk]
      _ = q + u₁ * c₁ + u₂ * c₂ := hq_eq.symm
      _ = a * u + u₁ * c₁ + u₂ * c₂ := by rw [ha_eq]
      _ = u * a + u₁ * c₁ + u₂ * c₂ := by ring
  · rintro ⟨u, v, w, a, b, c, k, _hu, _hv, _hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩
    exact hasPosSol_of_three_divisors_linear hn ha hb hc hk hu_dvd hv_dvd hw_dvd heq

/-- Universal 3-Divisor Divisibility Equivalence (`q ∣ v * b + w * c ∧ 4 * b * c ∣ u + q`)
for all `n ≥ 1` (even or odd, prime or composite). -/
theorem hasPosSol_iff_three_divisors_dvd {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ u v w b c q : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ q ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧ q ∣ v * b + w * c ∧ 4 * b * c ∣ u + q := by
  rw [hasPosSol_iff_three_divisors_linear hn]
  constructor
  · rintro ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩
    have hvb_pos : 1 ≤ v * b := Nat.mul_pos hv hb
    have ha_dvd : a ∣ v * b + w * c := by
      refine ⟨4 * b * c * k - u, ?_⟩
      have hle : u * a < 4 * a * b * c * k := by omega
      have hu_lt : u < 4 * b * c * k := by
        have : u * a < (4 * b * c * k) * a := by linarith
        exact Nat.lt_of_mul_lt_mul_right this
      calc v * b + w * c = 4 * a * b * c * k - u * a := by omega
        _ = a * (4 * b * c * k) - a * u := by ring_nf
        _ = a * (4 * b * c * k - u) := (Nat.mul_sub_left_distrib a (4 * b * c * k) u).symm
    obtain ⟨q, hq⟩ := ha_dvd
    have hq_pos : 1 ≤ q := by rcases q with _ | q <;> omega
    have h4bck : a * (4 * b * c * k) = a * (u + q) := by
      calc a * (4 * b * c * k) = 4 * a * b * c * k := by ring
        _ = u * a + (v * b + w * c) := by linarith
        _ = u * a + a * q := by rw [hq]
        _ = a * (u + q) := by ring
    have huq_eq : u + q = 4 * b * c * k :=
      (Nat.eq_of_mul_eq_mul_left ha h4bck).symm
    exact ⟨u, v, w, b, c, q, hu, hv, hw, hb, hc, hq_pos, hu_dvd, hv_dvd, hw_dvd,
      ⟨a, by rw [hq]; ring⟩, ⟨k, huq_eq⟩⟩
  · rintro ⟨u, v, w, b, c, q, hu, hv, hw, hb, hc, hq, hu_dvd, hv_dvd, hw_dvd,
      ⟨a, ha_eq⟩, ⟨k, hk_eq⟩⟩
    have hvb_pos : 1 ≤ v * b := Nat.mul_pos hv hb
    have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    refine ⟨u, v, w, a, b, c, k, hu, hv, hw, ha_pos, hb, hc, hk_pos, hu_dvd, hv_dvd, hw_dvd, ?_⟩
    calc 4 * a * b * c * k = a * (4 * b * c * k) := by ring
      _ = a * (u + q) := by rw [← hk_eq]
      _ = u * a + q * a := by ring
      _ = u * a + (v * b + w * c) := by rw [← ha_eq]
      _ = u * a + v * b + w * c := by ring

/-- Universal 3-Divisor Bilinear Rectangle Equivalence
(`f₁ * f₂ = 4 * u * a^2 * k + v * w ∧ 4 * a * k ∣ f₁ + w ∧ 4 * a * k ∣ f₂ + v`)
for all `n ≥ 1` (even or odd, prime or composite). -/
theorem hasPosSol_iff_three_divisors_rect {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ u v w a k f₁ f₂ : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ f₁ ∧ 1 ≤ f₂ ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧
      f₁ * f₂ = 4 * u * a * a * k + v * w ∧ 4 * a * k ∣ f₁ + w ∧ 4 * a * k ∣ f₂ + v := by
  rw [hasPosSol_iff_three_divisors_linear hn]
  constructor
  · rintro ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩
    have hua_pos : 1 ≤ u * a := Nat.mul_pos hu ha
    have hw_lt : w < 4 * a * b * k := by
      have h1 : (4 * a * b * k) * c = 4 * a * b * c * k := by ring
      have h2 : w * c < (4 * a * b * k) * c := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have hv_lt : v < 4 * a * c * k := by
      have h1 : (4 * a * c * k) * b = 4 * a * b * c * k := by ring
      have h2 : v * b < (4 * a * c * k) * b := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    set f₁ := 4 * a * b * k - w
    set f₂ := 4 * a * c * k - v
    have hf₁_pos : 1 ≤ f₁ := by omega
    have hf₂_pos : 1 ≤ f₂ := by omega
    have hf₁_eq : f₁ + w = 4 * a * k * b := by
      have : 4 * a * b * k = 4 * a * k * b := by ring
      omega
    have hf₂_eq : f₂ + v = 4 * a * k * c := by
      have : 4 * a * c * k = 4 * a * k * c := by ring
      omega
    have hrect : f₁ * f₂ = 4 * u * a * a * k + v * w := by
      have hid1 : (f₁ + w) * (f₂ + v) + v * w = f₁ * f₂ + v * (f₁ + w) + w * (f₂ + v) := by ring
      have hid2 : (f₁ + w) * (f₂ + v) = 4 * u * a * a * k + v * (f₁ + w) + w * (f₂ + v) := by
        calc (f₁ + w) * (f₂ + v) = (4 * a * k * b) * (4 * a * k * c) := by rw [hf₁_eq, hf₂_eq]
          _ = 4 * a * k * (4 * a * b * c * k) := by ring
          _ = 4 * a * k * (u * a + v * b + w * c) := by rw [heq]
          _ = 4 * u * a * a * k + v * (4 * a * k * b) + w * (4 * a * k * c) := by ring
          _ = 4 * u * a * a * k + v * (f₁ + w) + w * (f₂ + v) := by rw [← hf₁_eq, ← hf₂_eq]
      linarith
    exact ⟨u, v, w, a, k, f₁, f₂, hu, hv, hw, ha, hk, hf₁_pos, hf₂_pos,
      hu_dvd, hv_dvd, hw_dvd, hrect, ⟨b, hf₁_eq⟩, ⟨c, hf₂_eq⟩⟩
  · rintro ⟨u, v, w, a, k, f₁, f₂, hu, hv, hw, ha, hk, hf₁, hf₂,
      hu_dvd, hv_dvd, hw_dvd, hrect, ⟨b, hb_eq⟩, ⟨c, hc_eq⟩⟩
    have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have h4ak_pos : 0 < 4 * a * k := by positivity
    have hmul : (4 * a * k) * (4 * a * b * c * k) = (4 * a * k) * (u * a + v * b + w * c) := by
      have hid1 : (f₁ + w) * (f₂ + v) + v * w = f₁ * f₂ + v * (f₁ + w) + w * (f₂ + v) := by ring
      have hid2 : (f₁ + w) * (f₂ + v) = 4 * u * a * a * k + v * (f₁ + w) + w * (f₂ + v) := by
        linarith
      calc (4 * a * k) * (4 * a * b * c * k) = (4 * a * k * b) * (4 * a * k * c) := by ring
        _ = (f₁ + w) * (f₂ + v) := by rw [← hb_eq, ← hc_eq]
        _ = 4 * u * a * a * k + v * (f₁ + w) + w * (f₂ + v) := hid2
        _ = 4 * u * a * a * k + v * (4 * a * k * b) + w * (4 * a * k * c) := by rw [hb_eq, hc_eq]
        _ = (4 * a * k) * (u * a + v * b + w * c) := by ring
    exact ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb_pos, hc_pos, hk, hu_dvd, hv_dvd, hw_dvd,
      Nat.eq_of_mul_eq_mul_left h4ak_pos hmul⟩

/-- Universal 2-Variable Divisibility Equivalence for all `n ≥ 1` (even or odd, prime or composite):
`HasPosSol n` holds if and only if there exist `y, z ≥ 1` such that
`n * (y + z) < 4 * y * z` and `(4 * y * z - n * (y + z)) ∣ n * y * z`. -/
theorem hasPosSol_iff_four_mul_sub_dvd_prod {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ y z : ℕ, 1 ≤ y ∧ 1 ≤ z ∧
      n * (y + z) < 4 * y * z ∧ (4 * y * z - n * (y + z)) ∣ n * y * z := by
  rw [hasPosSol_iff_poly n hn]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hpoly⟩
    have hnyz_pos : 1 ≤ n * y * z := Nat.mul_pos (Nat.mul_pos hn hy) hz
    have h1 : n * (y + z) * x + n * y * z = 4 * y * z * x := by
      calc n * (y + z) * x + n * y * z = n * (x * y + x * z + y * z) := by ring
        _ = 4 * x * y * z := hpoly.symm
        _ = 4 * y * z * x := by ring
    have hlt : n * (y + z) < 4 * y * z := by
      have : n * (y + z) * x < (4 * y * z) * x := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hdvd : (4 * y * z - n * (y + z)) * x = n * y * z := by
      have h2 : (4 * y * z - n * (y + z)) * x + n * (y + z) * x = 4 * y * z * x := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    exact ⟨y, z, hy, hz, hlt, ⟨x, hdvd.symm⟩⟩
  · rintro ⟨y, z, hy, hz, hlt, ⟨x, hx_eq⟩⟩
    have hnyz_pos : 1 ≤ n * y * z := Nat.mul_pos (Nat.mul_pos hn hy) hz
    have hx_pos : 1 ≤ x := by rcases x with _ | x <;> omega
    refine ⟨x, y, z, hx_pos, hy, hz, ?_⟩
    have h2 : (4 * y * z - n * (y + z)) * x + n * (y + z) * x = 4 * y * z * x := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : n * (x * y + x * z + y * z) = n * y * z + n * (y + z) * x := by ring
    have h4 : 4 * x * y * z = 4 * y * z * x := by ring
    omega

/-- Universal `(4 * g * c₁ * c₂ - n * (c₁ + c₂)) * Q = n^2 * (c₁ + c₂)` Equivalence
for all `n ≥ 1` (even or odd, prime or composite). -/
theorem hasPosSol_iff_sum_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ g c₁ c₂ Q : ℕ, 1 ≤ g ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ Q ∧
      4 ∣ n + Q ∧ n * (c₁ + c₂) < 4 * g * c₁ * c₂ ∧
      (4 * g * c₁ * c₂ - n * (c₁ + c₂)) * Q = n * n * (c₁ + c₂) := by
  rw [hasPosSol_iff_poly n hn]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hpoly⟩
    have hnyz_pos : 1 ≤ n * y * z := Nat.mul_pos (Nat.mul_pos hn hy) hz
    have hxy_pos : 1 ≤ n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
    have h1 : n * (y + z) * x + n * y * z = 4 * y * z * x := by
      calc n * (y + z) * x + n * y * z = n * (x * y + x * z + y * z) := by ring
        _ = 4 * x * y * z := hpoly.symm
        _ = 4 * y * z * x := by ring
    have hlt_yz : n * (y + z) < 4 * 1 * y * z := by
      have h2 : n * (y + z) * x < (4 * y * z) * x := by omega
      have h3 : n * (y + z) < 4 * y * z := Nat.lt_of_mul_lt_mul_right h2
      omega
    have hlt_x : n < 4 * x := by
      have h2 : n * (y * z) < (4 * x) * (y * z) := by
        have : n * (x * y + x * z + y * z) = n * x * y + n * x * z + n * (y * z) := by ring
        have : (4 * x) * (y * z) = 4 * x * y * z := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h2
    set Q := 4 * x - n
    have hQ_pos : 1 ≤ Q := by omega
    have hQ_eq : n + Q = 4 * x := by omega
    set W := 4 * 1 * y * z - n * (y + z)
    have hW_eq : W + n * (y + z) = 4 * y * z := by
      have : 4 * 1 * y * z = 4 * y * z := by ring
      omega
    have hWQ : W * Q = n * n * (y + z) := by
      have hid1 : (W + n * (y + z)) * (n + Q) =
          W * Q + n * (W + n * (y + z)) + n * (y + z) * Q := by ring
      have hid2 : (W + n * (y + z)) * (n + Q) =
          n * n * (y + z) + n * (W + n * (y + z)) + n * (y + z) * Q := by
        calc (W + n * (y + z)) * (n + Q) = (4 * y * z) * (4 * x) := by rw [hW_eq, hQ_eq]
          _ = 4 * (4 * x * y * z) := by ring
          _ = 4 * (n * (x * y + x * z + y * z)) := by rw [hpoly]
          _ = n * (4 * y * z) + n * (y + z) * (4 * x) := by ring
          _ = n * (W + n * (y + z)) + n * (y + z) * (n + Q) := by rw [← hW_eq, ← hQ_eq]
          _ = n * n * (y + z) + n * (W + n * (y + z)) + n * (y + z) * Q := by ring
      linarith
    exact ⟨1, y, z, Q, le_rfl, hy, hz, hQ_pos, ⟨x, hQ_eq⟩, hlt_yz, hWQ⟩
  · rintro ⟨g, c₁, c₂, Q, hg, hc₁, hc₂, hQ, ⟨x, hx_eq⟩, hlt, hWQ⟩
    have hx_pos : 1 ≤ x := by omega
    set y := g * c₁
    set z := g * c₂
    have hy_pos : 1 ≤ y := Nat.mul_pos hg hc₁
    have hz_pos : 1 ≤ z := Nat.mul_pos hg hc₂
    set W := 4 * g * c₁ * c₂ - n * (c₁ + c₂)
    have hW_eq : W + n * (c₁ + c₂) = 4 * g * c₁ * c₂ := by omega
    have hid1 : (W + n * (c₁ + c₂)) * (n + Q) =
        W * Q + n * (W + n * (c₁ + c₂)) + n * (c₁ + c₂) * Q := by ring
    have hid2 : (4 * g * c₁ * c₂) * (4 * x) =
        n * (4 * g * c₁ * c₂) + n * (c₁ + c₂) * (4 * x) := by
      calc (4 * g * c₁ * c₂) * (4 * x) = (W + n * (c₁ + c₂)) * (n + Q) := by rw [← hW_eq, ← hx_eq]
        _ = W * Q + n * (W + n * (c₁ + c₂)) + n * (c₁ + c₂) * Q := hid1
        _ = n * n * (c₁ + c₂) + n * (4 * g * c₁ * c₂) + n * (c₁ + c₂) * Q := by rw [hWQ, hW_eq]
        _ = n * (4 * g * c₁ * c₂) + n * (c₁ + c₂) * (n + Q) := by ring
        _ = n * (4 * g * c₁ * c₂) + n * (c₁ + c₂) * (4 * x) := by rw [hx_eq]
    have hpoly4 : 4 * (4 * x * y * z) = 4 * (n * (x * y + x * z + y * z)) := by
      calc 4 * (4 * x * y * z) = g * ((4 * g * c₁ * c₂) * (4 * x)) := by ring
        _ = g * (n * (4 * g * c₁ * c₂) + n * (c₁ + c₂) * (4 * x)) := by rw [hid2]
        _ = 4 * (n * (x * y + x * z + y * z)) := by ring
    exact ⟨x, y, z, hx_pos, hy_pos, hz_pos, by linarith⟩

/-- Universal `W * Q = n^2 * (c₁ + c₂) ∧ 4 * c₁ * c₂ ∣ W + n * (c₁ + c₂)` Equivalence
for all `n ≥ 1` (even or odd, prime or composite). -/
theorem hasPosSol_iff_dvd_nsq_sum {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ c₁ c₂ W Q : ℕ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ W ∧ 1 ≤ Q ∧
      4 ∣ n + Q ∧ W * Q = n * n * (c₁ + c₂) ∧ 4 * c₁ * c₂ ∣ W + n * (c₁ + c₂) := by
  rw [hasPosSol_iff_sum_mul_eq hn]
  constructor
  · rintro ⟨g, c₁, c₂, Q, hg, hc₁, hc₂, hQ, h4_dvd, hlt, hWQ⟩
    set W := 4 * g * c₁ * c₂ - n * (c₁ + c₂)
    have hW_pos : 1 ≤ W := by omega
    have hW_eq : W + n * (c₁ + c₂) = 4 * c₁ * c₂ * g := by
      have : 4 * g * c₁ * c₂ = 4 * c₁ * c₂ * g := by ring
      omega
    exact ⟨c₁, c₂, W, Q, hc₁, hc₂, hW_pos, hQ, h4_dvd, hWQ, ⟨g, hW_eq⟩⟩
  · rintro ⟨c₁, c₂, W, Q, hc₁, hc₂, hW, hQ, h4_dvd, hWQ, ⟨g, hg_eq⟩⟩
    have hg_pos : 1 ≤ g := by rcases g with _ | g <;> omega
    have h1 : 4 * g * c₁ * c₂ = 4 * c₁ * c₂ * g := by ring
    have hlt : n * (c₁ + c₂) < 4 * g * c₁ * c₂ := by omega
    have hsub : 4 * g * c₁ * c₂ - n * (c₁ + c₂) = W := by omega
    refine ⟨g, c₁, c₂, Q, hg_pos, hc₁, hc₂, hQ, h4_dvd, hlt, ?_⟩
    rwa [hsub]

/-- Universal Subtraction-Free 3-Variable Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `s, Q ≥ 1` and `Δ ≥ 0` such that
`4 ∣ n + Q` and `s * s * Q = n * s * (n + Q) + Δ * Δ * Q`.
Remarkably, no inequality `Δ < s`, no parity condition `(s + Δ) % 2 = 0`, and no
auxiliary divisor of `n^2` is needed! -/
theorem hasPosSol_iff_sq_mul_eq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ s Q Δ : ℕ, 1 ≤ s ∧ 1 ≤ Q ∧
      4 ∣ n + Q ∧ s * s * Q = n * s * (n + Q) + Δ * Δ * Q := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := hsol
    have hxy_pos : 1 ≤ n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
    have hlt_x : n < 4 * x := by
      have h2 : n * (y * z) < (4 * x) * (y * z) := by
        have : n * (x * y + x * z + y * z) = n * x * y + n * x * z + n * (y * z) := by ring
        have : (4 * x) * (y * z) = 4 * x * y * z := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h2
    set Q := 4 * x - n
    have hQ_pos : 1 ≤ Q := by omega
    have hQ_eq : n + Q = 4 * x := by omega
    have hyz_symm : ∃ y' z' : ℕ, 1 ≤ y' ∧ 1 ≤ z' ∧ z' ≤ y' ∧
        y' + z' = y + z ∧ y' * z' = y * z := by
      rcases le_total z y with hzy | hyz
      · exact ⟨y, z, hy, hz, hzy, rfl, rfl⟩
      · exact ⟨z, y, hz, hy, hyz, by ring, by ring⟩
    obtain ⟨y', z', hy', hz', hzy', hsum_eq, hprod_eq⟩ := hyz_symm
    set s := y + z
    set Δ := y' - z'
    have hs_pos : 1 ≤ s := by omega
    have hsq_id : s * s = 4 * (y * z) + Δ * Δ := by
      have h1 : y' = z' + Δ := by omega
      have h2 : s = 2 * z' + Δ := by omega
      rw [← hprod_eq, h1, h2]; ring
    have h4yzQ : 4 * (y * z) * Q = n * s * (n + Q) := by
      have h3 : 4 * (y * z) * (n + Q) = n * (4 * (y * z)) + n * s * (n + Q) := by
        calc 4 * (y * z) * (n + Q) = 4 * (y * z) * (4 * x) := by rw [hQ_eq]
          _ = 4 * (4 * x * y * z) := by ring
          _ = 4 * (n * (x * y + x * z + y * z)) := by rw [hpoly]
          _ = n * (4 * (y * z)) + n * s * (4 * x) := by ring
          _ = n * (4 * (y * z)) + n * s * (n + Q) := by rw [← hQ_eq]
      have h4 : 4 * (y * z) * (n + Q) = n * (4 * (y * z)) + 4 * (y * z) * Q := by ring
      linarith
    refine ⟨s, Q, Δ, hs_pos, hQ_pos, ⟨x, hQ_eq⟩, ?_⟩
    calc s * s * Q = (4 * (y * z) + Δ * Δ) * Q := by rw [hsq_id]
      _ = 4 * (y * z) * Q + Δ * Δ * Q := by ring
      _ = n * s * (n + Q) + Δ * Δ * Q := by rw [h4yzQ]
  · rintro ⟨s, Q, Δ, hs, hQ, ⟨x, hx_eq⟩, hsqQ⟩
    have hx_pos : 1 ≤ x := by omega
    have hnsx_pos : 1 ≤ n * s * (n + Q) :=
      Nat.mul_pos (Nat.mul_pos hn hs) (by omega)
    have hsq_lt : Δ * Δ < s * s := by
      have : (Δ * Δ) * Q < (s * s) * Q := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hΔ_lt : Δ < s := Nat.mul_self_lt_mul_self_iff.mp hsq_lt
    have hQ_odd : Q % 2 = 1 := by omega
    have hpar : (s + Δ) % 2 = 0 := by
      have h1 : (s * s * Q) % 2 = (n * s * (4 * x) + Δ * Δ * Q) % 2 := by
        rw [← hx_eq, hsqQ]
      have h2 : n * s * (4 * x) = 2 * (2 * n * s * x) := by ring
      have h3 : s % 2 = 0 ∨ s % 2 = 1 := by omega
      have h4 : Δ % 2 = 0 ∨ Δ % 2 = 1 := by omega
      rcases h3 with hs0 | hs1 <;> rcases h4 with hΔ0 | hΔ1
      · omega
      · have hs2 : (s * s * Q) % 2 = 0 := by
          obtain ⟨k, hk⟩ : 2 ∣ s := by omega
          have : s * s * Q = 2 * (2 * k * k * Q) := by rw [hk]; ring
          omega
        have hΔ2 : (2 * (2 * n * s * x) + Δ * Δ * Q) % 2 = 1 := by
          obtain ⟨m, hm⟩ : 2 ∣ Δ - 1 := by omega
          have hΔ_eq : Δ = 2 * m + 1 := by omega
          obtain ⟨q, hq⟩ : 2 ∣ Q - 1 := by omega
          have hQ_eq2 : Q = 2 * q + 1 := by omega
          have : 2 * (2 * n * s * x) + Δ * Δ * Q =
              2 * (2 * n * s * x + (2 * m * m + 2 * m) * (2 * q + 1) + q) + 1 := by
            rw [hΔ_eq, hQ_eq2]; ring
          omega
        omega
      · have hs2 : (s * s * Q) % 2 = 1 := by
          obtain ⟨k, hk⟩ : 2 ∣ s - 1 := by omega
          have hs_eq : s = 2 * k + 1 := by omega
          obtain ⟨q, hq⟩ : 2 ∣ Q - 1 := by omega
          have hQ_eq2 : Q = 2 * q + 1 := by omega
          have : s * s * Q = 2 * ((2 * k * k + 2 * k) * (2 * q + 1) + q) + 1 := by
            rw [hs_eq, hQ_eq2]; ring
          omega
        have hΔ2 : (2 * (2 * n * s * x) + Δ * Δ * Q) % 2 = 0 := by
          obtain ⟨m, hm⟩ : 2 ∣ Δ := by omega
          have : 2 * (2 * n * s * x) + Δ * Δ * Q = 2 * (2 * n * s * x + 2 * m * m * Q) := by
            rw [hm]; ring
          omega
        omega
      · omega
    set c₁ := (s + Δ) / 2
    set c₂ := (s - Δ) / 2
    have hc₁_pos : 1 ≤ c₁ := by omega
    have hc₂_pos : 1 ≤ c₂ := by omega
    have hsum : c₁ + c₂ = s := by omega
    have h2c₁ : 2 * c₁ = s + Δ := by omega
    have h2c₂ : 2 * c₂ + Δ = s := by omega
    have h4c : 4 * 1 * c₁ * c₂ + Δ * Δ = s * s := by
      calc 4 * 1 * c₁ * c₂ + Δ * Δ = (2 * c₁) * (2 * c₂) + Δ * Δ := by ring
        _ = (s + Δ) * (2 * c₂) + Δ * Δ := by rw [h2c₁]
        _ = (2 * c₂ + Δ + Δ) * (2 * c₂) + Δ * Δ := by rw [← h2c₂]
        _ = (2 * c₂ + Δ) * (2 * c₂ + Δ) := by ring
        _ = s * s := by rw [h2c₂]
    have h4cQ : (4 * 1 * c₁ * c₂) * Q = n * s * (n + Q) := by
      have : (4 * 1 * c₁ * c₂ + Δ * Δ) * Q = n * s * (n + Q) + Δ * Δ * Q := by
        rw [h4c, hsqQ]
      linarith
    have hlt_s : n * s < 4 * 1 * c₁ * c₂ := by
      have h1 : (n * s) * Q < (4 * 1 * c₁ * c₂) * Q := by
        have : n * s * (n + Q) = n * n * s + (n * s) * Q := by ring
        have : 1 ≤ n * n * s := Nat.mul_pos (Nat.mul_pos hn hn) hs
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlt_c : n * (c₁ + c₂) < 4 * 1 * c₁ * c₂ := by rwa [hsum]
    have hWQ : (4 * 1 * c₁ * c₂ - n * (c₁ + c₂)) * Q = n * n * (c₁ + c₂) := by
      rw [hsum]
      have h1 : (4 * 1 * c₁ * c₂ - n * s) * Q + (n * s) * Q = (4 * 1 * c₁ * c₂) * Q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : n * s * (n + Q) = n * n * s + (n * s) * Q := by ring
      linarith
    rw [hasPosSol_iff_sum_mul_eq hn]
    exact ⟨1, c₁, c₂, Q, le_rfl, hc₁_pos, hc₂_pos, hQ, ⟨x, hx_eq⟩, hlt_c, hWQ⟩

/-- Helper lemma: in any solution `4 * x * y * z = n * (x * y + x * z + y * z)` with `n` odd,
permuting `(x, y, z)` yields a pair `(y', z')` whose reduced coprime parts `(c₁, c₂)` have odd sum. -/
theorem exists_odd_sum_pair_of_poly {n x y z : ℕ} (hn2 : n % 2 = 1)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hpoly : 4 * x * y * z = n * (x * y + x * z + y * z)) :
    ∃ x' g c₁ c₂ : ℕ, 1 ≤ x' ∧ 1 ≤ g ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      Nat.Coprime c₁ c₂ ∧ (c₁ + c₂) % 2 = 1 ∧
      4 * x' * (g * c₁) * (g * c₂) =
        n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂)) := by
  have hg₁_pos : 0 < Nat.gcd y z := Nat.gcd_pos_of_pos_left z hy
  obtain ⟨g₁, c₁, c₂, hg₁, hc₁₂, hy_eq, hz₁_eq⟩ := Nat.exists_coprime' hg₁_pos
  have hc₁_pos : 1 ≤ c₁ := by rcases c₁ with _ | c₁ <;> omega
  have hc₂_pos : 1 ≤ c₂ := by rcases c₂ with _ | c₂ <;> omega
  by_cases hpar₁ : (c₁ + c₂) % 2 = 1
  · refine ⟨x, g₁, c₁, c₂, hx, hg₁, hc₁_pos, hc₂_pos, hc₁₂, hpar₁, ?_⟩
    have h1 : g₁ * c₁ = y := by rw [hy_eq]; ring
    have h2 : g₁ * c₂ = z := by rw [hz₁_eq]; ring
    rw [h1, h2]
    exact hpoly
  · have hg₂_pos : 0 < Nat.gcd x z := Nat.gcd_pos_of_pos_left z hx
    obtain ⟨g₂, d₁, d₂, hg₂, hd₁₂, hx_eq, hz₂_eq⟩ := Nat.exists_coprime' hg₂_pos
    have hd₁_pos : 1 ≤ d₁ := by rcases d₁ with _ | d₁ <;> omega
    have hd₂_pos : 1 ≤ d₂ := by rcases d₂ with _ | d₂ <;> omega
    have hc_not_even : ¬ (c₁ % 2 = 0 ∧ c₂ % 2 = 0) := by
      rintro ⟨h1, h2⟩
      have hdvd1 : 2 ∣ c₁ := by omega
      have hdvd2 : 2 ∣ c₂ := by omega
      have hdvd_gcd : 2 ∣ Nat.gcd c₁ c₂ := Nat.dvd_gcd hdvd1 hdvd2
      rw [hc₁₂.gcd_eq_one] at hdvd_gcd
      omega
    have hd_not_even : ¬ (d₁ % 2 = 0 ∧ d₂ % 2 = 0) := by
      rintro ⟨h1, h2⟩
      have hdvd1 : 2 ∣ d₁ := by omega
      have hdvd2 : 2 ∣ d₂ := by omega
      have hdvd_gcd : 2 ∣ Nat.gcd d₁ d₂ := Nat.dvd_gcd hdvd1 hdvd2
      rw [hd₁₂.gcd_eq_one] at hdvd_gcd
      omega
    have hc₁_odd : c₁ % 2 = 1 := by omega
    have hc₂_odd : c₂ % 2 = 1 := by omega
    have hyc₂ : y * c₂ = c₁ * z := by rw [hy_eq, hz₁_eq]; ring
    have hxd₂ : x * d₂ = d₁ * z := by rw [hx_eq, hz₂_eq]; ring
    have hzz_pos : 0 < z * z := Nat.mul_pos hz hz
    have hzz_eq : (z * z) * (4 * d₁ * c₁ * z) =
        (z * z) * (n * (d₁ * c₁ + d₁ * c₂ + c₁ * d₂)) := by
      calc (z * z) * (4 * d₁ * c₁ * z)
          = 4 * (d₁ * z) * (c₁ * z) * z := by ring
        _ = 4 * (x * d₂) * (y * c₂) * z := by rw [← hxd₂, ← hyc₂]
        _ = c₂ * d₂ * (4 * x * y * z) := by ring
        _ = c₂ * d₂ * (n * (x * y + x * z + y * z)) := by rw [hpoly]
        _ = n * ((x * d₂) * (y * c₂) + (x * d₂) * z * c₂ + (y * c₂) * z * d₂) := by ring
        _ = n * ((d₁ * z) * (c₁ * z) + (d₁ * z) * z * c₂ + (c₁ * z) * z * d₂) := by
            rw [hxd₂, hyc₂]
        _ = (z * z) * (n * (d₁ * c₁ + d₁ * c₂ + c₁ * d₂)) := by ring
    have hrel : 4 * d₁ * c₁ * z = n * (d₁ * c₁ + d₁ * c₂ + c₁ * d₂) :=
      Nat.eq_of_mul_eq_mul_left hzz_pos hzz_eq
    have hpar₂ : (d₁ + d₂) % 2 = 1 := by
      by_contra h_even
      have hd₁_odd : d₁ % 2 = 1 := by omega
      have hd₂_odd : d₂ % 2 = 1 := by omega
      obtain ⟨kn, hkn⟩ : 2 ∣ n - 1 := by omega
      obtain ⟨kc₁, hkc₁⟩ : 2 ∣ c₁ - 1 := by omega
      obtain ⟨kc₂, hkc₂⟩ : 2 ∣ c₂ - 1 := by omega
      obtain ⟨kd₁, hkd₁⟩ : 2 ∣ d₁ - 1 := by omega
      obtain ⟨kd₂, hkd₂⟩ : 2 ∣ d₂ - 1 := by omega
      have hn_e : n = 2 * kn + 1 := by omega
      have hc₁_e : c₁ = 2 * kc₁ + 1 := by omega
      have hc₂_e : c₂ = 2 * kc₂ + 1 := by omega
      have hd₁_e : d₁ = 2 * kd₁ + 1 := by omega
      have hd₂_e : d₂ = 2 * kd₂ + 1 := by omega
      have hlhs : (4 * d₁ * c₁ * z) % 2 = 0 := by
        have : 4 * d₁ * c₁ * z = 2 * (2 * d₁ * c₁ * z) := by ring
        omega
      have hrhs : (n * (d₁ * c₁ + d₁ * c₂ + c₁ * d₂)) % 2 = 1 := by
        have : n * (d₁ * c₁ + d₁ * c₂ + c₁ * d₂) =
            2 * (kn * ((2 * kd₁ + 1) * (2 * kc₁ + 1) + (2 * kd₁ + 1) * (2 * kc₂ + 1) +
              (2 * kc₁ + 1) * (2 * kd₂ + 1)) +
              2 * kd₁ * kc₁ + kd₁ + kc₁ + 2 * kd₁ * kc₂ + kd₁ + kc₂ +
              2 * kc₁ * kd₂ + kc₁ + kd₂ + 1) + 1 := by
          rw [hn_e, hc₁_e, hc₂_e, hd₁_e, hd₂_e]; ring
        omega
      omega
    refine ⟨y, g₂, d₁, d₂, hy, hg₂, hd₁_pos, hd₂_pos, hd₁₂, hpar₂, ?_⟩
    have h1 : g₂ * d₁ = x := by rw [hx_eq]; ring
    have h2 : g₂ * d₂ = z := by rw [hz₂_eq]; ring
    rw [h1, h2]
    calc 4 * y * x * z = 4 * x * y * z := by ring
      _ = n * (x * y + x * z + y * z) := hpoly
      _ = n * (y * x + y * z + x * z) := by ring

/-- Universal Odd-Sum Divisibility Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `g, c₁, c₂ ≥ 1` with `(c₁ + c₂) % 2 = 1`
such that `n * (c₁ + c₂) < 4 * g * c₁ * c₂` and
`(4 * g * c₁ * c₂ - n * (c₁ + c₂)) ∣ n * n * (c₁ + c₂)`. -/
theorem hasPosSol_iff_sum_odd_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ g c₁ c₂ : ℕ, 1 ≤ g ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      (c₁ + c₂) % 2 = 1 ∧ n * (c₁ + c₂) < 4 * g * c₁ * c₂ ∧
      (4 * g * c₁ * c₂ - n * (c₁ + c₂)) ∣ n * n * (c₁ + c₂) := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := hsol
    obtain ⟨x', g, c₁, c₂, hx', hg, hc₁, hc₂, _hc₁₂, hpar, hpoly'⟩ :=
      exists_odd_sum_pair_of_poly hn2 hx hy hz hpoly
    have hgc₁_pos : 1 ≤ g * c₁ := Nat.mul_pos hg hc₁
    have hgc₂_pos : 1 ≤ g * c₂ := Nat.mul_pos hg hc₂
    have hxy_pos : 1 ≤ n * x' * (g * c₁) := Nat.mul_pos (Nat.mul_pos hn hx') hgc₁_pos
    have hlt_x : n < 4 * x' := by
      have h2 : n * ((g * c₁) * (g * c₂)) < (4 * x') * ((g * c₁) * (g * c₂)) := by
        have : n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂)) =
            n * x' * (g * c₁) + n * x' * (g * c₂) + n * ((g * c₁) * (g * c₂)) := by ring
        have : (4 * x') * ((g * c₁) * (g * c₂)) = 4 * x' * (g * c₁) * (g * c₂) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h2
    set Q := 4 * x' - n
    have hQ_pos : 1 ≤ Q := by omega
    have hQ_eq : n + Q = 4 * x' := by omega
    have hmul_id : g * ((4 * g * c₁ * c₂) * (4 * x')) =
        g * (n * (4 * g * c₁ * c₂) + n * (c₁ + c₂) * (4 * x')) := by
      calc g * ((4 * g * c₁ * c₂) * (4 * x'))
          = 4 * (4 * x' * (g * c₁) * (g * c₂)) := by ring
        _ = 4 * (n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂))) := by rw [hpoly']
        _ = g * (n * (4 * g * c₁ * c₂) + n * (c₁ + c₂) * (4 * x')) := by ring
    have hid2 : (4 * g * c₁ * c₂) * (n + Q) =
        n * (4 * g * c₁ * c₂) + n * (c₁ + c₂) * (n + Q) := by
      rw [hQ_eq]
      exact Nat.eq_of_mul_eq_mul_left hg hmul_id
    have hid3 : (4 * g * c₁ * c₂) * Q = n * n * (c₁ + c₂) + n * (c₁ + c₂) * Q := by
      linarith
    have hnns_pos : 1 ≤ n * n * (c₁ + c₂) :=
      Nat.mul_pos (Nat.mul_pos hn hn) (by omega)
    have hlt_c : n * (c₁ + c₂) < 4 * g * c₁ * c₂ := by
      have : (n * (c₁ + c₂)) * Q < (4 * g * c₁ * c₂) * Q := by linarith
      exact Nat.lt_of_mul_lt_mul_right this
    have hWQ : (4 * g * c₁ * c₂ - n * (c₁ + c₂)) * Q = n * n * (c₁ + c₂) := by
      have : (4 * g * c₁ * c₂ - n * (c₁ + c₂)) * Q + n * (c₁ + c₂) * Q =
          (4 * g * c₁ * c₂) * Q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    exact ⟨g, c₁, c₂, hg, hc₁, hc₂, hpar, hlt_c, ⟨Q, hWQ.symm⟩⟩
  · rintro ⟨g, c₁, c₂, hg, hc₁, hc₂, hpar, hlt, hdvd⟩
    exact hasPosSol_of_sum_odd_dvd hn2 hg hc₁ hc₂ hpar (by omega) hdvd

/-- Universal Subtraction-Free Odd-Sum Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `c₁, c₂, W ≥ 1` with `(c₁ + c₂) % 2 = 1`
such that `W ∣ n * n * (c₁ + c₂)` and `4 * c₁ * c₂ ∣ W + n * (c₁ + c₂)`. -/
theorem hasPosSol_iff_odd_sum_dvd_nsq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ c₁ c₂ W : ℕ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ W ∧
      (c₁ + c₂) % 2 = 1 ∧ W ∣ n * n * (c₁ + c₂) ∧ 4 * c₁ * c₂ ∣ W + n * (c₁ + c₂) := by
  rw [hasPosSol_iff_sum_odd_dvd hn2]
  constructor
  · rintro ⟨g, c₁, c₂, hg, hc₁, hc₂, hpar, hlt, hdvd⟩
    set W := 4 * g * c₁ * c₂ - n * (c₁ + c₂)
    have hW_pos : 1 ≤ W := by omega
    have hW_eq : W + n * (c₁ + c₂) = 4 * c₁ * c₂ * g := by
      have : 4 * g * c₁ * c₂ = 4 * c₁ * c₂ * g := by ring
      omega
    exact ⟨c₁, c₂, W, hc₁, hc₂, hW_pos, hpar, hdvd, ⟨g, hW_eq⟩⟩
  · rintro ⟨c₁, c₂, W, hc₁, hc₂, hW, hpar, hdvd, ⟨g, hg_eq⟩⟩
    have hg_pos : 1 ≤ g := by rcases g with _ | g <;> omega
    have h1 : 4 * g * c₁ * c₂ = 4 * c₁ * c₂ * g := by ring
    have hlt : n * (c₁ + c₂) < 4 * g * c₁ * c₂ := by omega
    have hsub : 4 * g * c₁ * c₂ - n * (c₁ + c₂) = W := by omega
    refine ⟨g, c₁, c₂, hg_pos, hc₁, hc₂, hpar, hlt, ?_⟩
    rwa [hsub]

/-- Universal Odd-Discriminant Divisibility Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `g, S₀, Δ₀ ≥ 1` with `S₀` and `Δ₀` odd
such that `n * S₀ + g * Δ₀ * Δ₀ < g * S₀ * S₀` and
`(g * S₀ * S₀ - n * S₀ - g * Δ₀ * Δ₀) ∣ n * n * S₀`. -/
theorem hasPosSol_iff_S_disc_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ g S₀ Δ₀ : ℕ, 1 ≤ g ∧ 1 ≤ S₀ ∧ 1 ≤ Δ₀ ∧
      S₀ % 2 = 1 ∧ Δ₀ % 2 = 1 ∧ n * S₀ + g * Δ₀ * Δ₀ < g * S₀ * S₀ ∧
      (g * S₀ * S₀ - n * S₀ - g * Δ₀ * Δ₀) ∣ n * n * S₀ := by
  rw [hasPosSol_iff_sum_odd_dvd hn2]
  constructor
  · rintro ⟨g, c₁, c₂, hg, hc₁, hc₂, hpar, hlt, hdvd⟩
    have hc_symm : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ b ≤ a ∧
        a + b = c₁ + c₂ ∧ a * b = c₁ * c₂ := by
      rcases le_total c₂ c₁ with h21 | h12
      · exact ⟨c₁, c₂, hc₁, hc₂, h21, rfl, rfl⟩
      · exact ⟨c₂, c₁, hc₂, hc₁, h12, by ring, by ring⟩
    obtain ⟨a, b, ha, hb, hba, hsum, hprod⟩ := hc_symm
    set S₀ := c₁ + c₂
    set Δ₀ := a - b
    have hS₀_pos : 1 ≤ S₀ := by omega
    have hΔ₀_odd : Δ₀ % 2 = 1 := by omega
    have hΔ₀_pos : 1 ≤ Δ₀ := by omega
    have hsq : g * S₀ * S₀ = 4 * g * c₁ * c₂ + g * Δ₀ * Δ₀ := by
      have h1 : a = b + Δ₀ := by omega
      have h2 : S₀ = 2 * b + Δ₀ := by omega
      have h3 : 4 * g * c₁ * c₂ = g * (4 * (a * b)) := by rw [hprod]; ring
      rw [h3, h1, h2]; ring
    have hlt_S : n * S₀ + g * Δ₀ * Δ₀ < g * S₀ * S₀ := by
      have : n * S₀ < 4 * g * c₁ * c₂ := hlt
      omega
    have hsub_eq : g * S₀ * S₀ - n * S₀ - g * Δ₀ * Δ₀ = 4 * g * c₁ * c₂ - n * (c₁ + c₂) := by
      change g * S₀ * S₀ - n * (c₁ + c₂) - g * Δ₀ * Δ₀ = 4 * g * c₁ * c₂ - n * (c₁ + c₂)
      rw [hsq]
      omega
    refine ⟨g, S₀, Δ₀, hg, hS₀_pos, hΔ₀_pos, hpar, hΔ₀_odd, hlt_S, ?_⟩
    rwa [hsub_eq]
  · rintro ⟨g, S₀, Δ₀, hg, hS₀, hΔ₀, hS₀_odd, hΔ₀_odd, hlt_S, hdvd⟩
    have hlt_sq : Δ₀ * Δ₀ < S₀ * S₀ := by
      have h1 : g * (Δ₀ * Δ₀) = g * Δ₀ * Δ₀ := by ring
      have h2 : g * (S₀ * S₀) = g * S₀ * S₀ := by ring
      have h3 : g * (Δ₀ * Δ₀) < g * (S₀ * S₀) := by omega
      exact Nat.lt_of_mul_lt_mul_left h3
    have hΔ_lt : Δ₀ < S₀ := Nat.mul_self_lt_mul_self_iff.mp hlt_sq
    set c₁ := (S₀ + Δ₀) / 2
    set c₂ := (S₀ - Δ₀) / 2
    have hc₁_pos : 1 ≤ c₁ := by omega
    have hc₂_pos : 1 ≤ c₂ := by omega
    have hsum : c₁ + c₂ = S₀ := by omega
    have h2c₁ : 2 * c₁ = S₀ + Δ₀ := by omega
    have h2c₂ : 2 * c₂ + Δ₀ = S₀ := by omega
    have h4c : 4 * c₁ * c₂ + Δ₀ * Δ₀ = S₀ * S₀ := by
      calc 4 * c₁ * c₂ + Δ₀ * Δ₀ = (2 * c₁) * (2 * c₂) + Δ₀ * Δ₀ := by ring
        _ = (S₀ + Δ₀) * (2 * c₂) + Δ₀ * Δ₀ := by rw [h2c₁]
        _ = (2 * c₂ + Δ₀ + Δ₀) * (2 * c₂) + Δ₀ * Δ₀ := by rw [← h2c₂]
        _ = (2 * c₂ + Δ₀) * (2 * c₂ + Δ₀) := by ring
        _ = S₀ * S₀ := by rw [h2c₂]
    have hg_sq : g * S₀ * S₀ = 4 * g * c₁ * c₂ + g * Δ₀ * Δ₀ := by
      calc g * S₀ * S₀ = g * (S₀ * S₀) := by ring
        _ = g * (4 * c₁ * c₂ + Δ₀ * Δ₀) := by rw [← h4c]
        _ = 4 * g * c₁ * c₂ + g * Δ₀ * Δ₀ := by ring
    have hlt_c : n * S₀ < 4 * g * c₁ * c₂ := by omega
    have hsub_eq : 4 * g * c₁ * c₂ - n * S₀ = g * S₀ * S₀ - n * S₀ - g * Δ₀ * Δ₀ := by
      omega
    refine ⟨g, c₁, c₂, hg, hc₁_pos, hc₂_pos, by omega, ?_, ?_⟩
    · rwa [hsum]
    · rw [hsum, hsub_eq]
      exact hdvd

/-- Universal Factor-8 `t₀ ∣ n^2` Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `t₀, h, a₁, b ≥ 1` with `b` odd such that
`t₀ ∣ n * n`, `h ∣ 2 * a₁ + b`, and `8 * a₁ * b ∣ n * h + t₀`. -/
theorem hasPosSol_iff_eight_dvd_nh_add_t₀ {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ h a₁ b : ℕ, 1 ≤ t₀ ∧ 1 ≤ h ∧ 1 ≤ a₁ ∧ 1 ≤ b ∧
      b % 2 = 1 ∧ t₀ ∣ n * n ∧ h ∣ 2 * a₁ + b ∧ 8 * a₁ * b ∣ n * h + t₀ := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := hsol
    obtain ⟨x', g, c₁, c₂, hx', hg, hc₁, hc₂, hc₁₂, hpar, hpoly'⟩ :=
      exists_odd_sum_pair_of_poly hn2 hx hy hz hpoly
    have hgc₁_pos : 1 ≤ g * c₁ := Nat.mul_pos hg hc₁
    have hgc₂_pos : 1 ≤ g * c₂ := Nat.mul_pos hg hc₂
    have hxy_pos : 1 ≤ n * x' * (g * c₁) := Nat.mul_pos (Nat.mul_pos hn hx') hgc₁_pos
    have hlt_x : n < 4 * x' := by
      have h2 : n * ((g * c₁) * (g * c₂)) < (4 * x') * ((g * c₁) * (g * c₂)) := by
        have : n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂)) =
            n * x' * (g * c₁) + n * x' * (g * c₂) + n * ((g * c₁) * (g * c₂)) := by ring
        have : (4 * x') * ((g * c₁) * (g * c₂)) = 4 * x' * (g * c₁) * (g * c₂) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h2
    set s := 4 * x' - n
    have hs_pos : 1 ≤ s := by omega
    have hs_eq : 4 * x' = n + s := by omega
    have hsyz₀ : g * (s * g * (c₁ * c₂)) = g * (n * x' * (c₁ + c₂)) := by
      have h1 : (n + s) * (g * c₁) * (g * c₂) =
          n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂)) := by
        rw [← hs_eq, hpoly']
      have h2 : (n + s) * (g * c₁) * (g * c₂) =
          n * ((g * c₁) * (g * c₂)) + g * (s * g * (c₁ * c₂)) := by ring
      have h3 : n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂)) =
          n * ((g * c₁) * (g * c₂)) + g * (n * x' * (c₁ + c₂)) := by ring
      linarith
    have hsyz₁ : s * g * (c₁ * c₂) = n * x' * (c₁ + c₂) :=
      Nat.eq_of_mul_eq_mul_left hg hsyz₀
    have hh_pos : 0 < Nat.gcd s (c₁ + c₂) := Nat.gcd_pos_of_pos_left (c₁ + c₂) hs_pos
    obtain ⟨h, s₀, w, hh_pos', hc_sw, hs₀, hw⟩ := Nat.exists_coprime' hh_pos
    have hs₀_pos : 1 ≤ s₀ := by rcases s₀ with _ | s₀ <;> omega
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hsyz₂ : h * (w * (n * x')) = h * (g * (s₀ * (c₁ * c₂))) := by
      calc h * (w * (n * x')) = n * x' * (w * h) := by ring
        _ = n * x' * (c₁ + c₂) := by rw [← hw]
        _ = s * g * (c₁ * c₂) := hsyz₁.symm
        _ = (s₀ * h) * g * (c₁ * c₂) := by rw [hs₀]
        _ = h * (g * (s₀ * (c₁ * c₂))) := by ring
    have hsyz₃ : w * (n * x') = g * (s₀ * (c₁ * c₂)) :=
      Nat.eq_of_mul_eq_mul_left hh_pos' hsyz₂
    have hc_c₁_sum : Nat.Coprime c₁ (c₁ + c₂) :=
      (Nat.coprime_self_add_right (m := c₁) (n := c₂)).mpr hc₁₂
    have hc_c₂_sum : Nat.Coprime c₂ (c₁ + c₂) := by
      rw [add_comm]
      exact (Nat.coprime_self_add_right (m := c₂) (n := c₁)).mpr hc₁₂.symm
    have hc_c₁₂_sum : Nat.Coprime (c₁ * c₂) (c₁ + c₂) :=
      Nat.Coprime.mul_left hc_c₁_sum hc_c₂_sum
    have hw_dvd_sum : w ∣ c₁ + c₂ := ⟨h, by rw [hw]⟩
    have hc_c₁₂_w : Nat.Coprime (c₁ * c₂) w :=
      Nat.Coprime.coprime_dvd_right hw_dvd_sum hc_c₁₂_sum
    have hc_s₀c_w : Nat.Coprime w (s₀ * (c₁ * c₂)) :=
      (Nat.Coprime.mul_left hc_sw hc_c₁₂_w).symm
    have hw_dvd_prod : w ∣ g * (s₀ * (c₁ * c₂)) := ⟨n * x', hsyz₃.symm⟩
    have hw_dvd_g : w ∣ g := hc_s₀c_w.dvd_of_dvd_mul_right hw_dvd_prod
    obtain ⟨k, hk⟩ := hw_dvd_g
    have hnx_eq : w * (n * x') = w * (k * s₀ * c₁ * c₂) := by
      calc w * (n * x') = g * (s₀ * (c₁ * c₂)) := hsyz₃
        _ = (w * k) * (s₀ * (c₁ * c₂)) := by rw [hk]
        _ = w * (k * s₀ * c₁ * c₂) := by ring
    have hnx_eq' : n * x' = k * s₀ * c₁ * c₂ :=
      Nat.eq_of_mul_eq_mul_left hw_pos hnx_eq
    have hmul_eq : n * (n + s₀ * h) = 4 * s₀ * c₁ * c₂ * k := by
      calc n * (n + s₀ * h) = n * (n + s) := by rw [← hs₀]
        _ = n * (4 * x') := by rw [← hs_eq]
        _ = 4 * (n * x') := by ring
        _ = 4 * (k * s₀ * c₁ * c₂) := by rw [hnx_eq']
        _ = 4 * s₀ * c₁ * c₂ * k := by ring
    have hs₀_dvd_nn : s₀ ∣ n * n := by
      refine ⟨4 * c₁ * c₂ * k - n * h, ?_⟩
      have h1 : n * n + s₀ * (n * h) = s₀ * (4 * c₁ * c₂ * k) := by
        calc n * n + s₀ * (n * h) = n * (n + s₀ * h) := by ring
          _ = 4 * s₀ * c₁ * c₂ * k := hmul_eq
          _ = s₀ * (4 * c₁ * c₂ * k) := by ring
      have h2 : n * h < 4 * c₁ * c₂ * k := by
        have : s₀ * (n * h) < s₀ * (4 * c₁ * c₂ * k) := by
          have : 1 ≤ n * n := Nat.mul_pos hn hn
          omega
        exact Nat.lt_of_mul_lt_mul_left this
      calc n * n = s₀ * (4 * c₁ * c₂ * k) - s₀ * (n * h) := by omega
        _ = s₀ * (4 * c₁ * c₂ * k - n * h) :=
            (Nat.mul_sub_left_distrib s₀ (4 * c₁ * c₂ * k) (n * h)).symm
    obtain ⟨t₀, ht₀_eq⟩ := hs₀_dvd_nn
    have ht₀_pos : 1 ≤ t₀ := by
      have : 1 ≤ n * n := Nat.mul_pos hn hn
      rcases t₀ with _ | t₀ <;> omega
    have hnh_t₀ : s₀ * (n * h + t₀) = s₀ * (4 * c₁ * c₂ * k) := by
      calc s₀ * (n * h + t₀) = s₀ * t₀ + s₀ * (n * h) := by ring
        _ = n * n + s₀ * (n * h) := by rw [← ht₀_eq]
        _ = n * (n + s₀ * h) := by ring
        _ = 4 * s₀ * c₁ * c₂ * k := hmul_eq
        _ = s₀ * (4 * c₁ * c₂ * k) := by ring
    have hnh_eq : n * h + t₀ = 4 * c₁ * c₂ * k :=
      Nat.eq_of_mul_eq_mul_left hs₀_pos hnh_t₀
    have hc_split : ∃ a₁ b : ℕ, 1 ≤ a₁ ∧ 1 ≤ b ∧ b % 2 = 1 ∧
        2 * a₁ + b = c₁ + c₂ ∧ 8 * a₁ * b = 4 * c₁ * c₂ := by
      have : c₁ % 2 = 0 ∨ c₂ % 2 = 0 := by omega
      rcases this with hc₁_even | hc₂_even
      · refine ⟨c₁ / 2, c₂, by omega, hc₂, by omega, by omega, ?_⟩
        have h2 : 2 * (c₁ / 2) = c₁ := by omega
        calc 8 * (c₁ / 2) * c₂ = 4 * (2 * (c₁ / 2)) * c₂ := by ring
          _ = 4 * c₁ * c₂ := by rw [h2]
      · refine ⟨c₂ / 2, c₁, by omega, hc₁, by omega, by omega, ?_⟩
        have h2 : 2 * (c₂ / 2) = c₂ := by omega
        calc 8 * (c₂ / 2) * c₁ = 4 * c₁ * (2 * (c₂ / 2)) := by ring
          _ = 4 * c₁ * c₂ := by rw [h2]
    obtain ⟨a₁, b, ha₁, hb, hb_odd, hsum_ab, hprod_ab⟩ := hc_split
    refine ⟨t₀, h, a₁, b, ht₀_pos, hh_pos', ha₁, hb, hb_odd,
      ⟨s₀, by rw [ht₀_eq]; ring⟩, ⟨w, by rw [hsum_ab, hw]; ring⟩, ⟨k, ?_⟩⟩
    rw [hnh_eq, ← hprod_ab]
  · rintro ⟨t₀, h, a₁, b, ht₀, hh, ha₁, hb, _hb_odd, ht₀_dvd, h_add, ⟨k, hk⟩⟩
    rw [hasPosSol_iff_dvd_nh_add_t₀ hn2]
    refine ⟨t₀, h, 2 * a₁, b, ht₀, hh, by omega, hb, ht₀_dvd, h_add, ⟨k, ?_⟩⟩
    calc n * h + t₀ = 8 * a₁ * b * k := hk
      _ = 4 * (2 * a₁) * b * k := by ring

/-- Universal Factor-8 Two-Divisor Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `h, a₁, b ≥ 1` such that
`h ∣ 2 * a₁ + b`, `8 * a₁ ∣ n * (n + h)`, and `8 * b ∣ n * (n + h)`. -/
theorem hasPosSol_iff_two_divisors_eight_mul_add {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ h a₁ b : ℕ, 1 ≤ h ∧ 1 ≤ a₁ ∧ 1 ≤ b ∧
      h ∣ 2 * a₁ + b ∧ 8 * a₁ ∣ n * (n + h) ∧ 8 * b ∣ n * (n + h) := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_dvd_nh_add_t₀ hn2] at hsol
    obtain ⟨t₀, h₀, a₀, b₀, ht₀, hh₀, ha₀, hb₀, _hb_odd, ⟨s₀, hs₀⟩, ⟨w, hw⟩, ⟨k, hk⟩⟩ := hsol
    have hs₀_pos : 1 ≤ s₀ := by
      have : 1 ≤ n * n := Nat.mul_pos hn hn
      rcases s₀ with _ | s₀ <;> omega
    set h := s₀ * h₀
    set a₁ := s₀ * a₀
    set b := s₀ * b₀
    have hmul_eq : n * (n + h) = s₀ * (8 * a₀ * b₀ * k) := by
      calc n * (n + h) = n * n + s₀ * (n * h₀) := by ring
        _ = t₀ * s₀ + s₀ * (n * h₀) := by rw [hs₀]
        _ = s₀ * (n * h₀ + t₀) := by ring
        _ = s₀ * (8 * a₀ * b₀ * k) := by rw [hk]
    refine ⟨h, a₁, b, Nat.mul_pos hs₀_pos hh₀, Nat.mul_pos hs₀_pos ha₀,
      Nat.mul_pos hs₀_pos hb₀, ⟨w, ?_⟩, ⟨b₀ * k, ?_⟩, ⟨a₀ * k, ?_⟩⟩
    · calc 2 * a₁ + b = s₀ * (2 * a₀ + b₀) := by ring
        _ = s₀ * (h₀ * w) := by rw [hw]
        _ = h * w := by ring
    · rw [hmul_eq]; ring
    · rw [hmul_eq]; ring
  · rintro ⟨h, a₁, b, hh, ha₁, hb, h_add, ⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
    rw [hasPosSol_iff_two_divisors_mul_add hn2]
    refine ⟨h, 2 * a₁, b, hh, by omega, hb, h_add, ⟨qa, ?_⟩, ⟨2 * qb, ?_⟩⟩
    · rw [hqa]; ring
    · rw [hqb]; ring

/-- Universal Factor-8 Bilinear Divisor-Pair Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `h ≥ 1` with `8 ∣ n + h`,
divisors `u₁, u₂ ∣ n`, and divisors `d₁, d₂ ∣ (n + h) / 8` such that
`h ∣ 2 * u₁ * d₁ + u₂ * d₂`. -/
theorem hasPosSol_iff_divisors_of_n_and_add_div_eight {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ h u₁ u₂ d₁ d₂ : ℕ, 1 ≤ h ∧ 1 ≤ u₁ ∧ 1 ≤ u₂ ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ ∧
      8 ∣ n + h ∧ u₁ ∣ n ∧ u₂ ∣ n ∧ d₁ ∣ (n + h) / 8 ∧ d₂ ∣ (n + h) / 8 ∧
      h ∣ 2 * u₁ * d₁ + u₂ * d₂ := by
  have hn_pos : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_two_divisors_eight_mul_add hn2] at hsol
    obtain ⟨h, a₁, b, hh, ha₁, hb, h_add, ⟨qa, hqa⟩, ⟨qb, hqb⟩⟩ := hsol
    have h8_dvd : 8 ∣ n + h := by
      have h8_mul : 8 ∣ n * (n + h) := ⟨a₁ * qa, by rw [hqa]; ring⟩
      have hc8 : Nat.Coprime 8 n := by
        rw [Nat.Coprime, Nat.gcd_rec]
        have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
        rcases this with h1 | h1 | h1 | h1 <;> simp [h1]
      exact hc8.dvd_of_dvd_mul_left h8_mul
    set x := (n + h) / 8
    have hx_eq : n + h = 8 * x := by omega
    have hnx_a : 8 * (n * x) = 8 * (a₁ * qa) := by
      calc 8 * (n * x) = n * (8 * x) := by ring
        _ = n * (n + h) := by rw [← hx_eq]
        _ = 8 * a₁ * qa := hqa
        _ = 8 * (a₁ * qa) := by ring
    have hnx_b : 8 * (n * x) = 8 * (b * qb) := by
      calc 8 * (n * x) = n * (8 * x) := by ring
        _ = n * (n + h) := by rw [← hx_eq]
        _ = 8 * b * qb := hqb
        _ = 8 * (b * qb) := by ring
    have ha_nx : n * x = a₁ * qa := by linarith
    have hb_nx : n * x = b * qb := by linarith
    have hg1_pos : 0 < Nat.gcd a₁ n := Nat.gcd_pos_of_pos_left n ha₁
    obtain ⟨u₁, d₁, n₁, hu₁_pos, hc₁, hd₁_eq, hn₁_eq⟩ := Nat.exists_coprime' hg1_pos
    have hd₁_pos : 1 ≤ d₁ := by rcases d₁ with _ | d₁ <;> omega
    have hd₁_mul : u₁ * (n₁ * x) = u₁ * (d₁ * qa) := by
      calc u₁ * (n₁ * x) = (n₁ * u₁) * x := by ring
        _ = n * x := by rw [← hn₁_eq]
        _ = a₁ * qa := ha_nx
        _ = (d₁ * u₁) * qa := by rw [← hd₁_eq]
        _ = u₁ * (d₁ * qa) := by ring
    have hd₁_dvd_nx : d₁ ∣ n₁ * x := ⟨qa, Nat.eq_of_mul_eq_mul_left hu₁_pos hd₁_mul⟩
    have hd₁_dvd_x : d₁ ∣ x := hc₁.dvd_of_dvd_mul_left hd₁_dvd_nx
    have hg2_pos : 0 < Nat.gcd b n := Nat.gcd_pos_of_pos_left n hb
    obtain ⟨u₂, d₂, n₂, hu₂_pos, hc₂, hd₂_eq, hn₂_eq⟩ := Nat.exists_coprime' hg2_pos
    have hd₂_pos : 1 ≤ d₂ := by rcases d₂ with _ | d₂ <;> omega
    have hd₂_mul : u₂ * (n₂ * x) = u₂ * (d₂ * qb) := by
      calc u₂ * (n₂ * x) = (n₂ * u₂) * x := by ring
        _ = n * x := by rw [← hn₂_eq]
        _ = b * qb := hb_nx
        _ = (d₂ * u₂) * qb := by rw [← hd₂_eq]
        _ = u₂ * (d₂ * qb) := by ring
    have hd₂_dvd_nx : d₂ ∣ n₂ * x := ⟨qb, Nat.eq_of_mul_eq_mul_left hu₂_pos hd₂_mul⟩
    have hd₂_dvd_x : d₂ ∣ x := hc₂.dvd_of_dvd_mul_left hd₂_dvd_nx
    refine ⟨h, u₁, u₂, d₁, d₂, hh, hu₁_pos, hu₂_pos, hd₁_pos, hd₂_pos, h8_dvd,
      ⟨n₁, by rw [hn₁_eq]; ring⟩, ⟨n₂, by rw [hn₂_eq]; ring⟩, hd₁_dvd_x, hd₂_dvd_x, ?_⟩
    have hab_eq : 2 * u₁ * d₁ + u₂ * d₂ = 2 * a₁ + b := by
      rw [hd₁_eq, hd₂_eq]; ring
    rwa [hab_eq]
  · rintro ⟨h, u₁, u₂, d₁, d₂, hh, hu₁, hu₂, hd₁, hd₂, h8_dvd,
      ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, h_add⟩
    have hx_eq : n + h = 8 * ((n + h) / 8) := by omega
    rw [hasPosSol_iff_two_divisors_eight_mul_add hn2]
    refine ⟨h, u₁ * d₁, u₂ * d₂, hh, Nat.mul_pos hu₁ hd₁, Nat.mul_pos hu₂ hd₂,
      ?_, ⟨n₁ * q₁, ?_⟩, ⟨n₂ * q₂, ?_⟩⟩
    · have : 2 * (u₁ * d₁) + u₂ * d₂ = 2 * u₁ * d₁ + u₂ * d₂ := by ring
      rwa [this]
    · calc n * (n + h) = (u₁ * n₁) * (8 * ((n + h) / 8)) := by rw [← hn₁, ← hx_eq]
        _ = (u₁ * n₁) * (8 * (d₁ * q₁)) := by rw [hq₁]
        _ = 8 * (u₁ * d₁) * (n₁ * q₁) := by ring
    · calc n * (n + h) = (u₂ * n₂) * (8 * ((n + h) / 8)) := by rw [← hn₂, ← hx_eq]
        _ = (u₂ * n₂) * (8 * (d₂ * q₂)) := by rw [hq₂]
        _ = 8 * (u₂ * d₂) * (n₂ * q₂) := by ring

/-- Universal Factor-8 3-Divisor Linear Classification (`8 * a * b * c * k = u * a + 2 * v * b + w * c`)
for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist divisors `u, v, w ∣ n` and `a, b, c, k ≥ 1`
such that `8 * a * b * c * k = u * a + 2 * v * b + w * c`. -/
theorem hasPosSol_iff_three_divisors_eight_linear {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ u v w a b c k : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧ 8 * a * b * c * k = u * a + 2 * v * b + w * c := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_three_divisors_linear hn]
  constructor
  · rintro ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩
    have hu_odd : u % 2 = 1 := by
      obtain ⟨u', hu'⟩ := hu_dvd
      have : ¬ 2 ∣ u := fun ⟨m, hm⟩ => by
        have : n = 2 * (m * u') := by rw [hu', hm]; ring
        omega
      omega
    have hv_odd : v % 2 = 1 := by
      obtain ⟨v', hv'⟩ := hv_dvd
      have : ¬ 2 ∣ v := fun ⟨m, hm⟩ => by
        have : n = 2 * (m * v') := by rw [hv', hm]; ring
        omega
      omega
    have hw_odd : w % 2 = 1 := by
      obtain ⟨w', hw'⟩ := hw_dvd
      have : ¬ 2 ∣ w := fun ⟨m, hm⟩ => by
        have : n = 2 * (m * w') := by rw [hw', hm]; ring
        omega
      omega
    have heven : a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 := by
      by_contra h_all_odd
      obtain ⟨ku, hku⟩ : 2 ∣ u - 1 := by omega
      obtain ⟨kv, hkv⟩ : 2 ∣ v - 1 := by omega
      obtain ⟨kw, hkw⟩ : 2 ∣ w - 1 := by omega
      obtain ⟨ka, hka⟩ : 2 ∣ a - 1 := by omega
      obtain ⟨kb, hkb⟩ : 2 ∣ b - 1 := by omega
      obtain ⟨kc, hkc⟩ : 2 ∣ c - 1 := by omega
      have hu_e : u = 2 * ku + 1 := by omega
      have hv_e : v = 2 * kv + 1 := by omega
      have hw_e : w = 2 * kw + 1 := by omega
      have ha_e : a = 2 * ka + 1 := by omega
      have hb_e : b = 2 * kb + 1 := by omega
      have hc_e : c = 2 * kc + 1 := by omega
      have hlhs : (4 * a * b * c * k) % 2 = 0 := by
        have : 4 * a * b * c * k = 2 * (2 * a * b * c * k) := by ring
        omega
      have hrhs : (u * a + v * b + w * c) % 2 = 1 := by
        have : u * a + v * b + w * c =
            2 * (2 * ku * ka + ku + ka + 2 * kv * kb + kv + kb + 2 * kw * kc + kw + kc + 1) + 1 := by
          rw [hu_e, hv_e, hw_e, ha_e, hb_e, hc_e]; ring
        omega
      omega
    rcases heven with ha_even | hb_even | hc_even
    · refine ⟨v, u, w, b, a / 2, c, k, hv, hu, hw, hb, by omega, hc, hk,
        hv_dvd, hu_dvd, hw_dvd, ?_⟩
      have h2a : 2 * (a / 2) = a := by omega
      calc 8 * b * (a / 2) * c * k = 4 * (2 * (a / 2)) * b * c * k := by ring
        _ = 4 * a * b * c * k := by rw [h2a]
        _ = u * a + v * b + w * c := heq
        _ = u * (2 * (a / 2)) + v * b + w * c := by rw [h2a]
        _ = v * b + 2 * u * (a / 2) + w * c := by ring
    · refine ⟨u, v, w, a, b / 2, c, k, hu, hv, hw, ha, by omega, hc, hk,
        hu_dvd, hv_dvd, hw_dvd, ?_⟩
      have h2b : 2 * (b / 2) = b := by omega
      calc 8 * a * (b / 2) * c * k = 4 * a * (2 * (b / 2)) * c * k := by ring
        _ = 4 * a * b * c * k := by rw [h2b]
        _ = u * a + v * b + w * c := heq
        _ = u * a + v * (2 * (b / 2)) + w * c := by rw [h2b]
        _ = u * a + 2 * v * (b / 2) + w * c := by ring
    · refine ⟨u, w, v, a, c / 2, b, k, hu, hw, hv, ha, by omega, hb, hk,
        hu_dvd, hw_dvd, hv_dvd, ?_⟩
      have h2c : 2 * (c / 2) = c := by omega
      calc 8 * a * (c / 2) * b * k = 4 * a * b * (2 * (c / 2)) * k := by ring
        _ = 4 * a * b * c * k := by rw [h2c]
        _ = u * a + v * b + w * c := heq
        _ = u * a + v * b + w * (2 * (c / 2)) := by rw [h2c]
        _ = u * a + 2 * w * (c / 2) + v * b := by ring
  · rintro ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩
    refine ⟨u, v, w, a, 2 * b, c, k, hu, hv, hw, ha, by omega, hc, hk, hu_dvd, hv_dvd, hw_dvd, ?_⟩
    calc 4 * a * (2 * b) * c * k = 8 * a * b * c * k := by ring
      _ = u * a + 2 * v * b + w * c := heq
      _ = u * a + v * (2 * b) + w * c := by ring

/-- Universal Factor-8 3-Divisor Divisibility Equivalence
(`q ∣ 2 * v * b + w * c ∧ 8 * b * c ∣ u + q`) for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_three_divisors_eight_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ u v w b c q : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ q ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧ q ∣ 2 * v * b + w * c ∧ 8 * b * c ∣ u + q := by
  rw [hasPosSol_iff_three_divisors_eight_linear hn2]
  constructor
  · rintro ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩
    have hvb_pos : 1 ≤ 2 * v * b := Nat.mul_pos (Nat.mul_pos (by omega) hv) hb
    have ha_dvd : a ∣ 2 * v * b + w * c := by
      refine ⟨8 * b * c * k - u, ?_⟩
      have hle : u * a < 8 * a * b * c * k := by omega
      have hu_lt : u < 8 * b * c * k := by
        have : u * a < (8 * b * c * k) * a := by linarith
        exact Nat.lt_of_mul_lt_mul_right this
      calc 2 * v * b + w * c = 8 * a * b * c * k - u * a := by omega
        _ = a * (8 * b * c * k) - a * u := by ring_nf
        _ = a * (8 * b * c * k - u) := (Nat.mul_sub_left_distrib a (8 * b * c * k) u).symm
    obtain ⟨q, hq⟩ := ha_dvd
    have hq_pos : 1 ≤ q := by rcases q with _ | q <;> omega
    have h8bck : a * (8 * b * c * k) = a * (u + q) := by
      calc a * (8 * b * c * k) = 8 * a * b * c * k := by ring
        _ = u * a + (2 * v * b + w * c) := by linarith
        _ = u * a + a * q := by rw [hq]
        _ = a * (u + q) := by ring
    have huq_eq : u + q = 8 * b * c * k :=
      (Nat.eq_of_mul_eq_mul_left ha h8bck).symm
    exact ⟨u, v, w, b, c, q, hu, hv, hw, hb, hc, hq_pos, hu_dvd, hv_dvd, hw_dvd,
      ⟨a, by rw [hq]; ring⟩, ⟨k, huq_eq⟩⟩
  · rintro ⟨u, v, w, b, c, q, hu, hv, hw, hb, hc, hq, hu_dvd, hv_dvd, hw_dvd,
      ⟨a, ha_eq⟩, ⟨k, hk_eq⟩⟩
    have hvb_pos : 1 ≤ 2 * v * b := Nat.mul_pos (Nat.mul_pos (by omega) hv) hb
    have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    refine ⟨u, v, w, a, b, c, k, hu, hv, hw, ha_pos, hb, hc, hk_pos, hu_dvd, hv_dvd, hw_dvd, ?_⟩
    calc 8 * a * b * c * k = a * (8 * b * c * k) := by ring
      _ = a * (u + q) := by rw [← hk_eq]
      _ = u * a + q * a := by ring
      _ = u * a + (2 * v * b + w * c) := by rw [← ha_eq]
      _ = u * a + 2 * v * b + w * c := by ring

/-- Universal Factor-16 Bilinear Rectangle Equivalence
(`f₁ * f₂ = 16 * v * b^2 * k + u * w ∧ 8 * b * k ∣ f₁ + w ∧ 8 * b * k ∣ f₂ + u`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_three_divisors_sixteen_rect {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ u v w b k f₁ f₂ : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ b ∧ 1 ≤ k ∧ 1 ≤ f₁ ∧ 1 ≤ f₂ ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧
      f₁ * f₂ = 16 * v * b * b * k + u * w ∧ 8 * b * k ∣ f₁ + w ∧ 8 * b * k ∣ f₂ + u := by
  rw [hasPosSol_iff_three_divisors_eight_linear hn2]
  constructor
  · rintro ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩
    have hvb_pos : 1 ≤ 2 * v * b := Nat.mul_pos (Nat.mul_pos (by omega) hv) hb
    have hw_lt : w < 8 * a * b * k := by
      have h1 : (8 * a * b * k) * c = 8 * a * b * c * k := by ring
      have h2 : w * c < (8 * a * b * k) * c := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have hu_lt : u < 8 * b * c * k := by
      have h1 : (8 * b * c * k) * a = 8 * a * b * c * k := by ring
      have h2 : u * a < (8 * b * c * k) * a := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    set f₁ := 8 * a * b * k - w
    set f₂ := 8 * b * c * k - u
    have hf₁_pos : 1 ≤ f₁ := by omega
    have hf₂_pos : 1 ≤ f₂ := by omega
    have hf₁_eq : f₁ + w = 8 * b * k * a := by
      have : 8 * a * b * k = 8 * b * k * a := by ring
      omega
    have hf₂_eq : f₂ + u = 8 * b * k * c := by
      have : 8 * b * c * k = 8 * b * k * c := by ring
      omega
    have hrect : f₁ * f₂ = 16 * v * b * b * k + u * w := by
      have hid1 : (f₁ + w) * (f₂ + u) + u * w = f₁ * f₂ + u * (f₁ + w) + w * (f₂ + u) := by ring
      have hid2 : (f₁ + w) * (f₂ + u) = 16 * v * b * b * k + u * (f₁ + w) + w * (f₂ + u) := by
        calc (f₁ + w) * (f₂ + u) = (8 * b * k * a) * (8 * b * k * c) := by rw [hf₁_eq, hf₂_eq]
          _ = 8 * b * k * (8 * a * b * c * k) := by ring
          _ = 8 * b * k * (u * a + 2 * v * b + w * c) := by rw [heq]
          _ = 16 * v * b * b * k + u * (8 * b * k * a) + w * (8 * b * k * c) := by ring
          _ = 16 * v * b * b * k + u * (f₁ + w) + w * (f₂ + u) := by rw [← hf₁_eq, ← hf₂_eq]
      linarith
    exact ⟨u, v, w, b, k, f₁, f₂, hu, hv, hw, hb, hk, hf₁_pos, hf₂_pos,
      hu_dvd, hv_dvd, hw_dvd, hrect, ⟨a, hf₁_eq⟩, ⟨c, hf₂_eq⟩⟩
  · rintro ⟨u, v, w, b, k, f₁, f₂, hu, hv, hw, hb, hk, hf₁, hf₂,
      hu_dvd, hv_dvd, hw_dvd, hrect, ⟨a, ha_eq⟩, ⟨c, hc_eq⟩⟩
    have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have h8bk_pos : 0 < 8 * b * k := by positivity
    have hmul : (8 * b * k) * (8 * a * b * c * k) = (8 * b * k) * (u * a + 2 * v * b + w * c) := by
      have hid1 : (f₁ + w) * (f₂ + u) + u * w = f₁ * f₂ + u * (f₁ + w) + w * (f₂ + u) := by ring
      have hid2 : (f₁ + w) * (f₂ + u) = 16 * v * b * b * k + u * (f₁ + w) + w * (f₂ + u) := by
        linarith
      calc (8 * b * k) * (8 * a * b * c * k) = (8 * b * k * a) * (8 * b * k * c) := by ring
        _ = (f₁ + w) * (f₂ + u) := by rw [← ha_eq, ← hc_eq]
        _ = 16 * v * b * b * k + u * (f₁ + w) + w * (f₂ + u) := hid2
        _ = 16 * v * b * b * k + u * (8 * b * k * a) + w * (8 * b * k * c) := by rw [ha_eq, hc_eq]
        _ = (8 * b * k) * (u * a + 2 * v * b + w * c) := by ring
    exact ⟨u, v, w, a, b, c, k, hu, hv, hw, ha_pos, hb, hc_pos, hk, hu_dvd, hv_dvd, hw_dvd,
      Nat.eq_of_mul_eq_mul_left h8bk_pos hmul⟩

/-- Universal Decoupled `(M, a, c)` Divisor-Pair Equivalence for all `n ≥ 1`
(even or odd, prime or composite):
`HasPosSol n` holds if and only if there exist divisors `u, v, w ∣ n`, `M ≥ 1` with `v < 4 * M`,
and two divisors `a ∣ M` and `c ∣ M` (not needing `a * c ∣ M`) such that
`(4 * M - v) ∣ u * a + w * c`. -/
theorem hasPosSol_iff_divisors_of_M_four_mul_sub {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ u v w M a c : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ M ∧ 1 ≤ a ∧ 1 ≤ c ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧ a ∣ M ∧ c ∣ M ∧
      v < 4 * M ∧ (4 * M - v) ∣ u * a + w * c := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_three_divisors_linear hn] at hsol
    obtain ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩ := hsol
    set M := a * c * k
    have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.mul_pos ha hc) hk
    have hua_pos : 1 ≤ u * a := Nat.mul_pos hu ha
    have hv_lt : v < 4 * M := by
      have h1 : (4 * M) * b = 4 * a * b * c * k := by ring
      have h2 : v * b < (4 * M) * b := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have hsub_mul : (4 * M - v) * b = u * a + w * c := by
      have h1 : (4 * M - v) * b + v * b = (4 * M) * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : (4 * M) * b = 4 * a * b * c * k := by ring
      omega
    exact ⟨u, v, w, M, a, c, hu, hv, hw, hM_pos, ha, hc, hu_dvd, hv_dvd, hw_dvd,
      ⟨c * k, by ring⟩, ⟨a * k, by ring⟩, hv_lt, ⟨b, hsub_mul.symm⟩⟩
  · rintro ⟨u, v, w, M, a, c, hu, hv, hw, hM, ha, hc,
      ⟨u', hu'⟩, ⟨v', hv'⟩, ⟨w', hw'⟩, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hv_lt, ⟨b, hb_eq⟩⟩
    have hu'_pos : 1 ≤ u' := by rcases u' with _ | u' <;> omega
    have hv'_pos : 1 ≤ v' := by rcases v' with _ | v' <;> omega
    have hw'_pos : 1 ≤ w' := by rcases w' with _ | w' <;> omega
    have hq₁_pos : 1 ≤ q₁ := by rcases q₁ with _ | q₁ <;> omega
    have hq₂_pos : 1 ≤ q₂ := by rcases q₂ with _ | q₂ <;> omega
    have hua_pos : 1 ≤ u * a := Nat.mul_pos hu ha
    have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
    set x := v' * M
    set y := u' * q₁ * b
    set z := w' * q₂ * b
    have hx_pos : 1 ≤ x := Nat.mul_pos hv'_pos hM
    have hy_pos : 1 ≤ y := Nat.mul_pos (Nat.mul_pos hu'_pos hq₁_pos) hb_pos
    have hz_pos : 1 ≤ z := Nat.mul_pos (Nat.mul_pos hw'_pos hq₂_pos) hb_pos
    rw [hasPosSol_iff_poly n hn]
    refine ⟨x, y, z, hx_pos, hy_pos, hz_pos, ?_⟩
    have hsum_id : (4 * M - v) * b + v * b = 4 * M * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h4Mb : 4 * M * b = u * a + w * c + v * b := by omega
    have h1 : n * (x * y) = w * c * (u' * v' * w' * q₁ * q₂ * b) := by
      calc n * (x * y) = (w * w') * ((v' * (c * q₂)) * (u' * q₁ * b)) := by rw [← hw', ← hq₂]
        _ = w * c * (u' * v' * w' * q₁ * q₂ * b) := by ring
    have h2 : n * (x * z) = u * a * (u' * v' * w' * q₁ * q₂ * b) := by
      calc n * (x * z) = (u * u') * ((v' * (a * q₁)) * (w' * q₂ * b)) := by rw [← hu', ← hq₁]
        _ = u * a * (u' * v' * w' * q₁ * q₂ * b) := by ring
    have h3 : n * (y * z) = v * b * (u' * v' * w' * q₁ * q₂ * b) := by
      calc n * (y * z) = (v * v') * ((u' * q₁ * b) * (w' * q₂ * b)) := by rw [← hv']
        _ = v * b * (u' * v' * w' * q₁ * q₂ * b) := by ring
    calc 4 * x * y * z
        = (4 * M * b) * (u' * v' * w' * q₁ * q₂ * b) := by ring
      _ = (u * a + w * c + v * b) * (u' * v' * w' * q₁ * q₂ * b) := by rw [h4Mb]
      _ = n * (x * y) + n * (x * z) + n * (y * z) := by rw [h1, h2, h3]; ring
      _ = n * (x * y + x * z + y * z) := by ring

/-- Universal Factor-8 Decoupled `(M, a, c)` Divisor-Pair Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist divisors `u, v, w ∣ n`, `M ≥ 1` with `v < 4 * M`,
and two divisors `a ∣ M` and `c ∣ M` such that `2 * (4 * M - v) ∣ u * a + w * c`. -/
theorem hasPosSol_iff_divisors_of_M_two_mul_four_mul_sub {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ u v w M a c : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ M ∧ 1 ≤ a ∧ 1 ≤ c ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧ a ∣ M ∧ c ∣ M ∧
      v < 4 * M ∧ 2 * (4 * M - v) ∣ u * a + w * c := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_three_divisors_eight_linear hn2] at hsol
    obtain ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩ := hsol
    set M := a * c * k
    have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.mul_pos ha hc) hk
    have hua_pos : 1 ≤ u * a := Nat.mul_pos hu ha
    have hv_lt : v < 4 * M := by
      have h1 : (4 * M) * (2 * b) = 8 * a * b * c * k := by ring
      have h2 : v * (2 * b) = 2 * v * b := by ring
      have h3 : v * (2 * b) < (4 * M) * (2 * b) := by omega
      exact Nat.lt_of_mul_lt_mul_right h3
    have hsub_mul : 2 * (4 * M - v) * b = u * a + w * c := by
      have h1 : (4 * M - v) * (2 * b) + v * (2 * b) = (4 * M) * (2 * b) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : (4 * M) * (2 * b) = 8 * a * b * c * k := by ring
      have h3 : (4 * M - v) * (2 * b) = 2 * (4 * M - v) * b := by ring
      have h4 : v * (2 * b) = 2 * v * b := by ring
      omega
    exact ⟨u, v, w, M, a, c, hu, hv, hw, hM_pos, ha, hc, hu_dvd, hv_dvd, hw_dvd,
      ⟨c * k, by ring⟩, ⟨a * k, by ring⟩, hv_lt, ⟨b, hsub_mul.symm⟩⟩
  · rintro ⟨u, v, w, M, a, c, hu, hv, hw, hM, ha, hc,
      hu_dvd, hv_dvd, hw_dvd, ha_dvd, hc_dvd, hv_lt, ⟨b, hb_eq⟩⟩
    rw [hasPosSol_iff_divisors_of_M_four_mul_sub hn]
    exact ⟨u, v, w, M, a, c, hu, hv, hw, hM, ha, hc, hu_dvd, hv_dvd, hw_dvd,
      ha_dvd, hc_dvd, hv_lt, ⟨2 * b, by rw [hb_eq]; ring⟩⟩

/-- Universal Single-Divisibility `(8 * a₁ * k * w - n) ∣ (16 * a₁^2 * k + t₀)` Equivalence
for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `t₀ ∣ n * n` and `a₁, k, w ≥ 1` such that
`n < 8 * a₁ * k * w` and `(8 * a₁ * k * w - n) ∣ 16 * a₁ * a₁ * k + t₀`.
Notice that `h`, `b`, `Δ`, and all parity conditions are completely eliminated! -/
theorem hasPosSol_iff_eight_mul_sub_dvd_sixteen_sq_add_t₀ {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ a₁ k w : ℕ, 1 ≤ t₀ ∧ 1 ≤ a₁ ∧ 1 ≤ k ∧ 1 ≤ w ∧
      t₀ ∣ n * n ∧ n < 8 * a₁ * k * w ∧
      (8 * a₁ * k * w - n) ∣ 16 * a₁ * a₁ * k + t₀ := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_dvd_nh_add_t₀ hn2] at hsol
    obtain ⟨t₀, h, a₁, b, ht₀, hh, ha₁, hb, _hb_odd, ht₀_dvd, ⟨w, hw⟩, ⟨k, hk⟩⟩ := hsol
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    have hid : h * (8 * a₁ * k * w) = h * n + (16 * a₁ * a₁ * k + t₀) := by
      calc h * (8 * a₁ * k * w) = 8 * a₁ * k * (h * w) := by ring
        _ = 8 * a₁ * k * (2 * a₁ + b) := by rw [← hw]
        _ = 16 * a₁ * a₁ * k + 8 * a₁ * b * k := by ring
        _ = 16 * a₁ * a₁ * k + (n * h + t₀) := by rw [← hk]
        _ = h * n + (16 * a₁ * a₁ * k + t₀) := by ring
    have hlt : n < 8 * a₁ * k * w := by
      have : h * n < h * (8 * a₁ * k * w) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hsub_mul : (8 * a₁ * k * w - n) * h = 16 * a₁ * a₁ * k + t₀ := by
      have h1 : (8 * a₁ * k * w - n) * h + n * h = (8 * a₁ * k * w) * h := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    exact ⟨t₀, a₁, k, w, ht₀, ha₁, hk_pos, hw_pos, ht₀_dvd, hlt, ⟨h, hsub_mul.symm⟩⟩
  · rintro ⟨t₀, a₁, k, w, ht₀, ha₁, hk, hw, ht₀_dvd, hlt, ⟨h, hh_eq⟩⟩
    have hh_pos : 1 ≤ h := by rcases h with _ | h <;> omega
    have hid : (8 * a₁ * k) * (h * w) = (8 * a₁ * k) * (2 * a₁) + (n * h + t₀) := by
      have h1 : (8 * a₁ * k * w - n) * h + n * h = (8 * a₁ * k * w) * h := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    have hnh_pos : 1 ≤ n * h := Nat.mul_pos hn hh_pos
    have h2a_lt : 2 * a₁ < h * w := by
      have : (8 * a₁ * k) * (2 * a₁) < (8 * a₁ * k) * (h * w) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := h * w - 2 * a₁
    have hb_pos : 1 ≤ b := by omega
    have hsum : 2 * a₁ + b = h * w := by omega
    have hnh_eq : n * h + t₀ = 4 * (2 * a₁) * b * k := by
      have : (8 * a₁ * k) * (2 * a₁ + b) = (8 * a₁ * k) * (2 * a₁) + (n * h + t₀) := by
        rw [hsum, hid]
      linarith
    rw [hasPosSol_iff_dvd_nh_add_t₀ hn2]
    exact ⟨t₀, h, 2 * a₁, b, ht₀, hh_pos, by omega, hb_pos, ht₀_dvd, ⟨w, hsum⟩, ⟨k, hnh_eq⟩⟩

/-- Universal Single-Branch Factor-16 Divisor Equivalence
(`8 * a₁ * k ∣ n + r ∧ r ∣ 16 * a₁^2 * k + t₀`) for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_dvd_add_and_dvd_sixteen_sq_add_t₀ {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ a₁ k r : ℕ, 1 ≤ t₀ ∧ 1 ≤ a₁ ∧ 1 ≤ k ∧ 1 ≤ r ∧
      t₀ ∣ n * n ∧ 8 * a₁ * k ∣ n + r ∧ r ∣ 16 * a₁ * a₁ * k + t₀ := by
  rw [hasPosSol_iff_eight_mul_sub_dvd_sixteen_sq_add_t₀ hn2]
  constructor
  · rintro ⟨t₀, a₁, k, w, ht₀, ha₁, hk, hw, ht₀_dvd, hlt, hdvd⟩
    set r := 8 * a₁ * k * w - n
    have hr_pos : 1 ≤ r := by omega
    have hr_eq : n + r = 8 * a₁ * k * w := by omega
    exact ⟨t₀, a₁, k, r, ht₀, ha₁, hk, hr_pos, ht₀_dvd, ⟨w, hr_eq⟩, hdvd⟩
  · rintro ⟨t₀, a₁, k, r, ht₀, ha₁, hk, hr, ht₀_dvd, ⟨w, hw_eq⟩, hdvd⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hlt : n < 8 * a₁ * k * w := by omega
    have hsub : 8 * a₁ * k * w - n = r := by omega
    refine ⟨t₀, a₁, k, w, ht₀, ha₁, hk, hw_pos, ht₀_dvd, hlt, ?_⟩
    rwa [hsub]

/-- Universal Single-Divisibility `(4 * a * k * w - n) ∣ (4 * a^2 * k + t₀)` Equivalence
for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `t₀ ∣ n * n` and `a, k, w ≥ 1` such that
`n < 4 * a * k * w` and `(4 * a * k * w - n) ∣ 4 * a * a * k + t₀`. -/
theorem hasPosSol_iff_four_mul_sub_dvd_four_sq_add_t₀ {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ a k w : ℕ, 1 ≤ t₀ ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ w ∧
      t₀ ∣ n * n ∧ n < 4 * a * k * w ∧
      (4 * a * k * w - n) ∣ 4 * a * a * k + t₀ := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_dvd_nh_add_t₀ hn2]
  constructor
  · rintro ⟨t₀, h, a, b, ht₀, hh, ha, hb, ht₀_dvd, ⟨w, hw⟩, ⟨k, hk⟩⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    have hid : h * (4 * a * k * w) = h * n + (4 * a * a * k + t₀) := by
      calc h * (4 * a * k * w) = 4 * a * k * (h * w) := by ring
        _ = 4 * a * k * (a + b) := by rw [← hw]
        _ = 4 * a * a * k + 4 * a * b * k := by ring
        _ = 4 * a * a * k + (n * h + t₀) := by rw [← hk]
        _ = h * n + (4 * a * a * k + t₀) := by ring
    have hlt : n < 4 * a * k * w := by
      have : h * n < h * (4 * a * k * w) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hsub_mul : (4 * a * k * w - n) * h = 4 * a * a * k + t₀ := by
      have h1 : (4 * a * k * w - n) * h + n * h = (4 * a * k * w) * h := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    exact ⟨t₀, a, k, w, ht₀, ha, hk_pos, hw_pos, ht₀_dvd, hlt, ⟨h, hsub_mul.symm⟩⟩
  · rintro ⟨t₀, a, k, w, ht₀, ha, hk, hw, ht₀_dvd, hlt, ⟨h, hh_eq⟩⟩
    have hh_pos : 1 ≤ h := by rcases h with _ | h <;> omega
    have hid : (4 * a * k) * (h * w) = (4 * a * k) * a + (n * h + t₀) := by
      have h1 : (4 * a * k * w - n) * h + n * h = (4 * a * k * w) * h := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    have hnh_pos : 1 ≤ n * h := Nat.mul_pos hn hh_pos
    have ha_lt : a < h * w := by
      have : (4 * a * k) * a < (4 * a * k) * (h * w) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := h * w - a
    have hb_pos : 1 ≤ b := by omega
    have hsum : a + b = h * w := by omega
    have hnh_eq : n * h + t₀ = 4 * a * b * k := by
      have : (4 * a * k) * (a + b) = (4 * a * k) * a + (n * h + t₀) := by
        rw [hsum, hid]
      linarith
    exact ⟨t₀, h, a, b, ht₀, hh_pos, ha, hb_pos, ht₀_dvd, ⟨w, hsum⟩, ⟨k, hnh_eq⟩⟩

/-- Universal Single-Branch Factor-4 Divisor Equivalence
(`4 * a * k ∣ n + r ∧ r ∣ 4 * a^2 * k + t₀`) for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_four_dvd_add_and_dvd_four_sq_add_t₀ {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ a k r : ℕ, 1 ≤ t₀ ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      t₀ ∣ n * n ∧ 4 * a * k ∣ n + r ∧ r ∣ 4 * a * a * k + t₀ := by
  rw [hasPosSol_iff_four_mul_sub_dvd_four_sq_add_t₀ hn2]
  constructor
  · rintro ⟨t₀, a, k, w, ht₀, ha, hk, hw, ht₀_dvd, hlt, hdvd⟩
    set r := 4 * a * k * w - n
    have hr_pos : 1 ≤ r := by omega
    have hr_eq : n + r = 4 * a * k * w := by omega
    exact ⟨t₀, a, k, r, ht₀, ha, hk, hr_pos, ht₀_dvd, ⟨w, hr_eq⟩, hdvd⟩
  · rintro ⟨t₀, a, k, r, ht₀, ha, hk, hr, ht₀_dvd, ⟨w, hw_eq⟩, hdvd⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hlt : n < 4 * a * k * w := by omega
    have hsub : 4 * a * k * w - n = r := by omega
    refine ⟨t₀, a, k, w, ht₀, ha, hk, hw_pos, ht₀_dvd, hlt, ?_⟩
    rwa [hsub]

/-- Universal Auxiliary-Free Product-Divisor Equivalence for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `H, a, b ≥ 1` such that
`4 * a * b ∣ n * (n + H)` and `4 * a * b * H ∣ n * (n + H) * (a + b)`. -/
theorem hasPosSol_iff_dvd_mul_add_and_dvd_mul_sum {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ H a b : ℕ, 1 ≤ H ∧ 1 ≤ a ∧ 1 ≤ b ∧
      4 * a * b ∣ n * (n + H) ∧ 4 * a * b * H ∣ n * (n + H) * (a + b) := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_dvd_mul_add hn2]
  constructor
  · rintro ⟨s₀, h, a, b, hs₀, hh, ha, hb, ⟨w, hw⟩, ⟨k, hk⟩⟩
    set H := s₀ * h
    have hH_pos : 1 ≤ H := Nat.mul_pos hs₀ hh
    refine ⟨H, a, b, hH_pos, ha, hb, ⟨s₀ * k, ?_⟩, ⟨k * w, ?_⟩⟩
    · calc n * (n + H) = 4 * s₀ * a * b * k := hk
        _ = 4 * a * b * (s₀ * k) := by ring
    · calc n * (n + H) * (a + b) = (4 * s₀ * a * b * k) * (h * w) := by rw [hk, hw]
        _ = 4 * a * b * (s₀ * h) * (k * w) := by ring
  · rintro ⟨H, a, b, hH, ha, hb, ⟨K, hK⟩, ⟨W, hW⟩⟩
    have hK_pos : 1 ≤ K := by
      have : 1 ≤ n * (n + H) := Nat.mul_pos hn (by omega)
      rcases K with _ | K <;> omega
    have h4ab_pos : 0 < 4 * a * b := by positivity
    have hHW_mul : (4 * a * b) * (K * (a + b)) = (4 * a * b) * (H * W) := by
      calc (4 * a * b) * (K * (a + b)) = (4 * a * b * K) * (a + b) := by ring
        _ = n * (n + H) * (a + b) := by rw [← hK]
        _ = 4 * a * b * H * W := hW
        _ = (4 * a * b) * (H * W) := by ring
    have hH_dvd : H * W = K * (a + b) :=
      (Nat.eq_of_mul_eq_mul_left h4ab_pos hHW_mul).symm
    have hg_pos : 0 < Nat.gcd H K := Nat.gcd_pos_of_pos_left K hH
    obtain ⟨s₀, h, k, hs₀_pos, hc_hk, hh_eq, hk_eq⟩ := Nat.exists_coprime' hg_pos
    have hh_pos : 1 ≤ h := by rcases h with _ | h <;> omega
    have hs₀_mul : s₀ * (h * W) = s₀ * (k * (a + b)) := by
      calc s₀ * (h * W) = (h * s₀) * W := by ring
        _ = H * W := by rw [← hh_eq]
        _ = K * (a + b) := hH_dvd
        _ = (k * s₀) * (a + b) := by rw [hk_eq]
        _ = s₀ * (k * (a + b)) := by ring
    have hh_dvd_kab : h ∣ k * (a + b) := ⟨W, (Nat.eq_of_mul_eq_mul_left hs₀_pos hs₀_mul).symm⟩
    have hh_dvd_ab : h ∣ a + b := hc_hk.dvd_of_dvd_mul_left hh_dvd_kab
    refine ⟨s₀, h, a, b, hs₀_pos, hh_pos, ha, hb, hh_dvd_ab, ⟨k, ?_⟩⟩
    calc n * (n + s₀ * h) = n * (n + h * s₀) := by ring
      _ = n * (n + H) := by rw [← hh_eq]
      _ = 4 * a * b * K := hK
      _ = 4 * a * b * (k * s₀) := by rw [hk_eq]
      _ = 4 * s₀ * a * b * k := by ring

/-- Universal Auxiliary-Free Linear-in-`(H, K)` Equivalence
(`K ∣ H * W ∧ (4 * a * W - n) * H = 4 * a^2 * K + n^2`) for all odd `n` (`n % 2 = 1`).
Remarkably, no auxiliary divisor `t₀ ∣ n^2`, no `b`, no `Δ`, and no parity condition is needed! -/
theorem hasPosSol_iff_four_mul_sub_mul_eq_four_sq_add_nsq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a W H K : ℕ, 1 ≤ a ∧ 1 ≤ W ∧ 1 ≤ H ∧ 1 ≤ K ∧
      n < 4 * a * W ∧ K ∣ H * W ∧ (4 * a * W - n) * H = 4 * a * a * K + n * n := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_dvd_mul_add_and_dvd_mul_sum hn2]
  constructor
  · rintro ⟨H, a, b, hH, ha, hb, ⟨K, hK⟩, ⟨W, hW⟩⟩
    have hK_pos : 1 ≤ K := by
      have : 1 ≤ n * (n + H) := Nat.mul_pos hn (by omega)
      rcases K with _ | K <;> omega
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ n * (n + H) * (a + b) := Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega)
      rcases W with _ | W <;> omega
    have h4ab_pos : 0 < 4 * a * b := by positivity
    have hHW_mul : (4 * a * b) * (H * W) = (4 * a * b) * (K * (a + b)) := by
      calc (4 * a * b) * (H * W) = 4 * a * b * H * W := by ring
        _ = n * (n + H) * (a + b) := hW.symm
        _ = (4 * a * b * K) * (a + b) := by rw [hK]
        _ = (4 * a * b) * (K * (a + b)) := by ring
    have hHW_eq : H * W = K * (a + b) :=
      Nat.eq_of_mul_eq_mul_left h4ab_pos hHW_mul
    have hid : H * (4 * a * W) = H * n + (4 * a * a * K + n * n) := by
      calc H * (4 * a * W) = 4 * a * (H * W) := by ring
        _ = 4 * a * (K * (a + b)) := by rw [hHW_eq]
        _ = 4 * a * a * K + 4 * a * b * K := by ring
        _ = 4 * a * a * K + n * (n + H) := by rw [← hK]
        _ = H * n + (4 * a * a * K + n * n) := by ring
    have hlt : n < 4 * a * W := by
      have : 1 ≤ n * n := Nat.mul_pos hn hn
      have : H * n < H * (4 * a * W) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hsub_eq : (4 * a * W - n) * H = 4 * a * a * K + n * n := by
      have h1 : (4 * a * W - n) * H + n * H = (4 * a * W) * H := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    exact ⟨a, W, H, K, ha, hW_pos, hH, hK_pos, hlt, ⟨a + b, hHW_eq⟩, hsub_eq⟩
  · rintro ⟨a, W, H, K, ha, hW, hH, hK, hlt, ⟨M, hM_eq⟩, hsub_eq⟩
    have hid : (4 * a * K) * M = (4 * a * K) * a + n * (n + H) := by
      have h1 : (4 * a * W - n) * H + n * H = (4 * a * W) * H := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : (4 * a * W) * H = 4 * a * (H * W) := by ring
      rw [hM_eq] at h2
      linarith
    have hnH_pos : 1 ≤ n * (n + H) := Nat.mul_pos hn (by omega)
    have ha_lt : a < M := by
      have : (4 * a * K) * a < (4 * a * K) * M := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := M - a
    have hb_pos : 1 ≤ b := by omega
    have hsum : a + b = M := by omega
    have hnh_eq : n * (n + H) = 4 * a * b * K := by
      have : (4 * a * K) * (a + b) = (4 * a * K) * a + n * (n + H) := by
        rw [hsum, hid]
      linarith
    refine ⟨H, a, b, hH, ha, hb_pos, ⟨K, hnh_eq⟩, ⟨W, ?_⟩⟩
    calc n * (n + H) * (a + b) = (4 * a * b * K) * M := by rw [hnh_eq, hsum]
      _ = 4 * a * b * (K * M) := by ring
      _ = 4 * a * b * (H * W) := by rw [← hM_eq]
      _ = 4 * a * b * H * W := by ring

/-- Universal Auxiliary-Free Factor-16 Linear-in-`(H, K)` Equivalence
(`K ∣ H * W ∧ (8 * a₁ * W - n) * H = 16 * a₁^2 * K + n^2`) for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_mul_sub_mul_eq_sixteen_sq_add_nsq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a₁ W H K : ℕ, 1 ≤ a₁ ∧ 1 ≤ W ∧ 1 ≤ H ∧ 1 ≤ K ∧
      n < 8 * a₁ * W ∧ K ∣ H * W ∧ (8 * a₁ * W - n) * H = 16 * a₁ * a₁ * K + n * n := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_mul_sub_dvd_sixteen_sq_add_t₀ hn2] at hsol
    obtain ⟨t₀, a₁, k, w, ht₀, ha₁, hk, hw, ⟨s₀, hs₀⟩, hlt, ⟨h, hh_eq⟩⟩ := hsol
    have hs₀_pos : 1 ≤ s₀ := by
      have : 1 ≤ n * n := Nat.mul_pos hn hn
      rcases s₀ with _ | s₀ <;> omega
    have hh_pos : 1 ≤ h := by rcases h with _ | h <;> omega
    set W := k * w
    set H := s₀ * h
    set K := s₀ * k
    have hW_pos : 1 ≤ W := Nat.mul_pos hk hw
    have hH_pos : 1 ≤ H := Nat.mul_pos hs₀_pos hh_pos
    have hK_pos : 1 ≤ K := Nat.mul_pos hs₀_pos hk
    have h8W : 8 * a₁ * W = 8 * a₁ * k * w := by ring
    refine ⟨a₁, W, H, K, ha₁, hW_pos, hH_pos, hK_pos, by rwa [h8W], ⟨h * w, by ring⟩, ?_⟩
    calc (8 * a₁ * W - n) * H = s₀ * ((8 * a₁ * k * w - n) * h) := by rw [h8W]; ring
      _ = s₀ * (16 * a₁ * a₁ * k + t₀) := by rw [hh_eq]
      _ = 16 * a₁ * a₁ * (s₀ * k) + t₀ * s₀ := by ring
      _ = 16 * a₁ * a₁ * K + n * n := by rw [← hs₀]
  · rintro ⟨a₁, W, H, K, ha₁, hW, hH, hK, hlt, hK_dvd, hsub_eq⟩
    rw [hasPosSol_iff_four_mul_sub_mul_eq_four_sq_add_nsq hn2]
    have h8W : 4 * (2 * a₁) * W = 8 * a₁ * W := by ring
    refine ⟨2 * a₁, W, H, K, by omega, hW, hH, hK, by rwa [h8W], hK_dvd, ?_⟩
    calc (4 * (2 * a₁) * W - n) * H = (8 * a₁ * W - n) * H := by rw [h8W]
      _ = 16 * a₁ * a₁ * K + n * n := hsub_eq
      _ = 4 * (2 * a₁) * (2 * a₁) * K + n * n := by ring

/-- Universal Three-Divisor Single-Divisibility Equivalence (`(4 * a * c * k - v) ∣ u * a + w * c`)
for all `n ≥ 1` (prime or composite, even or odd). -/
theorem hasPosSol_iff_three_divisors_mul_sub_dvd {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ u v w a c k : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧
      v < 4 * a * c * k ∧ (4 * a * c * k - v) ∣ u * a + w * c := by
  rw [hasPosSol_iff_three_divisors_linear hn]
  constructor
  · rintro ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hud, hvd, hwd, hlin⟩
    have hu_pos : 1 ≤ u * a := Nat.mul_pos hu ha
    have hlt : v < 4 * a * c * k := by
      have : v * b < (4 * a * c * k) * b := by
        have : (4 * a * c * k) * b = 4 * a * b * c * k := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨u, v, w, a, c, k, hu, hv, hw, ha, hc, hk, hud, hvd, hwd, hlt, ⟨b, ?_⟩⟩
    have h1 : (4 * a * c * k - v) * b + v * b = 4 * a * b * c * k := by
      calc (4 * a * c * k - v) * b + v * b = (4 * a * c * k) * b := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 4 * a * b * c * k := by ring
    omega
  · rintro ⟨u, v, w, a, c, k, hu, hv, hw, ha, hc, hk, hud, hvd, hwd, hlt, ⟨b, hb_eq⟩⟩
    have hu_pos : 1 ≤ u * a := Nat.mul_pos hu ha
    have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
    refine ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb_pos, hc, hk, hud, hvd, hwd, ?_⟩
    have h1 : (4 * a * c * k - v) * b + v * b = 4 * a * b * c * k := by
      calc (4 * a * c * k - v) * b + v * b = (4 * a * c * k) * b := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 4 * a * b * c * k := by ring
    omega

/-- Universal Factor-8 Three-Divisor Single-Divisibility Equivalence
(`(8 * a₁ * c * k - u) ∣ 2 * v * a₁ + w * c`) for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_three_divisors_eight_mul_sub_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ u v w a₁ c k : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ a₁ ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧
      u < 8 * a₁ * c * k ∧ (8 * a₁ * c * k - u) ∣ 2 * v * a₁ + w * c := by
  rw [hasPosSol_iff_three_divisors_eight_linear hn2]
  constructor
  · rintro ⟨u, v, w, a, a₁, c, k, hu, hv, hw, ha, ha₁, hc, hk, hud, hvd, hwd, hlin⟩
    have hv_pos : 1 ≤ 2 * v * a₁ := Nat.mul_pos (Nat.mul_pos (by omega) hv) ha₁
    have hlt : u < 8 * a₁ * c * k := by
      have : u * a < (8 * a₁ * c * k) * a := by
        have : (8 * a₁ * c * k) * a = 8 * a * a₁ * c * k := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨u, v, w, a₁, c, k, hu, hv, hw, ha₁, hc, hk, hud, hvd, hwd, hlt, ⟨a, ?_⟩⟩
    have h1 : (8 * a₁ * c * k - u) * a + u * a = 8 * a * a₁ * c * k := by
      calc (8 * a₁ * c * k - u) * a + u * a = (8 * a₁ * c * k) * a := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 8 * a * a₁ * c * k := by ring
    omega
  · rintro ⟨u, v, w, a₁, c, k, hu, hv, hw, ha₁, hc, hk, hud, hvd, hwd, hlt, ⟨a, ha_eq⟩⟩
    have hv_pos : 1 ≤ 2 * v * a₁ := Nat.mul_pos (Nat.mul_pos (by omega) hv) ha₁
    have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
    refine ⟨u, v, w, a, a₁, c, k, hu, hv, hw, ha_pos, ha₁, hc, hk, hud, hvd, hwd, ?_⟩
    have h1 : (8 * a₁ * c * k - u) * a + u * a = 8 * a * a₁ * c * k := by
      calc (8 * a₁ * c * k - u) * a + u * a = (8 * a₁ * c * k) * a := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 8 * a * a₁ * c * k := by ring
    omega

/-- Universal Odd-Sum Factor-8 Remainder Divisibility Equivalence
(`b % 2 = 1 ∧ 8 * a₁ ∣ n + r ∧ (r * b - 2 * n * a₁) ∣ n * b * (n + r)`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_odd_mul_sub_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a₁ b r : ℕ, 1 ≤ a₁ ∧ 1 ≤ b ∧ 1 ≤ r ∧
      b % 2 = 1 ∧ 8 * a₁ ∣ n + r ∧ 2 * n * a₁ < r * b ∧
      (r * b - 2 * n * a₁) ∣ n * b * (n + r) := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_sum_odd_dvd hn2]
  constructor
  · rintro ⟨g, c₁, c₂, hg, hc₁, hc₂, hpar, hlt, hdvd⟩
    have hc_split : ∃ a₁ b : ℕ, 1 ≤ a₁ ∧ 1 ≤ b ∧ b % 2 = 1 ∧
        2 * a₁ + b = c₁ + c₂ ∧ 8 * g * a₁ * b = 4 * g * c₁ * c₂ := by
      have : c₁ % 2 = 0 ∨ c₂ % 2 = 0 := by omega
      rcases this with hc₁_even | hc₂_even
      · refine ⟨c₁ / 2, c₂, by omega, hc₂, by omega, by omega, ?_⟩
        have h2 : 2 * (c₁ / 2) = c₁ := by omega
        calc 8 * g * (c₁ / 2) * c₂ = 4 * g * (2 * (c₁ / 2)) * c₂ := by ring
          _ = 4 * g * c₁ * c₂ := by rw [h2]
      · refine ⟨c₂ / 2, c₁, by omega, hc₁, by omega, by omega, ?_⟩
        have h2 : 2 * (c₂ / 2) = c₂ := by omega
        calc 8 * g * (c₂ / 2) * c₁ = 4 * g * c₁ * (2 * (c₂ / 2)) := by ring
          _ = 4 * g * c₁ * c₂ := by rw [h2]
    obtain ⟨a₁, b, ha₁, hb, hb_odd, hsum, hprod⟩ := hc_split
    have hlt_r : n < 8 * g * a₁ := by
      have hna_pos : 1 ≤ 2 * n * a₁ := Nat.mul_pos (Nat.mul_pos (by omega) hn) ha₁
      have : n * b < (8 * g * a₁) * b := by
        have hlt' : n * (2 * a₁ + b) < 8 * g * a₁ * b := by rwa [hsum, hprod]
        have : n * (2 * a₁ + b) = 2 * n * a₁ + n * b := by ring
        have : (8 * g * a₁) * b = 8 * g * a₁ * b := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set r := 8 * g * a₁ - n
    have hr_pos : 1 ≤ r := by omega
    have hr_eq : n + r = 8 * a₁ * g := by
      have : 8 * g * a₁ = 8 * a₁ * g := by ring
      omega
    have hsub_eq : r * b - 2 * n * a₁ = 4 * g * c₁ * c₂ - n * (c₁ + c₂) := by
      have h1 : r * b + n * b = 8 * g * a₁ * b := by
        calc r * b + n * b = (r + n) * b := (Nat.add_mul r n b).symm
          _ = 8 * g * a₁ * b := by
            have : r + n = 8 * g * a₁ := by omega
            rw [this]
      have h2 : n * (c₁ + c₂) = 2 * n * a₁ + n * b := by
        rw [← hsum]; ring
      omega
    have hlt_rb : 2 * n * a₁ < r * b := by omega
    set L₀ := r * b - 2 * n * a₁
    have hL₀_dvd : L₀ ∣ n * n * (2 * a₁ + b) := by
      rwa [hsub_eq, hsum]
    have hid : n * b * (n + r) = n * n * (2 * a₁ + b) + n * L₀ := by
      have h1 : L₀ + 2 * n * a₁ = r * b := by omega
      calc n * b * (n + r) = n * n * b + n * (r * b) := by ring
        _ = n * n * b + n * (L₀ + 2 * n * a₁) := by rw [h1]
        _ = n * n * (2 * a₁ + b) + n * L₀ := by ring
    refine ⟨a₁, b, r, ha₁, hb, hr_pos, hb_odd, ⟨g, hr_eq⟩, hlt_rb, ?_⟩
    rw [hid]
    exact Nat.dvd_add hL₀_dvd (dvd_mul_left L₀ n)
  · rintro ⟨a₁, b, r, ha₁, hb, hr, hb_odd, ⟨g, hr_eq⟩, hlt_rb, hdvd⟩
    have hg_pos : 1 ≤ g := by rcases g with _ | g <;> omega
    set L₀ := r * b - 2 * n * a₁
    have h1 : L₀ + 2 * n * a₁ = r * b := by omega
    have hid : n * b * (n + r) = n * n * (2 * a₁ + b) + n * L₀ := by
      calc n * b * (n + r) = n * n * b + n * (r * b) := by ring
        _ = n * n * b + n * (L₀ + 2 * n * a₁) := by rw [h1]
        _ = n * n * (2 * a₁ + b) + n * L₀ := by ring
    have hL₀_dvd_sum : L₀ ∣ n * n * (2 * a₁ + b) + n * L₀ := by
      rwa [← hid]
    have hL₀_dvd : L₀ ∣ n * n * (2 * a₁ + b) :=
      (Nat.dvd_add_left (dvd_mul_left L₀ n)).mp hL₀_dvd_sum
    have hrb_eq : r * b + n * b = 4 * g * (2 * a₁) * b := by
      calc r * b + n * b = (n + r) * b := by ring
        _ = (8 * a₁ * g) * b := by rw [hr_eq]
        _ = 4 * g * (2 * a₁) * b := by ring
    have hsub_eq : 4 * g * (2 * a₁) * b - n * (2 * a₁ + b) = L₀ := by
      have : n * (2 * a₁ + b) = 2 * n * a₁ + n * b := by ring
      omega
    refine ⟨g, 2 * a₁, b, hg_pos, by omega, hb, by omega, by omega, ?_⟩
    rwa [hsub_eq]

/-- Universal Symmetric Factor-8 Three-Divisor Single-Divisibility Equivalence
(`2 * (4 * a * c * k - v) ∣ u * a + w * c`) for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_three_divisors_two_mul_four_mul_sub_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ u v w a c k : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
      1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ n ∧ v ∣ n ∧ w ∣ n ∧
      v < 4 * a * c * k ∧ 2 * (4 * a * c * k - v) ∣ u * a + w * c := by
  rw [hasPosSol_iff_three_divisors_eight_linear hn2]
  constructor
  · rintro ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb, hc, hk, hud, hvd, hwd, hlin⟩
    have hu_pos : 1 ≤ u * a := Nat.mul_pos hu ha
    have hlt : v < 4 * a * c * k := by
      have : v * (2 * b) < (4 * a * c * k) * (2 * b) := by
        have : (4 * a * c * k) * (2 * b) = 8 * a * b * c * k := by ring
        have : v * (2 * b) = 2 * v * b := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨u, v, w, a, c, k, hu, hv, hw, ha, hc, hk, hud, hvd, hwd, hlt, ⟨b, ?_⟩⟩
    have h1 : 2 * (4 * a * c * k - v) * b + 2 * v * b = 8 * a * b * c * k := by
      calc 2 * (4 * a * c * k - v) * b + 2 * v * b
          = 2 * ((4 * a * c * k - v) + v) * b := by ring
        _ = 2 * (4 * a * c * k) * b := by rw [Nat.sub_add_cancel (by omega)]
        _ = 8 * a * b * c * k := by ring
    omega
  · rintro ⟨u, v, w, a, c, k, hu, hv, hw, ha, hc, hk, hud, hvd, hwd, hlt, ⟨b, hb_eq⟩⟩
    have hu_pos : 1 ≤ u * a := Nat.mul_pos hu ha
    have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
    refine ⟨u, v, w, a, b, c, k, hu, hv, hw, ha, hb_pos, hc, hk, hud, hvd, hwd, ?_⟩
    have h1 : 2 * (4 * a * c * k - v) * b + 2 * v * b = 8 * a * b * c * k := by
      calc 2 * (4 * a * c * k - v) * b + 2 * v * b
          = 2 * ((4 * a * c * k - v) + v) * b := by ring
        _ = 2 * (4 * a * c * k) * b := by rw [Nat.sub_add_cancel (by omega)]
        _ = 8 * a * b * c * k := by ring
    omega

/-- Universal Factor-8 Two-Variable Divisibility Equivalence
(`(8 * x₁ * y₁ - n * (x₁ + y₁)) ∣ 2 * n * x₁ * y₁`) for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_mul_sub_dvd_prod {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ x₁ y₁ : ℕ, 1 ≤ x₁ ∧ 1 ≤ y₁ ∧
      n * (x₁ + y₁) < 8 * x₁ * y₁ ∧ (8 * x₁ * y₁ - n * (x₁ + y₁)) ∣ 2 * n * x₁ * y₁ := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := hsol
    obtain ⟨x', g, c₁, c₂, hx', hg, hc₁, hc₂, _hc₁₂, hpar, hpoly'⟩ :=
      exists_odd_sum_pair_of_poly hn2 hx hy hz hpoly
    have hc_split : ∃ a₁ b : ℕ, 1 ≤ a₁ ∧ 1 ≤ b ∧ b % 2 = 1 ∧
        2 * a₁ + b = c₁ + c₂ ∧ 2 * g * a₁ * (g * b) = (g * c₁) * (g * c₂) ∧
        2 * g * a₁ + g * b = g * c₁ + g * c₂ := by
      have : c₁ % 2 = 0 ∨ c₂ % 2 = 0 := by omega
      rcases this with hc₁_even | hc₂_even
      · refine ⟨c₁ / 2, c₂, by omega, hc₂, by omega, by omega, ?_, ?_⟩
        · have h2 : 2 * (c₁ / 2) = c₁ := by omega
          calc 2 * g * (c₁ / 2) * (g * c₂) = (g * (2 * (c₁ / 2))) * (g * c₂) := by ring
            _ = (g * c₁) * (g * c₂) := by rw [h2]
        · have h2 : 2 * (c₁ / 2) = c₁ := by omega
          calc 2 * g * (c₁ / 2) + g * c₂ = g * (2 * (c₁ / 2)) + g * c₂ := by ring
            _ = g * c₁ + g * c₂ := by rw [h2]
      · refine ⟨c₂ / 2, c₁, by omega, hc₁, by omega, by omega, ?_, ?_⟩
        · have h2 : 2 * (c₂ / 2) = c₂ := by omega
          calc 2 * g * (c₂ / 2) * (g * c₁) = (g * c₁) * (g * (2 * (c₂ / 2))) := by ring
            _ = (g * c₁) * (g * c₂) := by rw [h2]
        · have h2 : 2 * (c₂ / 2) = c₂ := by omega
          calc 2 * g * (c₂ / 2) + g * c₁ = g * c₁ + g * (2 * (c₂ / 2)) := by ring
            _ = g * c₁ + g * c₂ := by rw [h2]
    obtain ⟨a₁, b, ha₁, hb, hb_odd, hsum_c, hprod_g, hsum_g⟩ := hc_split
    have hpoly_ab : 4 * x' * (2 * g * a₁) * (g * b) =
        n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := by
      calc 4 * x' * (2 * g * a₁) * (g * b)
          = 4 * x' * (2 * g * a₁ * (g * b)) := by ring
        _ = 4 * x' * ((g * c₁) * (g * c₂)) := by rw [hprod_g]
        _ = 4 * x' * (g * c₁) * (g * c₂) := by ring
        _ = n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂)) := hpoly'
        _ = n * (x' * (g * c₁ + g * c₂) + (g * c₁) * (g * c₂)) := by ring
        _ = n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := by rw [← hsum_g, ← hprod_g]
    have hrel_g : g * (8 * x' * g * a₁ * b) = g * (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) := by
      calc g * (8 * x' * g * a₁ * b) = 4 * x' * (2 * g * a₁) * (g * b) := by ring
        _ = n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := hpoly_ab
        _ = g * (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) := by ring
    have hrel : 8 * x' * g * a₁ * b = n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b) :=
      Nat.eq_of_mul_eq_mul_left hg hrel_g
    have hx'_even : x' % 2 = 0 := by
      by_contra hx'_odd
      obtain ⟨kn, hkn⟩ : 2 ∣ n - 1 := by omega
      obtain ⟨kx, hkx⟩ : 2 ∣ x' - 1 := by omega
      obtain ⟨kb, hkb⟩ : 2 ∣ b - 1 := by omega
      have hn_e : n = 2 * kn + 1 := by omega
      have hx_e : x' = 2 * kx + 1 := by omega
      have hb_e : b = 2 * kb + 1 := by omega
      have hlhs : (8 * x' * g * a₁ * b) % 2 = 0 := by
        have : 8 * x' * g * a₁ * b = 2 * (4 * x' * g * a₁ * b) := by ring
        omega
      have hrhs : (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) % 2 = 1 := by
        have : n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b) =
            2 * (kn * ((2 * kx + 1) * (2 * a₁ + 2 * kb + 1) + 2 * g * a₁ * (2 * kb + 1)) +
              kx * (2 * a₁ + 2 * kb + 1) + a₁ + kb + g * a₁ * (2 * kb + 1)) + 1 := by
          rw [hn_e, hx_e, hb_e]; ring
        omega
      omega
    set x₁ := x' / 2
    set y₁ := g * a₁
    have hx₁_pos : 1 ≤ x₁ := by omega
    have hy₁_pos : 1 ≤ y₁ := Nat.mul_pos hg ha₁
    have hx'_eq : x' = 2 * x₁ := by omega
    have hgb_pos : 1 ≤ g * b := Nat.mul_pos hg hb
    have hpoly_xy : 2 * ((8 * x₁ * y₁) * (g * b)) =
        2 * (n * (x₁ + y₁) * (g * b) + 2 * n * x₁ * y₁) := by
      calc 2 * ((8 * x₁ * y₁) * (g * b))
          = 4 * (2 * x₁) * (2 * g * a₁) * (g * b) := by ring
        _ = 4 * x' * (2 * g * a₁) * (g * b) := by rw [← hx'_eq]
        _ = n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := hpoly_ab
        _ = n * ((2 * x₁) * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := by rw [hx'_eq]
        _ = 2 * (n * (x₁ + y₁) * (g * b) + 2 * n * x₁ * y₁) := by ring
    have hid_xy : (8 * x₁ * y₁) * (g * b) = n * (x₁ + y₁) * (g * b) + 2 * n * x₁ * y₁ :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hpoly_xy
    have h2nxy_pos : 1 ≤ 2 * n * x₁ * y₁ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn) hx₁_pos) hy₁_pos
    have hlt_xy : n * (x₁ + y₁) < 8 * x₁ * y₁ := by
      have : (n * (x₁ + y₁)) * (g * b) < (8 * x₁ * y₁) * (g * b) := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨x₁, y₁, hx₁_pos, hy₁_pos, hlt_xy, ⟨g * b, ?_⟩⟩
    have hsub : (8 * x₁ * y₁ - n * (x₁ + y₁)) * (g * b) + n * (x₁ + y₁) * (g * b) =
        (8 * x₁ * y₁) * (g * b) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  · rintro ⟨x₁, y₁, hx₁, hy₁, hlt, ⟨z, hz_eq⟩⟩
    have h2nxy_pos : 1 ≤ 2 * n * x₁ * y₁ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn) hx₁) hy₁
    have hz_pos : 1 ≤ z := by rcases z with _ | z <;> omega
    rw [hasPosSol_iff_poly n hn]
    refine ⟨2 * x₁, 2 * y₁, z, by omega, by omega, hz_pos, ?_⟩
    have hsub : (8 * x₁ * y₁ - n * (x₁ + y₁)) * z + n * (x₁ + y₁) * z = 8 * x₁ * y₁ * z := by
      calc (8 * x₁ * y₁ - n * (x₁ + y₁)) * z + n * (x₁ + y₁) * z
          = (8 * x₁ * y₁) * z := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 8 * x₁ * y₁ * z := by ring
    have h1 : 8 * x₁ * y₁ * z = 2 * n * x₁ * y₁ + n * (x₁ + y₁) * z := by omega
    calc 4 * (2 * x₁) * (2 * y₁) * z = 2 * (8 * x₁ * y₁ * z) := by ring
      _ = 2 * (2 * n * x₁ * y₁ + n * (x₁ + y₁) * z) := by rw [h1]
      _ = n * ((2 * x₁) * (2 * y₁) + (2 * x₁) * z + (2 * y₁) * z) := by ring

/-- Universal Symmetric Two-Remainder Divisibility Equivalence
(`4 ∣ n + r ∧ 4 ∣ n + Q ∧ 4 * (r * Q - n^2) ∣ n * (n + r) * (n + Q)`)
for all `n ≥ 1` (prime or composite, even or odd). -/
theorem hasPosSol_iff_four_mul_sub_nsq_dvd {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ r Q : ℕ, 1 ≤ r ∧ 1 ≤ Q ∧
      4 ∣ n + r ∧ 4 ∣ n + Q ∧ n * n < r * Q ∧
      4 * (r * Q - n * n) ∣ n * (n + r) * (n + Q) := by
  rw [hasPosSol_iff_four_mul_sub_dvd_prod hn]
  constructor
  · rintro ⟨y, z, hy, hz, hlt, ⟨x, hx_eq⟩⟩
    have hnyz_pos : 1 ≤ n * y * z := Nat.mul_pos (Nat.mul_pos hn hy) hz
    have hlt_y : n < 4 * y := by
      have : n * z < (4 * y) * z := by
        have : n * (y + z) = n * y + n * z := by ring
        have : (4 * y) * z = 4 * y * z := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hlt_z : n < 4 * z := by
      have : n * y < (4 * z) * y := by
        have : n * (y + z) = n * y + n * z := by ring
        have : (4 * z) * y = 4 * y * z := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set r := 4 * y - n
    set Q := 4 * z - n
    have hr_pos : 1 ≤ r := by omega
    have hQ_pos : 1 ≤ Q := by omega
    have hr_eq : n + r = 4 * y := by omega
    have hQ_eq : n + Q = 4 * z := by omega
    have hrQ_id : r * Q = 4 * (4 * y * z - n * (y + z)) + n * n := by
      have h1 : (r + n) * (Q + n) = 4 * (4 * y * z) := by
        have hr' : r + n = 4 * y := by omega
        have hQ' : Q + n = 4 * z := by omega
        rw [hr', hQ']; ring
      have h3 : r + Q + 2 * n = 4 * (y + z) := by omega
      have h4 : (r + n) * (Q + n) + n * n = r * Q + 4 * (n * (y + z)) := by
        calc (r + n) * (Q + n) + n * n = r * Q + n * (r + Q + 2 * n) := by ring
          _ = r * Q + n * (4 * (y + z)) := by rw [h3]
          _ = r * Q + 4 * (n * (y + z)) := by ring
      omega
    have hlt_rQ : n * n < r * Q := by omega
    have hsub_rQ : r * Q - n * n = 4 * (4 * y * z - n * (y + z)) := by omega
    refine ⟨r, Q, hr_pos, hQ_pos, ⟨y, hr_eq⟩, ⟨z, hQ_eq⟩, hlt_rQ, ⟨x, ?_⟩⟩
    calc n * (n + r) * (n + Q) = n * (4 * y) * (4 * z) := by rw [hr_eq, hQ_eq]
      _ = 16 * (n * y * z) := by ring
      _ = 16 * ((4 * y * z - n * (y + z)) * x) := by rw [hx_eq]
      _ = 4 * (4 * (4 * y * z - n * (y + z))) * x := by ring
      _ = 4 * (r * Q - n * n) * x := by rw [← hsub_rQ]
  · rintro ⟨r, Q, hr, hQ, ⟨y, hy_eq⟩, ⟨z, hz_eq⟩, hlt_rQ, ⟨x, hx_eq⟩⟩
    have hy_pos : 1 ≤ y := by rcases y with _ | y <;> omega
    have hz_pos : 1 ≤ z := by rcases z with _ | z <;> omega
    have h4 : (r + n) * (Q + n) + n * n = r * Q + 4 * (n * (y + z)) := by
      have h3 : r + Q + 2 * n = 4 * (y + z) := by omega
      calc (r + n) * (Q + n) + n * n = r * Q + n * (r + Q + 2 * n) := by ring
        _ = r * Q + n * (4 * (y + z)) := by rw [h3]
        _ = r * Q + 4 * (n * (y + z)) := by ring
    have h1 : (r + n) * (Q + n) = 4 * (4 * y * z) := by
      have hr' : r + n = 4 * y := by omega
      have hQ' : Q + n = 4 * z := by omega
      rw [hr', hQ']; ring
    have hlt : n * (y + z) < 4 * y * z := by omega
    have hsub_rQ : r * Q - n * n = 4 * (4 * y * z - n * (y + z)) := by omega
    refine ⟨y, z, hy_pos, hz_pos, hlt, ⟨x, ?_⟩⟩
    have h16 : 16 * (n * y * z) = 16 * ((4 * y * z - n * (y + z)) * x) := by
      calc 16 * (n * y * z) = n * (4 * y) * (4 * z) := by ring
        _ = n * (n + r) * (n + Q) := by rw [← hy_eq, ← hz_eq]
        _ = 4 * (r * Q - n * n) * x := hx_eq
        _ = 4 * (4 * (4 * y * z - n * (y + z))) * x := by rw [hsub_rQ]
        _ = 16 * ((4 * y * z - n * (y + z)) * x) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 16) h16

/-- Universal Factor-8 Divisor-Sum Equivalence on `n * x₁`
(`n < 8 * x₁ ∧ d₁ ∣ n * x₁ ∧ d₂ ∣ n * x₁ ∧ (8 * x₁ - n) ∣ 2 * d₁ + d₂`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_dvd_nx_add {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ x₁ d₁ d₂ : ℕ, 1 ≤ x₁ ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ ∧
      n < 8 * x₁ ∧ d₁ ∣ n * x₁ ∧ d₂ ∣ n * x₁ ∧ (8 * x₁ - n) ∣ 2 * d₁ + d₂ := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := hsol
    obtain ⟨x', g, c₁, c₂, hx', hg, hc₁, hc₂, hc₁₂, hpar, hpoly'⟩ :=
      exists_odd_sum_pair_of_poly hn2 hx hy hz hpoly
    have hc_split : ∃ a₁ b : ℕ, 1 ≤ a₁ ∧ 1 ≤ b ∧ b % 2 = 1 ∧
        Nat.Coprime (2 * a₁) b ∧
        2 * a₁ + b = c₁ + c₂ ∧ 2 * g * a₁ * (g * b) = (g * c₁) * (g * c₂) ∧
        2 * g * a₁ + g * b = g * c₁ + g * c₂ := by
      have : c₁ % 2 = 0 ∨ c₂ % 2 = 0 := by omega
      rcases this with hc₁_even | hc₂_even
      · have h2 : 2 * (c₁ / 2) = c₁ := by omega
        refine ⟨c₁ / 2, c₂, by omega, hc₂, by omega, ?_, by omega, ?_, ?_⟩
        · rw [h2]; exact hc₁₂
        · calc 2 * g * (c₁ / 2) * (g * c₂) = (g * (2 * (c₁ / 2))) * (g * c₂) := by ring
            _ = (g * c₁) * (g * c₂) := by rw [h2]
        · calc 2 * g * (c₁ / 2) + g * c₂ = g * (2 * (c₁ / 2)) + g * c₂ := by ring
            _ = g * c₁ + g * c₂ := by rw [h2]
      · have h2 : 2 * (c₂ / 2) = c₂ := by omega
        refine ⟨c₂ / 2, c₁, by omega, hc₁, by omega, ?_, by omega, ?_, ?_⟩
        · rw [h2]; exact hc₁₂.symm
        · calc 2 * g * (c₂ / 2) * (g * c₁) = (g * c₁) * (g * (2 * (c₂ / 2))) := by ring
            _ = (g * c₁) * (g * c₂) := by rw [h2]
        · calc 2 * g * (c₂ / 2) + g * c₁ = g * c₁ + g * (2 * (c₂ / 2)) := by ring
            _ = g * c₁ + g * c₂ := by rw [h2]
    obtain ⟨a₁, b, ha₁, hb, hb_odd, hcop_ab, _hsum_c, hprod_g, hsum_g⟩ := hc_split
    have hpoly_ab : 4 * x' * (2 * g * a₁) * (g * b) =
        n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := by
      calc 4 * x' * (2 * g * a₁) * (g * b)
          = 4 * x' * (2 * g * a₁ * (g * b)) := by ring
        _ = 4 * x' * ((g * c₁) * (g * c₂)) := by rw [hprod_g]
        _ = 4 * x' * (g * c₁) * (g * c₂) := by ring
        _ = n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂)) := hpoly'
        _ = n * (x' * (g * c₁ + g * c₂) + (g * c₁) * (g * c₂)) := by ring
        _ = n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := by rw [← hsum_g, ← hprod_g]
    have hrel_g : g * (8 * x' * g * a₁ * b) = g * (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) := by
      calc g * (8 * x' * g * a₁ * b) = 4 * x' * (2 * g * a₁) * (g * b) := by ring
        _ = n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := hpoly_ab
        _ = g * (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) := by ring
    have hrel : 8 * x' * g * a₁ * b = n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b) :=
      Nat.eq_of_mul_eq_mul_left hg hrel_g
    have hx'_even : x' % 2 = 0 := by
      by_contra hx'_odd
      obtain ⟨kn, hkn⟩ : 2 ∣ n - 1 := by omega
      obtain ⟨kx, hkx⟩ : 2 ∣ x' - 1 := by omega
      obtain ⟨kb, hkb⟩ : 2 ∣ b - 1 := by omega
      have hn_e : n = 2 * kn + 1 := by omega
      have hx_e : x' = 2 * kx + 1 := by omega
      have hb_e : b = 2 * kb + 1 := by omega
      have hlhs : (8 * x' * g * a₁ * b) % 2 = 0 := by
        have : 8 * x' * g * a₁ * b = 2 * (4 * x' * g * a₁ * b) := by ring
        omega
      have hrhs : (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) % 2 = 1 := by
        have : n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b) =
            2 * (kn * ((2 * kx + 1) * (2 * a₁ + 2 * kb + 1) + 2 * g * a₁ * (2 * kb + 1)) +
              kx * (2 * a₁ + 2 * kb + 1) + a₁ + kb + g * a₁ * (2 * kb + 1)) + 1 := by
          rw [hn_e, hx_e, hb_e]; ring
        omega
      omega
    set x₁ := x' / 2
    have hx₁_pos : 1 ≤ x₁ := by omega
    have hx'_eq : x' = 2 * x₁ := by omega
    have hrel2_mul : 2 * (8 * x₁ * g * a₁ * b) =
        2 * (n * x₁ * (2 * a₁ + b) + n * g * a₁ * b) := by
      calc 2 * (8 * x₁ * g * a₁ * b) = 8 * (2 * x₁) * g * a₁ * b := by ring
        _ = 8 * x' * g * a₁ * b := by rw [← hx'_eq]
        _ = n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b) := hrel
        _ = n * ((2 * x₁) * (2 * a₁ + b) + 2 * g * a₁ * b) := by rw [hx'_eq]
        _ = 2 * (n * x₁ * (2 * a₁ + b) + n * g * a₁ * b) := by ring
    have hrel2 : 8 * x₁ * g * a₁ * b = n * x₁ * (2 * a₁ + b) + n * g * a₁ * b :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hrel2_mul
    have hlt_x₁ : n < 8 * x₁ := by
      have h1 : 1 ≤ n * x₁ * (2 * a₁ + b) :=
        Nat.mul_pos (Nat.mul_pos hn hx₁_pos) (by omega)
      have h2 : n * (g * a₁ * b) < (8 * x₁) * (g * a₁ * b) := by
        have : n * (g * a₁ * b) = n * g * a₁ * b := by ring
        have : (8 * x₁) * (g * a₁ * b) = 8 * x₁ * g * a₁ * b := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have hsub_x₁ : (8 * x₁ - n) * (g * a₁ * b) = n * x₁ * (2 * a₁ + b) := by
      have : (8 * x₁ - n) * (g * a₁ * b) + n * (g * a₁ * b) = 8 * x₁ * g * a₁ * b := by
        calc (8 * x₁ - n) * (g * a₁ * b) + n * (g * a₁ * b)
            = (8 * x₁) * (g * a₁ * b) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          _ = 8 * x₁ * g * a₁ * b := by ring
      have : n * (g * a₁ * b) = n * g * a₁ * b := by ring
      omega
    have hcop_2a₁_sum : Nat.Coprime (2 * a₁) (2 * a₁ + b) :=
      (Nat.coprime_self_add_right (m := 2 * a₁) (n := b)).mpr hcop_ab
    have hcop_a₁_sum : Nat.Coprime a₁ (2 * a₁ + b) :=
      Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ hcop_2a₁_sum
    have hcop_b_sum : Nat.Coprime b (2 * a₁ + b) := by
      rw [add_comm]
      exact (Nat.coprime_self_add_right (m := b) (n := 2 * a₁)).mpr hcop_ab.symm
    have hcop_prod_sum : Nat.Coprime (a₁ * b) (2 * a₁ + b) :=
      Nat.Coprime.mul_left hcop_a₁_sum hcop_b_sum
    have hab_dvd_mul : a₁ * b ∣ (2 * a₁ + b) * (n * x₁) := ⟨(8 * x₁ - n) * g, by
      calc (2 * a₁ + b) * (n * x₁) = n * x₁ * (2 * a₁ + b) := by ring
        _ = (8 * x₁ - n) * (g * a₁ * b) := hsub_x₁.symm
        _ = a₁ * b * ((8 * x₁ - n) * g) := by ring⟩
    obtain ⟨k, hk_eq⟩ := hcop_prod_sum.dvd_of_dvd_mul_left hab_dvd_mul
    have hk_pos : 1 ≤ k := by
      have : 1 ≤ n * x₁ := Nat.mul_pos hn hx₁_pos
      rcases k with _ | k <;> omega
    set d₁ := a₁ * k
    set d₂ := b * k
    have hd₁_pos : 1 ≤ d₁ := Nat.mul_pos ha₁ hk_pos
    have hd₂_pos : 1 ≤ d₂ := Nat.mul_pos hb hk_pos
    have hd₁_dvd : d₁ ∣ n * x₁ := ⟨b, by rw [hk_eq]; ring⟩
    have hd₂_dvd : d₂ ∣ n * x₁ := ⟨a₁, by rw [hk_eq]; ring⟩
    have hab_pos : 0 < a₁ * b := Nat.mul_pos ha₁ hb
    have hsum_d_mul : (a₁ * b) * (2 * d₁ + d₂) = (a₁ * b) * ((8 * x₁ - n) * g) := by
      calc (a₁ * b) * (2 * d₁ + d₂) = (a₁ * b * k) * (2 * a₁ + b) := by ring
        _ = (n * x₁) * (2 * a₁ + b) := by rw [← hk_eq]
        _ = (8 * x₁ - n) * (g * a₁ * b) := hsub_x₁.symm
        _ = (a₁ * b) * ((8 * x₁ - n) * g) := by ring
    have hsum_d : 2 * d₁ + d₂ = (8 * x₁ - n) * g :=
      Nat.eq_of_mul_eq_mul_left hab_pos hsum_d_mul
    exact ⟨x₁, d₁, d₂, hx₁_pos, hd₁_pos, hd₂_pos, hlt_x₁, hd₁_dvd, hd₂_dvd, ⟨g, hsum_d⟩⟩
  · rintro ⟨x₁, d₁, d₂, hx₁, hd₁, hd₂, hlt, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hdvd⟩
    rw [hasPosSol_iff_dvd_nx_add hn]
    have h8x : 4 * (2 * x₁) = 8 * x₁ := by ring
    refine ⟨2 * x₁, 2 * d₁, d₂, by omega, by omega, hd₂, by omega, ⟨q₁, ?_⟩, ⟨2 * q₂, ?_⟩, ?_⟩
    · calc n * (2 * x₁) = 2 * (n * x₁) := by ring
        _ = 2 * (d₁ * q₁) := by rw [hq₁]
        _ = 2 * d₁ * q₁ := by ring
    · calc n * (2 * x₁) = 2 * (n * x₁) := by ring
        _ = 2 * (d₂ * q₂) := by rw [hq₂]
        _ = d₂ * (2 * q₂) := by ring
    · rwa [h8x]

/-- Universal Two-Variable Single-Branch Equivalence
(`n < 4 * y ∧ (4 * y - n) ∣ n * y + L ∧ (4 * y - n) * L ∣ n * y * (n * y + L)`)
for all `n ≥ 1` (prime or composite, even or odd). -/
theorem hasPosSol_iff_two_var_four_mul_sub {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ y L : ℕ, 1 ≤ y ∧ 1 ≤ L ∧
      n < 4 * y ∧ (4 * y - n) ∣ n * y + L ∧ (4 * y - n) * L ∣ n * y * (n * y + L) := by
  rw [hasPosSol_iff_four_mul_sub_dvd_prod hn]
  constructor
  · rintro ⟨x, y, hx, hy, hlt, ⟨z, hz_eq⟩⟩
    have hnxy_pos : 1 ≤ n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
    have hlt_y : n < 4 * y := by
      have : n * x < (4 * y) * x := by
        have : n * (x + y) = n * x + n * y := by ring
        have : (4 * y) * x = 4 * x * y := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set L := 4 * x * y - n * (x + y)
    have hL_pos : 1 ≤ L := by omega
    have hny_L : n * y + L = (4 * y - n) * x := by
      have : (4 * y - n) * x + n * x = 4 * x * y := by
        calc (4 * y - n) * x + n * x = (4 * y) * x := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          _ = 4 * x * y := by ring
      have : n * (x + y) = n * x + n * y := by ring
      omega
    refine ⟨y, L, hy, hL_pos, hlt_y, ⟨x, hny_L⟩, ⟨z, ?_⟩⟩
    calc n * y * (n * y + L) = n * y * ((4 * y - n) * x) := by rw [hny_L]
      _ = (4 * y - n) * (n * x * y) := by ring
      _ = (4 * y - n) * (L * z) := by rw [hz_eq]
      _ = (4 * y - n) * L * z := by ring
  · rintro ⟨y, L, hy, hL, hlt_y, ⟨x, hx_eq⟩, ⟨z, hz_eq⟩⟩
    have hx_pos : 1 ≤ x := by rcases x with _ | x <;> omega
    have hr_pos : 0 < 4 * y - n := by omega
    have hmul : (4 * y - n) * (n * x * y) = (4 * y - n) * (L * z) := by
      calc (4 * y - n) * (n * x * y) = n * y * ((4 * y - n) * x) := by ring
        _ = n * y * (n * y + L) := by rw [← hx_eq]
        _ = (4 * y - n) * L * z := hz_eq
        _ = (4 * y - n) * (L * z) := by ring
    have hLz : n * x * y = L * z := Nat.eq_of_mul_eq_mul_left hr_pos hmul
    have h1 : (4 * y - n) * x + n * x = 4 * x * y := by
      calc (4 * y - n) * x + n * x = (4 * y) * x := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 4 * x * y := by ring
    have h2 : n * (x + y) = n * x + n * y := by ring
    have hlt_xy : n * (x + y) < 4 * x * y := by omega
    have hsub_xy : 4 * x * y - n * (x + y) = L := by omega
    refine ⟨x, y, hx_pos, hy, hlt_xy, ⟨z, ?_⟩⟩
    rwa [hsub_xy]

/-- Universal Factor-8 Two-Variable Single-Branch Equivalence
(`n < 8 * y₁ ∧ (8 * y₁ - n) ∣ n * y₁ + L ∧ (8 * y₁ - n) * L ∣ 2 * n * y₁ * (n * y₁ + L)`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_two_var_eight_mul_sub {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ y₁ L : ℕ, 1 ≤ y₁ ∧ 1 ≤ L ∧
      n < 8 * y₁ ∧ (8 * y₁ - n) ∣ n * y₁ + L ∧
      (8 * y₁ - n) * L ∣ 2 * n * y₁ * (n * y₁ + L) := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_eight_mul_sub_dvd_prod hn2]
  constructor
  · rintro ⟨x₁, y₁, hx₁, hy₁, hlt, ⟨z, hz_eq⟩⟩
    have hnxy_pos : 1 ≤ n * x₁ * y₁ := Nat.mul_pos (Nat.mul_pos hn hx₁) hy₁
    have hlt_y : n < 8 * y₁ := by
      have : n * x₁ < (8 * y₁) * x₁ := by
        have : n * (x₁ + y₁) = n * x₁ + n * y₁ := by ring
        have : (8 * y₁) * x₁ = 8 * x₁ * y₁ := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set L := 8 * x₁ * y₁ - n * (x₁ + y₁)
    have hL_pos : 1 ≤ L := by omega
    have hny_L : n * y₁ + L = (8 * y₁ - n) * x₁ := by
      have : (8 * y₁ - n) * x₁ + n * x₁ = 8 * x₁ * y₁ := by
        calc (8 * y₁ - n) * x₁ + n * x₁ = (8 * y₁) * x₁ := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          _ = 8 * x₁ * y₁ := by ring
      have : n * (x₁ + y₁) = n * x₁ + n * y₁ := by ring
      omega
    refine ⟨y₁, L, hy₁, hL_pos, hlt_y, ⟨x₁, hny_L⟩, ⟨z, ?_⟩⟩
    calc 2 * n * y₁ * (n * y₁ + L) = 2 * n * y₁ * ((8 * y₁ - n) * x₁) := by rw [hny_L]
      _ = (8 * y₁ - n) * (2 * n * x₁ * y₁) := by ring
      _ = (8 * y₁ - n) * (L * z) := by rw [hz_eq]
      _ = (8 * y₁ - n) * L * z := by ring
  · rintro ⟨y₁, L, hy₁, hL, hlt_y, ⟨x₁, hx_eq⟩, ⟨z, hz_eq⟩⟩
    have hx_pos : 1 ≤ x₁ := by rcases x₁ with _ | x₁ <;> omega
    have hr_pos : 0 < 8 * y₁ - n := by omega
    have hmul : (8 * y₁ - n) * (2 * n * x₁ * y₁) = (8 * y₁ - n) * (L * z) := by
      calc (8 * y₁ - n) * (2 * n * x₁ * y₁) = 2 * n * y₁ * ((8 * y₁ - n) * x₁) := by ring
        _ = 2 * n * y₁ * (n * y₁ + L) := by rw [← hx_eq]
        _ = (8 * y₁ - n) * L * z := hz_eq
        _ = (8 * y₁ - n) * (L * z) := by ring
    have hLz : 2 * n * x₁ * y₁ = L * z := Nat.eq_of_mul_eq_mul_left hr_pos hmul
    have h1 : (8 * y₁ - n) * x₁ + n * x₁ = 8 * x₁ * y₁ := by
      calc (8 * y₁ - n) * x₁ + n * x₁ = (8 * y₁) * x₁ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 8 * x₁ * y₁ := by ring
    have h2 : n * (x₁ + y₁) = n * x₁ + n * y₁ := by ring
    have hlt_xy : n * (x₁ + y₁) < 8 * x₁ * y₁ := by omega
    have hsub_xy : 8 * x₁ * y₁ - n * (x₁ + y₁) = L := by omega
    refine ⟨x₁, y₁, hx_pos, hy₁, hlt_xy, ⟨z, ?_⟩⟩
    rwa [hsub_xy]

/-- Universal Symmetric Factor-8 Two-Remainder Divisibility Equivalence
(`8 ∣ n + r ∧ 8 ∣ n + Q ∧ 4 * (r * Q - n^2) ∣ n * (n + r) * (n + Q)`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_mul_sub_nsq_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ r Q : ℕ, 1 ≤ r ∧ 1 ≤ Q ∧
      8 ∣ n + r ∧ 8 ∣ n + Q ∧ n * n < r * Q ∧
      4 * (r * Q - n * n) ∣ n * (n + r) * (n + Q) := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_eight_mul_sub_dvd_prod hn2]
  constructor
  · rintro ⟨x₁, y₁, hx₁, hy₁, hlt, ⟨z, hz_eq⟩⟩
    have hnxy_pos : 1 ≤ 2 * n * x₁ * y₁ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn) hx₁) hy₁
    have hlt_x : n < 8 * x₁ := by
      have : n * y₁ < (8 * x₁) * y₁ := by
        have : n * (x₁ + y₁) = n * x₁ + n * y₁ := by ring
        have : (8 * x₁) * y₁ = 8 * x₁ * y₁ := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hlt_y : n < 8 * y₁ := by
      have : n * x₁ < (8 * y₁) * x₁ := by
        have : n * (x₁ + y₁) = n * x₁ + n * y₁ := by ring
        have : (8 * y₁) * x₁ = 8 * x₁ * y₁ := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set r := 8 * x₁ - n
    set Q := 8 * y₁ - n
    have hr_pos : 1 ≤ r := by omega
    have hQ_pos : 1 ≤ Q := by omega
    have hr_eq : n + r = 8 * x₁ := by omega
    have hQ_eq : n + Q = 8 * y₁ := by omega
    have h1 : (r + n) * (Q + n) = 8 * (8 * x₁ * y₁) := by
      have hr' : r + n = 8 * x₁ := by omega
      have hQ' : Q + n = 8 * y₁ := by omega
      rw [hr', hQ']; ring
    have h4 : (r + n) * (Q + n) + n * n = r * Q + 8 * (n * (x₁ + y₁)) := by
      have h3 : r + Q + 2 * n = 8 * (x₁ + y₁) := by omega
      calc (r + n) * (Q + n) + n * n = r * Q + n * (r + Q + 2 * n) := by ring
        _ = r * Q + n * (8 * (x₁ + y₁)) := by rw [h3]
        _ = r * Q + 8 * (n * (x₁ + y₁)) := by ring
    have hlt_rQ : n * n < r * Q := by omega
    have hsub_rQ : r * Q - n * n = 8 * (8 * x₁ * y₁ - n * (x₁ + y₁)) := by omega
    refine ⟨r, Q, hr_pos, hQ_pos, ⟨x₁, hr_eq⟩, ⟨y₁, hQ_eq⟩, hlt_rQ, ⟨z, ?_⟩⟩
    calc n * (n + r) * (n + Q) = n * (8 * x₁) * (8 * y₁) := by rw [hr_eq, hQ_eq]
      _ = 32 * (2 * n * x₁ * y₁) := by ring
      _ = 32 * ((8 * x₁ * y₁ - n * (x₁ + y₁)) * z) := by rw [hz_eq]
      _ = 4 * (8 * (8 * x₁ * y₁ - n * (x₁ + y₁))) * z := by ring
      _ = 4 * (r * Q - n * n) * z := by rw [← hsub_rQ]
  · rintro ⟨r, Q, hr, hQ, ⟨x₁, hx_eq⟩, ⟨y₁, hy_eq⟩, hlt_rQ, ⟨z, hz_eq⟩⟩
    have hx₁_pos : 1 ≤ x₁ := by rcases x₁ with _ | x₁ <;> omega
    have hy₁_pos : 1 ≤ y₁ := by rcases y₁ with _ | y₁ <;> omega
    have h1 : (r + n) * (Q + n) = 8 * (8 * x₁ * y₁) := by
      have hr' : r + n = 8 * x₁ := by omega
      have hQ' : Q + n = 8 * y₁ := by omega
      rw [hr', hQ']; ring
    have h4 : (r + n) * (Q + n) + n * n = r * Q + 8 * (n * (x₁ + y₁)) := by
      have h3 : r + Q + 2 * n = 8 * (x₁ + y₁) := by omega
      calc (r + n) * (Q + n) + n * n = r * Q + n * (r + Q + 2 * n) := by ring
        _ = r * Q + n * (8 * (x₁ + y₁)) := by rw [h3]
        _ = r * Q + 8 * (n * (x₁ + y₁)) := by ring
    have hlt : n * (x₁ + y₁) < 8 * x₁ * y₁ := by omega
    have hsub_rQ : r * Q - n * n = 8 * (8 * x₁ * y₁ - n * (x₁ + y₁)) := by omega
    refine ⟨x₁, y₁, hx₁_pos, hy₁_pos, hlt, ⟨z, ?_⟩⟩
    have h32 : 32 * (2 * n * x₁ * y₁) = 32 * ((8 * x₁ * y₁ - n * (x₁ + y₁)) * z) := by
      calc 32 * (2 * n * x₁ * y₁) = n * (8 * x₁) * (8 * y₁) := by ring
        _ = n * (n + r) * (n + Q) := by rw [← hx_eq, ← hy_eq]
        _ = 4 * (r * Q - n * n) * z := hz_eq
        _ = 4 * (8 * (8 * x₁ * y₁ - n * (x₁ + y₁))) * z := by rw [hsub_rQ]
        _ = 32 * ((8 * x₁ * y₁ - n * (x₁ + y₁)) * z) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 32) h32

/-- Universal Subtraction-Free Rectangular `n^2 + 4 * L` Equivalence
(`r * Q = n^2 + 4 * L ∧ 4 ∣ n + r ∧ 4 ∣ n + Q ∧ 16 * L ∣ n * (n + r) * (n + Q)`)
for all `n ≥ 1` (prime or composite, even or odd). -/
theorem hasPosSol_iff_rect_four_L {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ L r Q : ℕ, 1 ≤ L ∧ 1 ≤ r ∧ 1 ≤ Q ∧
      r * Q = n * n + 4 * L ∧ 4 ∣ n + r ∧ 4 ∣ n + Q ∧
      16 * L ∣ n * (n + r) * (n + Q) := by
  rw [hasPosSol_iff_four_mul_sub_nsq_dvd hn]
  constructor
  · rintro ⟨r, Q, hr, hQ, ⟨y, hy_eq⟩, ⟨z, hz_eq⟩, hlt_rQ, ⟨x, hx_eq⟩⟩
    have hy_pos : 1 ≤ y := by rcases y with _ | y <;> omega
    have hz_pos : 1 ≤ z := by rcases z with _ | z <;> omega
    have h1 : (r + n) * (Q + n) = 4 * (4 * y * z) := by
      have hr' : r + n = 4 * y := by omega
      have hQ' : Q + n = 4 * z := by omega
      rw [hr', hQ']; ring
    have h4 : (r + n) * (Q + n) + n * n = r * Q + 4 * (n * (y + z)) := by
      have h3 : r + Q + 2 * n = 4 * (y + z) := by omega
      calc (r + n) * (Q + n) + n * n = r * Q + n * (r + Q + 2 * n) := by ring
        _ = r * Q + n * (4 * (y + z)) := by rw [h3]
        _ = r * Q + 4 * (n * (y + z)) := by ring
    set L := 4 * y * z - n * (y + z)
    have hL_pos : 1 ≤ L := by omega
    have hrQ_eq : r * Q = n * n + 4 * L := by omega
    have hsub_rQ : r * Q - n * n = 4 * L := by omega
    refine ⟨L, r, Q, hL_pos, hr, hQ, hrQ_eq, ⟨y, hy_eq⟩, ⟨z, hz_eq⟩, ⟨x, ?_⟩⟩
    calc n * (n + r) * (n + Q) = 4 * (r * Q - n * n) * x := hx_eq
      _ = 4 * (4 * L) * x := by rw [hsub_rQ]
      _ = 16 * L * x := by ring
  · rintro ⟨L, r, Q, hL, hr, hQ, hrQ_eq, h4r, h4Q, ⟨x, hx_eq⟩⟩
    have hsub_rQ : r * Q - n * n = 4 * L := by omega
    refine ⟨r, Q, hr, hQ, h4r, h4Q, by omega, ⟨x, ?_⟩⟩
    calc n * (n + r) * (n + Q) = 16 * L * x := hx_eq
      _ = 4 * (4 * L) * x := by ring
      _ = 4 * (r * Q - n * n) * x := by rw [← hsub_rQ]

/-- Universal Subtraction-Free Rectangular `n^2 + 8 * L` Equivalence
(`r * Q = n^2 + 8 * L ∧ 8 ∣ n + r ∧ 8 ∣ n + Q ∧ 32 * L ∣ n * (n + r) * (n + Q)`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_rect_eight_L {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ L r Q : ℕ, 1 ≤ L ∧ 1 ≤ r ∧ 1 ≤ Q ∧
      r * Q = n * n + 8 * L ∧ 8 ∣ n + r ∧ 8 ∣ n + Q ∧
      32 * L ∣ n * (n + r) * (n + Q) := by
  rw [hasPosSol_iff_eight_mul_sub_nsq_dvd hn2]
  constructor
  · rintro ⟨r, Q, hr, hQ, ⟨x₁, hx_eq⟩, ⟨y₁, hy_eq⟩, hlt_rQ, ⟨z, hz_eq⟩⟩
    have hx₁_pos : 1 ≤ x₁ := by rcases x₁ with _ | x₁ <;> omega
    have hy₁_pos : 1 ≤ y₁ := by rcases y₁ with _ | y₁ <;> omega
    have h1 : (r + n) * (Q + n) = 8 * (8 * x₁ * y₁) := by
      have hr' : r + n = 8 * x₁ := by omega
      have hQ' : Q + n = 8 * y₁ := by omega
      rw [hr', hQ']; ring
    have h4 : (r + n) * (Q + n) + n * n = r * Q + 8 * (n * (x₁ + y₁)) := by
      have h3 : r + Q + 2 * n = 8 * (x₁ + y₁) := by omega
      calc (r + n) * (Q + n) + n * n = r * Q + n * (r + Q + 2 * n) := by ring
        _ = r * Q + n * (8 * (x₁ + y₁)) := by rw [h3]
        _ = r * Q + 8 * (n * (x₁ + y₁)) := by ring
    set L := 8 * x₁ * y₁ - n * (x₁ + y₁)
    have hL_pos : 1 ≤ L := by omega
    have hrQ_eq : r * Q = n * n + 8 * L := by omega
    have hsub_rQ : r * Q - n * n = 8 * L := by omega
    refine ⟨L, r, Q, hL_pos, hr, hQ, hrQ_eq, ⟨x₁, hx_eq⟩, ⟨y₁, hy_eq⟩, ⟨z, ?_⟩⟩
    calc n * (n + r) * (n + Q) = 4 * (r * Q - n * n) * z := hz_eq
      _ = 4 * (8 * L) * z := by rw [hsub_rQ]
      _ = 32 * L * z := by ring
  · rintro ⟨L, r, Q, hL, hr, hQ, hrQ_eq, h8r, h8Q, ⟨z, hz_eq⟩⟩
    have hsub_rQ : r * Q - n * n = 8 * L := by omega
    refine ⟨r, Q, hr, hQ, h8r, h8Q, by omega, ⟨z, ?_⟩⟩
    calc n * (n + r) * (n + Q) = 32 * L * z := hz_eq
      _ = 4 * (8 * L) * z := by ring
      _ = 4 * (r * Q - n * n) * z := by rw [← hsub_rQ]

/-- Universal Factor-8 Product-Divisor Equivalence with `8 ∣ n + r`
(`8 ∣ n + r ∧ 8 * a₁ * b ∣ n * (n + r) ∧ 8 * a₁ * b * r ∣ n * (n + r) * (2 * a₁ + b)`)
for all odd `n` (`n % 2 = 1`), with no `s₀` or `t₀`. -/
theorem hasPosSol_iff_eight_dvd_mul_add_and_dvd_mul_sum {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ r a₁ b : ℕ, 1 ≤ r ∧ 1 ≤ a₁ ∧ 1 ≤ b ∧
      8 ∣ n + r ∧ 8 * a₁ * b ∣ n * (n + r) ∧
      8 * a₁ * b * r ∣ n * (n + r) * (2 * a₁ + b) := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := hsol
    obtain ⟨x', g, c₁, c₂, hx', hg, hc₁, hc₂, hc₁₂, hpar, hpoly'⟩ :=
      exists_odd_sum_pair_of_poly hn2 hx hy hz hpoly
    have hc_split : ∃ a₁ b : ℕ, 1 ≤ a₁ ∧ 1 ≤ b ∧ b % 2 = 1 ∧
        Nat.Coprime (2 * a₁) b ∧
        2 * a₁ + b = c₁ + c₂ ∧ 2 * g * a₁ * (g * b) = (g * c₁) * (g * c₂) ∧
        2 * g * a₁ + g * b = g * c₁ + g * c₂ := by
      have : c₁ % 2 = 0 ∨ c₂ % 2 = 0 := by omega
      rcases this with hc₁_even | hc₂_even
      · have h2 : 2 * (c₁ / 2) = c₁ := by omega
        refine ⟨c₁ / 2, c₂, by omega, hc₂, by omega, ?_, by omega, ?_, ?_⟩
        · rw [h2]; exact hc₁₂
        · calc 2 * g * (c₁ / 2) * (g * c₂) = (g * (2 * (c₁ / 2))) * (g * c₂) := by ring
            _ = (g * c₁) * (g * c₂) := by rw [h2]
        · calc 2 * g * (c₁ / 2) + g * c₂ = g * (2 * (c₁ / 2)) + g * c₂ := by ring
            _ = g * c₁ + g * c₂ := by rw [h2]
      · have h2 : 2 * (c₂ / 2) = c₂ := by omega
        refine ⟨c₂ / 2, c₁, by omega, hc₁, by omega, ?_, by omega, ?_, ?_⟩
        · rw [h2]; exact hc₁₂.symm
        · calc 2 * g * (c₂ / 2) * (g * c₁) = (g * c₁) * (g * (2 * (c₂ / 2))) := by ring
            _ = (g * c₁) * (g * c₂) := by rw [h2]
        · calc 2 * g * (c₂ / 2) + g * c₁ = g * c₁ + g * (2 * (c₂ / 2)) := by ring
            _ = g * c₁ + g * c₂ := by rw [h2]
    obtain ⟨a₁, b, ha₁, hb, hb_odd, hcop_ab, _hsum_c, hprod_g, hsum_g⟩ := hc_split
    have hpoly_ab : 4 * x' * (2 * g * a₁) * (g * b) =
        n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := by
      calc 4 * x' * (2 * g * a₁) * (g * b)
          = 4 * x' * (2 * g * a₁ * (g * b)) := by ring
        _ = 4 * x' * ((g * c₁) * (g * c₂)) := by rw [hprod_g]
        _ = 4 * x' * (g * c₁) * (g * c₂) := by ring
        _ = n * (x' * (g * c₁) + x' * (g * c₂) + (g * c₁) * (g * c₂)) := hpoly'
        _ = n * (x' * (g * c₁ + g * c₂) + (g * c₁) * (g * c₂)) := by ring
        _ = n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := by rw [← hsum_g, ← hprod_g]
    have hrel_g : g * (8 * x' * g * a₁ * b) = g * (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) := by
      calc g * (8 * x' * g * a₁ * b) = 4 * x' * (2 * g * a₁) * (g * b) := by ring
        _ = n * (x' * (2 * g * a₁ + g * b) + 2 * g * a₁ * (g * b)) := hpoly_ab
        _ = g * (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) := by ring
    have hrel : 8 * x' * g * a₁ * b = n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b) :=
      Nat.eq_of_mul_eq_mul_left hg hrel_g
    have hx'_even : x' % 2 = 0 := by
      by_contra hx'_odd
      obtain ⟨kn, hkn⟩ : 2 ∣ n - 1 := by omega
      obtain ⟨kx, hkx⟩ : 2 ∣ x' - 1 := by omega
      obtain ⟨kb, hkb⟩ : 2 ∣ b - 1 := by omega
      have hn_e : n = 2 * kn + 1 := by omega
      have hx_e : x' = 2 * kx + 1 := by omega
      have hb_e : b = 2 * kb + 1 := by omega
      have hlhs : (8 * x' * g * a₁ * b) % 2 = 0 := by
        have : 8 * x' * g * a₁ * b = 2 * (4 * x' * g * a₁ * b) := by ring
        omega
      have hrhs : (n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b)) % 2 = 1 := by
        have : n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b) =
            2 * (kn * ((2 * kx + 1) * (2 * a₁ + 2 * kb + 1) + 2 * g * a₁ * (2 * kb + 1)) +
              kx * (2 * a₁ + 2 * kb + 1) + a₁ + kb + g * a₁ * (2 * kb + 1)) + 1 := by
          rw [hn_e, hx_e, hb_e]; ring
        omega
      omega
    set x₁ := x' / 2
    have hx₁_pos : 1 ≤ x₁ := by omega
    have hx'_eq : x' = 2 * x₁ := by omega
    have hrel2_mul : 2 * (8 * x₁ * g * a₁ * b) =
        2 * (n * x₁ * (2 * a₁ + b) + n * g * a₁ * b) := by
      calc 2 * (8 * x₁ * g * a₁ * b) = 8 * (2 * x₁) * g * a₁ * b := by ring
        _ = 8 * x' * g * a₁ * b := by rw [← hx'_eq]
        _ = n * (x' * (2 * a₁ + b) + 2 * g * a₁ * b) := hrel
        _ = n * ((2 * x₁) * (2 * a₁ + b) + 2 * g * a₁ * b) := by rw [hx'_eq]
        _ = 2 * (n * x₁ * (2 * a₁ + b) + n * g * a₁ * b) := by ring
    have hrel2 : 8 * x₁ * g * a₁ * b = n * x₁ * (2 * a₁ + b) + n * g * a₁ * b :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hrel2_mul
    have hlt_x₁ : n < 8 * x₁ := by
      have h1 : 1 ≤ n * x₁ * (2 * a₁ + b) :=
        Nat.mul_pos (Nat.mul_pos hn hx₁_pos) (by omega)
      have h2 : n * (g * a₁ * b) < (8 * x₁) * (g * a₁ * b) := by
        have : n * (g * a₁ * b) = n * g * a₁ * b := by ring
        have : (8 * x₁) * (g * a₁ * b) = 8 * x₁ * g * a₁ * b := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h2
    set r := 8 * x₁ - n
    have hr_pos : 1 ≤ r := by omega
    have hr_eq : n + r = 8 * x₁ := by omega
    have hsub_x₁ : r * (g * a₁ * b) = n * x₁ * (2 * a₁ + b) := by
      have : r * (g * a₁ * b) + n * (g * a₁ * b) = 8 * x₁ * g * a₁ * b := by
        calc r * (g * a₁ * b) + n * (g * a₁ * b)
            = (8 * x₁) * (g * a₁ * b) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          _ = 8 * x₁ * g * a₁ * b := by ring
      have : n * (g * a₁ * b) = n * g * a₁ * b := by ring
      omega
    have hcop_2a₁_sum : Nat.Coprime (2 * a₁) (2 * a₁ + b) :=
      (Nat.coprime_self_add_right (m := 2 * a₁) (n := b)).mpr hcop_ab
    have hcop_a₁_sum : Nat.Coprime a₁ (2 * a₁ + b) :=
      Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ hcop_2a₁_sum
    have hcop_b_sum : Nat.Coprime b (2 * a₁ + b) := by
      rw [add_comm]
      exact (Nat.coprime_self_add_right (m := b) (n := 2 * a₁)).mpr hcop_ab.symm
    have hcop_prod_sum : Nat.Coprime (a₁ * b) (2 * a₁ + b) :=
      Nat.Coprime.mul_left hcop_a₁_sum hcop_b_sum
    have hab_dvd_mul : a₁ * b ∣ (2 * a₁ + b) * (n * x₁) := ⟨r * g, by
      calc (2 * a₁ + b) * (n * x₁) = n * x₁ * (2 * a₁ + b) := by ring
        _ = r * (g * a₁ * b) := hsub_x₁.symm
        _ = a₁ * b * (r * g) := by ring⟩
    obtain ⟨k, hk_eq⟩ := hcop_prod_sum.dvd_of_dvd_mul_left hab_dvd_mul
    refine ⟨r, a₁, b, hr_pos, ha₁, hb, ⟨x₁, hr_eq⟩, ⟨k, ?_⟩, ⟨g, ?_⟩⟩
    · calc n * (n + r) = n * (8 * x₁) := by rw [hr_eq]
        _ = 8 * (n * x₁) := by ring
        _ = 8 * (a₁ * b * k) := by rw [hk_eq]
        _ = 8 * a₁ * b * k := by ring
    · calc n * (n + r) * (2 * a₁ + b) = 8 * (n * x₁ * (2 * a₁ + b)) := by rw [hr_eq]; ring
        _ = 8 * (r * (g * a₁ * b)) := by rw [← hsub_x₁]
        _ = 8 * a₁ * b * r * g := by ring
  · rintro ⟨r, a₁, b, hr, ha₁, hb, _h8r, ⟨k, hk_eq⟩, ⟨g, hg_eq⟩⟩
    rw [hasPosSol_iff_dvd_mul_add_and_dvd_mul_sum hn2]
    refine ⟨r, 2 * a₁, b, hr, by omega, hb, ⟨k, ?_⟩, ⟨g, ?_⟩⟩
    · calc n * (n + r) = 8 * a₁ * b * k := hk_eq
        _ = 4 * (2 * a₁) * b * k := by ring
    · calc n * (n + r) * (2 * a₁ + b) = 8 * a₁ * b * r * g := hg_eq
        _ = 4 * (2 * a₁) * b * r * g := by ring

/-- Universal Auxiliary-Free Linear-in-`(x₁, K, W)` Equivalence
(`n < 8 * x₁ ∧ K ∣ (8 * x₁ - n) * W ∧ a₁ * (8 * x₁ - n) * W = 2 * a₁^2 * K + n * x₁`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_linear_x₁_K_W {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a₁ x₁ W K : ℕ, 1 ≤ a₁ ∧ 1 ≤ x₁ ∧ 1 ≤ W ∧ 1 ≤ K ∧
      n < 8 * x₁ ∧ K ∣ (8 * x₁ - n) * W ∧
      a₁ * (8 * x₁ - n) * W = 2 * a₁ * a₁ * K + n * x₁ := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_eight_dvd_mul_add_and_dvd_mul_sum hn2]
  constructor
  · rintro ⟨r, a₁, b, hr, ha₁, hb, ⟨x₁, hx₁_eq⟩, ⟨K, hK_eq⟩, ⟨W, hW_eq⟩⟩
    have hx₁_pos : 1 ≤ x₁ := by rcases x₁ with _ | x₁ <;> omega
    have hK_pos : 1 ≤ K := by
      have : 1 ≤ n * (n + r) := Nat.mul_pos hn (by omega)
      rcases K with _ | K <;> omega
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ n * (n + r) * (2 * a₁ + b) :=
        Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega)
      rcases W with _ | W <;> omega
    have hlt_x₁ : n < 8 * x₁ := by omega
    have hr_sub : 8 * x₁ - n = r := by omega
    have hnx₁_mul : 8 * (n * x₁) = 8 * (a₁ * b * K) := by
      calc 8 * (n * x₁) = n * (8 * x₁) := by ring
        _ = n * (n + r) := by rw [← hx₁_eq]
        _ = 8 * a₁ * b * K := hK_eq
        _ = 8 * (a₁ * b * K) := by ring
    have hnx₁_eq : n * x₁ = a₁ * b * K :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 8) hnx₁_mul
    have h8ab_pos : 0 < 8 * a₁ * b := by positivity
    have hrW_mul : (8 * a₁ * b) * (r * W) = (8 * a₁ * b) * (K * (2 * a₁ + b)) := by
      calc (8 * a₁ * b) * (r * W) = 8 * a₁ * b * r * W := by ring
        _ = n * (n + r) * (2 * a₁ + b) := hW_eq.symm
        _ = (8 * a₁ * b * K) * (2 * a₁ + b) := by rw [hK_eq]
        _ = (8 * a₁ * b) * (K * (2 * a₁ + b)) := by ring
    have hrW_eq : r * W = K * (2 * a₁ + b) :=
      Nat.eq_of_mul_eq_mul_left h8ab_pos hrW_mul
    refine ⟨a₁, x₁, W, K, ha₁, hx₁_pos, hW_pos, hK_pos, hlt_x₁, ?_, ?_⟩
    · rw [hr_sub]
      exact ⟨2 * a₁ + b, hrW_eq⟩
    · rw [hr_sub]
      calc a₁ * r * W = a₁ * (r * W) := by ring
        _ = a₁ * (K * (2 * a₁ + b)) := by rw [hrW_eq]
        _ = 2 * a₁ * a₁ * K + a₁ * b * K := by ring
        _ = 2 * a₁ * a₁ * K + n * x₁ := by rw [← hnx₁_eq]
  · rintro ⟨a₁, x₁, W, K, ha₁, hx₁, hW, hK, hlt_x₁, ⟨M, hM_eq⟩, hlin_eq⟩
    set r := 8 * x₁ - n
    have hr_pos : 1 ≤ r := by omega
    have hr_eq : n + r = 8 * x₁ := by omega
    have hid : (a₁ * K) * M = (a₁ * K) * (2 * a₁) + n * x₁ := by
      calc (a₁ * K) * M = a₁ * (K * M) := by ring
        _ = a₁ * (r * W) := by rw [← hM_eq]
        _ = a₁ * r * W := by ring
        _ = 2 * a₁ * a₁ * K + n * x₁ := hlin_eq
        _ = (a₁ * K) * (2 * a₁) + n * x₁ := by ring
    have hlt_M : 2 * a₁ < M := by
      have : 1 ≤ n * x₁ := Nat.mul_pos hn hx₁
      have : (a₁ * K) * (2 * a₁) < (a₁ * K) * M := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := M - 2 * a₁
    have hb_pos : 1 ≤ b := by omega
    have hsum_b : 2 * a₁ + b = M := by omega
    have hnx₁_eq : n * x₁ = a₁ * b * K := by
      have : (a₁ * K) * (2 * a₁ + b) = (a₁ * K) * (2 * a₁) + n * x₁ := by
        rw [hsum_b, hid]
      linarith
    refine ⟨r, a₁, b, hr_pos, ha₁, hb_pos, ⟨x₁, hr_eq⟩, ⟨K, ?_⟩, ⟨W, ?_⟩⟩
    · calc n * (n + r) = n * (8 * x₁) := by rw [hr_eq]
        _ = 8 * (n * x₁) := by ring
        _ = 8 * (a₁ * b * K) := by rw [hnx₁_eq]
        _ = 8 * a₁ * b * K := by ring
    · calc n * (n + r) * (2 * a₁ + b) = 8 * (n * x₁) * M := by rw [hr_eq, hsum_b]; ring
        _ = 8 * (a₁ * b * K) * M := by rw [hnx₁_eq]
        _ = 8 * a₁ * b * (K * M) := by ring
        _ = 8 * a₁ * b * (r * W) := by rw [← hM_eq]
        _ = 8 * a₁ * b * r * W := by ring

/-- Universal Subtraction-Free Three-Variable Equivalence
(`4 * a * K ∣ n * (n + H) ∧ 4 * a * H ∣ n * (n + H) + 4 * a^2 * K`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_four_dvd_mul_add_and_dvd_add_sq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a H K : ℕ, 1 ≤ a ∧ 1 ≤ H ∧ 1 ≤ K ∧
      4 * a * K ∣ n * (n + H) ∧ 4 * a * H ∣ n * (n + H) + 4 * a * a * K := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_four_mul_sub_mul_eq_four_sq_add_nsq hn2]
  constructor
  · rintro ⟨a, W, H, K, ha, hW, hH, hK, hlt, ⟨M, hM_eq⟩, hsub_eq⟩
    have h1 : (4 * a * W - n) * H + n * H = 4 * a * H * W := by
      calc (4 * a * W - n) * H + n * H = (4 * a * W) * H := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 4 * a * H * W := by ring
    have hHW_eq : n * (n + H) + 4 * a * a * K = 4 * a * H * W := by
      have : n * (n + H) = n * n + n * H := by ring
      omega
    have hid : (4 * a * K) * M = (4 * a * K) * a + n * (n + H) := by
      calc (4 * a * K) * M = 4 * a * (K * M) := by ring
        _ = 4 * a * (H * W) := by rw [← hM_eq]
        _ = 4 * a * H * W := by ring
        _ = n * (n + H) + 4 * a * a * K := hHW_eq.symm
        _ = (4 * a * K) * a + n * (n + H) := by ring
    have hlt_M : a < M := by
      have : 1 ≤ n * (n + H) := Nat.mul_pos hn (by omega)
      have : (4 * a * K) * a < (4 * a * K) * M := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := M - a
    have hsum : a + b = M := by omega
    have hnh_eq : n * (n + H) = 4 * a * K * b := by
      have : (4 * a * K) * (a + b) = (4 * a * K) * a + n * (n + H) := by
        rw [hsum, hid]
      linarith
    exact ⟨a, H, K, ha, hH, hK, ⟨b, hnh_eq⟩, ⟨W, hHW_eq⟩⟩
  · rintro ⟨a, H, K, ha, hH, hK, ⟨b, hb_eq⟩, ⟨W, hW_eq⟩⟩
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ n * (n + H) := Nat.mul_pos hn (by omega)
      rcases W with _ | W <;> omega
    have h4a_pos : 0 < 4 * a := by positivity
    have hHW_mul : (4 * a) * (H * W) = (4 * a) * (K * (a + b)) := by
      calc (4 * a) * (H * W) = 4 * a * H * W := by ring
        _ = n * (n + H) + 4 * a * a * K := hW_eq.symm
        _ = 4 * a * K * b + 4 * a * a * K := by rw [hb_eq]
        _ = (4 * a) * (K * (a + b)) := by ring
    have hHW_eq : H * W = K * (a + b) := Nat.eq_of_mul_eq_mul_left h4a_pos hHW_mul
    have hlt : n < 4 * a * W := by
      have : 1 ≤ n * n := Nat.mul_pos hn hn
      have : n * H < (4 * a * W) * H := by
        have : n * (n + H) = n * n + n * H := by ring
        have : (4 * a * W) * H = 4 * a * H * W := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨a, W, H, K, ha, hW_pos, hH, hK, hlt, ⟨a + b, hHW_eq⟩, ?_⟩
    have h1 : (4 * a * W - n) * H + n * H = 4 * a * H * W := by
      calc (4 * a * W - n) * H + n * H = (4 * a * W) * H := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 4 * a * H * W := by ring
    have : n * (n + H) = n * n + n * H := by ring
    omega

/-- Universal Subtraction-Free Factor-8 Three-Variable Equivalence
(`8 * a₁ * K ∣ n * (n + H) ∧ 8 * a₁ * H ∣ n * (n + H) + 16 * a₁^2 * K`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_dvd_mul_add_and_dvd_add_sq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a₁ H K : ℕ, 1 ≤ a₁ ∧ 1 ≤ H ∧ 1 ≤ K ∧
      8 * a₁ * K ∣ n * (n + H) ∧ 8 * a₁ * H ∣ n * (n + H) + 16 * a₁ * a₁ * K := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_eight_mul_sub_mul_eq_sixteen_sq_add_nsq hn2]
  constructor
  · rintro ⟨a₁, W, H, K, ha₁, hW, hH, hK, hlt, ⟨M, hM_eq⟩, hsub_eq⟩
    have h1 : (8 * a₁ * W - n) * H + n * H = 8 * a₁ * H * W := by
      calc (8 * a₁ * W - n) * H + n * H = (8 * a₁ * W) * H := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 8 * a₁ * H * W := by ring
    have hHW_eq : n * (n + H) + 16 * a₁ * a₁ * K = 8 * a₁ * H * W := by
      have : n * (n + H) = n * n + n * H := by ring
      omega
    have hid : (8 * a₁ * K) * M = (8 * a₁ * K) * (2 * a₁) + n * (n + H) := by
      calc (8 * a₁ * K) * M = 8 * a₁ * (K * M) := by ring
        _ = 8 * a₁ * (H * W) := by rw [← hM_eq]
        _ = 8 * a₁ * H * W := by ring
        _ = n * (n + H) + 16 * a₁ * a₁ * K := hHW_eq.symm
        _ = (8 * a₁ * K) * (2 * a₁) + n * (n + H) := by ring
    have hlt_M : 2 * a₁ < M := by
      have : 1 ≤ n * (n + H) := Nat.mul_pos hn (by omega)
      have : (8 * a₁ * K) * (2 * a₁) < (8 * a₁ * K) * M := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := M - 2 * a₁
    have hsum : 2 * a₁ + b = M := by omega
    have hnh_eq : n * (n + H) = 8 * a₁ * K * b := by
      have : (8 * a₁ * K) * (2 * a₁ + b) = (8 * a₁ * K) * (2 * a₁) + n * (n + H) := by
        rw [hsum, hid]
      linarith
    exact ⟨a₁, H, K, ha₁, hH, hK, ⟨b, hnh_eq⟩, ⟨W, hHW_eq⟩⟩
  · rintro ⟨a₁, H, K, ha₁, hH, hK, ⟨b, hb_eq⟩, ⟨W, hW_eq⟩⟩
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ n * (n + H) := Nat.mul_pos hn (by omega)
      rcases W with _ | W <;> omega
    have h8a_pos : 0 < 8 * a₁ := by positivity
    have hHW_mul : (8 * a₁) * (H * W) = (8 * a₁) * (K * (2 * a₁ + b)) := by
      calc (8 * a₁) * (H * W) = 8 * a₁ * H * W := by ring
        _ = n * (n + H) + 16 * a₁ * a₁ * K := hW_eq.symm
        _ = 8 * a₁ * K * b + 16 * a₁ * a₁ * K := by rw [hb_eq]
        _ = (8 * a₁) * (K * (2 * a₁ + b)) := by ring
    have hHW_eq : H * W = K * (2 * a₁ + b) := Nat.eq_of_mul_eq_mul_left h8a_pos hHW_mul
    have hlt : n < 8 * a₁ * W := by
      have : 1 ≤ n * n := Nat.mul_pos hn hn
      have : n * H < (8 * a₁ * W) * H := by
        have : n * (n + H) = n * n + n * H := by ring
        have : (8 * a₁ * W) * H = 8 * a₁ * H * W := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨a₁, W, H, K, ha₁, hW_pos, hH, hK, hlt, ⟨2 * a₁ + b, hHW_eq⟩, ?_⟩
    have h1 : (8 * a₁ * W - n) * H + n * H = 8 * a₁ * H * W := by
      calc (8 * a₁ * W - n) * H + n * H = (8 * a₁ * W) * H := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ = 8 * a₁ * H * W := by ring
    have : n * (n + H) = n * n + n * H := by ring
    omega

/-- Universal Subtraction-Free Rectangular `n^2 + 16 * a₁^2 * K` Equivalence
(`R * r = n^2 + 16 * a₁^2 * K ∧ 8 * a₁ ∣ n + R ∧ 8 * a₁ * K ∣ n * (n + r)`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_rect_sixteen_sq_add_nsq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a₁ K r R : ℕ, 1 ≤ a₁ ∧ 1 ≤ K ∧ 1 ≤ r ∧ 1 ≤ R ∧
      R * r = n * n + 16 * a₁ * a₁ * K ∧ 8 * a₁ ∣ n + R ∧ 8 * a₁ * K ∣ n * (n + r) := by
  have hn : 1 ≤ n := by omega
  have hnn : 1 ≤ n * n := Nat.mul_pos hn hn
  rw [hasPosSol_iff_eight_dvd_mul_add_and_dvd_add_sq hn2]
  constructor
  · rintro ⟨a₁, r, K, ha₁, hr, hK, hK_dvd, ⟨W, hW_eq⟩⟩
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ n * (n + r) := Nat.mul_pos hn (by omega)
      rcases W with _ | W <;> omega
    have hlt : n < 8 * a₁ * W := by
      have : n * r < (8 * a₁ * W) * r := by
        have : n * (n + r) = n * n + n * r := by ring
        have : (8 * a₁ * W) * r = 8 * a₁ * r * W := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set R := 8 * a₁ * W - n
    have hR_pos : 1 ≤ R := by omega
    have hR_eq : n + R = 8 * a₁ * W := by omega
    have hRr : R * r = n * n + 16 * a₁ * a₁ * K := by
      have h1 : R * r + n * r = 8 * a₁ * r * W := by
        calc R * r + n * r = (R + n) * r := (Nat.add_mul R n r).symm
          _ = (8 * a₁ * W) * r := by
            have : R + n = 8 * a₁ * W := by omega
            rw [this]
          _ = 8 * a₁ * r * W := by ring
      have : n * (n + r) = n * n + n * r := by ring
      omega
    exact ⟨a₁, K, r, R, ha₁, hK, hr, hR_pos, hRr, ⟨W, hR_eq⟩, hK_dvd⟩
  · rintro ⟨a₁, K, r, R, ha₁, hK, hr, hR, hRr, ⟨W, hW_eq⟩, hK_dvd⟩
    refine ⟨a₁, r, K, ha₁, hr, hK, hK_dvd, ⟨W, ?_⟩⟩
    calc n * (n + r) + 16 * a₁ * a₁ * K
        = n * r + (n * n + 16 * a₁ * a₁ * K) := by ring
      _ = n * r + R * r := by rw [← hRr]
      _ = (n + R) * r := by ring
      _ = (8 * a₁ * W) * r := by rw [hW_eq]
      _ = 8 * a₁ * r * W := by ring

/-- Universal Auxiliary-Free Three-Variable `(a₁, x₁, K)` Equivalence
(`n < 8 * x₁ ∧ a₁ * K ∣ n * x₁ ∧ a₁ * (8 * x₁ - n) ∣ n * x₁ + 2 * a₁^2 * K`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_dvd_nx₁_and_dvd_add_two_sq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a₁ x₁ K : ℕ, 1 ≤ a₁ ∧ 1 ≤ x₁ ∧ 1 ≤ K ∧
      n < 8 * x₁ ∧ a₁ * K ∣ n * x₁ ∧
      a₁ * (8 * x₁ - n) ∣ n * x₁ + 2 * a₁ * a₁ * K := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_linear_x₁_K_W hn2]
  constructor
  · rintro ⟨a₁, x₁, W, K, ha₁, hx₁, hW, hK, hlt_x₁, ⟨M, hM_eq⟩, hlin_eq⟩
    set r := 8 * x₁ - n
    have hid : (a₁ * K) * M = (a₁ * K) * (2 * a₁) + n * x₁ := by
      calc (a₁ * K) * M = a₁ * (K * M) := by ring
        _ = a₁ * (r * W) := by rw [← hM_eq]
        _ = a₁ * r * W := by ring
        _ = 2 * a₁ * a₁ * K + n * x₁ := hlin_eq
        _ = (a₁ * K) * (2 * a₁) + n * x₁ := by ring
    have hlt_M : 2 * a₁ < M := by
      have : 1 ≤ n * x₁ := Nat.mul_pos hn hx₁
      have : (a₁ * K) * (2 * a₁) < (a₁ * K) * M := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := M - 2 * a₁
    have hsum_b : 2 * a₁ + b = M := by omega
    have hnx₁_eq : n * x₁ = a₁ * K * b := by
      have : (a₁ * K) * (2 * a₁ + b) = (a₁ * K) * (2 * a₁) + n * x₁ := by
        rw [hsum_b, hid]
      linarith
    refine ⟨a₁, x₁, K, ha₁, hx₁, hK, hlt_x₁, ⟨b, hnx₁_eq⟩, ⟨W, ?_⟩⟩
    linarith
  · rintro ⟨a₁, x₁, K, ha₁, hx₁, hK, hlt_x₁, ⟨b, hb_eq⟩, ⟨W, hW_eq⟩⟩
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ n * x₁ := Nat.mul_pos hn hx₁
      rcases W with _ | W <;> omega
    set r := 8 * x₁ - n
    have hrW_mul : a₁ * (r * W) = a₁ * (K * (2 * a₁ + b)) := by
      calc a₁ * (r * W) = a₁ * r * W := by ring
        _ = n * x₁ + 2 * a₁ * a₁ * K := hW_eq.symm
        _ = a₁ * K * b + 2 * a₁ * a₁ * K := by rw [hb_eq]
        _ = a₁ * (K * (2 * a₁ + b)) := by ring
    have hrW_eq : r * W = K * (2 * a₁ + b) :=
      Nat.eq_of_mul_eq_mul_left ha₁ hrW_mul
    refine ⟨a₁, x₁, W, K, ha₁, hx₁, hW_pos, hK, hlt_x₁, ⟨2 * a₁ + b, hrW_eq⟩, ?_⟩
    linarith

/-- Universal Factor-4 Three-Factorization Equivalence
(`4 * a * b * K = n * (n + r) ∧ r ∣ K * (a + b)`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_four_mul_eq_mul_add_and_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ r a b K : ℕ, 1 ≤ r ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ K ∧
      4 * a * b * K = n * (n + r) ∧ r ∣ K * (a + b) := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_dvd_mul_add_and_dvd_mul_sum hn2]
  constructor
  · rintro ⟨r, a, b, hr, ha, hb, ⟨K, hK_eq⟩, ⟨W, hW_eq⟩⟩
    have hK_pos : 1 ≤ K := by
      have : 1 ≤ n * (n + r) := Nat.mul_pos hn (by omega)
      rcases K with _ | K <;> omega
    have h4ab_pos : 0 < 4 * a * b := by positivity
    have hrW_mul : (4 * a * b) * (r * W) = (4 * a * b) * (K * (a + b)) := by
      calc (4 * a * b) * (r * W) = 4 * a * b * r * W := by ring
        _ = n * (n + r) * (a + b) := hW_eq.symm
        _ = (4 * a * b * K) * (a + b) := by rw [hK_eq]
        _ = (4 * a * b) * (K * (a + b)) := by ring
    have hrW_eq : r * W = K * (a + b) := Nat.eq_of_mul_eq_mul_left h4ab_pos hrW_mul
    exact ⟨r, a, b, K, hr, ha, hb, hK_pos, hK_eq.symm, ⟨W, hrW_eq.symm⟩⟩
  · rintro ⟨r, a, b, K, hr, ha, hb, hK, hK_eq, ⟨W, hW_eq⟩⟩
    refine ⟨r, a, b, hr, ha, hb, ⟨K, hK_eq.symm⟩, ⟨W, ?_⟩⟩
    calc n * (n + r) * (a + b) = (4 * a * b * K) * (a + b) := by rw [← hK_eq]
      _ = 4 * a * b * (K * (a + b)) := by ring
      _ = 4 * a * b * (r * W) := by rw [hW_eq]
      _ = 4 * a * b * r * W := by ring

/-- Universal Factor-8 Three-Factorization Equivalence
(`8 * a₁ * b * K = n * (n + r) ∧ r ∣ K * (2 * a₁ + b)`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_mul_eq_mul_add_and_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ r a₁ b K : ℕ, 1 ≤ r ∧ 1 ≤ a₁ ∧ 1 ≤ b ∧ 1 ≤ K ∧
      8 * a₁ * b * K = n * (n + r) ∧ r ∣ K * (2 * a₁ + b) := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_eight_dvd_mul_add_and_dvd_mul_sum hn2]
  constructor
  · rintro ⟨r, a₁, b, hr, ha₁, hb, _, ⟨K, hK_eq⟩, ⟨W, hW_eq⟩⟩
    have hK_pos : 1 ≤ K := by
      have : 1 ≤ n * (n + r) := Nat.mul_pos hn (by omega)
      rcases K with _ | K <;> omega
    have h8ab_pos : 0 < 8 * a₁ * b := by positivity
    have hrW_mul : (8 * a₁ * b) * (r * W) = (8 * a₁ * b) * (K * (2 * a₁ + b)) := by
      calc (8 * a₁ * b) * (r * W) = 8 * a₁ * b * r * W := by ring
        _ = n * (n + r) * (2 * a₁ + b) := hW_eq.symm
        _ = (8 * a₁ * b * K) * (2 * a₁ + b) := by rw [hK_eq]
        _ = (8 * a₁ * b) * (K * (2 * a₁ + b)) := by ring
    have hrW_eq : r * W = K * (2 * a₁ + b) := Nat.eq_of_mul_eq_mul_left h8ab_pos hrW_mul
    exact ⟨r, a₁, b, K, hr, ha₁, hb, hK_pos, hK_eq.symm, ⟨W, hrW_eq.symm⟩⟩
  · rintro ⟨r, a₁, b, K, hr, ha₁, hb, hK, hK_eq, ⟨W, hW_eq⟩⟩
    have h8_dvd : 8 ∣ n + r := by
      have hcop8 : Nat.Coprime 8 n := by
        have hcop2 : Nat.Coprime 2 n :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
        exact hcop2.pow_left 3
      exact hcop8.dvd_of_dvd_mul_left ⟨a₁ * b * K, by linarith⟩
    refine ⟨r, a₁, b, hr, ha₁, hb, h8_dvd, ⟨K, hK_eq.symm⟩, ⟨W, ?_⟩⟩
    calc n * (n + r) * (2 * a₁ + b) = (8 * a₁ * b * K) * (2 * a₁ + b) := by rw [← hK_eq]
      _ = 8 * a₁ * b * (K * (2 * a₁ + b)) := by ring
      _ = 8 * a₁ * b * (r * W) := by rw [hW_eq]
      _ = 8 * a₁ * b * r * W := by ring

/-- Universal Factor-8 `(x₁, a₁, b, K)` Three-Factorization Equivalence
(`n < 8 * x₁ ∧ a₁ * b * K = n * x₁ ∧ (8 * x₁ - n) ∣ K * (2 * a₁ + b)`)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_mul_eq_nx₁_and_eight_mul_sub_dvd {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ x₁ a₁ b K : ℕ, 1 ≤ x₁ ∧ 1 ≤ a₁ ∧ 1 ≤ b ∧ 1 ≤ K ∧
      n < 8 * x₁ ∧ a₁ * b * K = n * x₁ ∧ (8 * x₁ - n) ∣ K * (2 * a₁ + b) := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_dvd_nx₁_and_dvd_add_two_sq hn2]
  constructor
  · rintro ⟨a₁, x₁, K, ha₁, hx₁, hK, hlt, ⟨b, hb_eq⟩, ⟨W, hW_eq⟩⟩
    have hb_pos : 1 ≤ b := by
      have : 1 ≤ n * x₁ := Nat.mul_pos hn hx₁
      rcases b with _ | b <;> omega
    have hrW_mul : a₁ * ((8 * x₁ - n) * W) = a₁ * (K * (2 * a₁ + b)) := by
      calc a₁ * ((8 * x₁ - n) * W) = a₁ * (8 * x₁ - n) * W := by ring
        _ = n * x₁ + 2 * a₁ * a₁ * K := hW_eq.symm
        _ = a₁ * K * b + 2 * a₁ * a₁ * K := by rw [hb_eq]
        _ = a₁ * (K * (2 * a₁ + b)) := by ring
    have hrW_eq : (8 * x₁ - n) * W = K * (2 * a₁ + b) :=
      Nat.eq_of_mul_eq_mul_left ha₁ hrW_mul
    refine ⟨x₁, a₁, b, K, hx₁, ha₁, hb_pos, hK, hlt, ?_, ⟨W, hrW_eq.symm⟩⟩
    linarith
  · rintro ⟨x₁, a₁, b, K, hx₁, ha₁, hb, hK, hlt, habK_eq, ⟨W, hW_eq⟩⟩
    refine ⟨a₁, x₁, K, ha₁, hx₁, hK, hlt, ⟨b, by linarith⟩, ⟨W, ?_⟩⟩
    calc n * x₁ + 2 * a₁ * a₁ * K = a₁ * b * K + 2 * a₁ * a₁ * K := by rw [← habK_eq]
      _ = a₁ * (K * (2 * a₁ + b)) := by ring
      _ = a₁ * ((8 * x₁ - n) * W) := by rw [hW_eq]
      _ = a₁ * (8 * x₁ - n) * W := by ring

/-- Universal Factor-4 `(x, a, b, K)` Three-Factorization Equivalence
(`n < 4 * x ∧ a * b * K = n * x ∧ (4 * x - n) ∣ K * (a + b)`)
for all `n ≥ 1` (even or odd, prime or composite). -/
theorem hasPosSol_iff_mul_eq_nx_and_four_mul_sub_dvd {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ x a b K : ℕ, 1 ≤ x ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ K ∧
      n < 4 * x ∧ a * b * K = n * x ∧ (4 * x - n) ∣ K * (a + b) := by
  rw [hasPosSol_iff_poly n hn]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hpoly⟩
    have hlt : n < 4 * x := by
      have h1 : n * (y * z) < (4 * x) * (y * z) := by
        have : 1 ≤ n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
        have : 1 ≤ n * x * z := Nat.mul_pos (Nat.mul_pos hn hx) hz
        nlinarith
      exact Nat.lt_of_mul_lt_mul_right h1
    set r := 4 * x - n
    have hr_eq : (4 * x) * (y * z) = r * y * z + n * (y * z) := by
      calc (4 * x) * (y * z) = (r + n) * (y * z) := by
            congr 1; omega
        _ = r * y * z + n * (y * z) := by ring
    have hryz : r * y * z = n * x * (y + z) := by
      have : 4 * x * y * z = (4 * x) * (y * z) := by ring
      have : n * (x * y + x * z + y * z) = n * x * (y + z) + n * (y * z) := by ring
      omega
    set W := Nat.gcd y z
    have hW_pos : 1 ≤ W := Nat.gcd_pos_of_pos_left z hy
    have hW_dvd_y : W ∣ y := Nat.gcd_dvd_left y z
    have hW_dvd_z : W ∣ z := Nat.gcd_dvd_right y z
    set a := y / W
    set b := z / W
    have hy_eq : y = a * W := (Nat.div_mul_cancel hW_dvd_y).symm
    have hz_eq : z = b * W := (Nat.div_mul_cancel hW_dvd_z).symm
    have ha_pos : 1 ≤ a := by
      rcases a with _ | a
      · simp at hy_eq; omega
      · omega
    have hb_pos : 1 ≤ b := by
      rcases b with _ | b
      · simp at hz_eq; omega
      · omega
    have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hW_pos
    have hW_cancel : r * a * b * W = n * x * (a + b) := by
      have hmul : W * (r * a * b * W) = W * (n * x * (a + b)) := by
        calc W * (r * a * b * W) = r * (a * W) * (b * W) := by ring
          _ = r * y * z := by rw [← hy_eq, ← hz_eq]
          _ = n * x * (y + z) := hryz
          _ = n * x * (a * W + b * W) := by rw [hy_eq, hz_eq]
          _ = W * (n * x * (a + b)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hW_pos hmul
    have hcop_sum : Nat.Coprime (a * b) (a + b) := by
      have h1 : Nat.Coprime a (a + b) :=
        (Nat.coprime_self_add_right (m := a) (n := b)).mpr hcop_ab
      have h2 : Nat.Coprime b (a + b) := by
        rw [Nat.add_comm]
        exact (Nat.coprime_self_add_right (m := b) (n := a)).mpr hcop_ab.symm
      exact h1.mul_left h2
    have hab_dvd_nx : a * b ∣ n * x := by
      apply hcop_sum.dvd_of_dvd_mul_right
      exact ⟨r * W, by linarith⟩
    rcases hab_dvd_nx with ⟨K, hK_eq⟩
    have hK_pos : 1 ≤ K := by
      have : 1 ≤ n * x := Nat.mul_pos hn hx
      rcases K with _ | K <;> omega
    have hrW_mul : (a * b) * (r * W) = (a * b) * (K * (a + b)) := by
      calc (a * b) * (r * W) = r * a * b * W := by ring
        _ = n * x * (a + b) := hW_cancel
        _ = (a * b * K) * (a + b) := by rw [hK_eq]
        _ = (a * b) * (K * (a + b)) := by ring
    have hrW_eq : r * W = K * (a + b) :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha_pos hb_pos) hrW_mul
    exact ⟨x, a, b, K, hx, ha_pos, hb_pos, hK_pos, hlt, hK_eq.symm, ⟨W, hrW_eq.symm⟩⟩
  · rintro ⟨x, a, b, K, hx, ha, hb, hK, hlt, habK_eq, ⟨W, hW_eq⟩⟩
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ K * (a + b) := Nat.mul_pos hK (by omega)
      rcases W with _ | W <;> omega
    refine ⟨x, a * W, b * W, hx, Nat.mul_pos ha hW_pos, Nat.mul_pos hb hW_pos, ?_⟩
    set r := 4 * x - n
    have hr_add : r + n = 4 * x := by omega
    have hryz : r * (a * W) * (b * W) = n * x * (a * W + b * W) := by
      calc r * (a * W) * (b * W) = a * b * W * (r * W) := by ring
        _ = a * b * W * (K * (a + b)) := by rw [← hW_eq]
        _ = (a * b * K) * (a * W + b * W) := by ring
        _ = n * x * (a * W + b * W) := by rw [habK_eq]
    calc 4 * x * (a * W) * (b * W)
        = (r + n) * (a * W) * (b * W) := by rw [hr_add]
      _ = r * (a * W) * (b * W) + n * (a * W) * (b * W) := by ring
      _ = n * x * (a * W + b * W) + n * (a * W) * (b * W) := by rw [hryz]
      _ = n * (x * (a * W) + x * (b * W) + (a * W) * (b * W)) := by ring

/-- Universal Subtraction-Free Odd-Square-Difference Equivalence
(`n * (n + r) + Δ^2 * K = S^2 * K ∧ r ∣ K * S` with `S, Δ` odd)
for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_sq_add_mul_eq_sq_mul {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ r S Δ K : ℕ, 1 ≤ r ∧ 1 ≤ S ∧ 1 ≤ Δ ∧ 1 ≤ K ∧
      S % 2 = 1 ∧ Δ % 2 = 1 ∧
      n * (n + r) + Δ * Δ * K = S * S * K ∧ r ∣ K * S := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_eight_dvd_nh_add_t₀ hn2]
  constructor
  · rintro ⟨t₀, h₀, a₁, b, ht₀, hh₀, ha₁, hb, hb_odd, ⟨s₀, hs₀⟩, ⟨w, hw⟩, ⟨k, hk⟩⟩
    have hs₀_pos : 1 ≤ s₀ := by
      have : 1 ≤ n * n := Nat.mul_pos hn hn
      rcases s₀ with _ | s₀ <;> omega
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    set r := s₀ * h₀
    set K := s₀ * k
    set S := 2 * a₁ + b
    have hr_pos : 1 ≤ r := Nat.mul_pos hs₀_pos hh₀
    have hK_pos : 1 ≤ K := Nat.mul_pos hs₀_pos hk_pos
    have hS_pos : 1 ≤ S := by omega
    have hS_odd : S % 2 = 1 := by omega
    have h8abK : n * (n + r) = 8 * a₁ * b * K := by
      calc n * (n + r) = n * n + s₀ * (n * h₀) := by ring
        _ = t₀ * s₀ + s₀ * (n * h₀) := by rw [hs₀]
        _ = s₀ * (n * h₀ + t₀) := by ring
        _ = s₀ * (8 * a₁ * b * k) := by rw [hk]
        _ = 8 * a₁ * b * K := by ring
    have hr_dvd_KS : r ∣ K * S := ⟨k * w, by
      calc K * S = s₀ * k * S := by rfl
        _ = s₀ * k * (h₀ * w) := by rw [hw]
        _ = (s₀ * h₀) * (k * w) := by ring⟩
    rcases le_total b (2 * a₁) with hle | hle
    · set Δ := 2 * a₁ - b
      have hΔ_pos : 1 ≤ Δ := by omega
      have hΔ_odd : Δ % 2 = 1 := by omega
      have hsq : 8 * a₁ * b + Δ * Δ = S * S := by
        have h2a₁ : 2 * a₁ = b + Δ := by omega
        have hsum_Δ : 8 * a₁ * b = 4 * (b + Δ) * b := by
          calc 8 * a₁ * b = 4 * (2 * a₁) * b := by ring
            _ = 4 * (b + Δ) * b := by rw [h2a₁]
        have hS_Δ : S = 2 * b + Δ := by omega
        rw [hsum_Δ, hS_Δ]
        ring
      refine ⟨r, S, Δ, K, hr_pos, hS_pos, hΔ_pos, hK_pos, hS_odd, hΔ_odd, ?_, hr_dvd_KS⟩
      calc n * (n + r) + Δ * Δ * K = (8 * a₁ * b + Δ * Δ) * K := by rw [h8abK]; ring
        _ = S * S * K := by rw [hsq]
    · set Δ := b - 2 * a₁
      have hΔ_pos : 1 ≤ Δ := by omega
      have hΔ_odd : Δ % 2 = 1 := by omega
      have hsq : 8 * a₁ * b + Δ * Δ = S * S := by
        have hb_Δ : b = 2 * a₁ + Δ := by omega
        have hS_Δ : S = 4 * a₁ + Δ := by omega
        rw [hb_Δ, hS_Δ]
        ring
      refine ⟨r, S, Δ, K, hr_pos, hS_pos, hΔ_pos, hK_pos, hS_odd, hΔ_odd, ?_, hr_dvd_KS⟩
      calc n * (n + r) + Δ * Δ * K = (8 * a₁ * b + Δ * Δ) * K := by rw [h8abK]; ring
        _ = S * S * K := by rw [hsq]
  · rintro ⟨r, S, Δ, K, hr, hS, hΔ, hK, hS_odd, hΔ_odd, hsq_eq, hr_dvd⟩
    rw [ ← hasPosSol_iff_eight_dvd_nh_add_t₀ hn2,
         hasPosSol_iff_eight_mul_eq_mul_add_and_dvd hn2 ]
    have hlt_sq : Δ * Δ < S * S := by
      have : 1 ≤ n * (n + r) := Nat.mul_pos hn (by omega)
      have : (Δ * Δ) * K < (S * S) * K := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hlt : Δ < S := by nlinarith
    set u := (S + Δ) / 2
    set v := (S - Δ) / 2
    have hu_eq : 2 * u = S + Δ := by omega
    have hv_eq : 2 * v = S - Δ := by omega
    have hu_pos : 1 ≤ u := by omega
    have hv_pos : 1 ≤ v := by omega
    have huv_sum : u + v = S := by omega
    have huv_prod : 4 * u * v + Δ * Δ = S * S := by
      have h1 : (2 * u) * (2 * v) + Δ * Δ = S * S := by
        calc (2 * u) * (2 * v) + Δ * Δ = (S + Δ) * (S - Δ) + Δ * Δ := by rw [hu_eq, hv_eq]
          _ = S * S := by
            have h2 : (S - Δ + Δ) * (S - Δ + Δ) = (S - Δ + 2 * Δ) * (S - Δ) + Δ * Δ := by ring
            have hsub : S - Δ + Δ = S := by omega
            have hadd : S - Δ + 2 * Δ = S + Δ := by omega
            rw [hsub, hadd] at h2
            exact h2.symm
      linarith
    have huv_par : u % 2 = 0 ∨ v % 2 = 0 := by omega
    rcases huv_par with hu_even | hv_even
    · set a₁ := u / 2
      have ha₁_eq : u = 2 * a₁ := by omega
      have ha₁_pos : 1 ≤ a₁ := by omega
      have h8abK : (8 * a₁ * v * K) + Δ * Δ * K = S * S * K := by
        calc (8 * a₁ * v * K) + Δ * Δ * K = (4 * u * v + Δ * Δ) * K := by rw [ha₁_eq]; ring
          _ = S * S * K := by rw [huv_prod]
      refine ⟨r, a₁, v, K, hr, ha₁_pos, hv_pos, hK, by omega, ?_⟩
      have hS_eq : 2 * a₁ + v = S := by omega
      rwa [hS_eq]
    · set a₁ := v / 2
      have ha₁_eq : v = 2 * a₁ := by omega
      have ha₁_pos : 1 ≤ a₁ := by omega
      have h8abK : (8 * a₁ * u * K) + Δ * Δ * K = S * S * K := by
        calc (8 * a₁ * u * K) + Δ * Δ * K = (4 * u * v + Δ * Δ) * K := by rw [ha₁_eq]; ring
          _ = S * S * K := by rw [huv_prod]
      refine ⟨r, a₁, u, K, hr, ha₁_pos, hu_pos, hK, by omega, ?_⟩
      have hS_eq : 2 * a₁ + u = S := by omega
      rwa [hS_eq]

/-- Helper inequality: for any `a, b, c, k ≥ 1`, `a + b + c < 4 * a * b * c * k`. -/
lemma add_add_lt_four_mul {a b c k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k) :
    a + b + c < 4 * a * b * c * k := by
  have h1 : a ≤ a * (b * c) := Nat.le_mul_of_pos_right a (Nat.mul_pos hb hc)
  have h2 : b ≤ b * (a * c) := Nat.le_mul_of_pos_right b (Nat.mul_pos ha hc)
  have h3 : c ≤ c * (a * b) := Nat.le_mul_of_pos_right c (Nat.mul_pos ha hb)
  have h4 : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have h5 : 4 * (a * b * c) ≤ 4 * (a * b * c) * k := Nat.le_mul_of_pos_right _ hk
  linarith

/-- Classical Rosati / Elsholtz-Tao Type II / Type I Linear Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, b, c, k ≥ 1` such that
`4 * a * b * c * k = a + b + p * c` (Type II) or `4 * a * b * c * k = p * (a + b) + c` (Type I). -/
theorem hasPosSol_iff_rosati_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b c k : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ k ∧
      (4 * a * b * c * k = a + b + p * c ∨ 4 * a * b * c * k = p * (a + b) + c) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_three_divisors_linear hp_pos]
  constructor
  · rintro ⟨u, v, w, a, b, c, k, _hu, _hv, _hw, ha, hb, hc, hk, hu_dvd, hv_dvd, hw_dvd, heq⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq <;>
    rcases hp.eq_one_or_self_of_dvd v hv_dvd with hv_eq | hv_eq <;>
    rcases hp.eq_one_or_self_of_dvd w hw_dvd with hw_eq | hw_eq <;>
    rw [hu_eq, hv_eq, hw_eq] at heq
    · exfalso
      have hlt := add_add_lt_four_mul ha hb hc hk
      linarith
    · exact ⟨a, b, c, k, ha, hb, hc, hk, Or.inl (by linarith)⟩
    · exact ⟨a, c, b, k, ha, hc, hb, hk, Or.inl (by linarith)⟩
    · exact ⟨b, c, a, k, hb, hc, ha, hk, Or.inr (by linarith)⟩
    · exact ⟨b, c, a, k, hb, hc, ha, hk, Or.inl (by linarith)⟩
    · exact ⟨a, c, b, k, ha, hc, hb, hk, Or.inr (by linarith)⟩
    · exact ⟨a, b, c, k, ha, hb, hc, hk, Or.inr (by linarith)⟩
    · have hp_dvd_4abck : p ∣ 4 * (a * b * c * k) := ⟨a + b + c, by linarith⟩
      have hcop_p4 : Nat.Coprime p 4 := by
        have hcop_2p : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
        exact (hcop_2p.pow_left 2).symm
      have hp_dvd_abck : p ∣ a * b * c * k := hcop_p4.dvd_of_dvd_mul_left hp_dvd_4abck
      have hp_cases : p ∣ a ∨ p ∣ b ∨ p ∣ c ∨ p ∣ k := by
        rcases hp.dvd_mul.mp hp_dvd_abck with h_abc | hk_dvd
        · rcases hp.dvd_mul.mp h_abc with h_ab | hc_dvd
          · rcases hp.dvd_mul.mp h_ab with ha_dvd | hb_dvd
            · exact Or.inl ha_dvd
            · exact Or.inr (Or.inl hb_dvd)
          · exact Or.inr (Or.inr (Or.inl hc_dvd))
        · exact Or.inr (Or.inr (Or.inr hk_dvd))
      rcases hp_cases with ⟨a', ha'⟩ | ⟨b', hb'⟩ | ⟨c', hc'⟩ | ⟨k', hk'⟩
      · subst ha'
        have ha'_pos : 1 ≤ a' := by rcases a' with _ | a' <;> omega
        have hcancel : p * (4 * (b * c * a' * k)) = p * (b + c + p * a') := by linarith
        have heq' := Nat.eq_of_mul_eq_mul_left hp_pos hcancel
        exact ⟨b, c, a', k, hb, hc, ha'_pos, hk, Or.inl (by linarith)⟩
      · subst hb'
        have hb'_pos : 1 ≤ b' := by rcases b' with _ | b' <;> omega
        have hcancel : p * (4 * (a * c * b' * k)) = p * (a + c + p * b') := by linarith
        have heq' := Nat.eq_of_mul_eq_mul_left hp_pos hcancel
        exact ⟨a, c, b', k, ha, hc, hb'_pos, hk, Or.inl (by linarith)⟩
      · subst hc'
        have hc'_pos : 1 ≤ c' := by rcases c' with _ | c' <;> omega
        have hcancel : p * (4 * (a * b * c' * k)) = p * (a + b + p * c') := by linarith
        have heq' := Nat.eq_of_mul_eq_mul_left hp_pos hcancel
        exact ⟨a, b, c', k, ha, hb, hc'_pos, hk, Or.inl (by linarith)⟩
      · subst hk'
        exfalso
        have hk'_pos : 1 ≤ k' := by rcases k' with _ | k' <;> omega
        have hcancel : p * (4 * a * b * c * k') = p * (a + b + c) := by linarith
        have heq' := Nat.eq_of_mul_eq_mul_left hp_pos hcancel
        have hlt := add_add_lt_four_mul ha hb hc hk'_pos
        linarith
  · rintro ⟨a, b, c, k, ha, hb, hc, hk, heq | heq⟩
    · exact ⟨1, 1, p, a, b, c, k, le_rfl, le_rfl, hp_pos, ha, hb, hc, hk,
        one_dvd p, one_dvd p, dvd_rfl, by linarith⟩
    · exact ⟨p, p, 1, a, b, c, k, hp_pos, hp_pos, le_rfl, ha, hb, hc, hk,
        dvd_rfl, dvd_rfl, one_dvd p, by linarith⟩

/-- Unified `4 * a * c * k - 1` Divisibility Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, k ≥ 1` such that
`(4 * a * c * k - 1) ∣ a + p * c` or `(4 * a * c * k - 1) ∣ p * (a + c)`. -/
theorem hasPosSol_iff_four_mul_sub_one_dvd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c k : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧
      ((4 * a * c * k - 1) ∣ a + p * c ∨ (4 * a * c * k - 1) ∣ p * (a + c)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, k, ha, hb, hc, hk, heq | heq⟩
    · have hpos : 1 ≤ 4 * a * c * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc) hk
      have h1 : (4 * a * c * k - 1) * b = a + p * c := by
        have : (4 * a * c * k - 1) * b + b = (4 * a * c * k) * b := by
          calc (4 * a * c * k - 1) * b + b = ((4 * a * c * k - 1) + 1) * b := by ring
            _ = (4 * a * c * k) * b := by rw [Nat.sub_add_cancel hpos]
        linarith
      exact ⟨a, c, k, ha, hc, hk, Or.inl ⟨b, h1.symm⟩⟩
    · have hpos : 1 ≤ 4 * a * b * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hb) hk
      have h1 : (4 * a * b * k - 1) * c = p * (a + b) := by
        have : (4 * a * b * k - 1) * c + c = (4 * a * b * k) * c := by
          calc (4 * a * b * k - 1) * c + c = ((4 * a * b * k - 1) + 1) * c := by ring
            _ = (4 * a * b * k) * c := by rw [Nat.sub_add_cancel hpos]
        linarith
      exact ⟨a, b, k, ha, hb, hk, Or.inr ⟨c, h1.symm⟩⟩
  · rintro ⟨a, c, k, ha, hc, hk, ⟨b, hb_eq⟩ | ⟨b, hb_eq⟩⟩
    · have hpos : 1 ≤ 4 * a * c * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc) hk
      have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      refine ⟨a, b, c, k, ha, hb_pos, hc, hk, Or.inl ?_⟩
      have : (4 * a * c * k - 1) * b + b = (4 * a * c * k) * b := by
        calc (4 * a * c * k - 1) * b + b = ((4 * a * c * k - 1) + 1) * b := by ring
          _ = (4 * a * c * k) * b := by rw [Nat.sub_add_cancel hpos]
      linarith
    · have hpos : 1 ≤ 4 * a * c * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc) hk
      have hb_pos : 1 ≤ b := by
        have : 1 ≤ p * (a + c) := Nat.mul_pos hp_pos (by omega)
        rcases b with _ | b <;> omega
      refine ⟨a, c, b, k, ha, hc, hb_pos, hk, Or.inr ?_⟩
      have : (4 * a * c * k - 1) * b + b = (4 * a * c * k) * b := by
        calc (4 * a * c * k - 1) * b + b = ((4 * a * c * k - 1) + 1) * b := by ring
          _ = (4 * a * c * k) * b := by rw [Nat.sub_add_cancel hpos]
      linarith

/-- Unified `a + c` Sum-Target Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, k ≥ 1` such that
`(p < 4 * a * c * k ∧ (4 * a * c * k - p) ∣ a + c)` or `(4 * a * c * k - 1) ∣ p * (a + c)`. -/
theorem hasPosSol_iff_four_mul_sub_p_or_one_dvd_sum_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c k : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧
      ((p < 4 * a * c * k ∧ (4 * a * c * k - p) ∣ a + c) ∨
       (4 * a * c * k - 1) ∣ p * (a + c)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, k, ha, hb, hc, hk, heq | heq⟩
    · have hlt : p < 4 * a * b * k := by
        have : p * c < (4 * a * b * k) * c := by linarith
        exact Nat.lt_of_mul_lt_mul_right this
      have h1 : (4 * a * b * k - p) * c = a + b := by
        have : (4 * a * b * k - p) * c + p * c = (4 * a * b * k) * c := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        linarith
      exact ⟨a, b, k, ha, hb, hk, Or.inl ⟨hlt, ⟨c, h1.symm⟩⟩⟩
    · have hpos : 1 ≤ 4 * a * b * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hb) hk
      have h1 : (4 * a * b * k - 1) * c = p * (a + b) := by
        have : (4 * a * b * k - 1) * c + c = (4 * a * b * k) * c := by
          calc (4 * a * b * k - 1) * c + c = ((4 * a * b * k - 1) + 1) * c := by ring
            _ = (4 * a * b * k) * c := by rw [Nat.sub_add_cancel hpos]
        linarith
      exact ⟨a, b, k, ha, hb, hk, Or.inr ⟨c, h1.symm⟩⟩
  · rintro ⟨a, c, k, ha, hc, hk, ⟨hlt, ⟨b, hb_eq⟩⟩ | ⟨b, hb_eq⟩⟩
    · have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      refine ⟨a, c, b, k, ha, hc, hb_pos, hk, Or.inl ?_⟩
      have : (4 * a * c * k - p) * b + p * b = (4 * a * c * k) * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    · have hpos : 1 ≤ 4 * a * c * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc) hk
      have hb_pos : 1 ≤ b := by
        have : 1 ≤ p * (a + c) := Nat.mul_pos hp_pos (by omega)
        rcases b with _ | b <;> omega
      refine ⟨a, c, b, k, ha, hc, hb_pos, hk, Or.inr ?_⟩
      have : (4 * a * c * k - 1) * b + b = (4 * a * c * k) * b := by
        calc (4 * a * c * k - 1) * b + b = ((4 * a * c * k - 1) + 1) * b := by ring
          _ = (4 * a * c * k) * b := by rw [Nat.sub_add_cancel hpos]
      linarith

/-- Unified `4 * a * c * k - p` Divisor Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, k ≥ 1` with `p < 4 * a * c * k` such that
`(4 * a * c * k - p) ∣ a + c` or `(4 * a * c * k - p) ∣ a + p * c`. -/
theorem hasPosSol_iff_four_mul_sub_p_dvd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c k : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧ p < 4 * a * c * k ∧
      ((4 * a * c * k - p) ∣ a + c ∨ (4 * a * c * k - p) ∣ a + p * c) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, k, ha, hb, hc, hk, heq | heq⟩
    · have hlt : p < 4 * a * b * k := by
        have : p * c < (4 * a * b * k) * c := by linarith
        exact Nat.lt_of_mul_lt_mul_right this
      have h1 : (4 * a * b * k - p) * c = a + b := by
        have : (4 * a * b * k - p) * c + p * c = (4 * a * b * k) * c := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        linarith
      exact ⟨a, b, k, ha, hb, hk, hlt, Or.inl ⟨c, h1.symm⟩⟩
    · have hpb_pos : 1 ≤ p * b := Nat.mul_pos hp_pos hb
      have hdist : p * (a + b) = p * a + p * b := by ring
      have hmul_eq : (4 * c * b * k) * a = 4 * a * b * c * k := by ring
      have hlt : p < 4 * c * b * k := by
        have : p * a < (4 * c * b * k) * a := by linarith
        exact Nat.lt_of_mul_lt_mul_right this
      have h1 : (4 * c * b * k - p) * a = c + p * b := by
        have : (4 * c * b * k - p) * a + p * a = (4 * c * b * k) * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        linarith
      exact ⟨c, b, k, hc, hb, hk, hlt, Or.inr ⟨a, h1.symm⟩⟩
  · rintro ⟨a, c, k, ha, hc, hk, hlt, ⟨b, hb_eq⟩ | ⟨b, hb_eq⟩⟩
    · have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      refine ⟨a, c, b, k, ha, hc, hb_pos, hk, Or.inl ?_⟩
      have : (4 * a * c * k - p) * b + p * b = (4 * a * c * k) * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    · have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      refine ⟨b, c, a, k, hb_pos, hc, ha, hk, Or.inr ?_⟩
      have : (4 * a * c * k - p) * b + p * b = (4 * a * c * k) * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      linarith

/-- Unified `4 * a * c * w - p` Divisor Equivalence (`a + c` or `4 * a^2 * c + 1`)
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, w ≥ 1` with `p < 4 * a * c * w` such that
`(4 * a * c * w - p) ∣ a + c` or `(4 * a * c * w - p) ∣ 4 * a * a * c + 1`.
Notice that neither dividend `a + c` nor `4 * a^2 * c + 1` depends on `p`! -/
theorem hasPosSol_iff_four_mul_sub_p_dvd_sum_or_four_sq_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c w : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ w ∧ p < 4 * a * c * w ∧
      ((4 * a * c * w - p) ∣ a + c ∨ (4 * a * c * w - p) ∣ 4 * a * a * c + 1) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨a, c, k, ha, hc, hk, hlt, hdvd | ⟨b, hb_eq⟩⟩
    · exact ⟨a, c, k, ha, hc, hk, hlt, Or.inl hdvd⟩
    · have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      set r := 4 * a * c * k - p
      have hr_pos : 1 ≤ r := by omega
      have hpr_eq : p + r = 4 * a * c * k := by omega
      have hid : a * (4 * c * c * k + 1) = r * (b + c) := by
        calc a * (4 * c * c * k + 1) = a + c * (4 * a * c * k) := by ring
          _ = a + c * (p + r) := by rw [← hpr_eq]
          _ = (a + p * c) + c * r := by ring
          _ = r * b + c * r := by rw [hb_eq]
          _ = r * (b + c) := by ring
      have hr_dvd_prod : r ∣ a * (4 * c * c * k + 1) := ⟨b + c, hid⟩
      set u := Nat.gcd r a
      have hu_dvd_r : u ∣ r := Nat.gcd_dvd_left r a
      have hu_dvd_a : u ∣ a := Nat.gcd_dvd_right r a
      have hu_dvd_p : u ∣ p := by
        rcases hu_dvd_r with ⟨qr, hqr⟩
        rcases hu_dvd_a with ⟨qa, hqa⟩
        refine ⟨4 * qa * c * k - qr, ?_⟩
        have h1 : u * qr + p = u * (4 * qa * c * k) := by
          calc u * qr + p = r + p := by rw [← hqr]
            _ = 4 * a * c * k := by omega
            _ = 4 * (u * qa) * c * k := by rw [← hqa]
            _ = u * (4 * qa * c * k) := by ring
        have h2 : qr < 4 * qa * c * k := by
          have : u * qr < u * (4 * qa * c * k) := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        calc p = u * (4 * qa * c * k) - u * qr := by omega
          _ = u * (4 * qa * c * k - qr) := (Nat.mul_sub_left_distrib u (4 * qa * c * k) qr).symm
      have hcop_ra : Nat.Coprime r a := by
        rcases hp.eq_one_or_self_of_dvd u hu_dvd_p with hu1 | hup
        · exact hu1
        · exfalso
          rw [hup] at hu_dvd_r hu_dvd_a
          rcases hu_dvd_r with ⟨r₀, hr₀⟩
          rcases hu_dvd_a with ⟨a₀, ha₀⟩
          have ha₀_pos : 1 ≤ a₀ := by rcases a₀ with _ | a₀ <;> omega
          have hmul_p : p * (4 * a₀ * b * c * k) = p * (a₀ + b + c) := by
            calc p * (4 * a₀ * b * c * k) = (4 * (p * a₀) * c * k) * b := by ring
              _ = (4 * a * c * k) * b := by rw [← ha₀]
              _ = (p + r) * b := by rw [hpr_eq]
              _ = p * b + r * b := by ring
              _ = p * b + (a + p * c) := by rw [← hb_eq]
              _ = p * b + (p * a₀ + p * c) := by rw [ha₀]
              _ = p * (a₀ + b + c) := by ring
          have heq_abc := Nat.eq_of_mul_eq_mul_left hp_pos hmul_p
          have hlt_abc := add_add_lt_four_mul ha₀_pos hb_pos hc hk
          linarith
      have hr_dvd_sq : r ∣ 4 * c * c * k + 1 := hcop_ra.dvd_of_dvd_mul_left hr_dvd_prod
      have hmul_comm : 4 * c * k * a = 4 * a * c * k := by ring
      refine ⟨c, k, a, hc, hk, ha, by linarith, Or.inr ?_⟩
      rwa [hmul_comm]
  · rintro ⟨a, c, w, ha, hc, hw, hlt, hdvd | ⟨M, hM_eq⟩⟩
    · exact ⟨a, c, w, ha, hc, hw, hlt, Or.inl hdvd⟩
    · set r := 4 * a * c * w - p
      have hpr_eq : p + r = 4 * a * c * w := by omega
      have hid2 : w * (r * M) = (w + p * a) + r * a := by
        calc w * (r * M) = w * (4 * a * a * c + 1) := by rw [← hM_eq]
          _ = w + a * (4 * a * c * w) := by ring
          _ = w + a * (p + r) := by rw [← hpr_eq]
          _ = (w + p * a) + r * a := by ring
      have hlt_aw : a < w * M := by
        have : r * a < r * (w * M) := by
          have : r * (w * M) = w * (r * M) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left this
      set b := w * M - a
      have hb_sum : b + a = w * M := by omega
      have hrb_eq : (w + p * a) + r * a = r * b + r * a := by
        calc (w + p * a) + r * a = w * (r * M) := hid2.symm
          _ = r * (w * M) := by ring
          _ = r * (b + a) := by rw [← hb_sum]
          _ = r * b + r * a := by ring
      have hmul_comm : 4 * w * a * c = 4 * a * c * w := by ring
      refine ⟨w, a, c, hw, ha, hc, by linarith, Or.inr ⟨b, ?_⟩⟩
      rw [hmul_comm]
      linarith

/-- Unified Subtraction-Free `4 * a * c ∣ p + r` Equivalence (`r ∣ a + c ∨ r ∣ 4 * a^2 * c + 1`)
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, r ≥ 1` such that
`4 * a * c ∣ p + r` and (`r ∣ a + c` or `r ∣ 4 * a * a * c + 1`). -/
theorem hasPosSol_iff_four_dvd_add_and_dvd_sum_or_four_sq_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      4 * a * c ∣ p + r ∧ (r ∣ a + c ∨ r ∣ 4 * a * a * c + 1) := by
  rw [hasPosSol_iff_four_mul_sub_p_dvd_sum_or_four_sq_add_one_prime hp hp2]
  constructor
  · rintro ⟨a, c, w, ha, hc, _hw, hlt, hdvd⟩
    set r := 4 * a * c * w - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * a * c * w := by omega
    exact ⟨a, c, r, ha, hc, hr_pos, ⟨w, hpr_eq⟩, hdvd⟩
  · rintro ⟨a, c, r, ha, hc, hr, ⟨w, hw_eq⟩, hdvd⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hlt : p < 4 * a * c * w := by omega
    have hsub : 4 * a * c * w - p = r := by omega
    refine ⟨a, c, w, ha, hc, hw_pos, hlt, ?_⟩
    rwa [hsub]

/-- Unified Two-Branch Quadratic Divisor Equivalence (`4 * a^2 * c + p` or `4 * a^2 * c + 1`)
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, w ≥ 1` with `p < 4 * a * c * w` such that
`(4 * a * c * w - p) ∣ 4 * a * a * c + p` or `(4 * a * c * w - p) ∣ 4 * a * a * c + 1`.
Notice that the `p^2` branch of `t₀ ∣ p^2` is completely eliminated! -/
theorem hasPosSol_iff_four_mul_sub_p_dvd_four_sq_add_p_or_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c w : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ w ∧ p < 4 * a * c * w ∧
      ((4 * a * c * w - p) ∣ 4 * a * a * c + p ∨
       (4 * a * c * w - p) ∣ 4 * a * a * c + 1) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_four_mul_sub_p_dvd_sum_or_four_sq_add_one_prime hp hp2] at hsol
    rcases hsol with ⟨a, c, w, ha, hc, hw, hlt, ⟨b, hb_eq⟩ | hdvd⟩
    · set r := 4 * a * c * w - p
      have hpr_eq : p + r = 4 * a * c * w := by omega
      have hid : 4 * a * a * w + p = r * (4 * a * w * b - 1) := by
        have h1 : (4 * a * a * w + p) + r = r * (4 * a * w * b) := by
          calc (4 * a * a * w + p) + r = 4 * a * a * w + (p + r) := by ring
            _ = 4 * a * a * w + 4 * a * c * w := by rw [hpr_eq]
            _ = 4 * a * w * (a + c) := by ring
            _ = 4 * a * w * (r * b) := by rw [hb_eq]
            _ = r * (4 * a * w * b) := by ring
        have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
        have h2 : 1 ≤ 4 * a * w * b :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hw) hb_pos
        calc 4 * a * a * w + p = r * (4 * a * w * b) - r * 1 := by omega
          _ = r * (4 * a * w * b - 1) := (Nat.mul_sub_left_distrib r (4 * a * w * b) 1).symm
      have hmul_comm : 4 * a * w * c = 4 * a * c * w := by ring
      refine ⟨a, w, c, ha, hw, hc, by linarith, Or.inl ?_⟩
      rw [hmul_comm]
      exact ⟨4 * a * w * b - 1, hid⟩
    · exact ⟨a, c, w, ha, hc, hw, hlt, Or.inr hdvd⟩
  · rintro ⟨a, c, w, ha, hc, hw, hlt, hdvd | hdvd⟩
    · rw [hasPosSol_iff_four_mul_sub_dvd_four_sq_add_t₀ hp2]
      exact ⟨p, a, c, w, hp.pos, ha, hc, hw, ⟨p, rfl⟩, hlt, hdvd⟩
    · rw [hasPosSol_iff_four_mul_sub_dvd_four_sq_add_t₀ hp2]
      exact ⟨1, a, c, w, le_rfl, ha, hc, hw, one_dvd (p * p), hlt, hdvd⟩

/-- Unified Subtraction-Free Two-Branch Quadratic Divisor Equivalence
(`4 * a * c ∣ p + r ∧ (r ∣ 4 * a^2 * c + p ∨ r ∣ 4 * a^2 * c + 1)`) for any odd prime `p`. -/
theorem hasPosSol_iff_four_dvd_add_and_dvd_four_sq_add_p_or_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      4 * a * c ∣ p + r ∧ (r ∣ 4 * a * a * c + p ∨ r ∣ 4 * a * a * c + 1) := by
  rw [hasPosSol_iff_four_mul_sub_p_dvd_four_sq_add_p_or_one_prime hp hp2]
  constructor
  · rintro ⟨a, c, w, ha, hc, _hw, hlt, hdvd⟩
    set r := 4 * a * c * w - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * a * c * w := by omega
    exact ⟨a, c, r, ha, hc, hr_pos, ⟨w, hpr_eq⟩, hdvd⟩
  · rintro ⟨a, c, r, ha, hc, hr, ⟨w, hw_eq⟩, hdvd⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hlt : p < 4 * a * c * w := by omega
    have hsub : 4 * a * c * w - p = r := by omega
    refine ⟨a, c, w, ha, hc, hw_pos, hlt, ?_⟩
    rwa [hsub]

/-- Universal Single-Divisibility `4 * a * k * r ∣ n * r + t₀ + 4 * a^2 * k` Equivalence
for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `t₀ ∣ n * n` and `a, k, r ≥ 1` such that
`4 * a * k * r ∣ n * r + t₀ + 4 * a * a * k`. -/
theorem hasPosSol_iff_four_mul_dvd_nr_add_t₀_add_four_sq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ a k r : ℕ, 1 ≤ t₀ ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      t₀ ∣ n * n ∧ 4 * a * k * r ∣ n * r + t₀ + 4 * a * a * k := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_dvd_nh_add_t₀ hn2]
  constructor
  · rintro ⟨t₀, r, a, b, ht₀, hr, ha, _hb, ht₀_dvd, ⟨c, hc_eq⟩, ⟨k, hk_eq⟩⟩
    have hk_pos : 1 ≤ k := by
      have : 1 ≤ n * r + t₀ := by omega
      rcases k with _ | k <;> omega
    refine ⟨t₀, a, k, r, ht₀, ha, hk_pos, hr, ht₀_dvd, ⟨c, ?_⟩⟩
    calc n * r + t₀ + 4 * a * a * k
        = 4 * a * b * k + 4 * a * a * k := by rw [hk_eq]
      _ = 4 * a * k * (a + b) := by ring
      _ = 4 * a * k * (r * c) := by rw [hc_eq]
      _ = 4 * a * k * r * c := by ring
  · rintro ⟨t₀, a, k, r, ht₀, ha, hk, hr, ht₀_dvd, ⟨c, hc_eq⟩⟩
    have hid : (4 * a * k) * (r * c) = (4 * a * k) * a + (n * r + t₀) := by
      calc (4 * a * k) * (r * c) = 4 * a * k * r * c := by ring
        _ = n * r + t₀ + 4 * a * a * k := hc_eq.symm
        _ = (4 * a * k) * a + (n * r + t₀) := by ring
    have hlt_a : a < r * c := by
      have : 1 ≤ n * r := Nat.mul_pos hn hr
      have : (4 * a * k) * a < (4 * a * k) * (r * c) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := r * c - a
    have hb_pos : 1 ≤ b := by omega
    have hsum : a + b = r * c := by omega
    have hnr_eq : n * r + t₀ = 4 * a * b * k := by
      have : (4 * a * k) * (a + b) = (4 * a * k) * a + (n * r + t₀) := by
        rw [hsum, hid]
      linarith
    exact ⟨t₀, r, a, b, ht₀, hr, ha, hb_pos, ht₀_dvd, ⟨c, hsum⟩, ⟨k, hnr_eq⟩⟩

/-- Universal Factor-8 Single-Divisibility `8 * a₁ * k * r ∣ n * r + t₀ + 16 * a₁^2 * k` Equivalence
for all odd `n` (`n % 2 = 1`):
`HasPosSol n` holds if and only if there exist `t₀ ∣ n * n` and `a₁, k, r ≥ 1` such that
`8 * a₁ * k * r ∣ n * r + t₀ + 16 * a₁ * a₁ * k`. -/
theorem hasPosSol_iff_eight_mul_dvd_nr_add_t₀_add_sixteen_sq {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ t₀ a₁ k r : ℕ, 1 ≤ t₀ ∧ 1 ≤ a₁ ∧ 1 ≤ k ∧ 1 ≤ r ∧
      t₀ ∣ n * n ∧ 8 * a₁ * k * r ∣ n * r + t₀ + 16 * a₁ * a₁ * k := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_eight_dvd_add_and_dvd_sixteen_sq_add_t₀ hn2]
  constructor
  · rintro ⟨t₀, a₁, k, w, ht₀, ha₁, hk, hw, ht₀_dvd, ⟨c, hc_eq⟩, ⟨r, hr_eq⟩⟩
    have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
    refine ⟨t₀, a₁, k, r, ht₀, ha₁, hk, hr_pos, ht₀_dvd, ⟨c, ?_⟩⟩
    calc n * r + t₀ + 16 * a₁ * a₁ * k
        = n * r + (16 * a₁ * a₁ * k + t₀) := by ring
      _ = n * r + w * r := by rw [hr_eq]
      _ = (n + w) * r := by ring
      _ = (8 * a₁ * k * c) * r := by rw [hc_eq]
      _ = 8 * a₁ * k * r * c := by ring
  · rintro ⟨t₀, a₁, k, r, ht₀, ha₁, hk, hr, ht₀_dvd, ⟨c, hc_eq⟩⟩
    have hlt : n < 8 * a₁ * k * c := by
      have : n * r < (8 * a₁ * k * c) * r := by
        have : (8 * a₁ * k * c) * r = 8 * a₁ * k * r * c := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set w := 8 * a₁ * k * c - n
    have hw_pos : 1 ≤ w := by omega
    have hnw_eq : n + w = 8 * a₁ * k * c := by omega
    have hwr_eq : 16 * a₁ * a₁ * k + t₀ = w * r := by
      have : w * r + n * r = (8 * a₁ * k * c) * r := by
        calc w * r + n * r = (w + n) * r := (Nat.add_mul w n r).symm
          _ = (8 * a₁ * k * c) * r := by
            have : w + n = 8 * a₁ * k * c := by omega
            rw [this]
      have : (8 * a₁ * k * c) * r = 8 * a₁ * k * r * c := by ring
      omega
    exact ⟨t₀, a₁, k, w, ht₀, ha₁, hk, hw_pos, ht₀_dvd, ⟨c, hnw_eq⟩, ⟨r, hwr_eq⟩⟩

/-- Unbranched Single-Divisibility Prime Characterization I (`4 * a * k * r ∣ p + r + 4 * u * a^2 * k`)
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, k, r ≥ 1` such that
`4 * a * k * r ∣ p + r + 4 * u * a * a * k`. -/
theorem hasPosSol_iff_four_mul_dvd_add_add_four_u_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * k * r ∣ p + r + 4 * u * a * a * k := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_sub_p_or_one_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨a, c, k, ha, hc, hk, ⟨hlt, ⟨b, hb_eq⟩⟩ | ⟨b, hb_eq⟩⟩
    · set r := 4 * a * c * k - p
      have hr_pos : 1 ≤ r := by omega
      have hpr_eq : p + r = 4 * a * c * k := by omega
      refine ⟨1, a, k, r, le_rfl, ha, hk, hr_pos, one_dvd p, ⟨b, ?_⟩⟩
      calc p + r + 4 * 1 * a * a * k
          = 4 * a * c * k + 4 * 1 * a * a * k := by rw [hpr_eq]
        _ = 4 * a * k * (a + c) := by ring
        _ = 4 * a * k * (r * b) := by rw [hb_eq]
        _ = 4 * a * k * r * b := by ring
    · have hb_pos : 1 ≤ b := by
        have : 1 ≤ p * (a + c) := Nat.mul_pos hp_pos (by omega)
        rcases b with _ | b <;> omega
      have hpos : 1 ≤ 4 * a * c * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc) hk
      have heq : 4 * a * b * c * k = p * a + b + p * c := by
        have : (4 * a * c * k - 1) * b + b = (4 * a * c * k) * b := by
          calc (4 * a * c * k - 1) * b + b = ((4 * a * c * k - 1) + 1) * b := by ring
            _ = (4 * a * c * k) * b := by rw [Nat.sub_add_cancel hpos]
        linarith
      have hlt : p < 4 * a * b * k := by
        have hpa_pos : 1 ≤ p * a := Nat.mul_pos hp_pos ha
        have : p * c < (4 * a * b * k) * c := by linarith
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * a * b * k - p
      have hr_pos : 1 ≤ r := by omega
      have hpr_eq : p + r = 4 * a * b * k := by omega
      have hrc_eq : r * c = p * a + b := by
        have : r * c + p * c = (4 * a * b * k) * c := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        linarith
      refine ⟨p, a, k, r, hp_pos, ha, hk, hr_pos, dvd_rfl, ⟨c, ?_⟩⟩
      calc p + r + 4 * p * a * a * k
          = 4 * a * b * k + 4 * p * a * a * k := by rw [hpr_eq]
        _ = 4 * a * k * (p * a + b) := by ring
        _ = 4 * a * k * (r * c) := by rw [← hrc_eq]
        _ = 4 * a * k * r * c := by ring
  · rintro ⟨u, a, k, r, _hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩⟩
    have hid : (4 * a * k) * (r * c) = (4 * a * k) * (u * a) + (p + r) := by
      calc (4 * a * k) * (r * c) = 4 * a * k * r * c := by ring
        _ = p + r + 4 * u * a * a * k := hc_eq.symm
        _ = (4 * a * k) * (u * a) + (p + r) := by ring
    have hlt_ua : u * a < r * c := by
      have : (4 * a * k) * (u * a) < (4 * a * k) * (r * c) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := r * c - u * a
    have hb_pos : 1 ≤ b := by omega
    have hsum : u * a + b = r * c := by omega
    have hpr_eq : p + r = 4 * a * b * k := by
      have : (4 * a * k) * (u * a + b) = (4 * a * k) * (u * a) + (p + r) := by
        rw [hsum, hid]
      linarith
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hsum
      refine ⟨a, b, k, ha, hb_pos, hk, Or.inl ⟨by omega, ⟨c, ?_⟩⟩⟩
      have hsub : 4 * a * b * k - p = r := by omega
      rw [hsub]
      linarith
    · rw [hu_eq] at hsum
      have h4abck : 4 * a * b * c * k = p * (a + c) + b := by
        calc 4 * a * b * c * k = (4 * a * b * k) * c := by ring
          _ = (p + r) * c := by rw [← hpr_eq]
          _ = p * c + r * c := by ring
          _ = p * c + (p * a + b) := by rw [← hsum]
          _ = p * (a + c) + b := by ring
      have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have hpos : 1 ≤ 4 * a * c * k :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc_pos) hk
      have hsub_b : (4 * a * c * k - 1) * b = p * (a + c) := by
        have : (4 * a * c * k - 1) * b + b = (4 * a * c * k) * b := by
          calc (4 * a * c * k - 1) * b + b = ((4 * a * c * k - 1) + 1) * b := by ring
            _ = (4 * a * c * k) * b := by rw [Nat.sub_add_cancel hpos]
        linarith
      exact ⟨a, c, k, ha, hc_pos, hk, Or.inr ⟨b, hsub_b.symm⟩⟩

/-- Unbranched Single-Divisibility Prime Characterization II (`4 * a * k * r ∣ p * r + u + 4 * a^2 * k`)
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, k, r ≥ 1` such that
`4 * a * k * r ∣ p * r + u + 4 * a * a * k`. -/
theorem hasPosSol_iff_four_mul_dvd_pr_add_u_add_four_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * k * r ∣ p * r + u + 4 * a * a * k := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_dvd_add_and_dvd_four_sq_add_p_or_one_prime hp hp2]
  constructor
  · rintro ⟨a, k, w, ha, hk, hw, ⟨c, hc_eq⟩, ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩⟩
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨p, a, k, r, hp_pos, ha, hk, hr_pos, dvd_rfl, ⟨c, ?_⟩⟩
      calc p * r + p + 4 * a * a * k
          = p * r + (4 * a * a * k + p) := by ring
        _ = p * r + w * r := by rw [hr_eq]
        _ = (p + w) * r := by ring
        _ = (4 * a * k * c) * r := by rw [hc_eq]
        _ = 4 * a * k * r * c := by ring
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨1, a, k, r, le_rfl, ha, hk, hr_pos, one_dvd p, ⟨c, ?_⟩⟩
      calc p * r + 1 + 4 * a * a * k
          = p * r + (4 * a * a * k + 1) := by ring
        _ = p * r + w * r := by rw [hr_eq]
        _ = (p + w) * r := by ring
        _ = (4 * a * k * c) * r := by rw [hc_eq]
        _ = 4 * a * k * r * c := by ring
  · rintro ⟨u, a, k, r, _hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩⟩
    have hlt : p < 4 * a * k * c := by
      have : p * r < (4 * a * k * c) * r := by
        have : (4 * a * k * c) * r = 4 * a * k * r * c := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set w := 4 * a * k * c - p
    have hw_pos : 1 ≤ w := by omega
    have hpw_eq : p + w = 4 * a * k * c := by omega
    have hwr_eq : 4 * a * a * k + u = w * r := by
      have : w * r + p * r = (4 * a * k * c) * r := by
        calc w * r + p * r = (w + p) * r := (Nat.add_mul w p r).symm
          _ = (4 * a * k * c) * r := by
            have : w + p = 4 * a * k * c := by omega
            rw [this]
      have : (4 * a * k * c) * r = 4 * a * k * r * c := by ring
      omega
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hwr_eq
      exact ⟨a, k, w, ha, hk, hw_pos, ⟨c, hpw_eq⟩, Or.inr ⟨r, hwr_eq⟩⟩
    · rw [hu_eq] at hwr_eq
      exact ⟨a, k, w, ha, hk, hw_pos, ⟨c, hpw_eq⟩, Or.inl ⟨r, hwr_eq⟩⟩

/-- Unbranched `(4 * a * c * k - 1) ∣ p + 4 * u * a^2 * k` Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, c, k ≥ 1` such that
`(4 * a * c * k - 1) ∣ p + 4 * u * a * a * k`.
Notice that `c` appears ONLY in the divisor `4 * a * c * k - 1` and nowhere in the dividend! -/
theorem hasPosSol_iff_four_mul_sub_one_dvd_p_add_four_u_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c k : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ p ∧ (4 * a * c * k - 1) ∣ p + 4 * u * a * a * k := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_dvd_add_add_four_u_sq_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hpos : 1 ≤ 4 * a * c * k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc_pos) hk
    have hsub_r : (4 * a * c * k - 1) * r = p + 4 * u * a * a * k := by
      have : (4 * a * c * k - 1) * r + r = (4 * a * c * k) * r := by
        calc (4 * a * c * k - 1) * r + r = ((4 * a * c * k - 1) + 1) * r := by ring
          _ = (4 * a * c * k) * r := by rw [Nat.sub_add_cancel hpos]
      linarith
    exact ⟨u, a, c, k, hu, ha, hc_pos, hk, hu_dvd, ⟨r, hsub_r.symm⟩⟩
  · rintro ⟨u, a, c, k, hu, ha, hc, hk, hu_dvd, ⟨r, hr_eq⟩⟩
    have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
    have hpos : 1 ≤ 4 * a * c * k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc) hk
    refine ⟨u, a, k, r, hu, ha, hk, hr_pos, hu_dvd, ⟨c, ?_⟩⟩
    have : (4 * a * c * k - 1) * r + r = (4 * a * c * k) * r := by
      calc (4 * a * c * k - 1) * r + r = ((4 * a * c * k - 1) + 1) * r := by ring
        _ = (4 * a * c * k) * r := by rw [Nat.sub_add_cancel hpos]
    linarith

/-- Unbranched Subtraction-Free `4 * a * k ∣ f + 1 ∧ f ∣ p + 4 * u * a^2 * k` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_four_dvd_add_one_and_dvd_p_add_four_u_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k f : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ f ∧
      u ∣ p ∧ 4 * a * k ∣ f + 1 ∧ f ∣ p + 4 * u * a * a * k := by
  rw [hasPosSol_iff_four_mul_sub_one_dvd_p_add_four_u_sq_prime hp hp2]
  constructor
  · rintro ⟨u, a, c, k, hu, ha, hc, hk, hu_dvd, hdvd⟩
    have hpos : 4 ≤ 4 * a * c * k := by
      have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
      linarith
    set f := 4 * a * c * k - 1
    have hf_pos : 1 ≤ f := by omega
    have hf_eq : f + 1 = 4 * a * k * c := by
      calc f + 1 = 4 * a * c * k := Nat.sub_add_cancel (by omega)
        _ = 4 * a * k * c := by ring
    exact ⟨u, a, k, f, hu, ha, hk, hf_pos, hu_dvd, ⟨c, hf_eq⟩, hdvd⟩
  · rintro ⟨u, a, k, f, hu, ha, hk, _hf, hu_dvd, ⟨c, hc_eq⟩, hdvd⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hsub : 4 * a * c * k - 1 = f := by
      have : 4 * a * c * k = 4 * a * k * c := by ring
      omega
    refine ⟨u, a, c, k, hu, ha, hc_pos, hk, hu_dvd, ?_⟩
    rwa [hsub]

/-- Unbranched `(4 * a * c * w - p) ∣ 4 * a^2 * c + u` Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, c, w ≥ 1` with `p < 4 * a * c * w`
such that `(4 * a * c * w - p) ∣ 4 * a * a * c + u`.
Notice that `t₀ = p^2` is completely eliminated! -/
theorem hasPosSol_iff_four_mul_sub_p_dvd_four_sq_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c w : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ w ∧
      u ∣ p ∧ p < 4 * a * c * w ∧ (4 * a * c * w - p) ∣ 4 * a * a * c + u := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_sub_p_dvd_four_sq_add_p_or_one_prime hp hp2]
  constructor
  · rintro ⟨a, c, w, ha, hc, hw, hlt, hdvd | hdvd⟩
    · exact ⟨p, a, c, w, hp_pos, ha, hc, hw, dvd_rfl, hlt, hdvd⟩
    · exact ⟨1, a, c, w, le_rfl, ha, hc, hw, one_dvd p, hlt, hdvd⟩
  · rintro ⟨u, a, c, w, _hu, ha, hc, hw, hu_dvd, hlt, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hdvd
      exact ⟨a, c, w, ha, hc, hw, hlt, Or.inr hdvd⟩
    · rw [hu_eq] at hdvd
      exact ⟨a, c, w, ha, hc, hw, hlt, Or.inl hdvd⟩

/-- Unbranched Subtraction-Free `4 * a * c ∣ p + r ∧ r ∣ 4 * a^2 * c + u` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_four_dvd_add_and_dvd_four_sq_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * c ∣ p + r ∧ r ∣ 4 * a * a * c + u := by
  rw [hasPosSol_iff_four_mul_sub_p_dvd_four_sq_add_u_prime hp hp2]
  constructor
  · rintro ⟨u, a, c, w, hu, ha, hc, _hw, hu_dvd, hlt, hdvd⟩
    set r := 4 * a * c * w - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * a * c * w := by omega
    exact ⟨u, a, c, r, hu, ha, hc, hr_pos, hu_dvd, ⟨w, hpr_eq⟩, hdvd⟩
  · rintro ⟨u, a, c, r, hu, ha, hc, _hr, hu_dvd, ⟨w, hw_eq⟩, hdvd⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hlt : p < 4 * a * c * w := by omega
    have hsub : 4 * a * c * w - p = r := by omega
    refine ⟨u, a, c, w, hu, ha, hc, hw_pos, hu_dvd, hlt, ?_⟩
    rwa [hsub]

/-- Factor-8 Rosati Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, b, c, k ≥ 1` such that
`8 * a * b * c * k = u * a + 2 * b + p * c` or `8 * a * b * c * k = u * a + 2 * p * b + c`. -/
theorem hasPosSol_iff_eight_rosati_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a b c k : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ p ∧ (8 * a * b * c * k = u * a + 2 * b + p * c ∨
               8 * a * b * c * k = u * a + 2 * p * b + c) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, c, k, ha, hb, hc, hk, heq | heq⟩
    · have heven : a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 := by
        by_contra h_all_odd
        obtain ⟨kp, hkp⟩ : 2 ∣ p - 1 := by omega
        obtain ⟨ka, hka⟩ : 2 ∣ a - 1 := by omega
        obtain ⟨kb, hkb⟩ : 2 ∣ b - 1 := by omega
        obtain ⟨kc, hkc⟩ : 2 ∣ c - 1 := by omega
        have hp_e : p = 2 * kp + 1 := by omega
        have ha_e : a = 2 * ka + 1 := by omega
        have hb_e : b = 2 * kb + 1 := by omega
        have hc_e : c = 2 * kc + 1 := by omega
        have hlhs : (4 * a * b * c * k) % 2 = 0 := by
          have : 4 * a * b * c * k = 2 * (2 * a * b * c * k) := by ring
          omega
        have hrhs : (a + b + p * c) % 2 = 1 := by
          have : a + b + p * c = 2 * (ka + kb + 2 * kp * kc + kp + kc + 1) + 1 := by
            rw [hp_e, ha_e, hb_e, hc_e]; ring
          omega
        omega
      rcases heven with ha_even | hb_even | hc_even
      · refine ⟨1, b, a / 2, c, k, le_rfl, hb, by omega, hc, hk, one_dvd p, Or.inl ?_⟩
        have h2a : 2 * (a / 2) = a := by omega
        calc 8 * b * (a / 2) * c * k = 4 * (2 * (a / 2)) * b * c * k := by ring
          _ = 4 * a * b * c * k := by rw [h2a]
          _ = a + b + p * c := heq
          _ = 2 * (a / 2) + b + p * c := by rw [h2a]
          _ = 1 * b + 2 * (a / 2) + p * c := by ring
      · refine ⟨1, a, b / 2, c, k, le_rfl, ha, by omega, hc, hk, one_dvd p, Or.inl ?_⟩
        have h2b : 2 * (b / 2) = b := by omega
        calc 8 * a * (b / 2) * c * k = 4 * a * (2 * (b / 2)) * c * k := by ring
          _ = 4 * a * b * c * k := by rw [h2b]
          _ = a + b + p * c := heq
          _ = a + 2 * (b / 2) + p * c := by rw [h2b]
          _ = 1 * a + 2 * (b / 2) + p * c := by ring
      · refine ⟨1, a, c / 2, b, k, le_rfl, ha, by omega, hb, hk, one_dvd p, Or.inr ?_⟩
        have h2c : 2 * (c / 2) = c := by omega
        calc 8 * a * (c / 2) * b * k = 4 * a * b * (2 * (c / 2)) * k := by ring
          _ = 4 * a * b * c * k := by rw [h2c]
          _ = a + b + p * c := heq
          _ = a + b + p * (2 * (c / 2)) := by rw [h2c]
          _ = 1 * a + 2 * p * (c / 2) + b := by ring
    · have heven : a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 := by
        by_contra h_all_odd
        obtain ⟨kp, hkp⟩ : 2 ∣ p - 1 := by omega
        obtain ⟨ka, hka⟩ : 2 ∣ a - 1 := by omega
        obtain ⟨kb, hkb⟩ : 2 ∣ b - 1 := by omega
        obtain ⟨kc, hkc⟩ : 2 ∣ c - 1 := by omega
        have hp_e : p = 2 * kp + 1 := by omega
        have ha_e : a = 2 * ka + 1 := by omega
        have hb_e : b = 2 * kb + 1 := by omega
        have hc_e : c = 2 * kc + 1 := by omega
        have hlhs : (4 * a * b * c * k) % 2 = 0 := by
          have : 4 * a * b * c * k = 2 * (2 * a * b * c * k) := by ring
          omega
        have hrhs : (p * (a + b) + c) % 2 = 1 := by
          have : p * (a + b) + c = 2 * (2 * kp * ka + 2 * kp * kb + 2 * kp + ka + kb + kc + 1) + 1 := by
            rw [hp_e, ha_e, hb_e, hc_e]; ring
          omega
        omega
      rcases heven with ha_even | hb_even | hc_even
      · refine ⟨p, b, a / 2, c, k, hp_pos, hb, by omega, hc, hk, dvd_rfl, Or.inr ?_⟩
        have h2a : 2 * (a / 2) = a := by omega
        calc 8 * b * (a / 2) * c * k = 4 * (2 * (a / 2)) * b * c * k := by ring
          _ = 4 * a * b * c * k := by rw [h2a]
          _ = p * (a + b) + c := heq
          _ = p * (2 * (a / 2) + b) + c := by rw [h2a]
          _ = p * b + 2 * p * (a / 2) + c := by ring
      · refine ⟨p, a, b / 2, c, k, hp_pos, ha, by omega, hc, hk, dvd_rfl, Or.inr ?_⟩
        have h2b : 2 * (b / 2) = b := by omega
        calc 8 * a * (b / 2) * c * k = 4 * a * (2 * (b / 2)) * c * k := by ring
          _ = 4 * a * b * c * k := by rw [h2b]
          _ = p * (a + b) + c := heq
          _ = p * (a + 2 * (b / 2)) + c := by rw [h2b]
          _ = p * a + 2 * p * (b / 2) + c := by ring
      · refine ⟨p, a, c / 2, b, k, hp_pos, ha, by omega, hb, hk, dvd_rfl, Or.inl ?_⟩
        have h2c : 2 * (c / 2) = c := by omega
        calc 8 * a * (c / 2) * b * k = 4 * a * b * (2 * (c / 2)) * k := by ring
          _ = 4 * a * b * c * k := by rw [h2c]
          _ = p * (a + b) + c := heq
          _ = p * (a + b) + 2 * (c / 2) := by rw [h2c]
          _ = p * a + 2 * (c / 2) + p * b := by ring
  · rintro ⟨u, a, b, c, k, hu, ha, hb, hc, hk, hu_dvd, heq | heq⟩
    · rw [hasPosSol_iff_three_divisors_eight_linear hp2]
      exact ⟨u, 1, p, a, b, c, k, hu, le_rfl, hp_pos, ha, hb, hc, hk,
        hu_dvd, one_dvd p, dvd_rfl, by linarith⟩
    · rw [hasPosSol_iff_three_divisors_eight_linear hp2]
      exact ⟨u, p, 1, a, b, c, k, hu, hp_pos, le_rfl, ha, hb, hc, hk,
        hu_dvd, dvd_rfl, one_dvd p, by linarith⟩

/-- Factor-8 Quadratic Divisibility Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, c, k ≥ 1` such that
(`p < 8 * a * c * k` and `(8 * a * c * k - p) ∣ 4 * a * a * k + u`) or
`(8 * a * c * k - 1) ∣ p + 4 * u * a * a * k`. -/
theorem hasPosSol_iff_eight_mul_sub_p_or_one_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c k : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧ u ∣ p ∧
      ((p < 8 * a * c * k ∧ (8 * a * c * k - p) ∣ 4 * a * a * k + u) ∨
       (8 * a * c * k - 1) ∣ p + 4 * u * a * a * k) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, b, c, k, hu, ha, hb, hc, hk, hu_dvd, heq | heq⟩
    · rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · rw [hu_eq] at heq
        have hlt : p < 8 * a * b * k := by
          have : p * c < (8 * a * b * k) * c := by
            have : (8 * a * b * k) * c = 8 * a * b * c * k := by ring
            omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hlt_c : 1 < 4 * a * k * c := by
          have : 1 ≤ a * k * c := Nat.mul_pos (Nat.mul_pos ha hk) hc
          linarith
        have hprod : (8 * a * b * k - p) * (4 * a * k * c - 1) = 4 * a * a * k + p := by
          have h1 : (8 * a * b * k - p) * c + p * c = 8 * a * b * c * k := by
            calc (8 * a * b * k - p) * c + p * c = ((8 * a * b * k - p) + p) * c := by ring
              _ = (8 * a * b * k) * c := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          have h2 : (8 * a * b * k - p) * c = a + 2 * b := by linarith
          have h3 : (8 * a * b * k - p) * (4 * a * k * c - 1) + (8 * a * b * k - p)
              = 4 * a * k * ((8 * a * b * k - p) * c) := by
            calc (8 * a * b * k - p) * (4 * a * k * c - 1) + (8 * a * b * k - p)
                = (8 * a * b * k - p) * ((4 * a * k * c - 1) + 1) := by ring
              _ = (8 * a * b * k - p) * (4 * a * k * c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 4 * a * k * ((8 * a * b * k - p) * c) := by ring
          rw [h2] at h3
          have h4 : (8 * a * b * k - p) + p = 8 * a * b * k := Nat.sub_add_cancel (by omega)
          linarith
        exact ⟨p, a, b, k, hp_pos, ha, hb, hk, dvd_rfl,
          Or.inl ⟨hlt, ⟨4 * a * k * c - 1, hprod.symm⟩⟩⟩
      · rw [hu_eq] at heq
        have hlt_ack : 1 < 4 * a * c * k := by
          have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
          linarith
        have hsub_b : (4 * a * c * k - 1) * (2 * b) = p * (a + c) := by
          have h1 : (4 * a * c * k - 1) * (2 * b) + 2 * b = 8 * a * b * c * k := by
            calc (4 * a * c * k - 1) * (2 * b) + 2 * b
                = ((4 * a * c * k - 1) + 1) * (2 * b) := by ring
              _ = (4 * a * c * k) * (2 * b) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        have hdvd_pac : (4 * a * c * k - 1) ∣ p * (a + c) := ⟨2 * b, hsub_b.symm⟩
        have hlt_sum : a + c < 4 * a * c * k - 1 := by
          have h1 := add_add_lt_four_mul ha le_rfl hc hk
          have h2 : 4 * a * 1 * c * k = 4 * a * c * k := by ring
          omega
        have hp_dvd_f : p ∣ 4 * a * c * k - 1 := by
          by_contra hnot
          have hcop : Nat.Coprime (4 * a * c * k - 1) p :=
            (hp.coprime_iff_not_dvd.mpr hnot).symm
          have hdvd_ac : (4 * a * c * k - 1) ∣ a + c :=
            hcop.dvd_of_dvd_mul_left hdvd_pac
          have hle : 4 * a * c * k - 1 ≤ a + c :=
            Nat.le_of_dvd (by omega) hdvd_ac
          omega
        obtain ⟨f₀, hf₀_eq⟩ := hp_dvd_f
        have hf₀_pos : 1 ≤ f₀ := by rcases f₀ with _ | f₀ <;> omega
        have hp_mul_f₀ : p * (2 * b * f₀) = p * (a + c) := by
          calc p * (2 * b * f₀) = (p * f₀) * (2 * b) := by ring
            _ = (4 * a * c * k - 1) * (2 * b) := by rw [← hf₀_eq]
            _ = p * (a + c) := hsub_b
        have h2bf₀ : 2 * b * f₀ = a + c := Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_f₀
        have h4ack : 4 * a * c * k = p * f₀ + 1 := by omega
        have hid : (8 * a * b * k) * f₀ = p * f₀ + (4 * a * a * k + 1) := by
          calc (8 * a * b * k) * f₀ = 4 * a * k * (2 * b * f₀) := by ring
            _ = 4 * a * k * (a + c) := by rw [h2bf₀]
            _ = 4 * a * a * k + 4 * a * c * k := by ring
            _ = 4 * a * a * k + (p * f₀ + 1) := by rw [h4ack]
            _ = p * f₀ + (4 * a * a * k + 1) := by ring
        have hlt_p : p < 8 * a * b * k := by
          have : p * f₀ < (8 * a * b * k) * f₀ := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (8 * a * b * k - p) * f₀ = 4 * a * a * k + 1 := by
          have : (8 * a * b * k - p) * f₀ + p * f₀ = (8 * a * b * k) * f₀ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        exact ⟨1, a, b, k, le_rfl, ha, hb, hk, one_dvd p,
          Or.inl ⟨hlt_p, ⟨f₀, hprod.symm⟩⟩⟩
    · have hlt_8 : 1 < 8 * a * b * k := by
        have : 1 ≤ a * b * k := Nat.mul_pos (Nat.mul_pos ha hb) hk
        linarith
      have hsub_c : (8 * a * b * k - 1) * c = u * a + 2 * p * b := by
        have h1 : (8 * a * b * k - 1) * c + c = 8 * a * b * c * k := by
          calc (8 * a * b * k - 1) * c + c = ((8 * a * b * k - 1) + 1) * c := by ring
            _ = (8 * a * b * k) * c := by rw [Nat.sub_add_cancel (by omega)]
            _ = 8 * a * b * c * k := by ring
        linarith
      have h2_p : (8 * a * b * k - 1) * p + p = 8 * a * b * k * p := by
        calc (8 * a * b * k - 1) * p + p = ((8 * a * b * k - 1) + 1) * p := by ring
          _ = 8 * a * b * k * p := by rw [Nat.sub_add_cancel (by omega)]
      have h3_p : (8 * a * b * k - 1) * (4 * a * k * c)
          = 4 * u * a * a * k + 8 * a * b * k * p := by
        calc (8 * a * b * k - 1) * (4 * a * k * c)
            = 4 * a * k * ((8 * a * b * k - 1) * c) := by ring
          _ = 4 * a * k * (u * a + 2 * p * b) := by rw [hsub_c]
          _ = 4 * u * a * a * k + 8 * a * b * k * p := by ring
      have hlt_4ac : p < 4 * a * k * c := by
        have : (8 * a * b * k - 1) * p < (8 * a * b * k - 1) * (4 * a * k * c) := by
          have : 1 ≤ u * a * a * k := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu ha) ha) hk
          linarith
        exact Nat.lt_of_mul_lt_mul_left this
      have hprod : (8 * a * b * k - 1) * (4 * a * k * c - p) = p + 4 * u * a * a * k := by
        have h1 : (8 * a * b * k - 1) * (4 * a * k * c - p) + (8 * a * b * k - 1) * p
            = (8 * a * b * k - 1) * (4 * a * k * c) := by
          calc (8 * a * b * k - 1) * (4 * a * k * c - p) + (8 * a * b * k - 1) * p
              = (8 * a * b * k - 1) * ((4 * a * k * c - p) + p) := by ring
            _ = (8 * a * b * k - 1) * (4 * a * k * c) := by rw [Nat.sub_add_cancel (by omega)]
        linarith
      exact ⟨u, a, b, k, hu, ha, hb, hk, hu_dvd,
        Or.inr ⟨4 * a * k * c - p, hprod.symm⟩⟩
  · rintro ⟨u, a, c, k, hu, ha, hc, hk, hu_dvd, ⟨hlt, hdvd⟩ | hdvd⟩
    · rw [hasPosSol_iff_four_mul_sub_p_dvd_four_sq_add_u_prime hp hp2]
      have h8 : 4 * a * k * (2 * c) = 8 * a * c * k := by ring
      exact ⟨u, a, k, 2 * c, hu, ha, hk, by omega, hu_dvd, by linarith, by rwa [h8]⟩
    · rw [hasPosSol_iff_four_mul_sub_one_dvd_p_add_four_u_sq_prime hp hp2]
      have h8 : 4 * a * (2 * c) * k = 8 * a * c * k := by ring
      exact ⟨u, a, 2 * c, k, hu, ha, by omega, hk, hu_dvd, by rwa [h8]⟩

/-- Unbranched Factor-8 & Factor-4 `8 * k ∣ p + r ∧ 4 * a * k ∣ p + r ∧ r ∣ 4 * a^2 * k + u`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_eight_and_four_dvd_add_and_dvd_four_sq_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 8 * k ∣ p + r ∧ 4 * a * k ∣ p + r ∧ r ∣ 4 * a * a * k + u := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, b, c, k, hu, ha, hb, hc, hk, hu_dvd, heq | heq⟩
    · rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · rw [hu_eq] at heq
        have hlt : p < 8 * a * b * k := by
          have : p * c < (8 * a * b * k) * c := by
            have : (8 * a * b * k) * c = 8 * a * b * c * k := by ring
            omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hlt_c : 1 < 4 * a * k * c := by
          have : 1 ≤ a * k * c := Nat.mul_pos (Nat.mul_pos ha hk) hc
          linarith
        have hprod : (8 * a * b * k - p) * (4 * a * k * c - 1) = 4 * a * a * k + p := by
          have h1 : (8 * a * b * k - p) * c + p * c = 8 * a * b * c * k := by
            calc (8 * a * b * k - p) * c + p * c = ((8 * a * b * k - p) + p) * c := by ring
              _ = (8 * a * b * k) * c := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          have h2 : (8 * a * b * k - p) * c = a + 2 * b := by linarith
          have h3 : (8 * a * b * k - p) * (4 * a * k * c - 1) + (8 * a * b * k - p)
              = 4 * a * k * ((8 * a * b * k - p) * c) := by
            calc (8 * a * b * k - p) * (4 * a * k * c - 1) + (8 * a * b * k - p)
                = (8 * a * b * k - p) * ((4 * a * k * c - 1) + 1) := by ring
              _ = (8 * a * b * k - p) * (4 * a * k * c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 4 * a * k * ((8 * a * b * k - p) * c) := by ring
          rw [h2] at h3
          have h4 : (8 * a * b * k - p) + p = 8 * a * b * k := Nat.sub_add_cancel (by omega)
          linarith
        set r := 8 * a * b * k - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * a * b * k := by omega
        exact ⟨p, a, k, r, hp_pos, ha, hk, hr_pos, dvd_rfl,
          ⟨a * b, by rw [hpr_eq]; ring⟩, ⟨2 * b, by rw [hpr_eq]; ring⟩,
          ⟨4 * a * k * c - 1, hprod.symm⟩⟩
      · rw [hu_eq] at heq
        have hlt_ack : 1 < 4 * a * c * k := by
          have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
          linarith
        have hsub_b : (4 * a * c * k - 1) * (2 * b) = p * (a + c) := by
          have h1 : (4 * a * c * k - 1) * (2 * b) + 2 * b = 8 * a * b * c * k := by
            calc (4 * a * c * k - 1) * (2 * b) + 2 * b
                = ((4 * a * c * k - 1) + 1) * (2 * b) := by ring
              _ = (4 * a * c * k) * (2 * b) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        have hdvd_pac : (4 * a * c * k - 1) ∣ p * (a + c) := ⟨2 * b, hsub_b.symm⟩
        have hlt_sum : a + c < 4 * a * c * k - 1 := by
          have h1 := add_add_lt_four_mul ha le_rfl hc hk
          have h2 : 4 * a * 1 * c * k = 4 * a * c * k := by ring
          omega
        have hp_dvd_f : p ∣ 4 * a * c * k - 1 := by
          by_contra hnot
          have hcop : Nat.Coprime (4 * a * c * k - 1) p :=
            (hp.coprime_iff_not_dvd.mpr hnot).symm
          have hdvd_ac : (4 * a * c * k - 1) ∣ a + c :=
            hcop.dvd_of_dvd_mul_left hdvd_pac
          have hle : 4 * a * c * k - 1 ≤ a + c :=
            Nat.le_of_dvd (by omega) hdvd_ac
          omega
        obtain ⟨f₀, hf₀_eq⟩ := hp_dvd_f
        have hf₀_pos : 1 ≤ f₀ := by rcases f₀ with _ | f₀ <;> omega
        have hp_mul_f₀ : p * (2 * b * f₀) = p * (a + c) := by
          calc p * (2 * b * f₀) = (p * f₀) * (2 * b) := by ring
            _ = (4 * a * c * k - 1) * (2 * b) := by rw [← hf₀_eq]
            _ = p * (a + c) := hsub_b
        have h2bf₀ : 2 * b * f₀ = a + c := Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_f₀
        have h4ack : 4 * a * c * k = p * f₀ + 1 := by omega
        have hid : (8 * a * b * k) * f₀ = p * f₀ + (4 * a * a * k + 1) := by
          calc (8 * a * b * k) * f₀ = 4 * a * k * (2 * b * f₀) := by ring
            _ = 4 * a * k * (a + c) := by rw [h2bf₀]
            _ = 4 * a * a * k + 4 * a * c * k := by ring
            _ = 4 * a * a * k + (p * f₀ + 1) := by rw [h4ack]
            _ = p * f₀ + (4 * a * a * k + 1) := by ring
        have hlt_p : p < 8 * a * b * k := by
          have : p * f₀ < (8 * a * b * k) * f₀ := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (8 * a * b * k - p) * f₀ = 4 * a * a * k + 1 := by
          have : (8 * a * b * k - p) * f₀ + p * f₀ = (8 * a * b * k) * f₀ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 8 * a * b * k - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * a * b * k := by omega
        exact ⟨1, a, k, r, le_rfl, ha, hk, hr_pos, one_dvd p,
          ⟨a * b, by rw [hpr_eq]; ring⟩, ⟨2 * b, by rw [hpr_eq]; ring⟩, ⟨f₀, hprod.symm⟩⟩
    · rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · rw [hu_eq] at heq
        have hlt_8bck : 1 < 8 * b * c * k := by
          have : 1 ≤ b * c * k := Nat.mul_pos (Nat.mul_pos hb hc) hk
          linarith
        have hsub_a : (8 * b * c * k - 1) * a = 2 * p * b + c := by
          have h1 : (8 * b * c * k - 1) * a + a = 8 * a * b * c * k := by
            calc (8 * b * c * k - 1) * a + a = ((8 * b * c * k - 1) + 1) * a := by ring
              _ = (8 * b * c * k) * a := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        set a' := 2 * p * b
        have ha'_pos : 1 ≤ a' := Nat.mul_pos (Nat.mul_pos (by omega) hp_pos) hb
        have hid : (4 * a' * k * a) * (8 * b * c * k - 1)
            = p * (8 * b * c * k - 1) + (4 * a' * a' * k + p) := by
          have h1 : p * (8 * b * c * k - 1) + p = p * (8 * b * c * k) := by
            calc p * (8 * b * c * k - 1) + p = p * ((8 * b * c * k - 1) + 1) := by ring
              _ = p * (8 * b * c * k) := by rw [Nat.sub_add_cancel (by omega)]
          have h2 : (4 * a' * k * a) * (8 * b * c * k - 1)
              = 4 * a' * a' * k + p * (8 * b * c * k) := by
            calc (4 * a' * k * a) * (8 * b * c * k - 1)
                = 4 * a' * k * ((8 * b * c * k - 1) * a) := by ring
              _ = 4 * a' * k * (2 * p * b + c) := by rw [hsub_a]
              _ = 4 * a' * a' * k + p * (8 * b * c * k) := by ring
          linarith
        have hlt_p : p < 4 * a' * k * a := by
          have : p * (8 * b * c * k - 1) < (4 * a' * k * a) * (8 * b * c * k - 1) := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (4 * a' * k * a - p) * (8 * b * c * k - 1) = 4 * a' * a' * k + p := by
          have : (4 * a' * k * a - p) * (8 * b * c * k - 1) + p * (8 * b * c * k - 1)
              = (4 * a' * k * a) * (8 * b * c * k - 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 4 * a' * k * a - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 4 * a' * k * a := by omega
        exact ⟨p, a', k, r, hp_pos, ha'_pos, hk, hr_pos, dvd_rfl,
          ⟨p * b * a, by rw [hpr_eq]; ring⟩, ⟨a, hpr_eq⟩, ⟨8 * b * c * k - 1, hprod.symm⟩⟩
      · rw [hu_eq] at heq
        have hlt_8abk : 1 < 8 * a * b * k := by
          have : 1 ≤ a * b * k := Nat.mul_pos (Nat.mul_pos ha hb) hk
          linarith
        have hsub_c : (8 * a * b * k - 1) * c = p * (a + 2 * b) := by
          have h1 : (8 * a * b * k - 1) * c + c = 8 * a * b * c * k := by
            calc (8 * a * b * k - 1) * c + c = ((8 * a * b * k - 1) + 1) * c := by ring
              _ = (8 * a * b * k) * c := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        have hdvd_pab : (8 * a * b * k - 1) ∣ p * (a + 2 * b) := ⟨c, hsub_c.symm⟩
        have hlt_sum : a + 2 * b < 8 * a * b * k - 1 := by
          have h1 := add_add_lt_four_mul ha (by omega : 1 ≤ 2 * b) le_rfl hk
          have h2 : 4 * a * (2 * b) * 1 * k = 8 * a * b * k := by ring
          omega
        have hp_dvd_f : p ∣ 8 * a * b * k - 1 := by
          by_contra hnot
          have hcop : Nat.Coprime (8 * a * b * k - 1) p :=
            (hp.coprime_iff_not_dvd.mpr hnot).symm
          have hdvd_ab : (8 * a * b * k - 1) ∣ a + 2 * b :=
            hcop.dvd_of_dvd_mul_left hdvd_pab
          have hle : 8 * a * b * k - 1 ≤ a + 2 * b :=
            Nat.le_of_dvd (by omega) hdvd_ab
          omega
        obtain ⟨f₀, hf₀_eq⟩ := hp_dvd_f
        have hf₀_pos : 1 ≤ f₀ := by rcases f₀ with _ | f₀ <;> omega
        have hp_mul_f₀ : p * (c * f₀) = p * (a + 2 * b) := by
          calc p * (c * f₀) = (p * f₀) * c := by ring
            _ = (8 * a * b * k - 1) * c := by rw [← hf₀_eq]
            _ = p * (a + 2 * b) := hsub_c
        have hcf₀ : c * f₀ = a + 2 * b := Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_f₀
        have h8abk : 8 * a * b * k = p * f₀ + 1 := by omega
        set a' := 2 * b
        have ha'_pos : 1 ≤ a' := by omega
        have hid : (4 * a' * k * c) * f₀ = p * f₀ + (4 * a' * a' * k + 1) := by
          calc (4 * a' * k * c) * f₀ = 4 * a' * k * (c * f₀) := by ring
            _ = 4 * a' * k * (a + 2 * b) := by rw [hcf₀]
            _ = 8 * a * b * k + 4 * a' * a' * k := by ring
            _ = (p * f₀ + 1) + 4 * a' * a' * k := by rw [h8abk]
            _ = p * f₀ + (4 * a' * a' * k + 1) := by ring
        have hlt_p : p < 4 * a' * k * c := by
          have : p * f₀ < (4 * a' * k * c) * f₀ := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (4 * a' * k * c - p) * f₀ = 4 * a' * a' * k + 1 := by
          have : (4 * a' * k * c - p) * f₀ + p * f₀ = (4 * a' * k * c) * f₀ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 4 * a' * k * c - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 4 * a' * k * c := by omega
        exact ⟨1, a', k, r, le_rfl, ha'_pos, hk, hr_pos, one_dvd p,
          ⟨b * c, by rw [hpr_eq]; ring⟩, ⟨c, hpr_eq⟩, ⟨f₀, hprod.symm⟩⟩
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, _h8, h4ak, hdvd⟩
    rw [hasPosSol_iff_four_dvd_add_and_dvd_four_sq_add_u_prime hp hp2]
    exact ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, h4ak, hdvd⟩

/-- Unbranched Single-Dividend Factor-8 & Factor-4 Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, k, r ≥ 1` such that
`8 * k * r ∣ p * r + u + 4 * a^2 * k` and `4 * a * k * r ∣ p * r + u + 4 * a^2 * k`. -/
theorem hasPosSol_iff_eight_and_four_mul_dvd_pr_add_u_add_four_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 8 * k * r ∣ p * r + u + 4 * a * a * k ∧
      4 * a * k * r ∣ p * r + u + 4 * a * a * k := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_and_four_dvd_add_and_dvd_four_sq_add_u_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, k, h, hu, ha, hk, _hh, hu_dvd, ⟨w8, hw8⟩, ⟨w4, hw4⟩, ⟨r, hr_eq⟩⟩
    have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
    have hid : p * r + u + 4 * a * a * k = (p + h) * r := by
      calc p * r + u + 4 * a * a * k = p * r + (4 * a * a * k + u) := by ring
        _ = p * r + h * r := by rw [hr_eq]
        _ = (p + h) * r := by ring
    refine ⟨u, a, k, r, hu, ha, hk, hr_pos, hu_dvd, ⟨w8, ?_⟩, ⟨w4, ?_⟩⟩
    · rw [hid, hw8]; ring
    · rw [hid, hw4]; ring
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, _h8, h4ak⟩
    rw [hasPosSol_iff_four_mul_dvd_pr_add_u_add_four_sq_prime hp hp2]
    exact ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, h4ak⟩

/-- Factor-8 Single-Divisibility Prime Characterization
(`8 * a * k * r ∣ p * r + u + 4 * a^2 * k ∨ 8 * a * k * r ∣ p + r + 4 * u * a^2 * k`)
for any odd prime `p`. -/
theorem hasPosSol_iff_eight_mul_dvd_pr_or_p_add_four_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧ u ∣ p ∧
      (8 * a * k * r ∣ p * r + u + 4 * a * a * k ∨
       8 * a * k * r ∣ p + r + 4 * u * a * a * k) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, b, c, k, hu, ha, hb, hc, hk, hu_dvd, heq | heq⟩
    · rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · rw [hu_eq] at heq
        have hlt_c : 1 < 4 * a * k * c := by
          have : 1 ≤ a * k * c := Nat.mul_pos (Nat.mul_pos ha hk) hc
          linarith
        set r := 4 * a * k * c - 1
        have hr_pos : 1 ≤ r := by omega
        have hid : p * r + p + 4 * a * a * k = 8 * a * k * r * b := by
          have h1 : r + 1 = 4 * a * k * c := Nat.sub_add_cancel (by omega)
          have h2 : (p * r + p + 4 * a * a * k) + 8 * a * b * k
              = 8 * a * k * r * b + 8 * a * b * k := by
            calc (p * r + p + 4 * a * a * k) + 8 * a * b * k
                = p * (r + 1) + 4 * a * a * k + 8 * a * b * k := by ring
              _ = p * (4 * a * k * c) + 4 * a * a * k + 8 * a * b * k := by rw [h1]
              _ = 4 * a * k * (1 * a + 2 * b + p * c) := by ring
              _ = 4 * a * k * (8 * a * b * c * k) := by rw [← heq]
              _ = 8 * a * b * k * (4 * a * k * c) := by ring
              _ = 8 * a * b * k * (r + 1) := by rw [← h1]
              _ = 8 * a * k * r * b + 8 * a * b * k := by ring
          linarith
        exact ⟨p, a, k, r, hp_pos, ha, hk, hr_pos, dvd_rfl, Or.inl ⟨b, hid⟩⟩
      · rw [hu_eq] at heq
        have hlt_ack : 1 < 4 * a * c * k := by
          have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
          linarith
        have hsub_b : (4 * a * c * k - 1) * (2 * b) = p * (a + c) := by
          have h1 : (4 * a * c * k - 1) * (2 * b) + 2 * b = 8 * a * b * c * k := by
            calc (4 * a * c * k - 1) * (2 * b) + 2 * b
                = ((4 * a * c * k - 1) + 1) * (2 * b) := by ring
              _ = (4 * a * c * k) * (2 * b) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        have hdvd_pac : (4 * a * c * k - 1) ∣ p * (a + c) := ⟨2 * b, hsub_b.symm⟩
        have hlt_sum : a + c < 4 * a * c * k - 1 := by
          have h1 := add_add_lt_four_mul ha le_rfl hc hk
          have h2 : 4 * a * 1 * c * k = 4 * a * c * k := by ring
          omega
        have hp_dvd_f : p ∣ 4 * a * c * k - 1 := by
          by_contra hnot
          have hcop : Nat.Coprime (4 * a * c * k - 1) p :=
            (hp.coprime_iff_not_dvd.mpr hnot).symm
          have hdvd_ac : (4 * a * c * k - 1) ∣ a + c :=
            hcop.dvd_of_dvd_mul_left hdvd_pac
          have hle : 4 * a * c * k - 1 ≤ a + c :=
            Nat.le_of_dvd (by omega) hdvd_ac
          omega
        obtain ⟨r, hr_eq⟩ := hp_dvd_f
        have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
        have hp_mul_r : p * (2 * b * r) = p * (a + c) := by
          calc p * (2 * b * r) = (p * r) * (2 * b) := by ring
            _ = (4 * a * c * k - 1) * (2 * b) := by rw [← hr_eq]
            _ = p * (a + c) := hsub_b
        have h2br : 2 * b * r = a + c := Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_r
        have h4ack : 4 * a * c * k = p * r + 1 := by omega
        have hid : p * r + 1 + 4 * a * a * k = 8 * a * k * r * b := by
          calc p * r + 1 + 4 * a * a * k
              = 4 * a * c * k + 4 * a * a * k := by rw [← h4ack]
            _ = 4 * a * k * (a + c) := by ring
            _ = 4 * a * k * (2 * b * r) := by rw [← h2br]
            _ = 8 * a * k * r * b := by ring
        exact ⟨1, a, k, r, le_rfl, ha, hk, hr_pos, one_dvd p, Or.inl ⟨b, hid⟩⟩
    · have hlt_p : p < 4 * a * c * k := by
        have : p * (2 * b) < (4 * a * c * k) * (2 * b) := by
          have : (4 * a * c * k) * (2 * b) = 8 * a * b * c * k := by ring
          have : p * (2 * b) = 2 * p * b := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * a * c * k - p
      have hr_pos : 1 ≤ r := by omega
      have hpr_eq : p + r = 4 * a * c * k := by omega
      have hr2b : r * (2 * b) = u * a + c := by
        have : r * (2 * b) + 2 * p * b = 8 * a * b * c * k := by
          calc r * (2 * b) + 2 * p * b = (p + r) * (2 * b) := by ring
            _ = (4 * a * c * k) * (2 * b) := by rw [hpr_eq]
            _ = 8 * a * b * c * k := by ring
        linarith
      have hid : p + r + 4 * u * a * a * k = 8 * a * k * r * b := by
        calc p + r + 4 * u * a * a * k
            = 4 * a * c * k + 4 * u * a * a * k := by rw [hpr_eq]
          _ = 4 * a * k * (u * a + c) := by ring
          _ = 4 * a * k * (r * (2 * b)) := by rw [← hr2b]
          _ = 8 * a * k * r * b := by ring
      exact ⟨u, a, k, r, hu, ha, hk, hr_pos, hu_dvd, Or.inr ⟨b, hid⟩⟩
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨b, hb_eq⟩ | ⟨b, hb_eq⟩⟩
    · rw [hasPosSol_iff_four_mul_dvd_pr_add_u_add_four_sq_prime hp hp2]
      exact ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨2 * b, by rw [hb_eq]; ring⟩⟩
    · rw [hasPosSol_iff_four_mul_dvd_add_add_four_u_sq_prime hp hp2]
      exact ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨2 * b, by rw [hb_eq]; ring⟩⟩

/-- Factor-8 Subtraction-Free `8 * a * k ∣ p + r` Equivalence
(`r ∣ 4 * a^2 * k + u ∨ r ∣ 16 * a^2 * k + u`) for any odd prime `p`. -/
theorem hasPosSol_iff_eight_dvd_add_and_dvd_four_or_sixteen_sq_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 8 * a * k ∣ p + r ∧
      (r ∣ 4 * a * a * k + u ∨ r ∣ 16 * a * a * k + u) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, b, c, k, hu, ha, hb, hc, hk, hu_dvd, heq | heq⟩
    · rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · rw [hu_eq] at heq
        have hlt : p < 8 * a * b * k := by
          have : p * c < (8 * a * b * k) * c := by
            have : (8 * a * b * k) * c = 8 * a * b * c * k := by ring
            omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hlt_c : 1 < 4 * a * k * c := by
          have : 1 ≤ a * k * c := Nat.mul_pos (Nat.mul_pos ha hk) hc
          linarith
        have hprod : (8 * a * b * k - p) * (4 * a * k * c - 1) = 4 * a * a * k + p := by
          have h1 : (8 * a * b * k - p) * c + p * c = 8 * a * b * c * k := by
            calc (8 * a * b * k - p) * c + p * c = ((8 * a * b * k - p) + p) * c := by ring
              _ = (8 * a * b * k) * c := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          have h2 : (8 * a * b * k - p) * c = a + 2 * b := by linarith
          have h3 : (8 * a * b * k - p) * (4 * a * k * c - 1) + (8 * a * b * k - p)
              = 4 * a * k * ((8 * a * b * k - p) * c) := by
            calc (8 * a * b * k - p) * (4 * a * k * c - 1) + (8 * a * b * k - p)
                = (8 * a * b * k - p) * ((4 * a * k * c - 1) + 1) := by ring
              _ = (8 * a * b * k - p) * (4 * a * k * c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 4 * a * k * ((8 * a * b * k - p) * c) := by ring
          rw [h2] at h3
          have h4 : (8 * a * b * k - p) + p = 8 * a * b * k := Nat.sub_add_cancel (by omega)
          linarith
        set r := 8 * a * b * k - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * a * b * k := by omega
        exact ⟨p, a, k, r, hp_pos, ha, hk, hr_pos, dvd_rfl,
          ⟨b, by rw [hpr_eq]; ring⟩, Or.inl ⟨4 * a * k * c - 1, hprod.symm⟩⟩
      · rw [hu_eq] at heq
        have hlt_ack : 1 < 4 * a * c * k := by
          have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
          linarith
        have hsub_b : (4 * a * c * k - 1) * (2 * b) = p * (a + c) := by
          have h1 : (4 * a * c * k - 1) * (2 * b) + 2 * b = 8 * a * b * c * k := by
            calc (4 * a * c * k - 1) * (2 * b) + 2 * b
                = ((4 * a * c * k - 1) + 1) * (2 * b) := by ring
              _ = (4 * a * c * k) * (2 * b) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        have hdvd_pac : (4 * a * c * k - 1) ∣ p * (a + c) := ⟨2 * b, hsub_b.symm⟩
        have hlt_sum : a + c < 4 * a * c * k - 1 := by
          have h1 := add_add_lt_four_mul ha le_rfl hc hk
          have h2 : 4 * a * 1 * c * k = 4 * a * c * k := by ring
          omega
        have hp_dvd_f : p ∣ 4 * a * c * k - 1 := by
          by_contra hnot
          have hcop : Nat.Coprime (4 * a * c * k - 1) p :=
            (hp.coprime_iff_not_dvd.mpr hnot).symm
          have hdvd_ac : (4 * a * c * k - 1) ∣ a + c :=
            hcop.dvd_of_dvd_mul_left hdvd_pac
          have hle : 4 * a * c * k - 1 ≤ a + c :=
            Nat.le_of_dvd (by omega) hdvd_ac
          omega
        obtain ⟨f₀, hf₀_eq⟩ := hp_dvd_f
        have hf₀_pos : 1 ≤ f₀ := by rcases f₀ with _ | f₀ <;> omega
        have hp_mul_f₀ : p * (2 * b * f₀) = p * (a + c) := by
          calc p * (2 * b * f₀) = (p * f₀) * (2 * b) := by ring
            _ = (4 * a * c * k - 1) * (2 * b) := by rw [← hf₀_eq]
            _ = p * (a + c) := hsub_b
        have h2bf₀ : 2 * b * f₀ = a + c := Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_f₀
        have h4ack : 4 * a * c * k = p * f₀ + 1 := by omega
        have hid : (8 * a * b * k) * f₀ = p * f₀ + (4 * a * a * k + 1) := by
          calc (8 * a * b * k) * f₀ = 4 * a * k * (2 * b * f₀) := by ring
            _ = 4 * a * k * (a + c) := by rw [h2bf₀]
            _ = 4 * a * a * k + 4 * a * c * k := by ring
            _ = 4 * a * a * k + (p * f₀ + 1) := by rw [h4ack]
            _ = p * f₀ + (4 * a * a * k + 1) := by ring
        have hlt_p : p < 8 * a * b * k := by
          have : p * f₀ < (8 * a * b * k) * f₀ := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (8 * a * b * k - p) * f₀ = 4 * a * a * k + 1 := by
          have : (8 * a * b * k - p) * f₀ + p * f₀ = (8 * a * b * k) * f₀ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 8 * a * b * k - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * a * b * k := by omega
        exact ⟨1, a, k, r, le_rfl, ha, hk, hr_pos, one_dvd p,
          ⟨b, by rw [hpr_eq]; ring⟩, Or.inl ⟨f₀, hprod.symm⟩⟩
    · rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · rw [hu_eq] at heq
        have hlt_8bck : 1 < 8 * b * c * k := by
          have : 1 ≤ b * c * k := Nat.mul_pos (Nat.mul_pos hb hc) hk
          linarith
        have hsub_a : (8 * b * c * k - 1) * a = 2 * p * b + c := by
          have h1 : (8 * b * c * k - 1) * a + a = 8 * a * b * c * k := by
            calc (8 * b * c * k - 1) * a + a = ((8 * b * c * k - 1) + 1) * a := by ring
              _ = (8 * b * c * k) * a := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        set a₁ := p * b
        have ha₁_pos : 1 ≤ a₁ := Nat.mul_pos hp_pos hb
        have hid : (8 * a₁ * k * a) * (8 * b * c * k - 1)
            = p * (8 * b * c * k - 1) + (16 * a₁ * a₁ * k + p) := by
          have h1 : p * (8 * b * c * k - 1) + p = p * (8 * b * c * k) := by
            calc p * (8 * b * c * k - 1) + p = p * ((8 * b * c * k - 1) + 1) := by ring
              _ = p * (8 * b * c * k) := by rw [Nat.sub_add_cancel (by omega)]
          have h2 : (8 * a₁ * k * a) * (8 * b * c * k - 1)
              = 16 * a₁ * a₁ * k + p * (8 * b * c * k) := by
            calc (8 * a₁ * k * a) * (8 * b * c * k - 1)
                = 8 * a₁ * k * ((8 * b * c * k - 1) * a) := by ring
              _ = 8 * a₁ * k * (2 * p * b + c) := by rw [hsub_a]
              _ = 16 * a₁ * a₁ * k + p * (8 * b * c * k) := by ring
          linarith
        have hlt_p : p < 8 * a₁ * k * a := by
          have : p * (8 * b * c * k - 1) < (8 * a₁ * k * a) * (8 * b * c * k - 1) := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (8 * a₁ * k * a - p) * (8 * b * c * k - 1) = 16 * a₁ * a₁ * k + p := by
          have : (8 * a₁ * k * a - p) * (8 * b * c * k - 1) + p * (8 * b * c * k - 1)
              = (8 * a₁ * k * a) * (8 * b * c * k - 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 8 * a₁ * k * a - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * a₁ * k * a := by omega
        exact ⟨p, a₁, k, r, hp_pos, ha₁_pos, hk, hr_pos, dvd_rfl,
          ⟨a, hpr_eq⟩, Or.inr ⟨8 * b * c * k - 1, hprod.symm⟩⟩
      · rw [hu_eq] at heq
        have hlt_8abk : 1 < 8 * a * b * k := by
          have : 1 ≤ a * b * k := Nat.mul_pos (Nat.mul_pos ha hb) hk
          linarith
        have hsub_c : (8 * a * b * k - 1) * c = p * (a + 2 * b) := by
          have h1 : (8 * a * b * k - 1) * c + c = 8 * a * b * c * k := by
            calc (8 * a * b * k - 1) * c + c = ((8 * a * b * k - 1) + 1) * c := by ring
              _ = (8 * a * b * k) * c := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        have hdvd_pab : (8 * a * b * k - 1) ∣ p * (a + 2 * b) := ⟨c, hsub_c.symm⟩
        have hlt_sum : a + 2 * b < 8 * a * b * k - 1 := by
          have h1 := add_add_lt_four_mul ha (by omega : 1 ≤ 2 * b) le_rfl hk
          have h2 : 4 * a * (2 * b) * 1 * k = 8 * a * b * k := by ring
          omega
        have hp_dvd_f : p ∣ 8 * a * b * k - 1 := by
          by_contra hnot
          have hcop : Nat.Coprime (8 * a * b * k - 1) p :=
            (hp.coprime_iff_not_dvd.mpr hnot).symm
          have hdvd_ab : (8 * a * b * k - 1) ∣ a + 2 * b :=
            hcop.dvd_of_dvd_mul_left hdvd_pab
          have hle : 8 * a * b * k - 1 ≤ a + 2 * b :=
            Nat.le_of_dvd (by omega) hdvd_ab
          omega
        obtain ⟨f₀, hf₀_eq⟩ := hp_dvd_f
        have hf₀_pos : 1 ≤ f₀ := by rcases f₀ with _ | f₀ <;> omega
        have hp_mul_f₀ : p * (c * f₀) = p * (a + 2 * b) := by
          calc p * (c * f₀) = (p * f₀) * c := by ring
            _ = (8 * a * b * k - 1) * c := by rw [← hf₀_eq]
            _ = p * (a + 2 * b) := hsub_c
        have hcf₀ : c * f₀ = a + 2 * b := Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_f₀
        have h8abk : 8 * a * b * k = p * f₀ + 1 := by omega
        have hid : (8 * b * k * c) * f₀ = p * f₀ + (16 * b * b * k + 1) := by
          calc (8 * b * k * c) * f₀ = 8 * b * k * (c * f₀) := by ring
            _ = 8 * b * k * (a + 2 * b) := by rw [hcf₀]
            _ = 8 * a * b * k + 16 * b * b * k := by ring
            _ = (p * f₀ + 1) + 16 * b * b * k := by rw [h8abk]
            _ = p * f₀ + (16 * b * b * k + 1) := by ring
        have hlt_p : p < 8 * b * k * c := by
          have : p * f₀ < (8 * b * k * c) * f₀ := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (8 * b * k * c - p) * f₀ = 16 * b * b * k + 1 := by
          have : (8 * b * k * c - p) * f₀ + p * f₀ = (8 * b * k * c) * f₀ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 8 * b * k * c - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * b * k * c := by omega
        exact ⟨1, b, k, r, le_rfl, hb, hk, hr_pos, one_dvd p,
          ⟨c, hpr_eq⟩, Or.inr ⟨f₀, hprod.symm⟩⟩
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨w, hw_eq⟩, hdvd | hdvd⟩
    · rw [hasPosSol_iff_four_dvd_add_and_dvd_four_sq_add_u_prime hp hp2]
      exact ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨2 * w, by rw [hw_eq]; ring⟩, hdvd⟩
    · rw [hasPosSol_iff_four_dvd_add_and_dvd_four_sq_add_u_prime hp hp2]
      have h16 : 4 * (2 * a) * (2 * a) * k + u = 16 * a * a * k + u := by ring
      exact ⟨u, 2 * a, k, r, hu, by omega, hk, hr, hu_dvd,
        ⟨w, by rw [hw_eq]; ring⟩, by rwa [h16]⟩

/-- Factor-8 Single-Dividend `p * r + u` Equivalence
(`8 * a * k * r ∣ p * r + u + 4 * a^2 * k ∨ 8 * a * k * r ∣ p * r + u + 16 * a^2 * k`)
for any odd prime `p`. -/
theorem hasPosSol_iff_eight_mul_dvd_pr_add_u_add_four_or_sixteen_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧ u ∣ p ∧
      (8 * a * k * r ∣ p * r + u + 4 * a * a * k ∨
       8 * a * k * r ∣ p * r + u + 16 * a * a * k) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_dvd_add_and_dvd_four_or_sixteen_sq_add_u_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, k, h, hu, ha, hk, _hh, hu_dvd, ⟨w, hw_eq⟩, ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩⟩
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨u, a, k, r, hu, ha, hk, hr_pos, hu_dvd, Or.inl ⟨w, ?_⟩⟩
      calc p * r + u + 4 * a * a * k = p * r + (4 * a * a * k + u) := by ring
        _ = p * r + h * r := by rw [hr_eq]
        _ = (p + h) * r := by ring
        _ = (8 * a * k * w) * r := by rw [hw_eq]
        _ = 8 * a * k * r * w := by ring
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨u, a, k, r, hu, ha, hk, hr_pos, hu_dvd, Or.inr ⟨w, ?_⟩⟩
      calc p * r + u + 16 * a * a * k = p * r + (16 * a * a * k + u) := by ring
        _ = p * r + h * r := by rw [hr_eq]
        _ = (p + h) * r := by ring
        _ = (8 * a * k * w) * r := by rw [hw_eq]
        _ = 8 * a * k * r * w := by ring
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨w, hw_eq⟩ | ⟨w, hw_eq⟩⟩
    · rw [hasPosSol_iff_four_mul_dvd_pr_add_u_add_four_sq_prime hp hp2]
      exact ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨2 * w, by rw [hw_eq]; ring⟩⟩
    · rw [hasPosSol_iff_four_mul_dvd_pr_add_u_add_four_sq_prime hp hp2]
      refine ⟨u, 2 * a, k, r, hu, by omega, hk, hr, hu_dvd, ⟨w, ?_⟩⟩
      calc p * r + u + 4 * (2 * a) * (2 * a) * k
          = p * r + u + 16 * a * a * k := by ring
        _ = 8 * a * k * r * w := hw_eq
        _ = 4 * (2 * a) * k * r * w := by ring

/-- Sharpened Factor-8 `8 * a * k ∣ p + r` Equivalence for any odd prime `p`:
In the `+ p` (Type II) branch, `16 * a^2 * k + p` is ALWAYS achieved (never needing `4 * a^2 * k + p`
with odd `a`); only in the `+ 1` (Type I) branch can `4 * a^2 * k + 1` occur alongside `16 * a^2 * k + 1`. -/
theorem hasPosSol_iff_eight_dvd_add_and_dvd_sixteen_sq_add_p_or_sq_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a k r : ℕ, 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      8 * a * k ∣ p + r ∧
      (r ∣ 16 * a * a * k + p ∨ r ∣ 16 * a * a * k + 1 ∨ r ∣ 4 * a * a * k + 1) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_eight_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, b, c, k, hu, ha, hb, hc, hk, hu_dvd, heq | heq⟩
    · rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · rw [hu_eq] at heq
        have hlt : p < 8 * a * b * k := by
          have : p * c < (8 * a * b * k) * c := by
            have : (8 * a * b * k) * c = 8 * a * b * c * k := by ring
            omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hlt_c : 1 < 8 * b * k * c := by
          have : 1 ≤ b * k * c := Nat.mul_pos (Nat.mul_pos hb hk) hc
          linarith
        have hprod : (8 * a * b * k - p) * (8 * b * k * c - 1) = 16 * b * b * k + p := by
          have h1 : (8 * a * b * k - p) * c + p * c = 8 * a * b * c * k := by
            calc (8 * a * b * k - p) * c + p * c = ((8 * a * b * k - p) + p) * c := by ring
              _ = (8 * a * b * k) * c := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          have h2 : (8 * a * b * k - p) * c = a + 2 * b := by linarith
          have h3 : (8 * a * b * k - p) * (8 * b * k * c - 1) + (8 * a * b * k - p)
              = 8 * b * k * ((8 * a * b * k - p) * c) := by
            calc (8 * a * b * k - p) * (8 * b * k * c - 1) + (8 * a * b * k - p)
                = (8 * a * b * k - p) * ((8 * b * k * c - 1) + 1) := by ring
              _ = (8 * a * b * k - p) * (8 * b * k * c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * b * k * ((8 * a * b * k - p) * c) := by ring
          rw [h2] at h3
          have h4 : (8 * a * b * k - p) + p = 8 * a * b * k := Nat.sub_add_cancel (by omega)
          linarith
        set r := 8 * a * b * k - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * b * k * a := by
          have : 8 * a * b * k = 8 * b * k * a := by ring
          omega
        exact ⟨b, k, r, hb, hk, hr_pos, ⟨a, hpr_eq⟩, Or.inl ⟨8 * b * k * c - 1, hprod.symm⟩⟩
      · rw [hu_eq] at heq
        have hlt_ack : 1 < 4 * a * c * k := by
          have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
          linarith
        have hsub_b : (4 * a * c * k - 1) * (2 * b) = p * (a + c) := by
          have h1 : (4 * a * c * k - 1) * (2 * b) + 2 * b = 8 * a * b * c * k := by
            calc (4 * a * c * k - 1) * (2 * b) + 2 * b
                = ((4 * a * c * k - 1) + 1) * (2 * b) := by ring
              _ = (4 * a * c * k) * (2 * b) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        have hdvd_pac : (4 * a * c * k - 1) ∣ p * (a + c) := ⟨2 * b, hsub_b.symm⟩
        have hlt_sum : a + c < 4 * a * c * k - 1 := by
          have h1 := add_add_lt_four_mul ha le_rfl hc hk
          have h2 : 4 * a * 1 * c * k = 4 * a * c * k := by ring
          omega
        have hp_dvd_f : p ∣ 4 * a * c * k - 1 := by
          by_contra hnot
          have hcop : Nat.Coprime (4 * a * c * k - 1) p :=
            (hp.coprime_iff_not_dvd.mpr hnot).symm
          have hdvd_ac : (4 * a * c * k - 1) ∣ a + c :=
            hcop.dvd_of_dvd_mul_left hdvd_pac
          have hle : 4 * a * c * k - 1 ≤ a + c :=
            Nat.le_of_dvd (by omega) hdvd_ac
          omega
        obtain ⟨f₀, hf₀_eq⟩ := hp_dvd_f
        have hf₀_pos : 1 ≤ f₀ := by rcases f₀ with _ | f₀ <;> omega
        have hp_mul_f₀ : p * (2 * b * f₀) = p * (a + c) := by
          calc p * (2 * b * f₀) = (p * f₀) * (2 * b) := by ring
            _ = (4 * a * c * k - 1) * (2 * b) := by rw [← hf₀_eq]
            _ = p * (a + c) := hsub_b
        have h2bf₀ : 2 * b * f₀ = a + c := Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_f₀
        have h4ack : 4 * a * c * k = p * f₀ + 1 := by omega
        have hid : (8 * a * b * k) * f₀ = p * f₀ + (4 * a * a * k + 1) := by
          calc (8 * a * b * k) * f₀ = 4 * a * k * (2 * b * f₀) := by ring
            _ = 4 * a * k * (a + c) := by rw [h2bf₀]
            _ = 4 * a * a * k + 4 * a * c * k := by ring
            _ = 4 * a * a * k + (p * f₀ + 1) := by rw [h4ack]
            _ = p * f₀ + (4 * a * a * k + 1) := by ring
        have hlt_p : p < 8 * a * b * k := by
          have : p * f₀ < (8 * a * b * k) * f₀ := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (8 * a * b * k - p) * f₀ = 4 * a * a * k + 1 := by
          have : (8 * a * b * k - p) * f₀ + p * f₀ = (8 * a * b * k) * f₀ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 8 * a * b * k - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * a * k * b := by
          have : 8 * a * b * k = 8 * a * k * b := by ring
          omega
        exact ⟨a, k, r, ha, hk, hr_pos, ⟨b, hpr_eq⟩, Or.inr (Or.inr ⟨f₀, hprod.symm⟩)⟩
    · rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · rw [hu_eq] at heq
        have hlt_8bck : 1 < 8 * b * c * k := by
          have : 1 ≤ b * c * k := Nat.mul_pos (Nat.mul_pos hb hc) hk
          linarith
        have hsub_a : (8 * b * c * k - 1) * a = 2 * p * b + c := by
          have h1 : (8 * b * c * k - 1) * a + a = 8 * a * b * c * k := by
            calc (8 * b * c * k - 1) * a + a = ((8 * b * c * k - 1) + 1) * a := by ring
              _ = (8 * b * c * k) * a := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        set a₁ := p * b
        have ha₁_pos : 1 ≤ a₁ := Nat.mul_pos hp_pos hb
        have hid : (8 * a₁ * k * a) * (8 * b * c * k - 1)
            = p * (8 * b * c * k - 1) + (16 * a₁ * a₁ * k + p) := by
          have h1 : p * (8 * b * c * k - 1) + p = p * (8 * b * c * k) := by
            calc p * (8 * b * c * k - 1) + p = p * ((8 * b * c * k - 1) + 1) := by ring
              _ = p * (8 * b * c * k) := by rw [Nat.sub_add_cancel (by omega)]
          have h2 : (8 * a₁ * k * a) * (8 * b * c * k - 1)
              = 16 * a₁ * a₁ * k + p * (8 * b * c * k) := by
            calc (8 * a₁ * k * a) * (8 * b * c * k - 1)
                = 8 * a₁ * k * ((8 * b * c * k - 1) * a) := by ring
              _ = 8 * a₁ * k * (2 * p * b + c) := by rw [hsub_a]
              _ = 16 * a₁ * a₁ * k + p * (8 * b * c * k) := by ring
          linarith
        have hlt_p : p < 8 * a₁ * k * a := by
          have : p * (8 * b * c * k - 1) < (8 * a₁ * k * a) * (8 * b * c * k - 1) := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (8 * a₁ * k * a - p) * (8 * b * c * k - 1) = 16 * a₁ * a₁ * k + p := by
          have : (8 * a₁ * k * a - p) * (8 * b * c * k - 1) + p * (8 * b * c * k - 1)
              = (8 * a₁ * k * a) * (8 * b * c * k - 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 8 * a₁ * k * a - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * a₁ * k * a := by omega
        exact ⟨a₁, k, r, ha₁_pos, hk, hr_pos, ⟨a, hpr_eq⟩, Or.inl ⟨8 * b * c * k - 1, hprod.symm⟩⟩
      · rw [hu_eq] at heq
        have hlt_8abk : 1 < 8 * a * b * k := by
          have : 1 ≤ a * b * k := Nat.mul_pos (Nat.mul_pos ha hb) hk
          linarith
        have hsub_c : (8 * a * b * k - 1) * c = p * (a + 2 * b) := by
          have h1 : (8 * a * b * k - 1) * c + c = 8 * a * b * c * k := by
            calc (8 * a * b * k - 1) * c + c = ((8 * a * b * k - 1) + 1) * c := by ring
              _ = (8 * a * b * k) * c := by rw [Nat.sub_add_cancel (by omega)]
              _ = 8 * a * b * c * k := by ring
          linarith
        have hdvd_pab : (8 * a * b * k - 1) ∣ p * (a + 2 * b) := ⟨c, hsub_c.symm⟩
        have hlt_sum : a + 2 * b < 8 * a * b * k - 1 := by
          have h1 := add_add_lt_four_mul ha (by omega : 1 ≤ 2 * b) le_rfl hk
          have h2 : 4 * a * (2 * b) * 1 * k = 8 * a * b * k := by ring
          omega
        have hp_dvd_f : p ∣ 8 * a * b * k - 1 := by
          by_contra hnot
          have hcop : Nat.Coprime (8 * a * b * k - 1) p :=
            (hp.coprime_iff_not_dvd.mpr hnot).symm
          have hdvd_ab : (8 * a * b * k - 1) ∣ a + 2 * b :=
            hcop.dvd_of_dvd_mul_left hdvd_pab
          have hle : 8 * a * b * k - 1 ≤ a + 2 * b :=
            Nat.le_of_dvd (by omega) hdvd_ab
          omega
        obtain ⟨f₀, hf₀_eq⟩ := hp_dvd_f
        have hf₀_pos : 1 ≤ f₀ := by rcases f₀ with _ | f₀ <;> omega
        have hp_mul_f₀ : p * (c * f₀) = p * (a + 2 * b) := by
          calc p * (c * f₀) = (p * f₀) * c := by ring
            _ = (8 * a * b * k - 1) * c := by rw [← hf₀_eq]
            _ = p * (a + 2 * b) := hsub_c
        have hcf₀ : c * f₀ = a + 2 * b := Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_f₀
        have h8abk : 8 * a * b * k = p * f₀ + 1 := by omega
        have hid : (8 * b * k * c) * f₀ = p * f₀ + (16 * b * b * k + 1) := by
          calc (8 * b * k * c) * f₀ = 8 * b * k * (c * f₀) := by ring
            _ = 8 * b * k * (a + 2 * b) := by rw [hcf₀]
            _ = 8 * a * b * k + 16 * b * b * k := by ring
            _ = (p * f₀ + 1) + 16 * b * b * k := by rw [h8abk]
            _ = p * f₀ + (16 * b * b * k + 1) := by ring
        have hlt_p : p < 8 * b * k * c := by
          have : p * f₀ < (8 * b * k * c) * f₀ := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hprod : (8 * b * k * c - p) * f₀ = 16 * b * b * k + 1 := by
          have : (8 * b * k * c - p) * f₀ + p * f₀ = (8 * b * k * c) * f₀ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          linarith
        set r := 8 * b * k * c - p
        have hr_pos : 1 ≤ r := by omega
        have hpr_eq : p + r = 8 * b * k * c := by omega
        exact ⟨b, k, r, hb, hk, hr_pos, ⟨c, hpr_eq⟩, Or.inr (Or.inl ⟨f₀, hprod.symm⟩)⟩
  · rintro ⟨a, k, r, ha, hk, hr, h8ak, hdvd | hdvd | hdvd⟩
    · rw [hasPosSol_iff_eight_dvd_add_and_dvd_four_or_sixteen_sq_add_u_prime hp hp2]
      exact ⟨p, a, k, r, hp_pos, ha, hk, hr, dvd_rfl, h8ak, Or.inr hdvd⟩
    · rw [hasPosSol_iff_eight_dvd_add_and_dvd_four_or_sixteen_sq_add_u_prime hp hp2]
      exact ⟨1, a, k, r, le_rfl, ha, hk, hr, one_dvd p, h8ak, Or.inr hdvd⟩
    · rw [hasPosSol_iff_eight_dvd_add_and_dvd_four_or_sixteen_sq_add_u_prime hp hp2]
      exact ⟨1, a, k, r, le_rfl, ha, hk, hr, one_dvd p, h8ak, Or.inl hdvd⟩

/-- Sharpened Factor-8 `(8 * a * c * k - p)` Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, k ≥ 1` with `p < 8 * a * c * k` such that
`(8 * a * c * k - p) ∣ 16 * a^2 * k + p`, `(8 * a * c * k - p) ∣ 16 * a^2 * k + 1`, or
`(8 * a * c * k - p) ∣ 4 * a^2 * k + 1`. -/
theorem hasPosSol_iff_eight_mul_sub_p_dvd_sixteen_sq_add_p_or_sq_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c k : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧ p < 8 * a * c * k ∧
      ((8 * a * c * k - p) ∣ 16 * a * a * k + p ∨
       (8 * a * c * k - p) ∣ 16 * a * a * k + 1 ∨
       (8 * a * c * k - p) ∣ 4 * a * a * k + 1) := by
  rw [hasPosSol_iff_eight_dvd_add_and_dvd_sixteen_sq_add_p_or_sq_add_one_prime hp hp2]
  constructor
  · rintro ⟨a, k, r, ha, hk, _hr, ⟨c, hc_eq⟩, hdvd⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have h8 : 8 * a * c * k = 8 * a * k * c := by ring
    have hlt : p < 8 * a * c * k := by omega
    have hsub : 8 * a * c * k - p = r := by omega
    refine ⟨a, c, k, ha, hc_pos, hk, hlt, ?_⟩
    rwa [hsub]
  · rintro ⟨a, c, k, ha, hc, hk, hlt, hdvd⟩
    set r := 8 * a * c * k - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 8 * a * k * c := by
      have : 8 * a * c * k = 8 * a * k * c := by ring
      omega
    exact ⟨a, k, r, ha, hk, hr_pos, ⟨c, hpr_eq⟩, hdvd⟩

/-- Sharpened Factor-8 Single-Divisibility `8 * a * k * r` Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_eight_mul_dvd_pr_add_p_or_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a k r : ℕ, 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      (8 * a * k * r ∣ p * r + p + 16 * a * a * k ∨
       8 * a * k * r ∣ p * r + 1 + 16 * a * a * k ∨
       8 * a * k * r ∣ p * r + 1 + 4 * a * a * k) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_eight_dvd_add_and_dvd_sixteen_sq_add_p_or_sq_add_one_prime hp hp2]
  constructor
  · rintro ⟨a, k, h, ha, hk, _hh, ⟨w, hw_eq⟩, ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩⟩
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨a, k, r, ha, hk, hr_pos, Or.inl ⟨w, ?_⟩⟩
      calc p * r + p + 16 * a * a * k = p * r + (16 * a * a * k + p) := by ring
        _ = p * r + h * r := by rw [hr_eq]
        _ = (p + h) * r := by ring
        _ = (8 * a * k * w) * r := by rw [hw_eq]
        _ = 8 * a * k * r * w := by ring
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨a, k, r, ha, hk, hr_pos, Or.inr (Or.inl ⟨w, ?_⟩)⟩
      calc p * r + 1 + 16 * a * a * k = p * r + (16 * a * a * k + 1) := by ring
        _ = p * r + h * r := by rw [hr_eq]
        _ = (p + h) * r := by ring
        _ = (8 * a * k * w) * r := by rw [hw_eq]
        _ = 8 * a * k * r * w := by ring
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨a, k, r, ha, hk, hr_pos, Or.inr (Or.inr ⟨w, ?_⟩)⟩
      calc p * r + 1 + 4 * a * a * k = p * r + (4 * a * a * k + 1) := by ring
        _ = p * r + h * r := by rw [hr_eq]
        _ = (p + h) * r := by ring
        _ = (8 * a * k * w) * r := by rw [hw_eq]
        _ = 8 * a * k * r * w := by ring
  · rintro ⟨a, k, r, ha, hk, hr, ⟨w, hw_eq⟩ | ⟨w, hw_eq⟩ | ⟨w, hw_eq⟩⟩
    · have hlt : p < 8 * a * k * w := by
        have : p * r < (8 * a * k * w) * r := by
          have : (8 * a * k * w) * r = 8 * a * k * r * w := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set h := 8 * a * k * w - p
      have hh_pos : 1 ≤ h := by omega
      have hph_eq : p + h = 8 * a * k * w := by omega
      have hhr_eq : 16 * a * a * k + p = h * r := by
        have : h * r + p * r = 8 * a * k * r * w := by
          calc h * r + p * r = (p + h) * r := by ring
            _ = (8 * a * k * w) * r := by rw [hph_eq]
            _ = 8 * a * k * r * w := by ring
        omega
      exact ⟨a, k, h, ha, hk, hh_pos, ⟨w, hph_eq⟩, Or.inl ⟨r, hhr_eq⟩⟩
    · have hlt : p < 8 * a * k * w := by
        have : p * r < (8 * a * k * w) * r := by
          have : (8 * a * k * w) * r = 8 * a * k * r * w := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set h := 8 * a * k * w - p
      have hh_pos : 1 ≤ h := by omega
      have hph_eq : p + h = 8 * a * k * w := by omega
      have hhr_eq : 16 * a * a * k + 1 = h * r := by
        have : h * r + p * r = 8 * a * k * r * w := by
          calc h * r + p * r = (p + h) * r := by ring
            _ = (8 * a * k * w) * r := by rw [hph_eq]
            _ = 8 * a * k * r * w := by ring
        omega
      exact ⟨a, k, h, ha, hk, hh_pos, ⟨w, hph_eq⟩, Or.inr (Or.inl ⟨r, hhr_eq⟩)⟩
    · have hlt : p < 8 * a * k * w := by
        have : p * r < (8 * a * k * w) * r := by
          have : (8 * a * k * w) * r = 8 * a * k * r * w := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set h := 8 * a * k * w - p
      have hh_pos : 1 ≤ h := by omega
      have hph_eq : p + h = 8 * a * k * w := by omega
      have hhr_eq : 4 * a * a * k + 1 = h * r := by
        have : h * r + p * r = 8 * a * k * r * w := by
          calc h * r + p * r = (p + h) * r := by ring
            _ = (8 * a * k * w) * r := by rw [hph_eq]
            _ = 8 * a * k * r * w := by ring
        omega
      exact ⟨a, k, h, ha, hk, hh_pos, ⟨w, hph_eq⟩, Or.inr (Or.inr ⟨r, hhr_eq⟩)⟩

/-- Even-Product Rosati Equivalence for any odd prime `p`:
By the symmetry of `a` and `b` in Rosati's equations, we can always assume `2 ∣ b * c`. -/
theorem hasPosSol_iff_even_prod_rosati_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b c k : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ k ∧
      2 ∣ b * c ∧ (4 * a * b * c * k = a + b + p * c ∨
                   4 * a * b * c * k = p * (a + b) + c) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, c, k, ha, hb, hc, hk, heq | heq⟩
    · have heven : a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 := by
        by_contra h_all_odd
        obtain ⟨kp, hkp⟩ : 2 ∣ p - 1 := by omega
        obtain ⟨ka, hka⟩ : 2 ∣ a - 1 := by omega
        obtain ⟨kb, hkb⟩ : 2 ∣ b - 1 := by omega
        obtain ⟨kc, hkc⟩ : 2 ∣ c - 1 := by omega
        have hp_e : p = 2 * kp + 1 := by omega
        have ha_e : a = 2 * ka + 1 := by omega
        have hb_e : b = 2 * kb + 1 := by omega
        have hc_e : c = 2 * kc + 1 := by omega
        have hlhs : (4 * a * b * c * k) % 2 = 0 := by
          have : 4 * a * b * c * k = 2 * (2 * a * b * c * k) := by ring
          omega
        have hrhs : (a + b + p * c) % 2 = 1 := by
          have : a + b + p * c = 2 * (ka + kb + 2 * kp * kc + kp + kc + 1) + 1 := by
            rw [hp_e, ha_e, hb_e, hc_e]; ring
          omega
        omega
      rcases heven with ha_even | hb_even | hc_even
      · refine ⟨b, a, c, k, hb, ha, hc, hk, ⟨(a / 2) * c, ?_⟩, Or.inl (by linarith)⟩
        have h2a : 2 * (a / 2) = a := by omega
        calc a * c = (2 * (a / 2)) * c := by rw [h2a]
          _ = 2 * ((a / 2) * c) := by ring
      · refine ⟨a, b, c, k, ha, hb, hc, hk, ⟨(b / 2) * c, ?_⟩, Or.inl heq⟩
        have h2b : 2 * (b / 2) = b := by omega
        calc b * c = (2 * (b / 2)) * c := by rw [h2b]
          _ = 2 * ((b / 2) * c) := by ring
      · refine ⟨a, b, c, k, ha, hb, hc, hk, ⟨b * (c / 2), ?_⟩, Or.inl heq⟩
        have h2c : 2 * (c / 2) = c := by omega
        calc b * c = b * (2 * (c / 2)) := by rw [h2c]
          _ = 2 * (b * (c / 2)) := by ring
    · have heven : a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 := by
        by_contra h_all_odd
        obtain ⟨kp, hkp⟩ : 2 ∣ p - 1 := by omega
        obtain ⟨ka, hka⟩ : 2 ∣ a - 1 := by omega
        obtain ⟨kb, hkb⟩ : 2 ∣ b - 1 := by omega
        obtain ⟨kc, hkc⟩ : 2 ∣ c - 1 := by omega
        have hp_e : p = 2 * kp + 1 := by omega
        have ha_e : a = 2 * ka + 1 := by omega
        have hb_e : b = 2 * kb + 1 := by omega
        have hc_e : c = 2 * kc + 1 := by omega
        have hlhs : (4 * a * b * c * k) % 2 = 0 := by
          have : 4 * a * b * c * k = 2 * (2 * a * b * c * k) := by ring
          omega
        have hrhs : (p * (a + b) + c) % 2 = 1 := by
          have : p * (a + b) + c = 2 * (2 * kp * ka + 2 * kp * kb + 2 * kp + ka + kb + kc + 1) + 1 := by
            rw [hp_e, ha_e, hb_e, hc_e]; ring
          omega
        omega
      rcases heven with ha_even | hb_even | hc_even
      · refine ⟨b, a, c, k, hb, ha, hc, hk, ⟨(a / 2) * c, ?_⟩, Or.inr (by linarith)⟩
        have h2a : 2 * (a / 2) = a := by omega
        calc a * c = (2 * (a / 2)) * c := by rw [h2a]
          _ = 2 * ((a / 2) * c) := by ring
      · refine ⟨a, b, c, k, ha, hb, hc, hk, ⟨(b / 2) * c, ?_⟩, Or.inr heq⟩
        have h2b : 2 * (b / 2) = b := by omega
        calc b * c = (2 * (b / 2)) * c := by rw [h2b]
          _ = 2 * ((b / 2) * c) := by ring
      · refine ⟨a, b, c, k, ha, hb, hc, hk, ⟨b * (c / 2), ?_⟩, Or.inr heq⟩
        have h2c : 2 * (c / 2) = c := by omega
        calc b * c = b * (2 * (c / 2)) := by rw [h2c]
          _ = 2 * (b * (c / 2)) := by ring
  · rintro ⟨a, b, c, k, ha, hb, hc, hk, _heven, heq⟩
    rw [hasPosSol_iff_rosati_prime hp hp2]
    exact ⟨a, b, c, k, ha, hb, hc, hk, heq⟩

/-- Unbranched Factor-32 Product & Factor-4 Single-Divisibility Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, k, r ≥ 1` such that
`4 * a * k * r ∣ p + r + 4 * u * a^2 * k` and
`32 * a^2 * k^2 * r ∣ (p + r) * (p + r + 4 * u * a^2 * k)`. -/
theorem hasPosSol_iff_four_mul_dvd_and_thirty_two_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * k * r ∣ p + r + 4 * u * a * a * k ∧
      32 * a * a * k * k * r ∣ (p + r) * (p + r + 4 * u * a * a * k) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, c, k, ha, hb, hc, hk, ⟨m, hm_eq⟩, heq | heq⟩
    · have hlt : p < 4 * a * b * k := by
        have : p * c < (4 * a * b * k) * c := by
          have : (4 * a * b * k) * c = 4 * a * b * c * k := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * a * b * k - p
      have hr_pos : 1 ≤ r := by omega
      have hpr_eq : p + r = 4 * a * b * k := by omega
      have hrc_eq : r * c = a + b := by
        have : r * c + p * c = 4 * a * b * c * k := by
          calc r * c + p * c = (p + r) * c := by ring
            _ = (4 * a * b * k) * c := by rw [hpr_eq]
            _ = 4 * a * b * c * k := by ring
        linarith
      have hsum_eq : p + r + 4 * 1 * a * a * k = 4 * a * k * r * c := by
        calc p + r + 4 * 1 * a * a * k = 4 * a * b * k + 4 * 1 * a * a * k := by rw [hpr_eq]
          _ = 4 * a * k * (a + b) := by ring
          _ = 4 * a * k * (r * c) := by rw [← hrc_eq]
          _ = 4 * a * k * r * c := by ring
      refine ⟨1, a, k, r, le_rfl, ha, hk, hr_pos, one_dvd p, ⟨c, hsum_eq⟩, ⟨m, ?_⟩⟩
      calc (p + r) * (p + r + 4 * 1 * a * a * k)
          = (4 * a * b * k) * (4 * a * k * r * c) := by rw [hsum_eq, hpr_eq]
        _ = 16 * a * a * k * k * r * (b * c) := by ring
        _ = 16 * a * a * k * k * r * (2 * m) := by rw [hm_eq]
        _ = 32 * a * a * k * k * r * m := by ring
    · have hlt : p < 4 * a * c * k := by
        have hpa_pos : 1 ≤ p * a := Nat.mul_pos hp_pos ha
        have : p * b < (4 * a * c * k) * b := by
          have : (4 * a * c * k) * b = 4 * a * b * c * k := by ring
          linarith
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * a * c * k - p
      have hr_pos : 1 ≤ r := by omega
      have hpr_eq : p + r = 4 * a * c * k := by omega
      have hrb_eq : r * b = p * a + c := by
        have : r * b + p * b = 4 * a * b * c * k := by
          calc r * b + p * b = (p + r) * b := by ring
            _ = (4 * a * c * k) * b := by rw [hpr_eq]
            _ = 4 * a * b * c * k := by ring
        linarith
      have hsum_eq : p + r + 4 * p * a * a * k = 4 * a * k * r * b := by
        calc p + r + 4 * p * a * a * k = 4 * a * c * k + 4 * p * a * a * k := by rw [hpr_eq]
          _ = 4 * a * k * (p * a + c) := by ring
          _ = 4 * a * k * (r * b) := by rw [← hrb_eq]
          _ = 4 * a * k * r * b := by ring
      refine ⟨p, a, k, r, hp_pos, ha, hk, hr_pos, dvd_rfl, ⟨b, hsum_eq⟩, ⟨m, ?_⟩⟩
      calc (p + r) * (p + r + 4 * p * a * a * k)
          = (4 * a * c * k) * (4 * a * k * r * b) := by rw [hsum_eq, hpr_eq]
        _ = 16 * a * a * k * k * r * (b * c) := by ring
        _ = 16 * a * a * k * k * r * (2 * m) := by rw [hm_eq]
        _ = 32 * a * a * k * k * r * m := by ring
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, hdvd4, _hdvd32⟩
    rw [hasPosSol_iff_four_mul_dvd_add_add_four_u_sq_prime hp hp2]
    exact ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, hdvd4⟩

/-- Unbranched Linear `(4 * a * c * k - 1) ∣ u * a + p * c` Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_four_mul_sub_one_dvd_ua_add_pc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c k : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ p ∧ (4 * a * c * k - 1) ∣ u * a + p * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_sub_one_dvd_prime hp hp2]
  constructor
  · rintro ⟨a, c, k, ha, hc, hk, hdvd | hdvd⟩
    · refine ⟨1, a, c, k, le_rfl, ha, hc, hk, one_dvd p, ?_⟩
      simpa using hdvd
    · refine ⟨p, a, c, k, hp_pos, ha, hc, hk, dvd_rfl, ?_⟩
      have : p * a + p * c = p * (a + c) := by ring
      rwa [this]
  · rintro ⟨u, a, c, k, _hu, ha, hc, hk, hu_dvd, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq, one_mul] at hdvd
      exact ⟨a, c, k, ha, hc, hk, Or.inl hdvd⟩
    · rw [hu_eq] at hdvd
      have : p * a + p * c = p * (a + c) := by ring
      rw [this] at hdvd
      exact ⟨a, c, k, ha, hc, hk, Or.inr hdvd⟩

/-- Unbranched Linear `(4 * a * c * k - p) ∣ a + u * c` Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_four_mul_sub_p_dvd_a_add_uc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c k : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ p ∧ p < 4 * a * c * k ∧ (4 * a * c * k - p) ∣ a + u * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨a, c, k, ha, hc, hk, hlt, hdvd | hdvd⟩
    · refine ⟨1, a, c, k, le_rfl, ha, hc, hk, one_dvd p, hlt, ?_⟩
      simpa using hdvd
    · exact ⟨p, a, c, k, hp_pos, ha, hc, hk, dvd_rfl, hlt, hdvd⟩
  · rintro ⟨u, a, c, k, _hu, ha, hc, hk, hu_dvd, hlt, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq, one_mul] at hdvd
      exact ⟨a, c, k, ha, hc, hk, hlt, Or.inl hdvd⟩
    · rw [hu_eq] at hdvd
      exact ⟨a, c, k, ha, hc, hk, hlt, Or.inr hdvd⟩

/-- Unbranched Single-Divisibility Prime Characterization III (`4 * a * k * r ∣ r + u + 4 * p * a^2 * k`)
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, k, r ≥ 1` such that
`4 * a * k * r ∣ r + u + 4 * p * a * a * k`.
Notice that `u ∈ {1, p}` appears ONLY as the additive constant `+ u`! -/
theorem hasPosSol_iff_four_mul_dvd_r_add_u_add_four_p_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * k * r ∣ r + u + 4 * p * a * a * k := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, k, ha, hb, hc, hk, heq | heq⟩
    · have hlt_4 : 1 < 4 * b * c * k := by
        have : 1 ≤ b * c * k := Nat.mul_pos (Nat.mul_pos hb hc) hk
        linarith
      set r := 4 * b * c * k - 1
      have hr_pos : 1 ≤ r := by omega
      have hr_eq : r + 1 = 4 * b * c * k := Nat.sub_add_cancel (by omega)
      have hra_eq : r * a = b + p * c := by
        have : r * a + a = 4 * a * b * c * k := by
          calc r * a + a = (r + 1) * a := by ring
            _ = (4 * b * c * k) * a := by rw [hr_eq]
            _ = 4 * a * b * c * k := by ring
        linarith
      refine ⟨1, c, k, r, le_rfl, hc, hk, hr_pos, one_dvd p, ⟨a, ?_⟩⟩
      calc r + 1 + 4 * p * c * c * k
          = 4 * b * c * k + 4 * p * c * c * k := by rw [hr_eq]
        _ = 4 * c * k * (b + p * c) := by ring
        _ = 4 * c * k * (r * a) := by rw [← hra_eq]
        _ = 4 * c * k * r * a := by ring
    · have hlt_p : p < 4 * a * c * k := by
        have hpa_pos : 1 ≤ p * a := Nat.mul_pos hp_pos ha
        have : p * b < (4 * a * c * k) * b := by
          have : (4 * a * c * k) * b = 4 * a * b * c * k := by ring
          linarith
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * a * c * k - p
      have hr_pos : 1 ≤ r := by omega
      have hr_eq : r + p = 4 * a * c * k := by omega
      have hrb_eq : r * b = p * a + c := by
        have : r * b + p * b = 4 * a * b * c * k := by
          calc r * b + p * b = (r + p) * b := by ring
            _ = (4 * a * c * k) * b := by rw [hr_eq]
            _ = 4 * a * b * c * k := by ring
        linarith
      refine ⟨p, a, k, r, hp_pos, ha, hk, hr_pos, dvd_rfl, ⟨b, ?_⟩⟩
      calc r + p + 4 * p * a * a * k
          = 4 * a * c * k + 4 * p * a * a * k := by rw [hr_eq]
        _ = 4 * a * k * (p * a + c) := by ring
        _ = 4 * a * k * (r * b) := by rw [← hrb_eq]
        _ = 4 * a * k * r * b := by ring
  · rintro ⟨u, a, k, r, _hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hid : (4 * a * k) * (r * c) = (4 * a * k) * (p * a) + (r + u) := by
      calc (4 * a * k) * (r * c) = 4 * a * k * r * c := by ring
        _ = r + u + 4 * p * a * a * k := hc_eq.symm
        _ = (4 * a * k) * (p * a) + (r + u) := by ring
    have hlt_pa : p * a < r * c := by
      have : (4 * a * k) * (p * a) < (4 * a * k) * (r * c) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := r * c - p * a
    have hb_pos : 1 ≤ b := by omega
    have hsum : p * a + b = r * c := by omega
    have hru_eq : r + u = 4 * a * b * k := by
      have : (4 * a * k) * (p * a + b) = (4 * a * k) * (p * a) + (r + u) := by
        rw [hsum, hid]
      linarith
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hru_eq
      refine ⟨b, c, a, k, hb_pos, hc_pos, ha, hk, Or.inl ?_⟩
      calc 4 * b * c * a * k = (4 * a * b * k) * c := by ring
        _ = (r + 1) * c := by rw [← hru_eq]
        _ = r * c + c := by ring
        _ = (p * a + b) + c := by rw [← hsum]
        _ = b + c + p * a := by ring
    · rw [hu_eq] at hru_eq
      refine ⟨a, c, b, k, ha, hc_pos, hb_pos, hk, Or.inr ?_⟩
      calc 4 * a * c * b * k = (4 * a * b * k) * c := by ring
        _ = (r + p) * c := by rw [← hru_eq]
        _ = r * c + p * c := by ring
        _ = (p * a + b) + p * c := by rw [← hsum]
        _ = p * (a + c) + b := by ring

/-- Unbranched `(4 * a * c * k - 1) ∣ 4 * p * a^2 * k + u` Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, c, k ≥ 1` such that
`(4 * a * c * k - 1) ∣ 4 * p * a * a * k + u`. -/
theorem hasPosSol_iff_four_mul_sub_one_dvd_four_p_sq_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c k : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ k ∧
      u ∣ p ∧ (4 * a * c * k - 1) ∣ 4 * p * a * a * k + u := by
  rw [hasPosSol_iff_four_mul_dvd_r_add_u_add_four_p_sq_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hpos : 1 ≤ 4 * a * c * k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc_pos) hk
    have hsub_r : (4 * a * c * k - 1) * r = 4 * p * a * a * k + u := by
      have : (4 * a * c * k - 1) * r + r = (4 * a * c * k) * r := by
        calc (4 * a * c * k - 1) * r + r = ((4 * a * c * k - 1) + 1) * r := by ring
          _ = (4 * a * c * k) * r := by rw [Nat.sub_add_cancel hpos]
      linarith
    exact ⟨u, a, c, k, hu, ha, hc_pos, hk, hu_dvd, ⟨r, hsub_r.symm⟩⟩
  · rintro ⟨u, a, c, k, hu, ha, hc, hk, hu_dvd, ⟨r, hr_eq⟩⟩
    have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
    have hpos : 1 ≤ 4 * a * c * k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hc) hk
    refine ⟨u, a, k, r, hu, ha, hk, hr_pos, hu_dvd, ⟨c, ?_⟩⟩
    have : (4 * a * c * k - 1) * r + r = (4 * a * c * k) * r := by
      calc (4 * a * c * k - 1) * r + r = ((4 * a * c * k - 1) + 1) * r := by ring
        _ = (4 * a * c * k) * r := by rw [Nat.sub_add_cancel hpos]
    linarith

/-- Unbranched Subtraction-Free `4 * a * k ∣ f + 1 ∧ f ∣ 4 * p * a^2 * k + u` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_four_dvd_add_one_and_dvd_four_p_sq_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k f : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ f ∧
      u ∣ p ∧ 4 * a * k ∣ f + 1 ∧ f ∣ 4 * p * a * a * k + u := by
  rw [hasPosSol_iff_four_mul_sub_one_dvd_four_p_sq_add_u_prime hp hp2]
  constructor
  · rintro ⟨u, a, c, k, hu, ha, hc, hk, hu_dvd, hdvd⟩
    have hpos : 4 ≤ 4 * a * c * k := by
      have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
      linarith
    set f := 4 * a * c * k - 1
    have hf_pos : 1 ≤ f := by omega
    have hf_eq : f + 1 = 4 * a * k * c := by
      calc f + 1 = 4 * a * c * k := Nat.sub_add_cancel (by omega)
        _ = 4 * a * k * c := by ring
    exact ⟨u, a, k, f, hu, ha, hk, hf_pos, hu_dvd, ⟨c, hf_eq⟩, hdvd⟩
  · rintro ⟨u, a, k, f, hu, ha, hk, _hf, hu_dvd, ⟨c, hc_eq⟩, hdvd⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hsub : 4 * a * c * k - 1 = f := by
      have : 4 * a * c * k = 4 * a * k * c := by ring
      omega
    refine ⟨u, a, c, k, hu, ha, hc_pos, hk, hu_dvd, ?_⟩
    rwa [hsub]

/-- Unified Product-Divisibility `(4 * a * k * w - p) ∣ w * (u * a + w)` Equivalence
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, k, w ≥ 1` with `p < 4 * a * k * w`
such that `(4 * a * k * w - p) ∣ w * (u * a + w)`.
Notice that the divisor `4 * a * k * w - p` is completely independent of `u ∈ {1, p}`! -/
theorem hasPosSol_iff_four_mul_sub_p_dvd_mul_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k w : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ w ∧
      u ∣ p ∧ p < 4 * a * k * w ∧ (4 * a * k * w - p) ∣ w * (u * a + w) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_four_mul_sub_one_dvd_ua_add_pc_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, c, k, hu, ha, hc, hk, hu_dvd, ⟨b, hb_eq⟩⟩
    set w := p * c
    have hw_pos : 1 ≤ w := Nat.mul_pos hp_pos hc
    have hlt_4 : 4 ≤ 4 * a * c * k := by
      have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
      linarith
    have hlt : p < 4 * a * k * w := by
      have : p * 1 < p * (4 * a * c * k) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
      have heq : p * (4 * a * c * k) = 4 * a * k * w := by
        dsimp [w]; ring
      linarith
    have hsub : 4 * a * k * w - p = p * (4 * a * c * k - 1) := by
      have h1 : p * (4 * a * c * k - 1) + p = 4 * a * k * w := by
        calc p * (4 * a * c * k - 1) + p
            = p * ((4 * a * c * k - 1) + 1) := by ring
          _ = p * (4 * a * c * k) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 4 * a * k * w := by dsimp [w]; ring
      omega
    refine ⟨u, a, k, w, hu, ha, hk, hw_pos, hu_dvd, hlt, ⟨b * c, ?_⟩⟩
    calc w * (u * a + w) = p * c * (u * a + p * c) := rfl
      _ = p * c * ((4 * a * c * k - 1) * b) := by rw [hb_eq]
      _ = (p * (4 * a * c * k - 1)) * (b * c) := by ring
      _ = (4 * a * k * w - p) * (b * c) := by rw [← hsub]
  · rintro ⟨u, a, k, w, hu, ha, hk, hw, hu_dvd, hlt, hdvd⟩
    set r := 4 * a * k * w - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : r + p = 4 * a * k * w := by omega
    set g := Nat.gcd r w
    have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r w
    have hg_dvd_w : g ∣ w := Nat.gcd_dvd_right r w
    have hg_dvd_p : g ∣ p := by
      rcases hg_dvd_r with ⟨qr, hqr⟩
      rcases hg_dvd_w with ⟨qw, hqw⟩
      refine ⟨4 * a * k * qw - qr, ?_⟩
      have h1 : g * qr + p = g * (4 * a * k * qw) := by
        calc g * qr + p = r + p := by rw [← hqr]
          _ = 4 * a * k * w := hpr_eq
          _ = 4 * a * k * (g * qw) := by rw [← hqw]
          _ = g * (4 * a * k * qw) := by ring
      have h2 : qr < 4 * a * k * qw := by
        have : g * qr < g * (4 * a * k * qw) := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      calc p = g * (4 * a * k * qw) - g * qr := by omega
        _ = g * (4 * a * k * qw - qr) := (Nat.mul_sub_left_distrib g (4 * a * k * qw) qr).symm
    rcases hp.eq_one_or_self_of_dvd g hg_dvd_p with hg1 | hgp
    · have hcop_rw : Nat.Coprime r w := hg1
      have hr_dvd_sum : r ∣ u * a + w := hcop_rw.dvd_of_dvd_mul_left hdvd
      rw [hasPosSol_iff_four_mul_sub_p_dvd_a_add_uc_prime hp hp2]
      rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu1 | hup
      · rw [hu1, one_mul] at hr_dvd_sum
        have hmul_eq : 4 * a * w * k = 4 * a * k * w := by ring
        refine ⟨1, a, w, k, le_rfl, ha, hw, hk, one_dvd p, by linarith, ?_⟩
        rw [hmul_eq]
        simpa using hr_dvd_sum
      · rw [hup] at hr_dvd_sum
        have hmul_eq : 4 * w * a * k = 4 * a * k * w := by ring
        have hadd_eq : w + p * a = p * a + w := by ring
        refine ⟨p, w, a, k, hp_pos, hw, ha, hk, dvd_rfl, by linarith, ?_⟩
        rw [hmul_eq, hadd_eq]
        exact hr_dvd_sum
    · rw [hgp] at hg_dvd_r hg_dvd_w
      rcases hg_dvd_r with ⟨r₀, hr₀⟩
      rcases hg_dvd_w with ⟨c, hc⟩
      have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have hr₀_eq : r₀ + 1 = 4 * a * c * k := by
        have : p * (r₀ + 1) = p * (4 * a * c * k) := by
          calc p * (r₀ + 1) = p * r₀ + p := by ring
            _ = r + p := by rw [← hr₀]
            _ = 4 * a * k * w := hpr_eq
            _ = 4 * a * k * (p * c) := by rw [← hc]
            _ = p * (4 * a * c * k) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      have hr₀_sub : 4 * a * c * k - 1 = r₀ := by omega
      have hr₀_dvd : r₀ ∣ c * (u * a + p * c) := by
        rcases hdvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have : p * (c * (u * a + p * c)) = p * (r₀ * m) := by
          calc p * (c * (u * a + p * c)) = (p * c) * (u * a + p * c) := by ring
            _ = w * (u * a + w) := by rw [← hc]
            _ = r * m := hm
            _ = (p * r₀) * m := by rw [hr₀]
            _ = p * (r₀ * m) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      have hcop_r₀_succ : Nat.Coprime r₀ (r₀ + 1) :=
        Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r₀)
      have hcop_r₀c : Nat.Coprime r₀ c :=
        hcop_r₀_succ.coprime_dvd_right ⟨4 * a * k, by linarith⟩
      have hr₀_dvd_sum : r₀ ∣ u * a + p * c := hcop_r₀c.dvd_of_dvd_mul_left hr₀_dvd
      rw [hasPosSol_iff_four_mul_sub_one_dvd_ua_add_pc_prime hp hp2]
      refine ⟨u, a, c, k, hu, ha, hc_pos, hk, hu_dvd, ?_⟩
      rwa [hr₀_sub]

/-- Dual Unified Product-Divisibility `(4 * a * k * w - u) ∣ w * (p * a + w)` Equivalence
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `u ∣ p` and `a, k, w ≥ 1` with `u < 4 * a * k * w`
such that `(4 * a * k * w - u) ∣ w * (p * a + w)`.
Notice that the dividend `w * (p * a + w)` is completely independent of `u ∈ {1, p}`! -/
theorem hasPosSol_iff_four_mul_sub_u_dvd_mul_pa_add_w_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k w : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ w ∧
      u ∣ p ∧ u < 4 * a * k * w ∧ (4 * a * k * w - u) ∣ w * (p * a + w) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_four_mul_sub_one_dvd_prime hp hp2] at hsol
    rcases hsol with ⟨a, c, k, ha, hc, hk, ⟨b, hb_eq⟩ | ⟨b, hb_eq⟩⟩
    · have hlt : 1 < 4 * c * k * a := by
        have : 1 ≤ c * k * a := Nat.mul_pos (Nat.mul_pos hc hk) ha
        linarith
      have hmul_eq : 4 * c * k * a = 4 * a * c * k := by ring
      refine ⟨1, c, k, a, le_rfl, hc, hk, ha, one_dvd p, hlt, ⟨a * b, ?_⟩⟩
      rw [hmul_eq]
      calc a * (p * c + a) = a * (a + p * c) := by ring
        _ = a * ((4 * a * c * k - 1) * b) := by rw [hb_eq]
        _ = (4 * a * c * k - 1) * (a * b) := by ring
    · set w := p * c
      have hw_pos : 1 ≤ w := Nat.mul_pos hp_pos hc
      have hlt_4 : 4 ≤ 4 * a * c * k := by
        have : 1 ≤ a * c * k := Nat.mul_pos (Nat.mul_pos ha hc) hk
        linarith
      have hlt : p < 4 * a * k * w := by
        have : p * 1 < p * (4 * a * c * k) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
        have heq : p * (4 * a * c * k) = 4 * a * k * w := by
          dsimp [w]; ring
        linarith
      have hsub : 4 * a * k * w - p = p * (4 * a * c * k - 1) := by
        have h1 : p * (4 * a * c * k - 1) + p = 4 * a * k * w := by
          calc p * (4 * a * c * k - 1) + p
              = p * ((4 * a * c * k - 1) + 1) := by ring
            _ = p * (4 * a * c * k) := by rw [Nat.sub_add_cancel (by omega)]
            _ = 4 * a * k * w := by dsimp [w]; ring
        omega
      refine ⟨p, a, k, w, hp_pos, ha, hk, hw_pos, dvd_rfl, hlt, ⟨b * c, ?_⟩⟩
      calc w * (p * a + w) = c * (p * (a + c)) * p := by dsimp [w]; ring
        _ = c * ((4 * a * c * k - 1) * b) * p := by rw [hb_eq]
        _ = (p * (4 * a * c * k - 1)) * (b * c) := by ring
        _ = (4 * a * k * w - p) * (b * c) := by rw [← hsub]
  · rintro ⟨u, a, k, w, _hu, ha, hk, hw, hu_dvd, hlt, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu1 | hup
    · rw [hu1] at hlt hdvd
      set r := 4 * a * k * w - 1
      have hr_eq : r + 1 = 4 * a * k * w := Nat.sub_add_cancel (by omega)
      have hcop_r_succ : Nat.Coprime r (r + 1) :=
        Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r)
      have hcop_rw : Nat.Coprime r w :=
        hcop_r_succ.coprime_dvd_right ⟨4 * a * k, by linarith⟩
      have hr_dvd_sum : r ∣ p * a + w := hcop_rw.dvd_of_dvd_mul_left hdvd
      rw [hasPosSol_iff_four_mul_sub_one_dvd_prime hp hp2]
      refine ⟨w, a, k, hw, ha, hk, Or.inl ?_⟩
      have hmul_eq : 4 * w * a * k = 4 * a * k * w := by ring
      have hadd_eq : w + p * a = p * a + w := by ring
      rw [hmul_eq, hadd_eq]
      exact hr_dvd_sum
    · rw [hup] at hlt hdvd
      rw [hasPosSol_iff_four_mul_sub_p_dvd_mul_sum_prime hp hp2]
      exact ⟨p, a, k, w, hp_pos, ha, hk, hw, dvd_rfl, hlt, hdvd⟩

/-- Unified Quadratic Product-Divisibility `4 * a * k ∣ p + r ∧ 16 * a^2 * k^2 * r ∣ (p + r) * (p + r + 4 * u * a^2 * k)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_four_dvd_add_and_sixteen_dvd_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * k ∣ p + r ∧
      16 * a * a * k * k * r ∣ (p + r) * (p + r + 4 * u * a * a * k) := by
  rw [hasPosSol_iff_four_mul_sub_p_dvd_mul_sum_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, w, hu, ha, hk, _hw, hu_dvd, hlt, ⟨m, hm_eq⟩⟩
    set r := 4 * a * k * w - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * a * k * w := by omega
    refine ⟨u, a, k, r, hu, ha, hk, hr_pos, hu_dvd, ⟨w, hpr_eq⟩, ⟨m, ?_⟩⟩
    have hid : (p + r) * (p + r + 4 * u * a * a * k) =
        16 * a * a * k * k * (w * (u * a + w)) := by
      calc (p + r) * (p + r + 4 * u * a * a * k)
          = (4 * a * k * w) * (4 * a * k * w + 4 * u * a * a * k) := by rw [hpr_eq]
        _ = 16 * a * a * k * k * (w * (u * a + w)) := by ring
    calc (p + r) * (p + r + 4 * u * a * a * k)
        = 16 * a * a * k * k * (w * (u * a + w)) := hid
      _ = 16 * a * a * k * k * (r * m) := by rw [hm_eq]
      _ = 16 * a * a * k * k * r * m := by ring
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨w, hw_eq⟩, ⟨m, hm_eq⟩⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hlt : p < 4 * a * k * w := by omega
    have hr_sub : 4 * a * k * w - p = r := by omega
    have h16_pos : 1 ≤ 16 * a * a * k * k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) ha) hk) hk
    refine ⟨u, a, k, w, hu, ha, hk, hw_pos, hu_dvd, hlt, ⟨m, ?_⟩⟩
    rw [hr_sub]
    have hmul : (16 * a * a * k * k) * (w * (u * a + w)) =
        (16 * a * a * k * k) * (r * m) := by
      calc (16 * a * a * k * k) * (w * (u * a + w))
          = (4 * a * k * w) * (4 * a * k * w + 4 * u * a * a * k) := by ring
        _ = (p + r) * (p + r + 4 * u * a * a * k) := by rw [← hw_eq]
        _ = 16 * a * a * k * k * r * m := hm_eq
        _ = (16 * a * a * k * k) * (r * m) := by ring
    exact Nat.eq_of_mul_eq_mul_left h16_pos hmul

/-- Unified Factor-32 Quadratic Product-Divisibility
`4 * a * k ∣ p + r ∧ 32 * a^2 * k^2 * r ∣ (p + r) * (p + r + 4 * u * a^2 * k)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_four_dvd_add_and_thirty_two_dvd_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * k ∣ p + r ∧
      32 * a * a * k * k * r ∣ (p + r) * (p + r + 4 * u * a * a * k) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_four_mul_dvd_and_thirty_two_dvd_prime hp hp2] at hsol
    rcases hsol with ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩, hdvd32⟩
    have hlt_ua : u * a < r * c := by
      have : (4 * a * k) * (u * a) < (4 * a * k) * (r * c) := by
        have h1 : (4 * a * k) * (u * a) = 4 * u * a * a * k := by ring
        have h2 : (4 * a * k) * (r * c) = 4 * a * k * r * c := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hdvd_pr : 4 * a * k ∣ p + r := by
      refine ⟨r * c - u * a, ?_⟩
      have h1 : (4 * a * k) * (r * c - u * a) + 4 * u * a * a * k = (4 * a * k) * (r * c) := by
        calc (4 * a * k) * (r * c - u * a) + 4 * u * a * a * k
            = (4 * a * k) * (r * c - u * a + u * a) := by ring
          _ = (4 * a * k) * (r * c) := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : (4 * a * k) * (r * c) = 4 * a * k * r * c := by ring
      omega
    exact ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, hdvd_pr, hdvd32⟩
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, hdvd_pr, ⟨m, hm_eq⟩⟩
    rw [hasPosSol_iff_four_dvd_add_and_sixteen_dvd_mul_prime hp hp2]
    refine ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, hdvd_pr, ⟨2 * m, ?_⟩⟩
    calc (p + r) * (p + r + 4 * u * a * a * k)
        = 32 * a * a * k * k * r * m := hm_eq
      _ = 16 * a * a * k * k * r * (2 * m) := by ring

/-- Dual Unified Quadratic Product-Divisibility
`4 * a * k ∣ r + u ∧ 16 * a^2 * k^2 * r ∣ (r + u) * (r + u + 4 * p * a^2 * k)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_four_dvd_r_add_u_and_sixteen_dvd_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a k r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ k ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * k ∣ r + u ∧
      16 * a * a * k * k * r ∣ (r + u) * (r + u + 4 * p * a * a * k) := by
  rw [hasPosSol_iff_four_mul_sub_u_dvd_mul_pa_add_w_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, w, hu, ha, hk, _hw, hu_dvd, hlt, ⟨m, hm_eq⟩⟩
    set r := 4 * a * k * w - u
    have hr_pos : 1 ≤ r := by omega
    have hru_eq : r + u = 4 * a * k * w := by omega
    refine ⟨u, a, k, r, hu, ha, hk, hr_pos, hu_dvd, ⟨w, hru_eq⟩, ⟨m, ?_⟩⟩
    have hid : (r + u) * (r + u + 4 * p * a * a * k) =
        16 * a * a * k * k * (w * (p * a + w)) := by
      calc (r + u) * (r + u + 4 * p * a * a * k)
          = (4 * a * k * w) * (4 * a * k * w + 4 * p * a * a * k) := by rw [hru_eq]
        _ = 16 * a * a * k * k * (w * (p * a + w)) := by ring
    calc (r + u) * (r + u + 4 * p * a * a * k)
        = 16 * a * a * k * k * (w * (p * a + w)) := hid
      _ = 16 * a * a * k * k * (r * m) := by rw [hm_eq]
      _ = 16 * a * a * k * k * r * m := by ring
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨w, hw_eq⟩, ⟨m, hm_eq⟩⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hlt : u < 4 * a * k * w := by omega
    have hr_sub : 4 * a * k * w - u = r := by omega
    have h16_pos : 1 ≤ 16 * a * a * k * k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) ha) hk) hk
    refine ⟨u, a, k, w, hu, ha, hk, hw_pos, hu_dvd, hlt, ⟨m, ?_⟩⟩
    rw [hr_sub]
    have hmul : (16 * a * a * k * k) * (w * (p * a + w)) =
        (16 * a * a * k * k) * (r * m) := by
      calc (16 * a * a * k * k) * (w * (p * a + w))
          = (4 * a * k * w) * (4 * a * k * w + 4 * p * a * a * k) := by ring
        _ = (r + u) * (r + u + 4 * p * a * a * k) := by rw [← hw_eq]
        _ = 16 * a * a * k * k * r * m := hm_eq
        _ = (16 * a * a * k * k) * (r * m) := by ring
    exact Nat.eq_of_mul_eq_mul_left h16_pos hmul

/-- Unbranched Linear `A ∣ p * m ∧ 4 * b * c * m = A + b + p * c` Rosati Equivalence
for any odd prime `p`:
Absorbing `u ∈ {1, p}` into `A = u * a` and `m = a * k` eliminates `u` and all squares completely! -/
theorem hasPosSol_iff_dvd_pm_rosati_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A b c m : ℕ, 1 ≤ A ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ m ∧
      A ∣ p * m ∧ 4 * b * c * m = A + b + p * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, k, ha, hb, hc, hk, heq | heq⟩
    · refine ⟨a, b, c, a * k, ha, hb, hc, Nat.mul_pos ha hk, ⟨p * k, by ring⟩, ?_⟩
      calc 4 * b * c * (a * k) = 4 * a * b * c * k := by ring
        _ = a + b + p * c := heq
    · refine ⟨p * a, c, b, a * k, Nat.mul_pos hp_pos ha, hc, hb, Nat.mul_pos ha hk,
        ⟨k, by ring⟩, ?_⟩
      calc 4 * c * b * (a * k) = 4 * a * b * c * k := by ring
        _ = p * (a + b) + c := heq
        _ = p * a + c + p * b := by ring
  · rintro ⟨A, b, c, m, hA, hb, hc, hm, ⟨K, hK⟩, heq⟩
    have hpm_pos : 1 ≤ p * m := Nat.mul_pos hp_pos hm
    have hK_pos : 1 ≤ K := by rcases K with _ | K <;> omega
    have hp_dvd : p ∣ A * K := ⟨m, hK.symm⟩
    rcases hp.dvd_mul.mp hp_dvd with ⟨a, ha_eq⟩ | ⟨k, hk_eq⟩
    · have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
      have hm_eq : m = a * K := by
        have : p * m = p * (a * K) := by
          calc p * m = A * K := hK
            _ = (p * a) * K := by rw [ha_eq]
            _ = p * (a * K) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      refine ⟨a, c, b, K, ha_pos, hc, hb, hK_pos, Or.inr ?_⟩
      calc 4 * a * c * b * K = 4 * b * c * (a * K) := by ring
        _ = 4 * b * c * m := by rw [← hm_eq]
        _ = A + b + p * c := heq
        _ = p * a + b + p * c := by rw [ha_eq]
        _ = p * (a + c) + b := by ring
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      have hm_eq : m = A * k := by
        have : p * m = p * (A * k) := by
          calc p * m = A * K := hK
            _ = A * (p * k) := by rw [hk_eq]
            _ = p * (A * k) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      refine ⟨A, b, c, k, hA, hb, hc, hk_pos, Or.inl ?_⟩
      calc 4 * A * b * c * k = 4 * b * c * (A * k) := by ring
        _ = 4 * b * c * m := by rw [← hm_eq]
        _ = A + b + p * c := heq

/-- Unbranched 3-Variable `A ∣ p * m ∧ (4 * c * m - 1) ∣ A + p * c` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_and_four_mul_sub_one_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A c m : ℕ, 1 ≤ A ∧ 1 ≤ c ∧ 1 ≤ m ∧
      A ∣ p * m ∧ (4 * c * m - 1) ∣ A + p * c := by
  rw [hasPosSol_iff_dvd_pm_rosati_prime hp hp2]
  constructor
  · rintro ⟨A, b, c, m, hA, hb, hc, hm, hA_dvd, heq⟩
    have hpos : 1 ≤ 4 * c * m := Nat.mul_pos (Nat.mul_pos (by omega) hc) hm
    refine ⟨A, c, m, hA, hc, hm, hA_dvd, ⟨b, ?_⟩⟩
    have : (4 * c * m - 1) * b + b = (4 * c * m) * b := by
      calc (4 * c * m - 1) * b + b = ((4 * c * m - 1) + 1) * b := by ring
        _ = (4 * c * m) * b := by rw [Nat.sub_add_cancel hpos]
    linarith
  · rintro ⟨A, c, m, hA, hc, hm, hA_dvd, ⟨b, hb_eq⟩⟩
    have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
    have hpos : 1 ≤ 4 * c * m := Nat.mul_pos (Nat.mul_pos (by omega) hc) hm
    refine ⟨A, b, c, m, hA, hb_pos, hc, hm, hA_dvd, ?_⟩
    have : (4 * c * m - 1) * b + b = (4 * c * m) * b := by
      calc (4 * c * m - 1) * b + b = ((4 * c * m - 1) + 1) * b := by ring
        _ = (4 * c * m) * b := by rw [Nat.sub_add_cancel hpos]
    linarith

/-- Unbranched 3-Variable `A ∣ p * m ∧ p < 4 * b * m ∧ (4 * b * m - p) ∣ A + b` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_and_four_mul_sub_p_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A b m : ℕ, 1 ≤ A ∧ 1 ≤ b ∧ 1 ≤ m ∧
      A ∣ p * m ∧ p < 4 * b * m ∧ (4 * b * m - p) ∣ A + b := by
  rw [hasPosSol_iff_dvd_pm_rosati_prime hp hp2]
  constructor
  · rintro ⟨A, b, c, m, hA, hb, hc, hm, hA_dvd, heq⟩
    have hlt : p < 4 * b * m := by
      have : p * c < (4 * b * m) * c := by
        have : (4 * b * m) * c = 4 * b * c * m := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨A, b, m, hA, hb, hm, hA_dvd, hlt, ⟨c, ?_⟩⟩
    have : (4 * b * m - p) * c + p * c = (4 * b * m) * c := by
      calc (4 * b * m - p) * c + p * c = ((4 * b * m - p) + p) * c := by ring
        _ = (4 * b * m) * c := by rw [Nat.sub_add_cancel (by omega)]
    linarith
  · rintro ⟨A, b, m, hA, hb, hm, hA_dvd, hlt, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    refine ⟨A, b, c, m, hA, hb, hc_pos, hm, hA_dvd, ?_⟩
    have : (4 * b * m - p) * c + p * c = (4 * b * m) * c := by
      calc (4 * b * m - p) * c + p * c = ((4 * b * m - p) + p) * c := by ring
        _ = (4 * b * m) * c := by rw [Nat.sub_add_cancel (by omega)]
    linarith

/-- Unbranched 3-Variable Single-Divisibility `A ∣ p * m ∧ 4 * m * r ∣ p + r + 4 * A * m`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_and_four_mul_dvd_add_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A m r : ℕ, 1 ≤ A ∧ 1 ≤ m ∧ 1 ≤ r ∧
      A ∣ p * m ∧ 4 * m * r ∣ p + r + 4 * A * m := by
  rw [hasPosSol_iff_dvd_pm_and_four_mul_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨A, b, m, hA, _hb, hm, hA_dvd, hlt, ⟨c, hc_eq⟩⟩
    set r := 4 * b * m - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * b * m := by omega
    refine ⟨A, m, r, hA, hm, hr_pos, hA_dvd, ⟨c, ?_⟩⟩
    calc p + r + 4 * A * m = 4 * b * m + 4 * A * m := by rw [hpr_eq]
      _ = 4 * m * (A + b) := by ring
      _ = 4 * m * (r * c) := by rw [hc_eq]
      _ = 4 * m * r * c := by ring
  · rintro ⟨A, m, r, hA, hm, hr, hA_dvd, ⟨c, hc_eq⟩⟩
    have hlt_A : A < r * c := by
      have : (4 * m) * A < (4 * m) * (r * c) := by
        have h1 : (4 * m) * A = 4 * A * m := by ring
        have h2 : (4 * m) * (r * c) = 4 * m * r * c := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    set b := r * c - A
    have hb_pos : 1 ≤ b := by omega
    have hsum : A + b = r * c := by omega
    have hpr_eq : p + r = 4 * b * m := by
      have : p + r + 4 * A * m = 4 * m * (A + b) := by
        calc p + r + 4 * A * m = 4 * m * r * c := hc_eq
          _ = 4 * m * (r * c) := by ring
          _ = 4 * m * (A + b) := by rw [← hsum]
      linarith
    have hlt : p < 4 * b * m := by omega
    have hr_sub : 4 * b * m - p = r := by omega
    refine ⟨A, b, m, hA, hb_pos, hm, hA_dvd, hlt, ⟨c, ?_⟩⟩
    rw [hr_sub, hsum]

/-- Unbranched 3-Variable Subtraction-Free `A ∣ p * m ∧ 4 * m ∣ f + 1 ∧ f ∣ 4 * A * m + p`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_and_four_dvd_add_one_and_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A m f : ℕ, 1 ≤ A ∧ 1 ≤ m ∧ 1 ≤ f ∧
      A ∣ p * m ∧ 4 * m ∣ f + 1 ∧ f ∣ 4 * A * m + p := by
  rw [hasPosSol_iff_dvd_pm_and_four_mul_dvd_add_prime hp hp2]
  constructor
  · rintro ⟨A, m, r, hA, hm, hr, hA_dvd, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have h4cm : 4 ≤ 4 * c * m := by
      have : 1 ≤ c * m := Nat.mul_pos hc_pos hm
      linarith
    set f := 4 * c * m - 1
    have hf_pos : 1 ≤ f := by omega
    have hf_eq : f + 1 = 4 * m * c := by
      calc f + 1 = 4 * c * m := Nat.sub_add_cancel (by omega)
        _ = 4 * m * c := by ring
    refine ⟨A, m, f, hA, hm, hf_pos, hA_dvd, ⟨c, hf_eq⟩, ⟨r, ?_⟩⟩
    have : f * r + r = 4 * m * r * c := by
      calc f * r + r = (f + 1) * r := by ring
        _ = (4 * m * c) * r := by rw [hf_eq]
        _ = 4 * m * r * c := by ring
    linarith
  · rintro ⟨A, m, f, hA, hm, _hf, hA_dvd, ⟨c, hc_eq⟩, ⟨r, hr_eq⟩⟩
    have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
    refine ⟨A, m, r, hA, hm, hr_pos, hA_dvd, ⟨c, ?_⟩⟩
    calc p + r + 4 * A * m = (4 * A * m + p) + r := by ring
      _ = f * r + r := by rw [hr_eq]
      _ = (f + 1) * r := by ring
      _ = (4 * m * c) * r := by rw [hc_eq]
      _ = 4 * m * r * c := by ring

/-- Unbranched Even-Product `A ∣ p * m ∧ 2 ∣ b * c ∧ 4 * b * c * m = A + b + p * c`
Rosati Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_even_prod_rosati_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A b c m : ℕ, 1 ≤ A ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ m ∧
      A ∣ p * m ∧ 2 ∣ b * c ∧ 4 * b * c * m = A + b + p * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_even_prod_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, k, ha, hb, hc, hk, heven, heq | heq⟩
    · refine ⟨a, b, c, a * k, ha, hb, hc, Nat.mul_pos ha hk, ⟨p * k, by ring⟩, heven, ?_⟩
      calc 4 * b * c * (a * k) = 4 * a * b * c * k := by ring
        _ = a + b + p * c := heq
    · have heven_cb : 2 ∣ c * b := by rwa [mul_comm]
      refine ⟨p * a, c, b, a * k, Nat.mul_pos hp_pos ha, hc, hb, Nat.mul_pos ha hk,
        ⟨k, by ring⟩, heven_cb, ?_⟩
      calc 4 * c * b * (a * k) = 4 * a * b * c * k := by ring
        _ = p * (a + b) + c := heq
        _ = p * a + c + p * b := by ring
  · rintro ⟨A, b, c, m, hA, hb, hc, hm, ⟨K, hK⟩, heven, heq⟩
    have hpm_pos : 1 ≤ p * m := Nat.mul_pos hp_pos hm
    have hK_pos : 1 ≤ K := by rcases K with _ | K <;> omega
    have hp_dvd : p ∣ A * K := ⟨m, hK.symm⟩
    rcases hp.dvd_mul.mp hp_dvd with ⟨a, ha_eq⟩ | ⟨k, hk_eq⟩
    · have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
      have hm_eq : m = a * K := by
        have : p * m = p * (a * K) := by
          calc p * m = A * K := hK
            _ = (p * a) * K := by rw [ha_eq]
            _ = p * (a * K) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      have heven_cb : 2 ∣ c * b := by rwa [mul_comm]
      refine ⟨a, c, b, K, ha_pos, hc, hb, hK_pos, heven_cb, Or.inr ?_⟩
      calc 4 * a * c * b * K = 4 * b * c * (a * K) := by ring
        _ = 4 * b * c * m := by rw [← hm_eq]
        _ = A + b + p * c := heq
        _ = p * a + b + p * c := by rw [ha_eq]
        _ = p * (a + c) + b := by ring
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      have hm_eq : m = A * k := by
        have : p * m = p * (A * k) := by
          calc p * m = A * K := hK
            _ = A * (p * k) := by rw [hk_eq]
            _ = p * (A * k) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      refine ⟨A, b, c, k, hA, hb, hc, hk_pos, heven, Or.inl ?_⟩
      calc 4 * A * b * c * k = 4 * b * c * (A * k) := by ring
        _ = 4 * b * c * m := by rw [← hm_eq]
        _ = A + b + p * c := heq

/-- Unbranched Factor-32 `A ∣ p * m ∧ 4 * m * r ∣ p + r + 4 * A * m ∧ 32 * m^2 * r ∣ (p + r) * (p + r + 4 * A * m)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_and_four_mul_dvd_and_thirty_two_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A m r : ℕ, 1 ≤ A ∧ 1 ≤ m ∧ 1 ≤ r ∧
      A ∣ p * m ∧ 4 * m * r ∣ p + r + 4 * A * m ∧
      32 * m * m * r ∣ (p + r) * (p + r + 4 * A * m) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_pm_even_prod_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨A, b, c, m, hA, _hb, _hc, hm, hA_dvd, ⟨q, hq_eq⟩, heq⟩
    have hlt : p < 4 * b * m := by
      have : p * c < (4 * b * m) * c := by
        have : (4 * b * m) * c = 4 * b * c * m := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set r := 4 * b * m - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * b * m := by omega
    have hrc_eq : r * c = A + b := by
      have : r * c + p * c = 4 * b * c * m := by
        calc r * c + p * c = (p + r) * c := by ring
          _ = (4 * b * m) * c := by rw [hpr_eq]
          _ = 4 * b * c * m := by ring
      linarith
    have hsum_eq : p + r + 4 * A * m = 4 * m * r * c := by
      calc p + r + 4 * A * m = 4 * b * m + 4 * A * m := by rw [hpr_eq]
        _ = 4 * m * (A + b) := by ring
        _ = 4 * m * (r * c) := by rw [← hrc_eq]
        _ = 4 * m * r * c := by ring
    refine ⟨A, m, r, hA, hm, hr_pos, hA_dvd, ⟨c, hsum_eq⟩, ⟨q, ?_⟩⟩
    calc (p + r) * (p + r + 4 * A * m)
        = (4 * b * m) * (4 * m * r * c) := by rw [hsum_eq, hpr_eq]
      _ = 16 * m * m * r * (b * c) := by ring
      _ = 16 * m * m * r * (2 * q) := by rw [hq_eq]
      _ = 32 * m * m * r * q := by ring
  · rintro ⟨A, m, r, hA, hm, hr, hA_dvd, hdvd4, _hdvd32⟩
    rw [hasPosSol_iff_dvd_pm_and_four_mul_dvd_add_prime hp hp2]
    exact ⟨A, m, r, hA, hm, hr, hA_dvd, hdvd4⟩

/-- Unified 3-Variable Product-Divisibility `A ∣ p * m ∧ p < 4 * m * w ∧ (4 * m * w - p) ∣ w * (A + w)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_and_four_mul_sub_p_dvd_mul_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A m w : ℕ, 1 ≤ A ∧ 1 ≤ m ∧ 1 ≤ w ∧
      A ∣ p * m ∧ p < 4 * m * w ∧ (4 * m * w - p) ∣ w * (A + w) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_sub_p_dvd_mul_sum_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, w, hu, ha, hk, hw, ⟨v, hv⟩, hlt, hdvd⟩
    have hmul_eq : 4 * (a * k) * w = 4 * a * k * w := by ring
    refine ⟨u * a, a * k, w, Nat.mul_pos hu ha, Nat.mul_pos ha hk, hw,
      ⟨v * k, by linear_combination k * a * hv⟩, by linarith, ?_⟩
    rwa [hmul_eq]
  · rintro ⟨A, m, w, hA, hm, hw, ⟨K, hK⟩, hlt, hdvd⟩
    have hpm_pos : 1 ≤ p * m := Nat.mul_pos hp_pos hm
    have hK_pos : 1 ≤ K := by rcases K with _ | K <;> omega
    have hp_dvd : p ∣ A * K := ⟨m, hK.symm⟩
    rcases hp.dvd_mul.mp hp_dvd with ⟨a, ha_eq⟩ | ⟨k, hk_eq⟩
    · have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
      have hm_eq : m = a * K := by
        have : p * m = p * (a * K) := by
          calc p * m = A * K := hK
            _ = (p * a) * K := by rw [ha_eq]
            _ = p * (a * K) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      have hmul_eq : 4 * a * K * w = 4 * m * w := by rw [hm_eq]; ring
      refine ⟨p, a, K, w, hp_pos, ha_pos, hK_pos, hw, dvd_rfl, by linarith, ?_⟩
      rw [hmul_eq, ← ha_eq]
      exact hdvd
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      have hm_eq : m = A * k := by
        have : p * m = p * (A * k) := by
          calc p * m = A * K := hK
            _ = A * (p * k) := by rw [hk_eq]
            _ = p * (A * k) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      have hmul_eq : 4 * A * k * w = 4 * m * w := by rw [hm_eq]; ring
      refine ⟨1, A, k, w, le_rfl, hA, hk_pos, hw, one_dvd p, by linarith, ?_⟩
      rw [hmul_eq, one_mul]
      exact hdvd

/-- Unified 3-Variable Quadratic Product-Divisibility
`A ∣ p * m ∧ 4 * m ∣ p + r ∧ 16 * m^2 * r ∣ (p + r) * (p + r + 4 * A * m)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_and_four_dvd_add_and_sixteen_dvd_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A m r : ℕ, 1 ≤ A ∧ 1 ≤ m ∧ 1 ≤ r ∧
      A ∣ p * m ∧ 4 * m ∣ p + r ∧
      16 * m * m * r ∣ (p + r) * (p + r + 4 * A * m) := by
  rw [hasPosSol_iff_dvd_pm_and_four_mul_sub_p_dvd_mul_sum_prime hp hp2]
  constructor
  · rintro ⟨A, m, w, hA, hm, _hw, hA_dvd, hlt, ⟨q, hq_eq⟩⟩
    set r := 4 * m * w - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * m * w := by omega
    refine ⟨A, m, r, hA, hm, hr_pos, hA_dvd, ⟨w, hpr_eq⟩, ⟨q, ?_⟩⟩
    have hid : (p + r) * (p + r + 4 * A * m) = 16 * m * m * (w * (A + w)) := by
      calc (p + r) * (p + r + 4 * A * m)
          = (4 * m * w) * (4 * m * w + 4 * A * m) := by rw [hpr_eq]
        _ = 16 * m * m * (w * (A + w)) := by ring
    calc (p + r) * (p + r + 4 * A * m)
        = 16 * m * m * (w * (A + w)) := hid
      _ = 16 * m * m * (r * q) := by rw [hq_eq]
      _ = 16 * m * m * r * q := by ring
  · rintro ⟨A, m, r, hA, hm, hr, hA_dvd, ⟨w, hw_eq⟩, ⟨q, hq_eq⟩⟩
    have hw_pos : 1 ≤ w := by rcases w with _ | w <;> omega
    have hlt : p < 4 * m * w := by omega
    have hr_sub : 4 * m * w - p = r := by omega
    have h16_pos : 1 ≤ 16 * m * m := Nat.mul_pos (Nat.mul_pos (by omega) hm) hm
    refine ⟨A, m, w, hA, hm, hw_pos, hA_dvd, hlt, ⟨q, ?_⟩⟩
    rw [hr_sub]
    have hmul : (16 * m * m) * (w * (A + w)) = (16 * m * m) * (r * q) := by
      calc (16 * m * m) * (w * (A + w))
          = (4 * m * w) * (4 * m * w + 4 * A * m) := by ring
        _ = (p + r) * (p + r + 4 * A * m) := by rw [← hw_eq]
        _ = 16 * m * m * r * q := hq_eq
        _ = (16 * m * m) * (r * q) := by ring
    exact Nat.eq_of_mul_eq_mul_left h16_pos hmul

/-- Unified 3-Variable Factor-32 Quadratic Product-Divisibility
`A ∣ p * m ∧ 4 * m ∣ p + r ∧ 32 * m^2 * r ∣ (p + r) * (p + r + 4 * A * m)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_pm_and_four_dvd_add_and_thirty_two_dvd_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ A m r : ℕ, 1 ≤ A ∧ 1 ≤ m ∧ 1 ≤ r ∧
      A ∣ p * m ∧ 4 * m ∣ p + r ∧
      32 * m * m * r ∣ (p + r) * (p + r + 4 * A * m) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_pm_and_four_mul_dvd_and_thirty_two_dvd_prime hp hp2] at hsol
    rcases hsol with ⟨A, m, r, hA, hm, hr, hA_dvd, ⟨c, hc_eq⟩, hdvd32⟩
    have hlt_A : A < r * c := by
      have : (4 * m) * A < (4 * m) * (r * c) := by
        have h1 : (4 * m) * A = 4 * A * m := by ring
        have h2 : (4 * m) * (r * c) = 4 * m * r * c := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hdvd_pr : 4 * m ∣ p + r := by
      refine ⟨r * c - A, ?_⟩
      have h1 : (4 * m) * (r * c - A) + 4 * A * m = (4 * m) * (r * c) := by
        calc (4 * m) * (r * c - A) + 4 * A * m
            = (4 * m) * (r * c - A + A) := by ring
          _ = (4 * m) * (r * c) := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : (4 * m) * (r * c) = 4 * m * r * c := by ring
      omega
    exact ⟨A, m, r, hA, hm, hr, hA_dvd, hdvd_pr, hdvd32⟩
  · rintro ⟨A, m, r, hA, hm, hr, hA_dvd, hdvd_pr, ⟨q, hq_eq⟩⟩
    rw [hasPosSol_iff_dvd_pm_and_four_dvd_add_and_sixteen_dvd_mul_prime hp hp2]
    refine ⟨A, m, r, hA, hm, hr, hA_dvd, hdvd_pr, ⟨2 * q, ?_⟩⟩
    calc (p + r) * (p + r + 4 * A * m)
        = 32 * m * m * r * q := hq_eq
      _ = 16 * m * m * r * (2 * q) := by ring

/-- Pure Symmetric 3-Variable `a * b ∣ p * M ∧ p < 4 * M ∧ (4 * M - p) ∣ a + b` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_ab_dvd_pm_and_four_mul_sub_p_dvd_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b M : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ M ∧
      a * b ∣ p * M ∧ p < 4 * M ∧ (4 * M - p) ∣ a + b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_pm_and_four_mul_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨A, b, m, hA, hb, hm, ⟨K, hK⟩, hlt, hdvd⟩
    have hmul_eq : 4 * (b * m) = 4 * b * m := by ring
    refine ⟨A, b, b * m, hA, hb, Nat.mul_pos hb hm,
      ⟨K, by linear_combination b * hK⟩, by linarith, ?_⟩
    rwa [hmul_eq]
  · rintro ⟨a, b, M, ha, hb, hM, ⟨K, hK⟩, hlt, hdvd⟩
    have hpM_pos : 1 ≤ p * M := Nat.mul_pos hp_pos hM
    have hK_pos : 1 ≤ K := by rcases K with _ | K <;> omega
    have hp_dvd : p ∣ a * b * K := ⟨M, hK.symm⟩
    rcases hp.dvd_mul.mp hp_dvd with hp_ab | ⟨k, hk_eq⟩
    · rcases hp.dvd_mul.mp hp_ab with ⟨a₀, ha₀_eq⟩ | ⟨b₀, hb₀_eq⟩
      · have ha₀_pos : 1 ≤ a₀ := by rcases a₀ with _ | a₀ <;> omega
        have hM_eq : M = b * (a₀ * K) := by
          have : p * M = p * (b * (a₀ * K)) := by
            calc p * M = a * b * K := hK
              _ = (p * a₀) * b * K := by rw [ha₀_eq]
              _ = p * (b * (a₀ * K)) := by ring
          exact Nat.eq_of_mul_eq_mul_left hp_pos this
        have hmul_eq : 4 * b * (a₀ * K) = 4 * M := by rw [hM_eq]; ring
        refine ⟨a, b, a₀ * K, ha, hb, Nat.mul_pos ha₀_pos hK_pos,
          ⟨K, by rw [ha₀_eq]; ring⟩, by linarith, ?_⟩
        rwa [hmul_eq]
      · have hb₀_pos : 1 ≤ b₀ := by rcases b₀ with _ | b₀ <;> omega
        have hM_eq : M = a * (b₀ * K) := by
          have : p * M = p * (a * (b₀ * K)) := by
            calc p * M = a * b * K := hK
              _ = a * (p * b₀) * K := by rw [hb₀_eq]
              _ = p * (a * (b₀ * K)) := by ring
          exact Nat.eq_of_mul_eq_mul_left hp_pos this
        have hmul_eq : 4 * a * (b₀ * K) = 4 * M := by rw [hM_eq]; ring
        have hadd_eq : b + a = a + b := by ring
        refine ⟨b, a, b₀ * K, hb, ha, Nat.mul_pos hb₀_pos hK_pos,
          ⟨K, by rw [hb₀_eq]; ring⟩, by linarith, ?_⟩
        rwa [hmul_eq, hadd_eq]
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      have hM_eq : M = b * (a * k) := by
        have : p * M = p * (b * (a * k)) := by
          calc p * M = a * b * K := hK
            _ = a * b * (p * k) := by rw [hk_eq]
            _ = p * (b * (a * k)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      have hmul_eq : 4 * b * (a * k) = 4 * M := by rw [hM_eq]; ring
      refine ⟨a, b, a * k, ha, hb, Nat.mul_pos ha hk_pos,
        ⟨p * k, by ring⟩, by linarith, ?_⟩
      rwa [hmul_eq]

/-- Pure Symmetric Subtraction-Free `4 * a * b ∣ p * (p + r) ∧ r ∣ a + b` Equivalence
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, b, r ≥ 1` such that
`4 * a * b ∣ p * (p + r)` and `r ∣ a + b`. -/
theorem hasPosSol_iff_four_ab_dvd_p_mul_add_and_dvd_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      4 * a * b ∣ p * (p + r) ∧ r ∣ a + b := by
  rw [hasPosSol_iff_ab_dvd_pm_and_four_mul_sub_p_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨a, b, M, ha, hb, _hM, ⟨K, hK⟩, hlt, hdvd⟩
    set r := 4 * M - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * M := by omega
    refine ⟨a, b, r, ha, hb, hr_pos, ⟨K, ?_⟩, hdvd⟩
    calc p * (p + r) = p * (4 * M) := by rw [hpr_eq]
      _ = 4 * (p * M) := by ring
      _ = 4 * (a * b * K) := by rw [hK]
      _ = 4 * a * b * K := by ring
  · rintro ⟨a, b, r, ha, hb, _hr, ⟨K, hK⟩, hdvd⟩
    have h4_dvd_prod : 4 ∣ p * (p + r) := ⟨a * b * K, by linarith⟩
    have hcop_4p : Nat.Coprime 4 p := by
      have hcop_2p : Nat.Coprime 2 p :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact hcop_2p.pow_left 2
    have h4_dvd_pr : 4 ∣ p + r := hcop_4p.dvd_of_dvd_mul_left h4_dvd_prod
    rcases h4_dvd_pr with ⟨M, hM_eq⟩
    have hM_pos : 1 ≤ M := by rcases M with _ | M <;> omega
    have hlt : p < 4 * M := by omega
    have hr_sub : 4 * M - p = r := by omega
    have hab_dvd : a * b ∣ p * M := by
      refine ⟨K, ?_⟩
      have : 4 * (p * M) = 4 * (a * b * K) := by
        calc 4 * (p * M) = p * (4 * M) := by ring
          _ = p * (p + r) := by rw [← hM_eq]
          _ = 4 * a * b * K := hK
          _ = 4 * (a * b * K) := by ring
      omega
    refine ⟨a, b, M, ha, hb, hM_pos, hab_dvd, hlt, ?_⟩
    rwa [hr_sub]

/-- Pure Subtraction-Free Even-Product `4 * a * b ∣ p * (p + r) ∧ r ∣ a + b ∧ 2 * r ∣ b * (a + b)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_four_ab_dvd_p_mul_add_and_two_r_dvd_mul_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      4 * a * b ∣ p * (p + r) ∧ r ∣ a + b ∧ 2 * r ∣ b * (a + b) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_pm_even_prod_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨A, b, c, m, hA, hb, _hc, _hm, ⟨K, hK⟩, ⟨q, hq_eq⟩, heq⟩
    have hlt : p < 4 * b * m := by
      have : p * c < (4 * b * m) * c := by
        have : (4 * b * m) * c = 4 * b * c * m := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set r := 4 * b * m - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * b * m := by omega
    have hrc_eq : A + b = r * c := by
      have : r * c + p * c = 4 * b * c * m := by
        calc r * c + p * c = (p + r) * c := by ring
          _ = (4 * b * m) * c := by rw [hpr_eq]
          _ = 4 * b * c * m := by ring
      linarith
    refine ⟨A, b, r, hA, hb, hr_pos, ⟨K, ?_⟩, ⟨c, hrc_eq⟩, ⟨q, ?_⟩⟩
    · calc p * (p + r) = p * (4 * b * m) := by rw [hpr_eq]
        _ = 4 * b * (p * m) := by ring
        _ = 4 * b * (A * K) := by rw [hK]
        _ = 4 * A * b * K := by ring
    · calc b * (A + b) = b * (r * c) := by rw [hrc_eq]
        _ = r * (b * c) := by ring
        _ = r * (2 * q) := by rw [hq_eq]
        _ = 2 * r * q := by ring
  · rintro ⟨a, b, r, ha, hb, hr, hdvd4, hdvd_r, _hdvd_2r⟩
    rw [hasPosSol_iff_four_ab_dvd_p_mul_add_and_dvd_sum_prime hp hp2]
    exact ⟨a, b, r, ha, hb, hr, hdvd4, hdvd_r⟩

/-- Unified Subtraction-Free `4 * b ∣ p + r ∧ 4 * a * b ∣ p * (p + r) ∧ r ∣ b * (a + b)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_four_b_dvd_add_and_r_dvd_mul_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      4 * b ∣ p + r ∧ 4 * a * b ∣ p * (p + r) ∧ r ∣ b * (a + b) := by
  rw [hasPosSol_iff_dvd_pm_and_four_mul_sub_p_dvd_mul_sum_prime hp hp2]
  constructor
  · rintro ⟨A, m, w, hA, _hm, hw, ⟨K, hK⟩, hlt, hdvd⟩
    set r := 4 * m * w - p
    have hr_pos : 1 ≤ r := by omega
    have hmul_eq : 4 * w * m = 4 * m * w := by ring
    have hpr_eq : p + r = 4 * w * m := by omega
    refine ⟨A, w, r, hA, hw, hr_pos, ⟨m, hpr_eq⟩, ⟨K, ?_⟩, hdvd⟩
    calc p * (p + r) = p * (4 * w * m) := by rw [hpr_eq]
      _ = 4 * w * (p * m) := by ring
      _ = 4 * w * (A * K) := by rw [hK]
      _ = 4 * A * w * K := by ring
  · rintro ⟨a, b, r, ha, hb, _hr, ⟨m, hm_eq⟩, ⟨K, hK_eq⟩, hdvd⟩
    have hm_pos : 1 ≤ m := by rcases m with _ | m <;> omega
    have hmul_eq : 4 * m * b = 4 * b * m := by ring
    have hlt : p < 4 * m * b := by omega
    have hr_sub : 4 * m * b - p = r := by omega
    have h4b_pos : 1 ≤ 4 * b := Nat.mul_pos (by omega) hb
    have ha_dvd : a ∣ p * m := by
      refine ⟨K, ?_⟩
      have : (4 * b) * (p * m) = (4 * b) * (a * K) := by
        calc (4 * b) * (p * m) = p * (4 * b * m) := by ring
          _ = p * (p + r) := by rw [← hm_eq]
          _ = 4 * a * b * K := hK_eq
          _ = (4 * b) * (a * K) := by ring
      exact Nat.eq_of_mul_eq_mul_left h4b_pos this
    refine ⟨a, m, b, ha, hm_pos, hb, ha_dvd, hlt, ?_⟩
    rwa [hr_sub]

/-- Unified Subtraction-Free Even-Product `4 * b ∣ p + r ∧ 4 * a * b ∣ p * (p + r) ∧ 2 * r ∣ b * (a + b)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_four_b_dvd_add_and_two_r_dvd_mul_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      4 * b ∣ p + r ∧ 4 * a * b ∣ p * (p + r) ∧ 2 * r ∣ b * (a + b) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_pm_even_prod_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨A, b, c, m, hA, hb, _hc, _hm, ⟨K, hK⟩, ⟨q, hq_eq⟩, heq⟩
    have hlt : p < 4 * b * m := by
      have : p * c < (4 * b * m) * c := by
        have : (4 * b * m) * c = 4 * b * c * m := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set r := 4 * b * m - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * b * m := by omega
    have hrc_eq : A + b = r * c := by
      have : r * c + p * c = 4 * b * c * m := by
        calc r * c + p * c = (p + r) * c := by ring
          _ = (4 * b * m) * c := by rw [hpr_eq]
          _ = 4 * b * c * m := by ring
      linarith
    refine ⟨A, b, r, hA, hb, hr_pos, ⟨m, hpr_eq⟩, ⟨K, ?_⟩, ⟨q, ?_⟩⟩
    · calc p * (p + r) = p * (4 * b * m) := by rw [hpr_eq]
        _ = 4 * b * (p * m) := by ring
        _ = 4 * b * (A * K) := by rw [hK]
        _ = 4 * A * b * K := by ring
    · calc b * (A + b) = b * (r * c) := by rw [hrc_eq]
        _ = r * (b * c) := by ring
        _ = r * (2 * q) := by rw [hq_eq]
        _ = 2 * r * q := by ring
  · rintro ⟨a, b, r, ha, hb, hr, hdvd_4b, hdvd_4ab, ⟨q, hq_eq⟩⟩
    rw [hasPosSol_iff_four_b_dvd_add_and_r_dvd_mul_sum_prime hp hp2]
    refine ⟨a, b, r, ha, hb, hr, hdvd_4b, hdvd_4ab, ⟨2 * q, ?_⟩⟩
    calc b * (a + b) = 2 * r * q := hq_eq
      _ = r * (2 * q) := by ring

/-- Pure Linear-Form `4 * c ∣ a + b + p * c ∧ 4 * a * b * c ∣ p * (a + b + p * c)` Equivalence
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, b, c ≥ 1` such that
`4 * c ∣ a + b + p * c` and `4 * a * b * c ∣ p * (a + b + p * c)`. -/
theorem hasPosSol_iff_four_c_dvd_and_four_abc_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      4 * c ∣ a + b + p * c ∧ 4 * a * b * c ∣ p * (a + b + p * c) := by
  rw [hasPosSol_iff_ab_dvd_pm_and_four_mul_sub_p_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨a, b, M, ha, hb, _hM, ⟨K, hK⟩, hlt, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hsum_eq : a + b + p * c = 4 * c * M := by
      have : (4 * M - p) * c + p * c = 4 * c * M := by
        calc (4 * M - p) * c + p * c = ((4 * M - p) + p) * c := by ring
          _ = (4 * M) * c := by rw [Nat.sub_add_cancel (by omega)]
          _ = 4 * c * M := by ring
      linarith
    refine ⟨a, b, c, ha, hb, hc_pos, ⟨M, hsum_eq⟩, ⟨K, ?_⟩⟩
    calc p * (a + b + p * c) = p * (4 * c * M) := by rw [hsum_eq]
      _ = 4 * c * (p * M) := by ring
      _ = 4 * c * (a * b * K) := by rw [hK]
      _ = 4 * a * b * c * K := by ring
  · rintro ⟨a, b, c, ha, hb, hc, ⟨M, hM_eq⟩, ⟨K, hK_eq⟩⟩
    have hM_pos : 1 ≤ M := by rcases M with _ | M <;> omega
    have h4c_pos : 1 ≤ 4 * c := Nat.mul_pos (by omega) hc
    have hlt : p < 4 * M := by
      have : p * c < (4 * M) * c := by
        have : (4 * M) * c = 4 * c * M := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hab_dvd : a * b ∣ p * M := by
      refine ⟨K, ?_⟩
      have : (4 * c) * (p * M) = (4 * c) * (a * b * K) := by
        calc (4 * c) * (p * M) = p * (4 * c * M) := by ring
          _ = p * (a + b + p * c) := by rw [← hM_eq]
          _ = 4 * a * b * c * K := hK_eq
          _ = (4 * c) * (a * b * K) := by ring
      exact Nat.eq_of_mul_eq_mul_left h4c_pos this
    have hsub_dvd : (4 * M - p) ∣ a + b := by
      refine ⟨c, ?_⟩
      have : (4 * M - p) * c + p * c = 4 * c * M := by
        calc (4 * M - p) * c + p * c = ((4 * M - p) + p) * c := by ring
          _ = (4 * M) * c := by rw [Nat.sub_add_cancel (by omega)]
          _ = 4 * c * M := by ring
      linarith
    exact ⟨a, b, M, ha, hb, hM_pos, hab_dvd, hlt, hsub_dvd⟩

/-- Pure Linear-Form Even-Product `2 ∣ b * c ∧ 4 * c ∣ a + b + p * c ∧ 4 * a * b * c ∣ p * (a + b + p * c)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_even_prod_four_c_dvd_and_four_abc_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      2 ∣ b * c ∧ 4 * c ∣ a + b + p * c ∧ 4 * a * b * c ∣ p * (a + b + p * c) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_pm_even_prod_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨A, b, c, m, hA, hb, hc, _hm, ⟨K, hK⟩, heven, heq⟩
    have hsum_eq : A + b + p * c = 4 * c * (b * m) := by linarith
    refine ⟨A, b, c, hA, hb, hc, heven, ⟨b * m, hsum_eq⟩, ⟨K, ?_⟩⟩
    calc p * (A + b + p * c) = p * (4 * c * (b * m)) := by rw [hsum_eq]
      _ = 4 * b * c * (p * m) := by ring
      _ = 4 * b * c * (A * K) := by rw [hK]
      _ = 4 * A * b * c * K := by ring
  · rintro ⟨a, b, c, ha, hb, hc, _heven, hdvd_4c, hdvd_4abc⟩
    rw [hasPosSol_iff_four_c_dvd_and_four_abc_dvd_prime hp hp2]
    exact ⟨a, b, c, ha, hb, hc, hdvd_4c, hdvd_4abc⟩

/-- Universal Subtraction-Free `4 * a ∣ n * (n + r) ∧ 4 * b ∣ n * (n + r) ∧ r ∣ a + b`
Equivalence for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_four_dvd_mul_add_and_dvd_sum
    {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      4 * a ∣ n * (n + r) ∧ 4 * b ∣ n * (n + r) ∧ r ∣ a + b := by
  have hn_pos : 1 ≤ n := by omega
  rw [hasPosSol_iff_dvd_nx_add hn_pos]
  constructor
  · rintro ⟨x, a, b, _hx, ha, hb, hlt, ⟨ka, hka⟩, ⟨kb, hkb⟩, hdvd⟩
    set r := 4 * x - n
    have hr_pos : 1 ≤ r := by omega
    have hnr_eq : n + r = 4 * x := by omega
    refine ⟨a, b, r, ha, hb, hr_pos, ⟨ka, ?_⟩, ⟨kb, ?_⟩, hdvd⟩
    · calc n * (n + r) = n * (4 * x) := by rw [hnr_eq]
        _ = 4 * (n * x) := by ring
        _ = 4 * (a * ka) := by rw [hka]
        _ = 4 * a * ka := by ring
    · calc n * (n + r) = n * (4 * x) := by rw [hnr_eq]
        _ = 4 * (n * x) := by ring
        _ = 4 * (b * kb) := by rw [hkb]
        _ = 4 * b * kb := by ring
  · rintro ⟨a, b, r, ha, hb, _hr, ⟨ka, hka⟩, ⟨kb, hkb⟩, hdvd⟩
    have h4_dvd_prod : 4 ∣ n * (n + r) := ⟨a * ka, by linarith⟩
    have hcop_4n : Nat.Coprime 4 n := by
      have hcop_2n : Nat.Coprime 2 n :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact hcop_2n.pow_left 2
    have h4_dvd_nr : 4 ∣ n + r := hcop_4n.dvd_of_dvd_mul_left h4_dvd_prod
    rcases h4_dvd_nr with ⟨x, hx_eq⟩
    have hx_pos : 1 ≤ x := by rcases x with _ | x <;> omega
    have hlt : n < 4 * x := by omega
    have hr_sub : 4 * x - n = r := by omega
    have ha_dvd : a ∣ n * x := by
      refine ⟨ka, ?_⟩
      have : 4 * (n * x) = 4 * (a * ka) := by
        calc 4 * (n * x) = n * (4 * x) := by ring
          _ = n * (n + r) := by rw [← hx_eq]
          _ = 4 * a * ka := hka
          _ = 4 * (a * ka) := by ring
      omega
    have hb_dvd : b ∣ n * x := by
      refine ⟨kb, ?_⟩
      have : 4 * (n * x) = 4 * (b * kb) := by
        calc 4 * (n * x) = n * (4 * x) := by ring
          _ = n * (n + r) := by rw [← hx_eq]
          _ = 4 * b * kb := hkb
          _ = 4 * (b * kb) := by ring
      omega
    refine ⟨x, a, b, hx_pos, ha, hb, hlt, ha_dvd, hb_dvd, ?_⟩
    rwa [hr_sub]

/-- Universal Pure Linear-Form `4 * c ∣ a + b + n * c ∧ 4 * a * c ∣ n * (a + b + n * c) ∧ 4 * b * c ∣ n * (a + b + n * c)`
Equivalence for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_four_c_dvd_and_four_ac_bc_dvd
    {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      4 * c ∣ a + b + n * c ∧
      4 * a * c ∣ n * (a + b + n * c) ∧
      4 * b * c ∣ n * (a + b + n * c) := by
  rw [hasPosSol_iff_four_dvd_mul_add_and_dvd_sum hn2]
  constructor
  · rintro ⟨a, b, r, ha, hb, _hr, ⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have h4_dvd_prod : 4 ∣ n * (n + r) := ⟨a * ka, by linarith⟩
    have hcop_4n : Nat.Coprime 4 n := by
      have hcop_2n : Nat.Coprime 2 n :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact hcop_2n.pow_left 2
    rcases hcop_4n.dvd_of_dvd_mul_left h4_dvd_prod with ⟨x, hx_eq⟩
    have hsum_eq : a + b + n * c = (n + r) * c := by
      calc a + b + n * c = r * c + n * c := by rw [hc_eq]
        _ = (n + r) * c := by ring
    refine ⟨a, b, c, ha, hb, hc_pos, ⟨x, ?_⟩, ⟨ka, ?_⟩, ⟨kb, ?_⟩⟩
    · calc a + b + n * c = (n + r) * c := hsum_eq
        _ = (4 * x) * c := by rw [hx_eq]
        _ = 4 * c * x := by ring
    · calc n * (a + b + n * c) = n * ((n + r) * c) := by rw [hsum_eq]
        _ = (n * (n + r)) * c := by ring
        _ = (4 * a * ka) * c := by rw [hka]
        _ = 4 * a * c * ka := by ring
    · calc n * (a + b + n * c) = n * ((n + r) * c) := by rw [hsum_eq]
        _ = (n * (n + r)) * c := by ring
        _ = (4 * b * kb) * c := by rw [hkb]
        _ = 4 * b * c * kb := by ring
  · rintro ⟨a, b, c, ha, hb, hc, ⟨x, hx_eq⟩, ⟨ka, hka⟩, ⟨kb, hkb⟩⟩
    have hlt_nc : n * c < (4 * x) * c := by
      have : (4 * x) * c = 4 * c * x := by ring
      omega
    have hlt : n < 4 * x := Nat.lt_of_mul_lt_mul_right hlt_nc
    set r := 4 * x - n
    have hr_pos : 1 ≤ r := by omega
    have hnr_eq : n + r = 4 * x := by omega
    have hsum_eq : a + b + n * c = (n + r) * c := by
      calc a + b + n * c = 4 * c * x := hx_eq
        _ = (4 * x) * c := by ring
        _ = (n + r) * c := by rw [← hnr_eq]
    have hrc_eq : a + b = r * c := by
      have : (n + r) * c = n * c + r * c := by ring
      linarith
    refine ⟨a, b, r, ha, hb, hr_pos, ⟨ka, ?_⟩, ⟨kb, ?_⟩, ⟨c, hrc_eq⟩⟩
    · have : c * (n * (n + r)) = c * (4 * a * ka) := by
        calc c * (n * (n + r)) = n * ((n + r) * c) := by ring
          _ = n * (a + b + n * c) := by rw [← hsum_eq]
          _ = 4 * a * c * ka := hka
          _ = c * (4 * a * ka) := by ring
      exact Nat.eq_of_mul_eq_mul_left hc this
    · have : c * (n * (n + r)) = c * (4 * b * kb) := by
        calc c * (n * (n + r)) = n * ((n + r) * c) := by ring
          _ = n * (a + b + n * c) := by rw [← hsum_eq]
          _ = 4 * b * c * kb := hkb
          _ = c * (4 * b * kb) := by ring
      exact Nat.eq_of_mul_eq_mul_left hc this

/-- Universal Factor-8 Subtraction-Free `8 * a ∣ n * (n + r) ∧ 8 * b ∣ n * (n + r) ∧ r ∣ 2 * a + b`
Equivalence for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_dvd_mul_add_and_dvd_two_add
    {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      8 * a ∣ n * (n + r) ∧ 8 * b ∣ n * (n + r) ∧ r ∣ 2 * a + b := by
  rw [hasPosSol_iff_eight_dvd_nx_add hn2]
  constructor
  · rintro ⟨x₁, a, b, _hx₁, ha, hb, hlt, ⟨ka, hka⟩, ⟨kb, hkb⟩, hdvd⟩
    set r := 8 * x₁ - n
    have hr_pos : 1 ≤ r := by omega
    have hnr_eq : n + r = 8 * x₁ := by omega
    refine ⟨a, b, r, ha, hb, hr_pos, ⟨ka, ?_⟩, ⟨kb, ?_⟩, hdvd⟩
    · calc n * (n + r) = n * (8 * x₁) := by rw [hnr_eq]
        _ = 8 * (n * x₁) := by ring
        _ = 8 * (a * ka) := by rw [hka]
        _ = 8 * a * ka := by ring
    · calc n * (n + r) = n * (8 * x₁) := by rw [hnr_eq]
        _ = 8 * (n * x₁) := by ring
        _ = 8 * (b * kb) := by rw [hkb]
        _ = 8 * b * kb := by ring
  · rintro ⟨a, b, r, ha, hb, _hr, ⟨ka, hka⟩, ⟨kb, hkb⟩, hdvd⟩
    have h8_dvd_prod : 8 ∣ n * (n + r) := ⟨a * ka, by linarith⟩
    have hcop_8n : Nat.Coprime 8 n := by
      have hcop_2n : Nat.Coprime 2 n :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact hcop_2n.pow_left 3
    have h8_dvd_nr : 8 ∣ n + r := hcop_8n.dvd_of_dvd_mul_left h8_dvd_prod
    rcases h8_dvd_nr with ⟨x₁, hx₁_eq⟩
    have hx₁_pos : 1 ≤ x₁ := by rcases x₁ with _ | x₁ <;> omega
    have hlt : n < 8 * x₁ := by omega
    have hr_sub : 8 * x₁ - n = r := by omega
    have ha_dvd : a ∣ n * x₁ := by
      refine ⟨ka, ?_⟩
      have : 8 * (n * x₁) = 8 * (a * ka) := by
        calc 8 * (n * x₁) = n * (8 * x₁) := by ring
          _ = n * (n + r) := by rw [← hx₁_eq]
          _ = 8 * a * ka := hka
          _ = 8 * (a * ka) := by ring
      omega
    have hb_dvd : b ∣ n * x₁ := by
      refine ⟨kb, ?_⟩
      have : 8 * (n * x₁) = 8 * (b * kb) := by
        calc 8 * (n * x₁) = n * (8 * x₁) := by ring
          _ = n * (n + r) := by rw [← hx₁_eq]
          _ = 8 * b * kb := hkb
          _ = 8 * (b * kb) := by ring
      omega
    refine ⟨x₁, a, b, hx₁_pos, ha, hb, hlt, ha_dvd, hb_dvd, ?_⟩
    rwa [hr_sub]

/-- Universal Factor-8 Linear-Form `8 * c ∣ 2 * a + b + n * c ∧ 8 * a * c ∣ n * (2 * a + b + n * c) ∧ 8 * b * c ∣ n * (2 * a + b + n * c)`
Equivalence for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_c_dvd_and_eight_ac_bc_dvd
    {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      8 * c ∣ 2 * a + b + n * c ∧
      8 * a * c ∣ n * (2 * a + b + n * c) ∧
      8 * b * c ∣ n * (2 * a + b + n * c) := by
  rw [hasPosSol_iff_eight_dvd_mul_add_and_dvd_two_add hn2]
  constructor
  · rintro ⟨a, b, r, ha, hb, _hr, ⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have h8_dvd_prod : 8 ∣ n * (n + r) := ⟨a * ka, by linarith⟩
    have hcop_8n : Nat.Coprime 8 n := by
      have hcop_2n : Nat.Coprime 2 n :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact hcop_2n.pow_left 3
    rcases hcop_8n.dvd_of_dvd_mul_left h8_dvd_prod with ⟨x₁, hx₁_eq⟩
    have hsum_eq : 2 * a + b + n * c = (n + r) * c := by
      calc 2 * a + b + n * c = r * c + n * c := by rw [hc_eq]
        _ = (n + r) * c := by ring
    refine ⟨a, b, c, ha, hb, hc_pos, ⟨x₁, ?_⟩, ⟨ka, ?_⟩, ⟨kb, ?_⟩⟩
    · calc 2 * a + b + n * c = (n + r) * c := hsum_eq
        _ = (8 * x₁) * c := by rw [hx₁_eq]
        _ = 8 * c * x₁ := by ring
    · calc n * (2 * a + b + n * c) = n * ((n + r) * c) := by rw [hsum_eq]
        _ = (n * (n + r)) * c := by ring
        _ = (8 * a * ka) * c := by rw [hka]
        _ = 8 * a * c * ka := by ring
    · calc n * (2 * a + b + n * c) = n * ((n + r) * c) := by rw [hsum_eq]
        _ = (n * (n + r)) * c := by ring
        _ = (8 * b * kb) * c := by rw [hkb]
        _ = 8 * b * c * kb := by ring
  · rintro ⟨a, b, c, ha, hb, hc, ⟨x₁, hx₁_eq⟩, ⟨ka, hka⟩, ⟨kb, hkb⟩⟩
    have hlt_nc : n * c < (8 * x₁) * c := by
      have : (8 * x₁) * c = 8 * c * x₁ := by ring
      omega
    have hlt : n < 8 * x₁ := Nat.lt_of_mul_lt_mul_right hlt_nc
    set r := 8 * x₁ - n
    have hr_pos : 1 ≤ r := by omega
    have hnr_eq : n + r = 8 * x₁ := by omega
    have hsum_eq : 2 * a + b + n * c = (n + r) * c := by
      calc 2 * a + b + n * c = 8 * c * x₁ := hx₁_eq
        _ = (8 * x₁) * c := by ring
        _ = (n + r) * c := by rw [← hnr_eq]
    have hrc_eq : 2 * a + b = r * c := by
      have : (n + r) * c = n * c + r * c := by ring
      linarith
    refine ⟨a, b, r, ha, hb, hr_pos, ⟨ka, ?_⟩, ⟨kb, ?_⟩, ⟨c, hrc_eq⟩⟩
    · have : c * (n * (n + r)) = c * (8 * a * ka) := by
        calc c * (n * (n + r)) = n * ((n + r) * c) := by ring
          _ = n * (2 * a + b + n * c) := by rw [← hsum_eq]
          _ = 8 * a * c * ka := hka
          _ = c * (8 * a * ka) := by ring
      exact Nat.eq_of_mul_eq_mul_left hc this
    · have : c * (n * (n + r)) = c * (8 * b * kb) := by
        calc c * (n * (n + r)) = n * ((n + r) * c) := by ring
          _ = n * (2 * a + b + n * c) := by rw [← hsum_eq]
          _ = 8 * b * c * kb := hkb
          _ = c * (8 * b * kb) := by ring
      exact Nat.eq_of_mul_eq_mul_left hc this

/-- Pure Single-Divisibility 3-Variable `4 * a * (r * c - a) ∣ p * (p + r)` Equivalence
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, r ≥ 1` such that
`4 * a * (r * c - a) ∣ p * (p + r)`.
Notice that `a < r * c` is automatic from `1 ≤ p * (p + r)`, leaving a single divisibility
with no auxiliary parameters! -/
theorem hasPosSol_iff_four_mul_sub_dvd_p_mul_add_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      4 * a * (r * c - a) ∣ p * (p + r) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_ab_dvd_p_mul_add_and_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨a, b, r, ha, _hb, hr, hdvd4, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hsub : r * c - a = b := by omega
    refine ⟨a, c, r, ha, hc_pos, hr, ?_⟩
    rwa [hsub]
  · rintro ⟨a, c, r, ha, _hc, hr, ⟨K, hK_eq⟩⟩
    have hp_pr_pos : 1 ≤ p * (p + r) := Nat.mul_pos hp_pos (by omega)
    set b := r * c - a
    have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * K = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : a + b = r * c := by omega
    exact ⟨a, b, r, ha, hb_pos, hr, ⟨K, hK_eq⟩, ⟨c, hsum⟩⟩

/-- Universal 3-Variable `d ∣ n * x ∧ (4 * c * x - (d + n * c)) ∣ n * x` Equivalence
for all `n ≥ 1` (even or odd, prime or composite!):
`HasPosSol n` holds if and only if there exist `d, c, x ≥ 1` such that
`d ∣ n * x` and `(4 * c * x - (d + n * c)) ∣ n * x`. -/
theorem hasPosSol_iff_dvd_nx_and_sub_dvd_nx
    {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ d c x : ℕ, 1 ≤ d ∧ 1 ≤ c ∧ 1 ≤ x ∧
      d ∣ n * x ∧ (4 * c * x - (d + n * c)) ∣ n * x := by
  rw [hasPosSol_iff_dvd_nx_add hn]
  constructor
  · rintro ⟨x, d₁, d₂, hx, _hd₁, hd₂, hlt, hd₁_dvd, hd₂_dvd, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hsum : d₁ + d₂ + n * c = 4 * c * x := by
      have : (4 * x - n) * c + n * c = 4 * c * x := by
        calc (4 * x - n) * c + n * c = ((4 * x - n) + n) * c := by ring
          _ = (4 * x) * c := by rw [Nat.sub_add_cancel (by omega)]
          _ = 4 * c * x := by ring
      linarith
    have hsub : 4 * c * x - (d₂ + n * c) = d₁ := by omega
    refine ⟨d₂, c, x, hd₂, hc_pos, hx, hd₂_dvd, ?_⟩
    rwa [hsub]
  · rintro ⟨d, c, x, hd, hc, hx, hd_dvd, ⟨k, hk_eq⟩⟩
    have hnx_pos : 1 ≤ n * x := Nat.mul_pos hn hx
    set d₁ := 4 * c * x - (d + n * c)
    have hd₁_pos : 1 ≤ d₁ := by
      have : d₁ ≠ 0 := by
        intro hd₁0
        have : d₁ * k = 0 := by rw [hd₁0]; ring
        omega
      omega
    have hsum : d₁ + d + n * c = 4 * c * x := by omega
    have hlt : n < 4 * x := by
      have : n * c < (4 * x) * c := by
        have : (4 * x) * c = 4 * c * x := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hsub_c : d₁ + d = (4 * x - n) * c := by
      have : (4 * x - n) * c + n * c = 4 * c * x := by
        calc (4 * x - n) * c + n * c = ((4 * x - n) + n) * c := by ring
          _ = (4 * x) * c := by rw [Nat.sub_add_cancel (by omega)]
          _ = 4 * c * x := by ring
      linarith
    exact ⟨x, d₁, d, hx, hd₁_pos, hd, hlt, ⟨k, hk_eq⟩, hd_dvd, ⟨c, hsub_c⟩⟩

/-- Pure Single-Divisibility `(4 * b * c * m - (b + p * c)) ∣ p * m` Equivalence
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `b, c, m ≥ 1` such that
`(4 * b * c * m - (b + p * c)) ∣ p * m`. -/
theorem hasPosSol_iff_sub_dvd_pm_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c m : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ m ∧
      (4 * b * c * m - (b + p * c)) ∣ p * m := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_pm_rosati_prime hp hp2]
  constructor
  · rintro ⟨A, b, c, m, _hA, hb, hc, hm, hA_dvd, heq⟩
    have hsub : 4 * b * c * m - (b + p * c) = A := by omega
    refine ⟨b, c, m, hb, hc, hm, ?_⟩
    rwa [hsub]
  · rintro ⟨b, c, m, hb, hc, hm, ⟨K, hK_eq⟩⟩
    have hpm_pos : 1 ≤ p * m := Nat.mul_pos hp_pos hm
    set A := 4 * b * c * m - (b + p * c)
    have hA_pos : 1 ≤ A := by
      have : A ≠ 0 := by
        intro hA0
        have : A * K = 0 := by rw [hA0]; ring
        omega
      omega
    have heq : 4 * b * c * m = A + b + p * c := by omega
    exact ⟨A, b, c, m, hA_pos, hb, hc, hm, ⟨K, hK_eq⟩, heq⟩

/-- Pure Even-Product `(4 * b * c * m - (b + p * c)) ∣ p * m` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_even_prod_sub_dvd_pm_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c m : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ m ∧
      2 ∣ b * c ∧ (4 * b * c * m - (b + p * c)) ∣ p * m := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_pm_even_prod_rosati_prime hp hp2]
  constructor
  · rintro ⟨A, b, c, m, _hA, hb, hc, hm, hA_dvd, heven, heq⟩
    have hsub : 4 * b * c * m - (b + p * c) = A := by omega
    refine ⟨b, c, m, hb, hc, hm, heven, ?_⟩
    rwa [hsub]
  · rintro ⟨b, c, m, hb, hc, hm, heven, ⟨K, hK_eq⟩⟩
    have hpm_pos : 1 ≤ p * m := Nat.mul_pos hp_pos hm
    set A := 4 * b * c * m - (b + p * c)
    have hA_pos : 1 ≤ A := by
      have : A ≠ 0 := by
        intro hA0
        have : A * K = 0 := by rw [hA0]; ring
        omega
      omega
    have heq : 4 * b * c * m = A + b + p * c := by omega
    exact ⟨A, b, c, m, hA_pos, hb, hc, hm, ⟨K, hK_eq⟩, heven, heq⟩

/-- Pure Single-Divisibility `a * ((4 * M - p) * c - a) ∣ p * M` Equivalence
for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `a, c, M ≥ 1` such that
`a * ((4 * M - p) * c - a) ∣ p * M`. -/
theorem hasPosSol_iff_mul_sub_dvd_pm_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c M : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ M ∧
      a * ((4 * M - p) * c - a) ∣ p * M := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_ab_dvd_pm_and_four_mul_sub_p_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨a, b, M, ha, _hb, hM, hab_dvd, _hlt, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hsub : (4 * M - p) * c - a = b := by omega
    refine ⟨a, c, M, ha, hc_pos, hM, ?_⟩
    rwa [hsub]
  · rintro ⟨a, c, M, ha, hc, hM, ⟨K, hK_eq⟩⟩
    have hpM_pos : 1 ≤ p * M := Nat.mul_pos hp_pos hM
    set b := (4 * M - p) * c - a
    have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : a * b * K = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : a + b = (4 * M - p) * c := by omega
    have hlt : p < 4 * M := by
      have : 4 * M - p ≠ 0 := by
        intro h0
        have : (4 * M - p) * c = 0 := by rw [h0]; ring
        omega
      omega
    exact ⟨a, b, M, ha, hb_pos, hM, ⟨K, hK_eq⟩, hlt, ⟨c, hsum⟩⟩

/-- Universal Factor-8 3-Variable `d ∣ n * x₁ ∧ (8 * c * x₁ - (2 * d + n * c)) ∣ n * x₁`
Equivalence for all odd `n` (`n % 2 = 1`). -/
theorem hasPosSol_iff_eight_dvd_nx_and_sub_dvd_nx
    {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ d c x₁ : ℕ, 1 ≤ d ∧ 1 ≤ c ∧ 1 ≤ x₁ ∧
      d ∣ n * x₁ ∧ (8 * c * x₁ - (2 * d + n * c)) ∣ n * x₁ := by
  have hn : 1 ≤ n := by omega
  rw [hasPosSol_iff_eight_dvd_nx_add hn2]
  constructor
  · rintro ⟨x₁, d₁, d₂, hx₁, hd₁, _hd₂, hlt, hd₁_dvd, hd₂_dvd, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hsum : 2 * d₁ + d₂ + n * c = 8 * c * x₁ := by
      have : (8 * x₁ - n) * c + n * c = 8 * c * x₁ := by
        calc (8 * x₁ - n) * c + n * c = ((8 * x₁ - n) + n) * c := by ring
          _ = (8 * x₁) * c := by rw [Nat.sub_add_cancel (by omega)]
          _ = 8 * c * x₁ := by ring
      linarith
    have hsub : 8 * c * x₁ - (2 * d₁ + n * c) = d₂ := by omega
    refine ⟨d₁, c, x₁, hd₁, hc_pos, hx₁, hd₁_dvd, ?_⟩
    rwa [hsub]
  · rintro ⟨d, c, x₁, hd, hc, hx₁, hd_dvd, ⟨k, hk_eq⟩⟩
    have hnx₁_pos : 1 ≤ n * x₁ := Nat.mul_pos hn hx₁
    set d₂ := 8 * c * x₁ - (2 * d + n * c)
    have hd₂_pos : 1 ≤ d₂ := by
      have : d₂ ≠ 0 := by
        intro hd₂0
        have : d₂ * k = 0 := by rw [hd₂0]; ring
        omega
      omega
    have hsum : 2 * d + d₂ + n * c = 8 * c * x₁ := by omega
    have hlt : n < 8 * x₁ := by
      have : n * c < (8 * x₁) * c := by
        have : (8 * x₁) * c = 8 * c * x₁ := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hsub_c : 2 * d + d₂ = (8 * x₁ - n) * c := by
      have : (8 * x₁ - n) * c + n * c = 8 * c * x₁ := by
        calc (8 * x₁ - n) * c + n * c = ((8 * x₁ - n) + n) * c := by ring
          _ = (8 * x₁) * c := by rw [Nat.sub_add_cancel (by omega)]
          _ = 8 * c * x₁ := by ring
      linarith
    exact ⟨x₁, d, d₂, hx₁, hd, hd₂_pos, hlt, hd_dvd, ⟨k, hk_eq⟩, ⟨c, hsub_c⟩⟩

/-- Pure Even-Product `2 ∣ a * c ∧ 4 * a * (r * c - a) ∣ p * (p + r)` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_even_prod_four_mul_sub_dvd_p_mul_add_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      2 ∣ a * c ∧ 4 * a * (r * c - a) ∣ p * (p + r) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_pm_even_prod_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨A, b, c, m, _hA, hb, hc, _hm, ⟨K, hK⟩, heven, heq⟩
    have hlt : p < 4 * b * m := by
      have : p * c < (4 * b * m) * c := by
        have : (4 * b * m) * c = 4 * b * c * m := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    set r := 4 * b * m - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * b * m := by omega
    have hrc_eq : A + b = r * c := by
      have : r * c + p * c = 4 * b * c * m := by
        calc r * c + p * c = (p + r) * c := by ring
          _ = (4 * b * m) * c := by rw [hpr_eq]
          _ = 4 * b * c * m := by ring
      linarith
    have hsub : r * c - b = A := by omega
    refine ⟨b, c, r, hb, hc, hr_pos, heven, ⟨K, ?_⟩⟩
    rw [hsub]
    calc p * (p + r) = p * (4 * b * m) := by rw [hpr_eq]
      _ = 4 * b * (p * m) := by ring
      _ = 4 * b * (A * K) := by rw [hK]
      _ = 4 * b * A * K := by ring
  · rintro ⟨a, c, r, ha, hc, hr, _heven, hdvd⟩
    rw [hasPosSol_iff_four_mul_sub_dvd_p_mul_add_prime hp hp2]
    exact ⟨a, c, r, ha, hc, hr, hdvd⟩

/-- Pure Even-Product `2 ∣ a * c ∧ a * ((4 * M - p) * c - a) ∣ p * M` Equivalence
for any odd prime `p`. -/
theorem hasPosSol_iff_even_prod_mul_sub_dvd_pm_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c M : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ M ∧
      2 ∣ a * c ∧ a * ((4 * M - p) * c - a) ∣ p * M := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_four_mul_sub_dvd_p_mul_add_prime hp hp2] at hsol
    rcases hsol with ⟨a, c, r, ha, hc, _hr, heven, ⟨K, hK_eq⟩⟩
    have h4_dvd_prod : 4 ∣ p * (p + r) := ⟨a * (r * c - a) * K, by linarith⟩
    have hcop_4p : Nat.Coprime 4 p := by
      have hcop_2p : Nat.Coprime 2 p :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact hcop_2p.pow_left 2
    rcases hcop_4p.dvd_of_dvd_mul_left h4_dvd_prod with ⟨M, hM_eq⟩
    have hM_pos : 1 ≤ M := by rcases M with _ | M <;> omega
    have hr_sub : 4 * M - p = r := by omega
    refine ⟨a, c, M, ha, hc, hM_pos, heven, ⟨K, ?_⟩⟩
    rw [hr_sub]
    have : 4 * (p * M) = 4 * (a * (r * c - a) * K) := by
      calc 4 * (p * M) = p * (4 * M) := by ring
        _ = p * (p + r) := by rw [← hM_eq]
        _ = 4 * a * (r * c - a) * K := hK_eq
        _ = 4 * (a * (r * c - a) * K) := by ring
    omega
  · rintro ⟨a, c, M, ha, hc, hM, _heven, hdvd⟩
    rw [hasPosSol_iff_mul_sub_dvd_pm_prime hp hp2]
    exact ⟨a, c, M, ha, hc, hM, hdvd⟩

/-- Factor-8 / Even-Multiplier `8 * a * (r * c - 2 * a) ∣ p * (p + r) ∨ 4 * a * (2 * r * c - a) ∣ p * (p + r)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_eight_or_four_mul_sub_dvd_p_mul_add_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      (8 * a * (r * c - 2 * a) ∣ p * (p + r) ∨
       4 * a * (2 * r * c - a) ∣ p * (p + r)) := by
  rw [hasPosSol_iff_even_prod_four_mul_sub_dvd_p_mul_add_prime hp hp2]
  constructor
  · rintro ⟨a, c, r, ha, hc, hr, heven, hdvd⟩
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp heven with ⟨a₀, ha₀_eq⟩ | ⟨c₀, hc₀_eq⟩
    · have ha₀_pos : 1 ≤ a₀ := by rcases a₀ with _ | a₀ <;> omega
      refine ⟨a₀, c, r, ha₀_pos, hc, hr, Or.inl ?_⟩
      have : 8 * a₀ * (r * c - 2 * a₀) = 4 * a * (r * c - a) := by
        rw [ha₀_eq]; ring
      rwa [this]
    · have hc₀_pos : 1 ≤ c₀ := by rcases c₀ with _ | c₀ <;> omega
      refine ⟨a, c₀, r, ha, hc₀_pos, hr, Or.inr ?_⟩
      have : 2 * r * c₀ = r * c := by rw [hc₀_eq]; ring
      rwa [this]
  · rintro ⟨a, c, r, ha, hc, hr, hdvd | hdvd⟩
    · refine ⟨2 * a, c, r, by omega, hc, hr, ⟨a * c, by ring⟩, ?_⟩
      have : 4 * (2 * a) * (r * c - 2 * a) = 8 * a * (r * c - 2 * a) := by ring
      rwa [this]
    · refine ⟨a, 2 * c, r, ha, by omega, hr, ⟨a * c, by ring⟩, ?_⟩
      have : r * (2 * c) = 2 * r * c := by ring
      rwa [this]

/-- Symmetric `p ∣ X * Y ∧ (4 * X * Y * m - p * (X + Y)) ∣ p^2 * m` Equivalence
for any odd prime `p`, where `X` and `Y` do not appear in the dividend `p * p * m`! -/
theorem hasPosSol_iff_p_dvd_mul_and_four_sub_dvd_psq_m_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ X Y m : ℕ, 1 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ m ∧
      p ∣ X * Y ∧ (4 * X * Y * m - p * (X + Y)) ∣ p * p * m := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_sub_dvd_pm_prime hp hp2]
  constructor
  · rintro ⟨b, c, m, hb, hc, hm, ⟨K, hK_eq⟩⟩
    refine ⟨b, p * c, m, hb, Nat.mul_pos hp_pos hc, hm, ⟨b * c, by ring⟩, ⟨K, ?_⟩⟩
    have hsub : 4 * b * (p * c) * m - p * (b + p * c) = p * (4 * b * c * m - (b + p * c)) := by
      have h1 : 4 * b * (p * c) * m = p * (4 * b * c * m) := by ring
      rw [h1, ← Nat.mul_sub_left_distrib]
    calc p * p * m = p * (p * m) := by ring
      _ = p * ((4 * b * c * m - (b + p * c)) * K) := by rw [hK_eq]
      _ = (p * (4 * b * c * m - (b + p * c))) * K := by ring
      _ = (4 * b * (p * c) * m - p * (b + p * c)) * K := by rw [← hsub]
  · rintro ⟨X, Y, m, hX, hY, hm, hp_dvd, ⟨K, hK_eq⟩⟩
    rcases hp.dvd_mul.mp hp_dvd with ⟨c, hc_eq⟩ | ⟨c, hc_eq⟩
    · have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have hsub : 4 * X * Y * m - p * (X + Y) = p * (4 * Y * c * m - (Y + p * c)) := by
        have h1 : 4 * X * Y * m = p * (4 * Y * c * m) := by rw [hc_eq]; ring
        have h2 : p * (X + Y) = p * (Y + p * c) := by rw [hc_eq]; ring
        rw [h1, h2, ← Nat.mul_sub_left_distrib]
      refine ⟨Y, c, m, hY, hc_pos, hm, ⟨K, ?_⟩⟩
      have : p * (p * m) = p * ((4 * Y * c * m - (Y + p * c)) * K) := by
        calc p * (p * m) = p * p * m := by ring
          _ = (4 * X * Y * m - p * (X + Y)) * K := hK_eq
          _ = (p * (4 * Y * c * m - (Y + p * c))) * K := by rw [hsub]
          _ = p * ((4 * Y * c * m - (Y + p * c)) * K) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    · have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have hsub : 4 * X * Y * m - p * (X + Y) = p * (4 * X * c * m - (X + p * c)) := by
        have h1 : 4 * X * Y * m = p * (4 * X * c * m) := by rw [hc_eq]; ring
        have h2 : p * (X + Y) = p * (X + p * c) := by rw [hc_eq]
        rw [h1, h2, ← Nat.mul_sub_left_distrib]
      refine ⟨X, c, m, hX, hc_pos, hm, ⟨K, ?_⟩⟩
      have : p * (p * m) = p * ((4 * X * c * m - (X + p * c)) * K) := by
        calc p * (p * m) = p * p * m := by ring
          _ = (4 * X * Y * m - p * (X + Y)) * K := hK_eq
          _ = (p * (4 * X * c * m - (X + p * c))) * K := by rw [hsub]
          _ = p * ((4 * X * c * m - (X + p * c)) * K) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos this

/-- Factor-8 Unbranched `p ∣ X * Y ∧ (8 * X * Y * m - p * (2 * X + Y)) ∣ p^2 * m` Equivalence
for any odd prime `p`, where `X` and `Y` do not appear in the dividend `p * p * m`! -/
theorem hasPosSol_iff_p_dvd_mul_and_eight_sub_dvd_psq_m_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ X Y m : ℕ, 1 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ m ∧
      p ∣ X * Y ∧ (8 * X * Y * m - p * (2 * X + Y)) ∣ p * p * m := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_even_prod_sub_dvd_pm_prime hp hp2]
  constructor
  · rintro ⟨b, c, m, hb, hc, hm, heven, ⟨K, hK_eq⟩⟩
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp heven with ⟨b₀, hb₀_eq⟩ | ⟨c₀, hc₀_eq⟩
    · have hb₀_pos : 1 ≤ b₀ := by rcases b₀ with _ | b₀ <;> omega
      refine ⟨b₀, p * c, m, hb₀_pos, Nat.mul_pos hp_pos hc, hm, ⟨b₀ * c, by ring⟩, ⟨K, ?_⟩⟩
      have hsub : 8 * b₀ * (p * c) * m - p * (2 * b₀ + p * c) =
          p * (4 * b * c * m - (b + p * c)) := by
        have h1 : 8 * b₀ * (p * c) * m = p * (4 * b * c * m) := by rw [hb₀_eq]; ring
        have h2 : p * (2 * b₀ + p * c) = p * (b + p * c) := by rw [hb₀_eq]
        rw [h1, h2, ← Nat.mul_sub_left_distrib]
      calc p * p * m = p * (p * m) := by ring
        _ = p * ((4 * b * c * m - (b + p * c)) * K) := by rw [hK_eq]
        _ = (p * (4 * b * c * m - (b + p * c))) * K := by ring
        _ = (8 * b₀ * (p * c) * m - p * (2 * b₀ + p * c)) * K := by rw [← hsub]
    · have hc₀_pos : 1 ≤ c₀ := by rcases c₀ with _ | c₀ <;> omega
      refine ⟨p * c₀, b, m, Nat.mul_pos hp_pos hc₀_pos, hb, hm, ⟨b * c₀, by ring⟩, ⟨K, ?_⟩⟩
      have hsub : 8 * (p * c₀) * b * m - p * (2 * (p * c₀) + b) =
          p * (4 * b * c * m - (b + p * c)) := by
        have h1 : 8 * (p * c₀) * b * m = p * (4 * b * c * m) := by rw [hc₀_eq]; ring
        have h2 : p * (2 * (p * c₀) + b) = p * (b + p * c) := by rw [hc₀_eq]; ring
        rw [h1, h2, ← Nat.mul_sub_left_distrib]
      calc p * p * m = p * (p * m) := by ring
        _ = p * ((4 * b * c * m - (b + p * c)) * K) := by rw [hK_eq]
        _ = (p * (4 * b * c * m - (b + p * c))) * K := by ring
        _ = (8 * (p * c₀) * b * m - p * (2 * (p * c₀) + b)) * K := by rw [← hsub]
  · rintro ⟨X, Y, m, hX, hY, hm, hp_dvd, ⟨K, hK_eq⟩⟩
    rcases hp.dvd_mul.mp hp_dvd with ⟨c₀, hc₀_eq⟩ | ⟨c, hc_eq⟩
    · have hc₀_pos : 1 ≤ c₀ := by rcases c₀ with _ | c₀ <;> omega
      have hsub : 8 * X * Y * m - p * (2 * X + Y) =
          p * (4 * Y * (2 * c₀) * m - (Y + p * (2 * c₀))) := by
        have h1 : 8 * X * Y * m = p * (4 * Y * (2 * c₀) * m) := by rw [hc₀_eq]; ring
        have h2 : p * (2 * X + Y) = p * (Y + p * (2 * c₀)) := by rw [hc₀_eq]; ring
        rw [h1, h2, ← Nat.mul_sub_left_distrib]
      refine ⟨Y, 2 * c₀, m, hY, by omega, hm, ⟨Y * c₀, by ring⟩, ⟨K, ?_⟩⟩
      have : p * (p * m) = p * ((4 * Y * (2 * c₀) * m - (Y + p * (2 * c₀))) * K) := by
        calc p * (p * m) = p * p * m := by ring
          _ = (8 * X * Y * m - p * (2 * X + Y)) * K := hK_eq
          _ = (p * (4 * Y * (2 * c₀) * m - (Y + p * (2 * c₀)))) * K := by rw [hsub]
          _ = p * ((4 * Y * (2 * c₀) * m - (Y + p * (2 * c₀))) * K) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    · have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have hsub : 8 * X * Y * m - p * (2 * X + Y) =
          p * (4 * (2 * X) * c * m - (2 * X + p * c)) := by
        have h1 : 8 * X * Y * m = p * (4 * (2 * X) * c * m) := by rw [hc_eq]; ring
        have h2 : p * (2 * X + Y) = p * (2 * X + p * c) := by rw [hc_eq]
        rw [h1, h2, ← Nat.mul_sub_left_distrib]
      refine ⟨2 * X, c, m, by omega, hc_pos, hm, ⟨X * c, by ring⟩, ⟨K, ?_⟩⟩
      have : p * (p * m) = p * ((4 * (2 * X) * c * m - (2 * X + p * c)) * K) := by
        calc p * (p * m) = p * p * m := by ring
          _ = (8 * X * Y * m - p * (2 * X + Y)) * K := hK_eq
          _ = (p * (4 * (2 * X) * c * m - (2 * X + p * c))) * K := by rw [hsub]
          _ = p * ((4 * (2 * X) * c * m - (2 * X + p * c)) * K) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos this

/-- Square-Free Sister I Single-Divisibility `a ∣ m ∧ 4 * m * r ∣ p * r + u + 4 * a * m`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_four_mul_dvd_pr_add_u_add_four_am_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a m r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ r ∧
      u ∣ p ∧ a ∣ m ∧ 4 * m * r ∣ p * r + u + 4 * a * m := by
  rw [hasPosSol_iff_four_mul_dvd_pr_add_u_add_four_sq_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩⟩
    refine ⟨u, a, a * k, r, hu, ha, Nat.mul_pos ha hk, hr, hu_dvd, ⟨k, rfl⟩, ⟨c, ?_⟩⟩
    calc p * r + u + 4 * a * (a * k)
        = p * r + u + 4 * a * a * k := by ring
      _ = 4 * a * k * r * c := hc_eq
      _ = 4 * (a * k) * r * c := by ring
  · rintro ⟨u, a, m, r, hu, ha, _hm, hr, hu_dvd, ⟨k, rfl⟩, ⟨c, hc_eq⟩⟩
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    refine ⟨u, a, k, r, hu, ha, hk_pos, hr, hu_dvd, ⟨c, ?_⟩⟩
    calc p * r + u + 4 * a * a * k
        = p * r + u + 4 * a * (a * k) := by ring
      _ = 4 * (a * k) * r * c := hc_eq
      _ = 4 * a * k * r * c := by ring

/-- Square-Free Sister I Divisor-Form `a ∣ m ∧ 4 * m ∣ p + r ∧ r ∣ 4 * a * m + u`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_four_dvd_add_and_dvd_four_am_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a m r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ r ∧
      u ∣ p ∧ a ∣ m ∧ 4 * m ∣ p + r ∧ r ∣ 4 * a * m + u := by
  rw [hasPosSol_iff_four_dvd_add_and_dvd_four_sq_add_u_prime hp hp2]
  constructor
  · rintro ⟨u, a, c, r, hu, ha, hc, hr, hu_dvd, ⟨w, hw_eq⟩, ⟨q, hq_eq⟩⟩
    refine ⟨u, a, a * c, r, hu, ha, Nat.mul_pos ha hc, hr, hu_dvd, ⟨c, rfl⟩,
      ⟨w, by linear_combination hw_eq⟩, ⟨q, by linear_combination hq_eq⟩⟩
  · rintro ⟨u, a, m, r, hu, ha, _hm, hr, hu_dvd, ⟨c, rfl⟩, ⟨w, hw_eq⟩, ⟨q, hq_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    refine ⟨u, a, c, r, hu, ha, hc_pos, hr, hu_dvd,
      ⟨w, by linear_combination hw_eq⟩, ⟨q, by linear_combination hq_eq⟩⟩

/-- Square-Free Sister II Single-Divisibility `a ∣ m ∧ 4 * m * r ∣ p + r + 4 * u * a * m`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_four_mul_dvd_add_add_four_u_am_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a m r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ r ∧
      u ∣ p ∧ a ∣ m ∧ 4 * m * r ∣ p + r + 4 * u * a * m := by
  rw [hasPosSol_iff_four_mul_dvd_add_add_four_u_sq_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩⟩
    refine ⟨u, a, a * k, r, hu, ha, Nat.mul_pos ha hk, hr, hu_dvd, ⟨k, rfl⟩, ⟨c, ?_⟩⟩
    calc p + r + 4 * u * a * (a * k)
        = p + r + 4 * u * a * a * k := by ring
      _ = 4 * a * k * r * c := hc_eq
      _ = 4 * (a * k) * r * c := by ring
  · rintro ⟨u, a, m, r, hu, ha, _hm, hr, hu_dvd, ⟨k, rfl⟩, ⟨c, hc_eq⟩⟩
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    refine ⟨u, a, k, r, hu, ha, hk_pos, hr, hu_dvd, ⟨c, ?_⟩⟩
    calc p + r + 4 * u * a * a * k
        = p + r + 4 * u * a * (a * k) := by ring
      _ = 4 * (a * k) * r * c := hc_eq
      _ = 4 * a * k * r * c := by ring

/-- Square-Free Sister II Divisor-Form `a ∣ m ∧ 4 * m ∣ f + 1 ∧ f ∣ p + 4 * u * a * m`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_four_dvd_add_one_and_dvd_p_add_four_u_am_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a m f : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ f ∧
      u ∣ p ∧ a ∣ m ∧ 4 * m ∣ f + 1 ∧ f ∣ p + 4 * u * a * m := by
  rw [hasPosSol_iff_four_dvd_add_one_and_dvd_p_add_four_u_sq_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, f, hu, ha, hk, hf, hu_dvd, ⟨c, hc_eq⟩, ⟨r, hr_eq⟩⟩
    refine ⟨u, a, a * k, f, hu, ha, Nat.mul_pos ha hk, hf, hu_dvd, ⟨k, rfl⟩,
      ⟨c, by linear_combination hc_eq⟩, ⟨r, by linear_combination hr_eq⟩⟩
  · rintro ⟨u, a, m, f, hu, ha, _hm, hf, hu_dvd, ⟨k, rfl⟩, ⟨c, hc_eq⟩, ⟨r, hr_eq⟩⟩
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    refine ⟨u, a, k, f, hu, ha, hk_pos, hf, hu_dvd,
      ⟨c, by linear_combination hc_eq⟩, ⟨r, by linear_combination hr_eq⟩⟩

/-- Square-Free Sister III Single-Divisibility `a ∣ m ∧ 4 * m * r ∣ r + u + 4 * p * a * m`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_four_mul_dvd_r_add_u_add_four_p_am_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a m r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ r ∧
      u ∣ p ∧ a ∣ m ∧ 4 * m * r ∣ r + u + 4 * p * a * m := by
  rw [hasPosSol_iff_four_mul_dvd_r_add_u_add_four_p_sq_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩⟩
    refine ⟨u, a, a * k, r, hu, ha, Nat.mul_pos ha hk, hr, hu_dvd, ⟨k, rfl⟩, ⟨c, ?_⟩⟩
    calc r + u + 4 * p * a * (a * k)
        = r + u + 4 * p * a * a * k := by ring
      _ = 4 * a * k * r * c := hc_eq
      _ = 4 * (a * k) * r * c := by ring
  · rintro ⟨u, a, m, r, hu, ha, _hm, hr, hu_dvd, ⟨k, rfl⟩, ⟨c, hc_eq⟩⟩
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    refine ⟨u, a, k, r, hu, ha, hk_pos, hr, hu_dvd, ⟨c, ?_⟩⟩
    calc r + u + 4 * p * a * a * k
        = r + u + 4 * p * a * (a * k) := by ring
      _ = 4 * (a * k) * r * c := hc_eq
      _ = 4 * a * k * r * c := by ring

/-- Square-Free Sister III Divisor-Form `a ∣ m ∧ 4 * m ∣ f + 1 ∧ f ∣ 4 * p * a * m + u`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_four_dvd_add_one_and_dvd_four_p_am_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a m f : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ f ∧
      u ∣ p ∧ a ∣ m ∧ 4 * m ∣ f + 1 ∧ f ∣ 4 * p * a * m + u := by
  rw [hasPosSol_iff_four_dvd_add_one_and_dvd_four_p_sq_add_u_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, f, hu, ha, hk, hf, hu_dvd, ⟨c, hc_eq⟩, ⟨r, hr_eq⟩⟩
    refine ⟨u, a, a * k, f, hu, ha, Nat.mul_pos ha hk, hf, hu_dvd, ⟨k, rfl⟩,
      ⟨c, by linear_combination hc_eq⟩, ⟨r, by linear_combination hr_eq⟩⟩
  · rintro ⟨u, a, m, f, hu, ha, _hm, hf, hu_dvd, ⟨k, rfl⟩, ⟨c, hc_eq⟩, ⟨r, hr_eq⟩⟩
    have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
    refine ⟨u, a, k, f, hu, ha, hk_pos, hf, hu_dvd,
      ⟨c, by linear_combination hc_eq⟩, ⟨r, by linear_combination hr_eq⟩⟩

/-- Square-Free Factor-8 Single-Divisibility
`a ∣ m ∧ (8 * m * r ∣ p * r + u + 4 * a * m ∨ 8 * m * r ∣ p + r + 4 * u * a * m)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_eight_mul_dvd_pr_or_p_add_four_am_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a m r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ r ∧
      u ∣ p ∧ a ∣ m ∧
      (8 * m * r ∣ p * r + u + 4 * a * m ∨ 8 * m * r ∣ p + r + 4 * u * a * m) := by
  rw [hasPosSol_iff_eight_mul_dvd_pr_or_p_add_four_sq_prime hp hp2]
  constructor
  · rintro ⟨u, a, k, r, hu, ha, hk, hr, hu_dvd, ⟨c, hc_eq⟩ | ⟨c, hc_eq⟩⟩
    · refine ⟨u, a, a * k, r, hu, ha, Nat.mul_pos ha hk, hr, hu_dvd, ⟨k, rfl⟩,
        Or.inl ⟨c, by linear_combination hc_eq⟩⟩
    · refine ⟨u, a, a * k, r, hu, ha, Nat.mul_pos ha hk, hr, hu_dvd, ⟨k, rfl⟩,
        Or.inr ⟨c, by linear_combination hc_eq⟩⟩
  · rintro ⟨u, a, m, r, hu, ha, _hm, hr, hu_dvd, ⟨k, rfl⟩, ⟨c, hc_eq⟩ | ⟨c, hc_eq⟩⟩
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      refine ⟨u, a, k, r, hu, ha, hk_pos, hr, hu_dvd,
        Or.inl ⟨c, by linear_combination hc_eq⟩⟩
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      refine ⟨u, a, k, r, hu, ha, hk_pos, hr, hu_dvd,
        Or.inr ⟨c, by linear_combination hc_eq⟩⟩

/-- Square-Free Factor-8 Divisor-Form
`a ∣ m ∧ (8 * m ∣ p + r ∧ r ∣ 4 * a * m + u ∨ 8 * m ∣ r + 1 ∧ r ∣ p + 4 * u * a * m)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_eight_dvd_add_or_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a m r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ r ∧
      u ∣ p ∧ a ∣ m ∧
      ((8 * m ∣ p + r ∧ r ∣ 4 * a * m + u) ∨
       (8 * m ∣ r + 1 ∧ r ∣ p + 4 * u * a * m)) := by
  rw [hasPosSol_iff_dvd_m_and_eight_mul_dvd_pr_or_p_add_four_am_prime hp hp2]
  constructor
  · rintro ⟨u, a, m, r, hu, ha, hm, hr, hu_dvd, ha_dvd, ⟨c, hc_eq⟩ | ⟨c, hc_eq⟩⟩
    · have hlt_p : p < 8 * m * c := by
        have : p * r < (8 * m * c) * r := by
          have : (8 * m * c) * r = 8 * m * r * c := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set f := 8 * m * c - p
      have hf_pos : 1 ≤ f := by omega
      have hpf_eq : p + f = 8 * m * c := by omega
      have hfr_eq : 4 * a * m + u = f * r := by
        have : f * r + p * r = 8 * m * r * c := by
          calc f * r + p * r = (p + f) * r := by ring
            _ = (8 * m * c) * r := by rw [hpf_eq]
            _ = 8 * m * r * c := by ring
        linarith
      exact ⟨u, a, m, f, hu, ha, hm, hf_pos, hu_dvd, ha_dvd, Or.inl ⟨⟨c, hpf_eq⟩, ⟨r, hfr_eq⟩⟩⟩
    · have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have h8mc : 8 ≤ 8 * m * c := by
        have : 1 ≤ m * c := Nat.mul_pos hm hc_pos
        linarith
      set f := 8 * m * c - 1
      have hf_pos : 1 ≤ f := by omega
      have hf_eq : f + 1 = 8 * m * c := Nat.sub_add_cancel (by omega)
      have hfr_eq : p + 4 * u * a * m = f * r := by
        have : f * r + r = 8 * m * r * c := by
          calc f * r + r = (f + 1) * r := by ring
            _ = (8 * m * c) * r := by rw [hf_eq]
            _ = 8 * m * r * c := by ring
        linarith
      exact ⟨u, a, m, f, hu, ha, hm, hf_pos, hu_dvd, ha_dvd, Or.inr ⟨⟨c, hf_eq⟩, ⟨r, hfr_eq⟩⟩⟩
  · rintro ⟨u, a, m, f, hu, ha, hm, _hf, hu_dvd, ha_dvd,
      ⟨⟨c, hc_eq⟩, ⟨r, hr_eq⟩⟩ | ⟨⟨c, hc_eq⟩, ⟨r, hr_eq⟩⟩⟩
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨u, a, m, r, hu, ha, hm, hr_pos, hu_dvd, ha_dvd, Or.inl ⟨c, ?_⟩⟩
      calc p * r + u + 4 * a * m = p * r + (4 * a * m + u) := by ring
        _ = p * r + f * r := by rw [hr_eq]
        _ = (p + f) * r := by ring
        _ = (8 * m * c) * r := by rw [hc_eq]
        _ = 8 * m * r * c := by ring
    · have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      refine ⟨u, a, m, r, hu, ha, hm, hr_pos, hu_dvd, ha_dvd, Or.inr ⟨c, ?_⟩⟩
      calc p + r + 4 * u * a * m = (p + 4 * u * a * m) + r := by ring
        _ = f * r + r := by rw [hr_eq]
        _ = (f + 1) * r := by ring
        _ = (8 * m * c) * r := by rw [hc_eq]
        _ = 8 * m * r * c := by ring

/-- Square-Free Factor-8 Auxiliary-Free Divisor-Form
`a ∣ m ∧ 8 * m ∣ p + r ∧ (r ∣ 16 * a * m + p ∨ r ∣ 16 * a * m + 1 ∨ r ∣ 4 * a * m + 1)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_eight_dvd_add_and_dvd_sixteen_or_four_am_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a m r : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ r ∧
      a ∣ m ∧ 8 * m ∣ p + r ∧
      (r ∣ 16 * a * m + p ∨ r ∣ 16 * a * m + 1 ∨ r ∣ 4 * a * m + 1) := by
  rw [hasPosSol_iff_eight_dvd_add_and_dvd_sixteen_sq_add_p_or_sq_add_one_prime hp hp2]
  constructor
  · rintro ⟨a, k, r, ha, hk, hr, ⟨w, hw_eq⟩, ⟨q, hq_eq⟩ | ⟨q, hq_eq⟩ | ⟨q, hq_eq⟩⟩
    · refine ⟨a, a * k, r, ha, Nat.mul_pos ha hk, hr, ⟨k, rfl⟩,
        ⟨w, by linear_combination hw_eq⟩, Or.inl ⟨q, by linear_combination hq_eq⟩⟩
    · refine ⟨a, a * k, r, ha, Nat.mul_pos ha hk, hr, ⟨k, rfl⟩,
        ⟨w, by linear_combination hw_eq⟩, Or.inr (Or.inl ⟨q, by linear_combination hq_eq⟩)⟩
    · refine ⟨a, a * k, r, ha, Nat.mul_pos ha hk, hr, ⟨k, rfl⟩,
        ⟨w, by linear_combination hw_eq⟩, Or.inr (Or.inr ⟨q, by linear_combination hq_eq⟩)⟩
  · rintro ⟨a, m, r, ha, _hm, hr, ⟨k, rfl⟩, ⟨w, hw_eq⟩, ⟨q, hq_eq⟩ | ⟨q, hq_eq⟩ | ⟨q, hq_eq⟩⟩
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      refine ⟨a, k, r, ha, hk_pos, hr, ⟨w, by linear_combination hw_eq⟩,
        Or.inl ⟨q, by linear_combination hq_eq⟩⟩
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      refine ⟨a, k, r, ha, hk_pos, hr, ⟨w, by linear_combination hw_eq⟩,
        Or.inr (Or.inl ⟨q, by linear_combination hq_eq⟩)⟩
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      refine ⟨a, k, r, ha, hk_pos, hr, ⟨w, by linear_combination hw_eq⟩,
        Or.inr (Or.inr ⟨q, by linear_combination hq_eq⟩)⟩

/-- Square-Free Factor-8 Auxiliary-Free Single-Divisibility
`a ∣ m ∧ (8 * m * r ∣ p * r + p + 16 * a * m ∨ 8 * m * r ∣ p * r + 1 + 16 * a * m ∨ 8 * m * r ∣ p * r + 1 + 4 * a * m)`
Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_dvd_m_and_eight_mul_dvd_pr_add_p_or_one_am_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a m r : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ r ∧
      a ∣ m ∧
      (8 * m * r ∣ p * r + p + 16 * a * m ∨
       8 * m * r ∣ p * r + 1 + 16 * a * m ∨
       8 * m * r ∣ p * r + 1 + 4 * a * m) := by
  rw [hasPosSol_iff_eight_mul_dvd_pr_add_p_or_one_prime hp hp2]
  constructor
  · rintro ⟨a, k, r, ha, hk, hr, ⟨c, hc_eq⟩ | ⟨c, hc_eq⟩ | ⟨c, hc_eq⟩⟩
    · refine ⟨a, a * k, r, ha, Nat.mul_pos ha hk, hr, ⟨k, rfl⟩,
        Or.inl ⟨c, by linear_combination hc_eq⟩⟩
    · refine ⟨a, a * k, r, ha, Nat.mul_pos ha hk, hr, ⟨k, rfl⟩,
        Or.inr (Or.inl ⟨c, by linear_combination hc_eq⟩)⟩
    · refine ⟨a, a * k, r, ha, Nat.mul_pos ha hk, hr, ⟨k, rfl⟩,
        Or.inr (Or.inr ⟨c, by linear_combination hc_eq⟩)⟩
  · rintro ⟨a, m, r, ha, _hm, hr, ⟨k, rfl⟩, ⟨c, hc_eq⟩ | ⟨c, hc_eq⟩ | ⟨c, hc_eq⟩⟩
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      refine ⟨a, k, r, ha, hk_pos, hr, Or.inl ⟨c, by linear_combination hc_eq⟩⟩
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      refine ⟨a, k, r, ha, hk_pos, hr, Or.inr (Or.inl ⟨c, by linear_combination hc_eq⟩)⟩
    · have hk_pos : 1 ≤ k := by rcases k with _ | k <;> omega
      refine ⟨a, k, r, ha, hk_pos, hr, Or.inr (Or.inr ⟨c, by linear_combination hc_eq⟩)⟩

/-- Universal Linear `A ∣ n * m ∧ 4 * b * c * m = A + b + n * c` Theorem for all `n ≥ 1`:
Gives the explicit solution `x = b * m`, `y = b * c * K`, `z = n * c * m` where `n * m = A * K`! -/
theorem hasPosSol_of_dvd_nm_rosati
    {n A b c m : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hA_dvd : A ∣ n * m) (heq : 4 * b * c * m = A + b + n * c) :
    HasPosSol n := by
  rcases hA_dvd with ⟨K, hK⟩
  have hnm_pos : 1 ≤ n * m := Nat.mul_pos hn hm
  have hK_pos : 1 ≤ K := by rcases K with _ | K <;> omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨b * m, b * c * K, n * c * m,
    Nat.mul_pos hb hm,
    Nat.mul_pos (Nat.mul_pos hb hc) hK_pos,
    Nat.mul_pos (Nat.mul_pos hn hc) hm, ?_⟩
  calc 4 * (b * m) * (b * c * K) * (n * c * m)
      = n * b * c * m * K * (4 * b * c * m) := by ring
    _ = n * b * c * m * K * (A + b + n * c) := by rw [heq]
    _ = n * b * c * m * (A * K) + n * b * b * c * m * K + n * n * b * c * c * m * K := by ring
    _ = n * b * c * m * (n * m) + n * b * b * c * m * K + n * n * b * c * c * m * K := by rw [← hK]
    _ = n * ((b * m) * (b * c * K) + (b * m) * (n * c * m) + (b * c * K) * (n * c * m)) := by ring

/-- Universal Single-Divisibility `(4 * b * c * m - (b + n * c)) ∣ n * m` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_sub_dvd_nm
    {n b c m : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hdvd : (4 * b * c * m - (b + n * c)) ∣ n * m) :
    HasPosSol n := by
  rcases hdvd with ⟨K, hK_eq⟩
  have hnm_pos : 1 ≤ n * m := Nat.mul_pos hn hm
  set A := 4 * b * c * m - (b + n * c)
  have hA_pos : 1 ≤ A := by
    have : A ≠ 0 := by
      intro hA0
      have : A * K = 0 := by rw [hA0]; ring
      omega
    omega
  have heq : 4 * b * c * m = A + b + n * c := by omega
  exact hasPosSol_of_dvd_nm_rosati hn hb hc hm ⟨K, hK_eq⟩ heq

/-- Universal Symmetric `a * b ∣ n * M ∧ n < 4 * M ∧ (4 * M - n) ∣ a + b` Theorem for all `n ≥ 1`:
Gives the explicit solution `x = M`, `y = b * c * K`, `z = a * c * K` where `n * M = a * b * K`
and `a + b = (4 * M - n) * c`! -/
theorem hasPosSol_of_ab_dvd_nM_and_four_mul_sub_dvd
    {n a b M : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : 1 ≤ M)
    (hab_dvd : a * b ∣ n * M) (hlt : n < 4 * M) (hdvd : (4 * M - n) ∣ a + b) :
    HasPosSol n := by
  rcases hab_dvd with ⟨K, hK⟩
  rcases hdvd with ⟨c, hc_eq⟩
  have hnM_pos : 1 ≤ n * M := Nat.mul_pos hn hM
  have hK_pos : 1 ≤ K := by rcases K with _ | K <;> omega
  have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
  have hsum : 4 * M * c = a + b + n * c := by
    have : (4 * M - n) * c + n * c = 4 * M * c := by
      calc (4 * M - n) * c + n * c = ((4 * M - n) + n) * c := by ring
        _ = (4 * M) * c := by rw [Nat.sub_add_cancel (by omega)]
    linarith
  rw [hasPosSol_iff_poly n hn]
  refine ⟨M, b * c * K, a * c * K, hM,
    Nat.mul_pos (Nat.mul_pos hb hc_pos) hK_pos,
    Nat.mul_pos (Nat.mul_pos ha hc_pos) hK_pos, ?_⟩
  calc 4 * M * (b * c * K) * (a * c * K)
      = (a * b * K) * c * K * (4 * M * c) := by ring
    _ = (n * M) * c * K * (a + b + n * c) := by rw [← hK, hsum]
    _ = n * M * (a * c * K) + n * M * (b * c * K) + n * (n * M) * c * c * K := by ring
    _ = n * M * (a * c * K) + n * M * (b * c * K) + n * (a * b * K) * c * c * K := by rw [hK]
    _ = n * (M * (b * c * K) + M * (a * c * K) + (b * c * K) * (a * c * K)) := by ring

/-- Universal Single-Divisibility `a * ((4 * M - n) * c - a) ∣ n * M` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_mul_sub_dvd_nM
    {n a c M : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (_hc : 1 ≤ c) (hM : 1 ≤ M)
    (hdvd : a * ((4 * M - n) * c - a) ∣ n * M) :
    HasPosSol n := by
  rcases hdvd with ⟨K, hK_eq⟩
  have hnM_pos : 1 ≤ n * M := Nat.mul_pos hn hM
  set b := (4 * M - n) * c - a
  have hb_pos : 1 ≤ b := by
    have : b ≠ 0 := by
      intro hb0
      have : a * b * K = 0 := by rw [hb0]; ring
      omega
    omega
  have hsum : a + b = (4 * M - n) * c := by omega
  have hlt : n < 4 * M := by
    have : 4 * M - n ≠ 0 := by
      intro h0
      have : (4 * M - n) * c = 0 := by rw [h0]; ring
      omega
    omega
  exact hasPosSol_of_ab_dvd_nM_and_four_mul_sub_dvd hn ha hb_pos hM ⟨K, hK_eq⟩ hlt ⟨c, hsum⟩

/-- Universal `A ∣ n * m ∧ (4 * c * m - 1) ∣ A + n * c` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_dvd_nm_and_four_mul_sub_one_dvd
    {n A c m : ℕ} (hn : 1 ≤ n) (_hA : 1 ≤ A) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hA_dvd : A ∣ n * m) (hdvd : (4 * c * m - 1) ∣ A + n * c) :
    HasPosSol n := by
  rcases hdvd with ⟨b, hb_eq⟩
  have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
  have hpos : 1 ≤ 4 * c * m := Nat.mul_pos (Nat.mul_pos (by omega) hc) hm
  have heq : 4 * b * c * m = A + b + n * c := by
    have : (4 * c * m - 1) * b + b = (4 * c * m) * b := by
      calc (4 * c * m - 1) * b + b = ((4 * c * m - 1) + 1) * b := by ring
        _ = (4 * c * m) * b := by rw [Nat.sub_add_cancel hpos]
    linarith
  exact hasPosSol_of_dvd_nm_rosati hn hb_pos hc hm hA_dvd heq

/-- Universal `A ∣ n * m ∧ n < 4 * b * m ∧ (4 * b * m - n) ∣ A + b` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_dvd_nm_and_four_mul_sub_n_dvd
    {n A b m : ℕ} (hn : 1 ≤ n) (_hA : 1 ≤ A) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (hA_dvd : A ∣ n * m) (hlt : n < 4 * b * m) (hdvd : (4 * b * m - n) ∣ A + b) :
    HasPosSol n := by
  rcases hdvd with ⟨c, hc_eq⟩
  have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
  have heq : 4 * b * c * m = A + b + n * c := by
    have : (4 * b * m - n) * c + n * c = (4 * b * m) * c := by
      calc (4 * b * m - n) * c + n * c = ((4 * b * m - n) + n) * c := by ring
        _ = (4 * b * m) * c := by rw [Nat.sub_add_cancel (by omega)]
    linarith
  exact hasPosSol_of_dvd_nm_rosati hn hb hc_pos hm hA_dvd heq

/-- Universal `A ∣ n * m ∧ 4 * m * r ∣ n + r + 4 * A * m` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_dvd_nm_and_four_mul_dvd_add
    {n A m r : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A) (hm : 1 ≤ m) (_hr : 1 ≤ r)
    (hA_dvd : A ∣ n * m) (hdvd : 4 * m * r ∣ n + r + 4 * A * m) :
    HasPosSol n := by
  rcases hdvd with ⟨c, hc_eq⟩
  have hlt_A : A < r * c := by
    have : (4 * m) * A < (4 * m) * (r * c) := by
      have h1 : (4 * m) * A = 4 * A * m := by ring
      have h2 : (4 * m) * (r * c) = 4 * m * r * c := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  set b := r * c - A
  have hb_pos : 1 ≤ b := by omega
  have hsum : A + b = r * c := by omega
  have hnr_eq : n + r = 4 * b * m := by
    have : n + r + 4 * A * m = 4 * m * (A + b) := by
      calc n + r + 4 * A * m = 4 * m * r * c := hc_eq
        _ = 4 * m * (r * c) := by ring
        _ = 4 * m * (A + b) := by rw [← hsum]
    linarith
  have hlt : n < 4 * b * m := by omega
  have hr_sub : 4 * b * m - n = r := by omega
  refine hasPosSol_of_dvd_nm_and_four_mul_sub_n_dvd hn hA hb_pos hm hA_dvd hlt ⟨c, ?_⟩
  rw [hr_sub, hsum]

/-- Universal `A ∣ n * m ∧ 4 * m ∣ f + 1 ∧ f ∣ 4 * A * m + n` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_dvd_nm_and_four_dvd_add_one_and_dvd
    {n A m f : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A) (hm : 1 ≤ m) (_hf : 1 ≤ f)
    (hA_dvd : A ∣ n * m) (hf_mod : 4 * m ∣ f + 1) (hf_dvd : f ∣ 4 * A * m + n) :
    HasPosSol n := by
  rcases hf_mod with ⟨c, hc_eq⟩
  rcases hf_dvd with ⟨r, hr_eq⟩
  have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
  refine hasPosSol_of_dvd_nm_and_four_mul_dvd_add hn hA hm hr_pos hA_dvd ⟨c, ?_⟩
  calc n + r + 4 * A * m = (4 * A * m + n) + r := by ring
    _ = f * r + r := by rw [hr_eq]
    _ = (f + 1) * r := by ring
    _ = (4 * m * c) * r := by rw [hc_eq]
    _ = 4 * m * r * c := by ring

/-- Universal `4 * c ∣ a + b + n * c ∧ 4 * a * b * c ∣ n * (a + b + n * c)` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_four_c_dvd_and_four_abc_dvd
    {n a b c : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hc_dvd : 4 * c ∣ a + b + n * c) (habc_dvd : 4 * a * b * c ∣ n * (a + b + n * c)) :
    HasPosSol n := by
  rcases hc_dvd with ⟨M, hM_eq⟩
  rcases habc_dvd with ⟨K, hK_eq⟩
  have hM_pos : 1 ≤ M := by rcases M with _ | M <;> omega
  have hab_dvd : a * b ∣ n * M := by
    refine ⟨K, ?_⟩
    have h4c_pos : 1 ≤ 4 * c := by omega
    have : (4 * c) * (n * M) = (4 * c) * (a * b * K) := by
      calc (4 * c) * (n * M) = n * (4 * c * M) := by ring
        _ = n * (a + b + n * c) := by rw [← hM_eq]
        _ = 4 * a * b * c * K := hK_eq
        _ = (4 * c) * (a * b * K) := by ring
    exact Nat.eq_of_mul_eq_mul_left h4c_pos this
  have hlt : n < 4 * M := by
    have : n * c < (4 * M) * c := by
      have : (4 * M) * c = 4 * c * M := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hdvd : (4 * M - n) ∣ a + b := by
    refine ⟨c, ?_⟩
    have : (4 * M - n) * c + n * c = (4 * M) * c := by
      calc (4 * M - n) * c + n * c = ((4 * M - n) + n) * c := by ring
        _ = (4 * M) * c := by rw [Nat.sub_add_cancel (by omega)]
    linarith
  exact hasPosSol_of_ab_dvd_nM_and_four_mul_sub_dvd hn ha hb hM_pos hab_dvd hlt hdvd

/-- Universal Symmetric `4 * a * b ∣ n * (n + r) ∧ r ∣ a + b` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_four_ab_dvd_n_mul_add_and_dvd_sum
    {n a b r : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (_hr : 1 ≤ r)
    (hab_dvd : 4 * a * b ∣ n * (n + r)) (hr_dvd : r ∣ a + b) :
    HasPosSol n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk_pos : 1 ≤ k := by omega
    rw [hasPosSol_iff_poly (2 * k) hn]
    refine ⟨k, 2 * k, 2 * k, hk_pos, by omega, by omega, by ring⟩
  · rcases hab_dvd with ⟨K, hK_eq⟩
    have hcop_2 : Nat.Coprime 2 (2 * k + 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop_4 : Nat.Coprime 4 (2 * k + 1) := by
      simpa using hcop_2.pow_left 2
    have h4_dvd : 4 ∣ 2 * k + 1 + r :=
      hcop_4.dvd_of_dvd_mul_left ⟨a * b * K, by linear_combination hK_eq⟩
    rcases h4_dvd with ⟨M, hM_eq⟩
    have hM_pos : 1 ≤ M := by rcases M with _ | M <;> omega
    have hab_dvd_nM : a * b ∣ (2 * k + 1) * M := by
      refine ⟨K, ?_⟩
      have : 4 * ((2 * k + 1) * M) = 4 * (a * b * K) := by
        calc 4 * ((2 * k + 1) * M) = (2 * k + 1) * (4 * M) := by ring
          _ = (2 * k + 1) * (2 * k + 1 + r) := by rw [← hM_eq]
          _ = 4 * a * b * K := hK_eq
          _ = 4 * (a * b * K) := by ring
      omega
    have hlt : 2 * k + 1 < 4 * M := by omega
    have hr_sub : 4 * M - (2 * k + 1) = r := by omega
    rw [← hr_sub] at hr_dvd
    exact hasPosSol_of_ab_dvd_nM_and_four_mul_sub_dvd hn ha hb hM_pos hab_dvd_nM hlt hr_dvd

/-- Universal Single-Divisibility `4 * a * (r * c - a) ∣ n * (n + r)` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_four_mul_sub_dvd_n_mul_add
    {n a c r : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (_hc : 1 ≤ c) (hr : 1 ≤ r)
    (hdvd : 4 * a * (r * c - a) ∣ n * (n + r)) :
    HasPosSol n := by
  rcases hdvd with ⟨K, hK_eq⟩
  have hnr_pos : 1 ≤ n * (n + r) := Nat.mul_pos hn (by omega)
  set b := r * c - a
  have hb_pos : 1 ≤ b := by
    have : b ≠ 0 := by
      intro hb0
      have : 4 * a * b * K = 0 := by rw [hb0]; ring
      omega
    omega
  have hsum : a + b = r * c := by omega
  exact hasPosSol_of_four_ab_dvd_n_mul_add_and_dvd_sum hn ha hb_pos hr ⟨K, hK_eq⟩ ⟨c, hsum⟩

/-- Pure Subtraction-Free Divisor-Product Sister III Equivalence:
`4 * a * b ∣ r + u ∧ r ∣ p * a + b` for any odd prime `p`. -/
theorem hasPosSol_iff_four_ab_dvd_add_u_and_dvd_pa_add_b_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a b r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * b ∣ r + u ∧ r ∣ p * a + b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a₀, b₀, c₀, d₀, ha₀, hb₀, hc₀, hd₀, heq | heq⟩
    · have hlt : 1 < 4 * b₀ * c₀ * d₀ := by
        have h1 : 1 ≤ b₀ * c₀ * d₀ := Nat.mul_pos (Nat.mul_pos hb₀ hc₀) hd₀
        have h2 : 4 * (b₀ * c₀ * d₀) = 4 * b₀ * c₀ * d₀ := by ring
        omega
      set r := 4 * b₀ * c₀ * d₀ - 1
      have hmul_eq : 4 * c₀ * b₀ * d₀ = 4 * b₀ * c₀ * d₀ := by ring
      refine ⟨1, c₀, b₀, r, le_rfl, hc₀, hb₀, by omega, one_dvd p,
        ⟨d₀, by omega⟩, ⟨a₀, ?_⟩⟩
      have : (4 * b₀ * c₀ * d₀ - 1) * a₀ + a₀ = (4 * b₀ * c₀ * d₀) * a₀ := by
        calc (4 * b₀ * c₀ * d₀ - 1) * a₀ + a₀
            = ((4 * b₀ * c₀ * d₀ - 1) + 1) * a₀ := by ring
          _ = (4 * b₀ * c₀ * d₀) * a₀ := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    · have hlt : p < 4 * b₀ * c₀ * d₀ := by
        have : p * a₀ < (4 * b₀ * c₀ * d₀) * a₀ := by
          have h1 : (4 * b₀ * c₀ * d₀) * a₀ = 4 * a₀ * b₀ * c₀ * d₀ := by ring
          have h2 : p * (a₀ + b₀) = p * a₀ + p * b₀ := by ring
          have h3 : 1 ≤ p * b₀ := Nat.mul_pos hp_pos hb₀
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * b₀ * c₀ * d₀ - p
      refine ⟨p, b₀, c₀, r, hp_pos, hb₀, hc₀, by omega, dvd_rfl,
        ⟨d₀, by omega⟩, ⟨a₀, ?_⟩⟩
      have h1 : (4 * b₀ * c₀ * d₀ - p) * a₀ + p * a₀ = (4 * b₀ * c₀ * d₀) * a₀ := by
        calc (4 * b₀ * c₀ * d₀ - p) * a₀ + p * a₀
            = ((4 * b₀ * c₀ * d₀ - p) + p) * a₀ := by ring
          _ = (4 * b₀ * c₀ * d₀) * a₀ := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : p * (a₀ + b₀) = p * a₀ + p * b₀ := by ring
      linarith
  · rintro ⟨u, a, b, r, _hu, ha, hb, _hr, hu_dvd, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩
    have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
    have hc_pos : 1 ≤ c := by rcases d with _ | d <;> rcases c with _ | c <;> omega
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hd_eq
      refine ⟨c, b, a, d, hc_pos, hb, ha, hd_pos, Or.inl ?_⟩
      calc 4 * c * b * a * d = (4 * a * b * d) * c := by ring
        _ = (r + 1) * c := by rw [← hd_eq]
        _ = r * c + c := by ring
        _ = (p * a + b) + c := by rw [← hc_eq]
        _ = c + b + p * a := by ring
    · rw [hu_eq] at hd_eq
      refine ⟨c, a, b, d, hc_pos, ha, hb, hd_pos, Or.inr ?_⟩
      calc 4 * c * a * b * d = (4 * a * b * d) * c := by ring
        _ = (r + p) * c := by rw [← hd_eq]
        _ = r * c + p * c := by ring
        _ = (p * a + b) + p * c := by rw [← hc_eq]
        _ = p * (c + a) + b := by ring

/-- Auxiliary-Free Subtraction-Free Divisor-Product Sister III Equivalence:
`(4 * a * b ∣ r + p ∨ 4 * a * b ∣ r + 1) ∧ r ∣ p * a + b` for any odd prime `p`. -/
theorem hasPosSol_iff_four_ab_dvd_add_p_or_one_and_dvd_pa_add_b_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      (4 * a * b ∣ r + p ∨ 4 * a * b ∣ r + 1) ∧ r ∣ p * a + b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_ab_dvd_add_u_and_dvd_pa_add_b_prime hp hp2]
  constructor
  · rintro ⟨u, a, b, r, _hu, ha, hb, hr, hu_dvd, hdvd1, hdvd2⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hdvd1
      exact ⟨a, b, r, ha, hb, hr, Or.inr hdvd1, hdvd2⟩
    · rw [hu_eq] at hdvd1
      exact ⟨a, b, r, ha, hb, hr, Or.inl hdvd1, hdvd2⟩
  · rintro ⟨a, b, r, ha, hb, hr, hdvd1 | hdvd1, hdvd2⟩
    · exact ⟨p, a, b, r, hp_pos, ha, hb, hr, dvd_rfl, hdvd1, hdvd2⟩
    · exact ⟨1, a, b, r, le_rfl, ha, hb, hr, one_dvd p, hdvd1, hdvd2⟩

/-- Pure Single-Divisibility Sister III Equivalence:
`4 * a * (r * c - p * a) ∣ r + u` for any odd prime `p`. -/
theorem hasPosSol_iff_four_mul_sub_pa_dvd_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * (r * c - p * a) ∣ r + u := by
  rw [hasPosSol_iff_four_ab_dvd_add_u_and_dvd_pa_add_b_prime hp hp2]
  constructor
  · rintro ⟨u, a, b, r, hu, ha, _hb, hr, hu_dvd, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hb_sub : r * c - p * a = b := by omega
    refine ⟨u, a, c, r, hu, ha, hc_pos, hr, hu_dvd, ?_⟩
    rw [hb_sub]
    exact ⟨d, hd_eq⟩
  · rintro ⟨u, a, c, r, hu, ha, _hc, hr, hu_dvd, ⟨d, hd_eq⟩⟩
    set b := r * c - p * a
    have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * d = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : p * a + b = r * c := by omega
    exact ⟨u, a, b, r, hu, ha, hb_pos, hr, hu_dvd, ⟨d, hd_eq⟩, ⟨c, hsum⟩⟩

/-- Auxiliary-Free Pure Single-Divisibility Sister III Equivalence:
`4 * a * (r * c - p * a) ∣ r + p ∨ 4 * a * (r * c - p * a) ∣ r + 1` for any odd prime `p`. -/
theorem hasPosSol_iff_four_mul_sub_pa_dvd_add_p_or_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      (4 * a * (r * c - p * a) ∣ r + p ∨ 4 * a * (r * c - p * a) ∣ r + 1) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_sub_pa_dvd_add_u_prime hp hp2]
  constructor
  · rintro ⟨u, a, c, r, _hu, ha, hc, hr, hu_dvd, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hdvd
      exact ⟨a, c, r, ha, hc, hr, Or.inr hdvd⟩
    · rw [hu_eq] at hdvd
      exact ⟨a, c, r, ha, hc, hr, Or.inl hdvd⟩
  · rintro ⟨a, c, r, ha, hc, hr, hdvd | hdvd⟩
    · exact ⟨p, a, c, r, hp_pos, ha, hc, hr, dvd_rfl, hdvd⟩
    · exact ⟨1, a, c, r, le_rfl, ha, hc, hr, one_dvd p, hdvd⟩

/-- Pure Subtraction-Free Divisor-Product Sister I Equivalence:
`4 * a * b ∣ p + r ∧ r ∣ u * a + b` for any odd prime `p`. -/
theorem hasPosSol_iff_four_ab_dvd_add_and_dvd_ua_add_b_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a b r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * b ∣ p + r ∧ r ∣ u * a + b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, heq | heq⟩
    · have hlt : p < 4 * a * b * d := by
        have : p * c < (4 * a * b * d) * c := by
          have : (4 * a * b * d) * c = 4 * a * b * c * d := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * a * b * d - p
      refine ⟨1, a, b, r, le_rfl, ha, hb, by omega, one_dvd p,
        ⟨d, by omega⟩, ⟨c, ?_⟩⟩
      have : (4 * a * b * d - p) * c + p * c = (4 * a * b * d) * c := by
        calc (4 * a * b * d - p) * c + p * c = ((4 * a * b * d - p) + p) * c := by ring
          _ = (4 * a * b * d) * c := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    · have hlt : p < 4 * a * c * d := by
        have : p * b < (4 * a * c * d) * b := by
          have h1 : (4 * a * c * d) * b = 4 * a * b * c * d := by ring
          have h2 : p * (a + b) = p * a + p * b := by ring
          have h3 : 1 ≤ p * a := Nat.mul_pos hp_pos ha
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * a * c * d - p
      refine ⟨p, a, c, r, hp_pos, ha, hc, by omega, dvd_rfl,
        ⟨d, by omega⟩, ⟨b, ?_⟩⟩
      have h1 : (4 * a * c * d - p) * b + p * b = (4 * a * c * d) * b := by
        calc (4 * a * c * d - p) * b + p * b = ((4 * a * c * d - p) + p) * b := by ring
          _ = (4 * a * c * d) * b := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : p * (a + b) = p * a + p * b := by ring
      linarith
  · rintro ⟨u, a, b, r, _hu, ha, hb, _hr, hu_dvd, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩
    have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hc_eq
      refine ⟨a, b, c, d, ha, hb, hc_pos, hd_pos, Or.inl ?_⟩
      calc 4 * a * b * c * d = (4 * a * b * d) * c := by ring
        _ = (p + r) * c := by rw [← hd_eq]
        _ = r * c + p * c := by ring
        _ = (1 * a + b) + p * c := by rw [← hc_eq]
        _ = a + b + p * c := by ring
    · rw [hu_eq] at hc_eq
      refine ⟨a, c, b, d, ha, hc_pos, hb, hd_pos, Or.inr ?_⟩
      calc 4 * a * c * b * d = (4 * a * b * d) * c := by ring
        _ = (p + r) * c := by rw [← hd_eq]
        _ = r * c + p * c := by ring
        _ = (p * a + b) + p * c := by rw [← hc_eq]
        _ = p * (a + c) + b := by ring

/-- Auxiliary-Free Subtraction-Free Divisor-Product Sister I Equivalence:
`4 * a * b ∣ p + r ∧ (r ∣ a + b ∨ r ∣ p * a + b)` for any odd prime `p`. -/
theorem hasPosSol_iff_four_ab_dvd_add_and_dvd_sum_or_pa_add_b_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      4 * a * b ∣ p + r ∧ (r ∣ a + b ∨ r ∣ p * a + b) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_ab_dvd_add_and_dvd_ua_add_b_prime hp hp2]
  constructor
  · rintro ⟨u, a, b, r, _hu, ha, hb, hr, hu_dvd, hdvd1, hdvd2⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq, one_mul] at hdvd2
      exact ⟨a, b, r, ha, hb, hr, hdvd1, Or.inl hdvd2⟩
    · rw [hu_eq] at hdvd2
      exact ⟨a, b, r, ha, hb, hr, hdvd1, Or.inr hdvd2⟩
  · rintro ⟨a, b, r, ha, hb, hr, hdvd1, hdvd2 | hdvd2⟩
    · refine ⟨1, a, b, r, le_rfl, ha, hb, hr, one_dvd p, hdvd1, ?_⟩
      rwa [one_mul]
    · exact ⟨p, a, b, r, hp_pos, ha, hb, hr, dvd_rfl, hdvd1, hdvd2⟩

/-- Pure Single-Divisibility Sister I Equivalence:
`4 * a * (r * c - u * a) ∣ p + r` for any odd prime `p`. -/
theorem hasPosSol_iff_four_mul_sub_ua_dvd_add_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * (r * c - u * a) ∣ p + r := by
  rw [hasPosSol_iff_four_ab_dvd_add_and_dvd_ua_add_b_prime hp hp2]
  constructor
  · rintro ⟨u, a, b, r, hu, ha, _hb, hr, hu_dvd, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hb_sub : r * c - u * a = b := by omega
    refine ⟨u, a, c, r, hu, ha, hc_pos, hr, hu_dvd, ?_⟩
    rw [hb_sub]
    exact ⟨d, hd_eq⟩
  · rintro ⟨u, a, c, r, hu, ha, _hc, hr, hu_dvd, ⟨d, hd_eq⟩⟩
    set b := r * c - u * a
    have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * d = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : u * a + b = r * c := by omega
    exact ⟨u, a, b, r, hu, ha, hb_pos, hr, hu_dvd, ⟨d, hd_eq⟩, ⟨c, hsum⟩⟩

/-- Auxiliary-Free Pure Single-Divisibility Sister I Equivalence:
`4 * a * (r * c - a) ∣ p + r ∨ 4 * a * (r * c - p * a) ∣ p + r` for any odd prime `p`. -/
theorem hasPosSol_iff_four_mul_sub_a_or_pa_dvd_add_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      (4 * a * (r * c - a) ∣ p + r ∨ 4 * a * (r * c - p * a) ∣ p + r) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_mul_sub_ua_dvd_add_prime hp hp2]
  constructor
  · rintro ⟨u, a, c, r, _hu, ha, hc, hr, hu_dvd, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq, one_mul] at hdvd
      exact ⟨a, c, r, ha, hc, hr, Or.inl hdvd⟩
    · rw [hu_eq] at hdvd
      exact ⟨a, c, r, ha, hc, hr, Or.inr hdvd⟩
  · rintro ⟨a, c, r, ha, hc, hr, hdvd | hdvd⟩
    · refine ⟨1, a, c, r, le_rfl, ha, hc, hr, one_dvd p, ?_⟩
      rwa [one_mul]
    · exact ⟨p, a, c, r, hp_pos, ha, hc, hr, dvd_rfl, hdvd⟩

/-- Universal Single-Divisibility `4 * a * (r * c - n * a) ∣ r + n ∨ 4 * a * (r * c - n * a) ∣ r + 1`
Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_four_mul_sub_na_dvd_add_n_or_one
    {n a c r : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hc : 1 ≤ c) (hr : 1 ≤ r)
    (hdvd : 4 * a * (r * c - n * a) ∣ r + n ∨ 4 * a * (r * c - n * a) ∣ r + 1) :
    HasPosSol n := by
  rcases hdvd with ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩
  · refine hasPosSol_of_four_mul_sub_dvd_n_mul_add hn (Nat.mul_pos hn ha) hc hr ⟨d, ?_⟩
    calc n * (n + r) = n * (r + n) := by ring
      _ = n * (4 * a * (r * c - n * a) * d) := by rw [hd_eq]
      _ = 4 * (n * a) * (r * c - n * a) * d := by ring
  · set b := r * c - n * a
    have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * d = 0 := by rw [hb0]; ring
        omega
      omega
    have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
    have hsum : n * a + b = r * c := by omega
    refine @hasPosSol_of_dvd_nm_rosati n b c a (b * d) hn hc ha (Nat.mul_pos hb_pos hd_pos)
      ⟨n * d, by ring⟩ ?_
    calc 4 * c * a * (b * d) = (4 * a * b * d) * c := by ring
      _ = (r + 1) * c := by rw [← hd_eq]
      _ = r * c + c := by ring
      _ = (n * a + b) + c := by rw [← hsum]
      _ = b + c + n * a := by ring

/-- Even-Product Subtraction-Free Divisor-Product Sister III Equivalence:
`2 ∣ a * b ∧ 4 * a * b ∣ r + u ∧ r ∣ p * a + b` for any odd prime `p`. -/
theorem hasPosSol_iff_even_prod_four_ab_dvd_add_u_and_dvd_pa_add_b_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a b r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      u ∣ p ∧ 2 ∣ a * b ∧ 4 * a * b ∣ r + u ∧ r ∣ p * a + b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_even_prod_rosati_prime hp hp2]
  constructor
  · rintro ⟨a₀, b₀, c₀, d₀, ha₀, hb₀, hc₀, hd₀, ⟨q, hq_eq⟩, heq | heq⟩
    · have hlt : 1 < 4 * b₀ * c₀ * d₀ := by
        have h1 : 1 ≤ b₀ * c₀ * d₀ := Nat.mul_pos (Nat.mul_pos hb₀ hc₀) hd₀
        have h2 : 4 * (b₀ * c₀ * d₀) = 4 * b₀ * c₀ * d₀ := by ring
        omega
      set r := 4 * b₀ * c₀ * d₀ - 1
      have hmul_eq : 4 * c₀ * b₀ * d₀ = 4 * b₀ * c₀ * d₀ := by ring
      refine ⟨1, c₀, b₀, r, le_rfl, hc₀, hb₀, by omega, one_dvd p,
        ⟨q, by linear_combination hq_eq⟩, ⟨d₀, by omega⟩, ⟨a₀, ?_⟩⟩
      have : (4 * b₀ * c₀ * d₀ - 1) * a₀ + a₀ = (4 * b₀ * c₀ * d₀) * a₀ := by
        calc (4 * b₀ * c₀ * d₀ - 1) * a₀ + a₀
            = ((4 * b₀ * c₀ * d₀ - 1) + 1) * a₀ := by ring
          _ = (4 * b₀ * c₀ * d₀) * a₀ := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    · have hlt : p < 4 * b₀ * c₀ * d₀ := by
        have : p * a₀ < (4 * b₀ * c₀ * d₀) * a₀ := by
          have h1 : (4 * b₀ * c₀ * d₀) * a₀ = 4 * a₀ * b₀ * c₀ * d₀ := by ring
          have h2 : p * (a₀ + b₀) = p * a₀ + p * b₀ := by ring
          have h3 : 1 ≤ p * b₀ := Nat.mul_pos hp_pos hb₀
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * b₀ * c₀ * d₀ - p
      refine ⟨p, b₀, c₀, r, hp_pos, hb₀, hc₀, by omega, dvd_rfl,
        ⟨q, hq_eq⟩, ⟨d₀, by omega⟩, ⟨a₀, ?_⟩⟩
      have h1 : (4 * b₀ * c₀ * d₀ - p) * a₀ + p * a₀ = (4 * b₀ * c₀ * d₀) * a₀ := by
        calc (4 * b₀ * c₀ * d₀ - p) * a₀ + p * a₀
            = ((4 * b₀ * c₀ * d₀ - p) + p) * a₀ := by ring
          _ = (4 * b₀ * c₀ * d₀) * a₀ := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : p * (a₀ + b₀) = p * a₀ + p * b₀ := by ring
      linarith
  · rintro ⟨u, a, b, r, _hu, ha, hb, _hr, hu_dvd, ⟨q, hq_eq⟩, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩
    have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
    have hc_pos : 1 ≤ c := by rcases d with _ | d <;> rcases c with _ | c <;> omega
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hd_eq
      refine ⟨c, b, a, d, hc_pos, hb, ha, hd_pos, ⟨q, by linear_combination hq_eq⟩, Or.inl ?_⟩
      calc 4 * c * b * a * d = (4 * a * b * d) * c := by ring
        _ = (r + 1) * c := by rw [← hd_eq]
        _ = r * c + c := by ring
        _ = (p * a + b) + c := by rw [← hc_eq]
        _ = c + b + p * a := by ring
    · rw [hu_eq] at hd_eq
      refine ⟨c, a, b, d, hc_pos, ha, hb, hd_pos, ⟨q, hq_eq⟩, Or.inr ?_⟩
      calc 4 * c * a * b * d = (4 * a * b * d) * c := by ring
        _ = (r + p) * c := by rw [← hd_eq]
        _ = r * c + p * c := by ring
        _ = (p * a + b) + p * c := by rw [← hc_eq]
        _ = p * (c + a) + b := by ring

/-- Even-Product Single-Divisibility Sister III Equivalence:
`2 ∣ a * (r * c - p * a) ∧ 4 * a * (r * c - p * a) ∣ r + u` for any odd prime `p`. -/
theorem hasPosSol_iff_even_prod_four_mul_sub_pa_dvd_add_u_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a c r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      u ∣ p ∧ 2 ∣ a * (r * c - p * a) ∧ 4 * a * (r * c - p * a) ∣ r + u := by
  rw [hasPosSol_iff_even_prod_four_ab_dvd_add_u_and_dvd_pa_add_b_prime hp hp2]
  constructor
  · rintro ⟨u, a, b, r, hu, ha, _hb, hr, hu_dvd, heven, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hb_sub : r * c - p * a = b := by omega
    refine ⟨u, a, c, r, hu, ha, hc_pos, hr, hu_dvd, ?_, ?_⟩
    · rwa [hb_sub]
    · rw [hb_sub]
      exact ⟨d, hd_eq⟩
  · rintro ⟨u, a, c, r, hu, ha, _hc, hr, hu_dvd, heven, ⟨d, hd_eq⟩⟩
    set b := r * c - p * a
    have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * d = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : p * a + b = r * c := by omega
    exact ⟨u, a, b, r, hu, ha, hb_pos, hr, hu_dvd, heven, ⟨d, hd_eq⟩, ⟨c, hsum⟩⟩

/-- Auxiliary-Free Even-Product Single-Divisibility Sister III Equivalence:
`2 ∣ a * (r * c - p * a) ∧ (4 * a * (r * c - p * a) ∣ r + p ∨ 4 * a * (r * c - p * a) ∣ r + 1)`
for any odd prime `p`. -/
theorem hasPosSol_iff_even_prod_four_mul_sub_pa_dvd_add_p_or_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      2 ∣ a * (r * c - p * a) ∧
      (4 * a * (r * c - p * a) ∣ r + p ∨ 4 * a * (r * c - p * a) ∣ r + 1) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_even_prod_four_mul_sub_pa_dvd_add_u_prime hp hp2]
  constructor
  · rintro ⟨u, a, c, r, _hu, ha, hc, hr, hu_dvd, heven, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hdvd
      exact ⟨a, c, r, ha, hc, hr, heven, Or.inr hdvd⟩
    · rw [hu_eq] at hdvd
      exact ⟨a, c, r, ha, hc, hr, heven, Or.inl hdvd⟩
  · rintro ⟨a, c, r, ha, hc, hr, heven, hdvd | hdvd⟩
    · exact ⟨p, a, c, r, hp_pos, ha, hc, hr, dvd_rfl, heven, hdvd⟩
    · exact ⟨1, a, c, r, le_rfl, ha, hc, hr, one_dvd p, heven, hdvd⟩

/-- Universal Aigner Sum-Product Theorem for all `n ≥ 1`:
If `4 * a * b ∣ n + r ∨ 4 * a * b ∣ n * r + 1` and `r ∣ a + b`, then `HasPosSol n`. -/
theorem hasPosSol_of_four_ab_dvd_add_or_mul_add_one_and_dvd_sum
    {n a b r : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (_hr : 1 ≤ r)
    (hab_dvd : 4 * a * b ∣ n + r ∨ 4 * a * b ∣ n * r + 1) (hr_dvd : r ∣ a + b) :
    HasPosSol n := by
  rcases hr_dvd with ⟨c, hc_eq⟩
  have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
  rcases hab_dvd with ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩
  · have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
    refine @hasPosSol_of_dvd_nm_rosati n a b c (a * d) hn hb hc_pos (Nat.mul_pos ha hd_pos)
      ⟨n * d, by ring⟩ ?_
    calc 4 * b * c * (a * d) = (4 * a * b * d) * c := by ring
      _ = (n + r) * c := by rw [← hd_eq]
      _ = r * c + n * c := by ring
      _ = (a + b) + n * c := by rw [← hc_eq]
      _ = a + b + n * c := by ring
  · have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
    refine @hasPosSol_of_dvd_nm_rosati n (n * a) c b (a * d) hn hc_pos hb (Nat.mul_pos ha hd_pos)
      ⟨d, by ring⟩ ?_
    calc 4 * c * b * (a * d) = (4 * a * b * d) * c := by ring
      _ = (n * r + 1) * c := by rw [← hd_eq]
      _ = n * (r * c) + c := by ring
      _ = n * (a + b) + c := by rw [← hc_eq]
      _ = n * a + c + n * b := by ring

/-- Universal Aigner Single-Divisibility Theorem for all `n ≥ 1`:
If `4 * a * (r * c - a) ∣ n + r ∨ 4 * a * (r * c - a) ∣ n * r + 1`, then `HasPosSol n`. -/
theorem hasPosSol_of_four_mul_sub_dvd_add_or_mul_add_one
    {n a c r : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (_hc : 1 ≤ c) (hr : 1 ≤ r)
    (hdvd : 4 * a * (r * c - a) ∣ n + r ∨ 4 * a * (r * c - a) ∣ n * r + 1) :
    HasPosSol n := by
  set b := r * c - a
  rcases hdvd with ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩
  · have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * d = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : a + b = r * c := by omega
    exact hasPosSol_of_four_ab_dvd_add_or_mul_add_one_and_dvd_sum hn ha hb_pos hr
      (Or.inl ⟨d, hd_eq⟩) ⟨c, hsum⟩
  · have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * d = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : a + b = r * c := by omega
    exact hasPosSol_of_four_ab_dvd_add_or_mul_add_one_and_dvd_sum hn ha hb_pos hr
      (Or.inr ⟨d, hd_eq⟩) ⟨c, hsum⟩

/-- Complete Aigner Sum-Product Equivalence with Even-Product Parity for any odd prime `p`:
`HasPosSol p` holds iff there exist `a, b, r ≥ 1` with `(4 * a * b ∣ p + r ∨ 4 * a * b ∣ p * r + 1)`,
`r ∣ a + b`, and `2 * r ∣ b * (a + b)`. -/
theorem hasPosSol_iff_even_prod_four_ab_dvd_add_or_mul_add_one_and_dvd_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      (4 * a * b ∣ p + r ∨ 4 * a * b ∣ p * r + 1) ∧ r ∣ a + b ∧ 2 * r ∣ b * (a + b) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, c, d, ha, hb, hc, hd, ⟨q, hq_eq⟩, heq | heq⟩
    · have hlt : p < 4 * a * b * d := by
        have : p * c < (4 * a * b * d) * c := by
          have : (4 * a * b * d) * c = 4 * a * b * c * d := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right this
      set r := 4 * a * b * d - p
      have hc_sum : a + b = r * c := by
        have : (4 * a * b * d - p) * c + p * c = (4 * a * b * d) * c := by
          calc (4 * a * b * d - p) * c + p * c = ((4 * a * b * d - p) + p) * c := by ring
            _ = (4 * a * b * d) * c := by rw [Nat.sub_add_cancel (by omega)]
        linarith
      refine ⟨a, b, r, ha, hb, by omega, Or.inl ⟨d, by omega⟩, ⟨c, hc_sum⟩, ⟨q, ?_⟩⟩
      calc b * (a + b) = b * (r * c) := by rw [hc_sum]
        _ = r * (b * c) := by ring
        _ = r * (2 * q) := by rw [hq_eq]
        _ = 2 * r * q := by ring
    · have hlt_abd : 1 < 4 * a * b * d := by
        have h1 : 1 ≤ a * b * d := Nat.mul_pos (Nat.mul_pos ha hb) hd
        have h2 : 4 * (a * b * d) = 4 * a * b * d := by ring
        omega
      have hsub_c : (4 * a * b * d - 1) * c = p * (a + b) := by
        have : (4 * a * b * d - 1) * c + c = (4 * a * b * d) * c := by
          calc (4 * a * b * d - 1) * c + c = ((4 * a * b * d - 1) + 1) * c := by ring
            _ = (4 * a * b * d) * c := by rw [Nat.sub_add_cancel (by omega)]
        linarith
      have hdvd_pab : (4 * a * b * d - 1) ∣ p * (a + b) := ⟨c, hsub_c.symm⟩
      have hlt_sum : a + b < 4 * a * b * d - 1 := by
        have h1 := add_add_lt_four_mul ha hb le_rfl hd
        have h2 : 4 * a * b * 1 * d = 4 * a * b * d := by ring
        omega
      have hp_dvd : p ∣ 4 * a * b * d - 1 := by
        by_contra hnot
        have hcop : Nat.Coprime (4 * a * b * d - 1) p :=
          (hp.coprime_iff_not_dvd.mpr hnot).symm
        have hdvd_ab : (4 * a * b * d - 1) ∣ a + b :=
          hcop.dvd_of_dvd_mul_left hdvd_pab
        have hle : 4 * a * b * d - 1 ≤ a + b :=
          Nat.le_of_dvd (by omega) hdvd_ab
        omega
      rcases hp_dvd with ⟨r, hr_eq⟩
      have hr_pos : 1 ≤ r := by rcases r with _ | r <;> omega
      have hp_mul_r : p * (r * c) = p * (a + b) := by
        calc p * (r * c) = (p * r) * c := by ring
          _ = (4 * a * b * d - 1) * c := by rw [← hr_eq]
          _ = p * (a + b) := hsub_c
      have hrc_eq : a + b = r * c := (Nat.eq_of_mul_eq_mul_left hp_pos hp_mul_r).symm
      refine ⟨a, b, r, ha, hb, hr_pos, Or.inr ⟨d, by omega⟩, ⟨c, hrc_eq⟩, ⟨q, ?_⟩⟩
      calc b * (a + b) = b * (r * c) := by rw [hrc_eq]
        _ = r * (b * c) := by ring
        _ = r * (2 * q) := by rw [hq_eq]
        _ = 2 * r * q := by ring
  · rintro ⟨a, b, r, ha, hb, hr, hab_dvd, hr_dvd, _h2r_dvd⟩
    exact hasPosSol_of_four_ab_dvd_add_or_mul_add_one_and_dvd_sum hp_pos ha hb hr hab_dvd hr_dvd

/-- Complete Aigner Sum-Product Equivalence for any odd prime `p`:
`HasPosSol p` holds iff there exist `a, b, r ≥ 1` with `(4 * a * b ∣ p + r ∨ 4 * a * b ∣ p * r + 1)`
and `r ∣ a + b`. -/
theorem hasPosSol_iff_four_ab_dvd_add_or_mul_add_one_and_dvd_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      (4 * a * b ∣ p + r ∨ 4 * a * b ∣ p * r + 1) ∧ r ∣ a + b := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_four_ab_dvd_add_or_mul_add_one_and_dvd_sum_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, r, ha, hb, hr, hab_dvd, hr_dvd, _⟩
    exact ⟨a, b, r, ha, hb, hr, hab_dvd, hr_dvd⟩
  · rintro ⟨a, b, r, ha, hb, hr, hab_dvd, hr_dvd⟩
    exact hasPosSol_of_four_ab_dvd_add_or_mul_add_one_and_dvd_sum hp_pos ha hb hr hab_dvd hr_dvd

/-- Complete Aigner Single-Divisibility Equivalence for any odd prime `p`:
`4 * a * (r * c - a) ∣ p + r ∨ 4 * a * (r * c - a) ∣ p * r + 1`!
Notice that the divisor `4 * a * (r * c - a)` on the left is completely independent of `p`! -/
theorem hasPosSol_iff_four_mul_sub_dvd_add_or_mul_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      (4 * a * (r * c - a) ∣ p + r ∨ 4 * a * (r * c - a) ∣ p * r + 1) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_four_ab_dvd_add_or_mul_add_one_and_dvd_sum_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, r, ha, _hb, hr, hab_dvd, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hb_sub : r * c - a = b := by omega
    refine ⟨a, c, r, ha, hc_pos, hr, ?_⟩
    rwa [hb_sub]
  · rintro ⟨a, c, r, ha, hc, hr, hdvd⟩
    exact hasPosSol_of_four_mul_sub_dvd_add_or_mul_add_one hp_pos ha hc hr hdvd

/-- Complete Even-Product Aigner Single-Divisibility Equivalence for any odd prime `p`:
`2 ∣ (r * c - a) * c ∧ (4 * a * (r * c - a) ∣ p + r ∨ 4 * a * (r * c - a) ∣ p * r + 1)`. -/
theorem hasPosSol_iff_even_prod_four_mul_sub_dvd_add_or_mul_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      2 ∣ (r * c - a) * c ∧
      (4 * a * (r * c - a) ∣ p + r ∨ 4 * a * (r * c - a) ∣ p * r + 1) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_four_ab_dvd_add_or_mul_add_one_and_dvd_sum_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, r, ha, _hb, hr, hab_dvd, ⟨c, hc_eq⟩, ⟨q, hq_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hb_sub : r * c - a = b := by omega
    have heven : 2 ∣ b * c := by
      refine ⟨q, ?_⟩
      have : r * (b * c) = r * (2 * q) := by
        calc r * (b * c) = b * (r * c) := by ring
          _ = b * (a + b) := by rw [← hc_eq]
          _ = 2 * r * q := hq_eq
          _ = r * (2 * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left hr this
    refine ⟨a, c, r, ha, hc_pos, hr, ?_, ?_⟩
    · rwa [hb_sub]
    · rwa [hb_sub]
  · rintro ⟨a, c, r, ha, hc, hr, _heven, hdvd⟩
    exact hasPosSol_of_four_mul_sub_dvd_add_or_mul_add_one hp_pos ha hc hr hdvd

/-- Universal Factorization Sum-Product Theorem for all `n ≥ 1`:
For any factorization `u * v = n`, if `4 * a * b ∣ u * r + v` and `r ∣ a + b`, then `HasPosSol n`
via the explicit denominators `x = u * a * b * d`, `y = v * b * c * d`, `z = v * a * c * d`! -/
theorem hasPosSol_of_mul_eq_n_and_four_ab_dvd_ur_add_v_and_dvd_sum
    {n u v a b r : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (_hr : 1 ≤ r)
    (huv : u * v = n) (hab_dvd : 4 * a * b ∣ u * r + v) (hr_dvd : r ∣ a + b) :
    HasPosSol n := by
  rcases hab_dvd with ⟨d, hd_eq⟩
  rcases hr_dvd with ⟨c, hc_eq⟩
  have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
  have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨u * a * b * d, v * b * c * d, v * a * c * d,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu ha) hb) hd_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hv hb) hc_pos) hd_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hv ha) hc_pos) hd_pos, ?_⟩
  calc 4 * (u * a * b * d) * (v * b * c * d) * (v * a * c * d)
      = (u * v) * v * a * b * c * c * d * d * (4 * a * b * d) := by ring
    _ = n * v * a * b * c * c * d * d * (u * r + v) := by rw [huv, ← hd_eq]
    _ = n * v * a * b * c * d * d * (u * (r * c) + v * c) := by ring
    _ = n * v * a * b * c * d * d * (u * (a + b) + v * c) := by rw [← hc_eq]
    _ = n * ((u * a * b * d) * (v * b * c * d) +
             (u * a * b * d) * (v * a * c * d) +
             (v * b * c * d) * (v * a * c * d)) := by ring

/-- Universal Factorization Single-Divisibility Theorem for all `n ≥ 1`:
For any factorization `u * v = n`, if `4 * a * (r * c - a) ∣ u * r + v`, then `HasPosSol n`. -/
theorem hasPosSol_of_mul_eq_n_and_four_mul_sub_dvd_ur_add_v
    {n u v a c r : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : 1 ≤ a) (_hc : 1 ≤ c) (hr : 1 ≤ r)
    (huv : u * v = n) (hdvd : 4 * a * (r * c - a) ∣ u * r + v) :
    HasPosSol n := by
  rcases hdvd with ⟨d, hd_eq⟩
  set b := r * c - a
  have hb_pos : 1 ≤ b := by
    have : b ≠ 0 := by
      intro hb0
      have : 4 * a * b * d = 0 := by rw [hb0]; ring
      omega
    omega
  have hsum : a + b = r * c := by omega
  exact hasPosSol_of_mul_eq_n_and_four_ab_dvd_ur_add_v_and_dvd_sum
    hn hu hv ha hb_pos hr huv ⟨d, hd_eq⟩ ⟨c, hsum⟩

/-- Complete Unbranched Factorization Sum-Product Equivalence for any odd prime `p`:
`HasPosSol p` holds iff there exist `u, v, a, b, r ≥ 1` with `u * v = p`,
`4 * a * b ∣ u * r + v`, and `r ∣ a + b`. -/
theorem hasPosSol_iff_mul_eq_p_and_four_ab_dvd_ur_add_v_and_dvd_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b r : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      u * v = p ∧ 4 * a * b ∣ u * r + v ∧ r ∣ a + b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_ab_dvd_add_or_mul_add_one_and_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨a, b, r, ha, hb, hr, hab_dvd | hab_dvd, hr_dvd⟩
    · refine ⟨1, p, a, b, r, le_rfl, hp_pos, ha, hb, hr, one_mul p, ?_, hr_dvd⟩
      have : 1 * r + p = p + r := by ring
      rwa [this]
    · refine ⟨p, 1, a, b, r, hp_pos, le_rfl, ha, hb, hr, mul_one p, hab_dvd, hr_dvd⟩
  · rintro ⟨u, v, a, b, r, _hu, _hv, ha, hb, hr, huv, hab_dvd, hr_dvd⟩
    have hu_dvd : u ∣ p := ⟨v, huv.symm⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = p := by nlinarith
      rw [hu_eq, hv_eq] at hab_dvd
      have h1 : 1 * r + p = p + r := by ring
      rw [h1] at hab_dvd
      exact ⟨a, b, r, ha, hb, hr, Or.inl hab_dvd, hr_dvd⟩
    · have hv_eq : v = 1 := by
        rw [hu_eq] at huv
        have : p * v = p * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      rw [hu_eq, hv_eq] at hab_dvd
      exact ⟨a, b, r, ha, hb, hr, Or.inr hab_dvd, hr_dvd⟩

/-- Complete Unbranched Factorization Single-Divisibility Equivalence for any odd prime `p`:
`HasPosSol p` holds iff there exist `u, v, a, c, r ≥ 1` with `u * v = p` and
`4 * a * (r * c - a) ∣ u * r + v`! -/
theorem hasPosSol_iff_mul_eq_p_and_four_mul_sub_dvd_ur_add_v_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a c r : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      u * v = p ∧ 4 * a * (r * c - a) ∣ u * r + v := by
  rw [hasPosSol_iff_mul_eq_p_and_four_ab_dvd_ur_add_v_and_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, r, hu, hv, ha, _hb, hr, huv, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hb_sub : r * c - a = b := by omega
    refine ⟨u, v, a, c, r, hu, hv, ha, hc_pos, hr, huv, ?_⟩
    rw [hb_sub]
    exact ⟨d, hd_eq⟩
  · rintro ⟨u, v, a, c, r, hu, hv, ha, _hc, hr, huv, ⟨d, hd_eq⟩⟩
    set b := r * c - a
    have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * d = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : a + b = r * c := by omega
    exact ⟨u, v, a, b, r, hu, hv, ha, hb_pos, hr, huv, ⟨d, hd_eq⟩, ⟨c, hsum⟩⟩

/-- Universal Factorization Rosati Divisibility Theorem for all `n ≥ 1`:
For any factorization `u * v = n`, if `4 * a * b * c ∣ u * (a + b) + v * c`, then `HasPosSol n`
via `x = u * a * b * d`, `y = v * b * c * d`, `z = v * a * c * d`! -/
theorem hasPosSol_of_mul_eq_n_and_four_abc_dvd
    {n u v a b c : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (huv : u * v = n) (hdvd : 4 * a * b * c ∣ u * (a + b) + v * c) :
    HasPosSol n := by
  rcases hdvd with ⟨d, hd_eq⟩
  have hvc_pos : 1 ≤ v * c := Nat.mul_pos hv hc
  have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨u * a * b * d, v * b * c * d, v * a * c * d,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu ha) hb) hd_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hv hb) hc) hd_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hv ha) hc) hd_pos, ?_⟩
  calc 4 * (u * a * b * d) * (v * b * c * d) * (v * a * c * d)
      = (u * v) * v * a * b * c * d * d * (4 * a * b * c * d) := by ring
    _ = n * v * a * b * c * d * d * (u * (a + b) + v * c) := by rw [huv, ← hd_eq]
    _ = n * ((u * a * b * d) * (v * b * c * d) +
             (u * a * b * d) * (v * a * c * d) +
             (v * b * c * d) * (v * a * c * d)) := by ring

/-- Complete Unbranched Factorization Rosati Divisibility Equivalence for any odd prime `p`:
`HasPosSol p` holds iff there exist `u, v, a, b, c ≥ 1` with `u * v = p` and
`4 * a * b * c ∣ u * (a + b) + v * c`. -/
theorem hasPosSol_iff_mul_eq_p_and_four_abc_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b c : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      u * v = p ∧ 4 * a * b * c ∣ u * (a + b) + v * c := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_rosati_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, c, d, ha, hb, hc, _hd, heq | heq⟩
    · refine ⟨1, p, a, b, c, le_rfl, hp_pos, ha, hb, hc, one_mul p, ⟨d, ?_⟩⟩
      linarith
    · refine ⟨p, 1, a, b, c, hp_pos, le_rfl, ha, hb, hc, mul_one p, ⟨d, ?_⟩⟩
      linarith
  · rintro ⟨u, v, a, b, c, hu, hv, ha, hb, hc, huv, hdvd⟩
    exact hasPosSol_of_mul_eq_n_and_four_abc_dvd hp_pos hu hv ha hb hc huv hdvd

/-- Auxiliary-Free Rosati Divisibility Equivalence for any odd prime `p`:
`4 * a * b * c ∣ a + b + p * c ∨ 4 * a * b * c ∣ p * (a + b) + c`. -/
theorem hasPosSol_iff_four_abc_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      (4 * a * b * c ∣ a + b + p * c ∨ 4 * a * b * c ∣ p * (a + b) + c) := by
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, _hd, heq | heq⟩
    · exact ⟨a, b, c, ha, hb, hc, Or.inl ⟨d, heq.symm⟩⟩
    · exact ⟨a, b, c, ha, hb, hc, Or.inr ⟨d, heq.symm⟩⟩
  · rintro ⟨a, b, c, ha, hb, hc, ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩⟩
    · have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
      exact ⟨a, b, c, d, ha, hb, hc, hd_pos, Or.inl hd_eq.symm⟩
    · have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
      exact ⟨a, b, c, d, ha, hb, hc, hd_pos, Or.inr hd_eq.symm⟩

/-- Even-Product Rosati Divisibility Equivalence for any odd prime `p`:
`2 ∣ b * c ∧ (4 * a * b * c ∣ a + b + p * c ∨ 4 * a * b * c ∣ p * (a + b) + c)`. -/
theorem hasPosSol_iff_even_prod_four_abc_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      2 ∣ b * c ∧ (4 * a * b * c ∣ a + b + p * c ∨ 4 * a * b * c ∣ p * (a + b) + c) := by
  rw [hasPosSol_iff_even_prod_rosati_prime hp hp2]
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, _hd, heven, heq | heq⟩
    · exact ⟨a, b, c, ha, hb, hc, heven, Or.inl ⟨d, heq.symm⟩⟩
    · exact ⟨a, b, c, ha, hb, hc, heven, Or.inr ⟨d, heq.symm⟩⟩
  · rintro ⟨a, b, c, ha, hb, hc, heven, ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩⟩
    · have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
      exact ⟨a, b, c, d, ha, hb, hc, hd_pos, heven, Or.inl hd_eq.symm⟩
    · have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
      exact ⟨a, b, c, d, ha, hb, hc, hd_pos, heven, Or.inr hd_eq.symm⟩

/-- Even-Product Unbranched Factorization Rosati Divisibility Equivalence for any odd prime `p`:
`u * v = p ∧ 2 ∣ b * c ∧ 4 * a * b * c ∣ u * (a + b) + v * c`. -/
theorem hasPosSol_iff_even_prod_mul_eq_p_and_four_abc_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b c : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      u * v = p ∧ 2 ∣ b * c ∧ 4 * a * b * c ∣ u * (a + b) + v * c := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_four_abc_dvd_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, c, ha, hb, hc, heven, ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩⟩
    · refine ⟨1, p, a, b, c, le_rfl, hp_pos, ha, hb, hc, one_mul p, heven, ⟨d, ?_⟩⟩
      linarith
    · refine ⟨p, 1, a, b, c, hp_pos, le_rfl, ha, hb, hc, mul_one p, heven, ⟨d, ?_⟩⟩
      linarith
  · rintro ⟨u, v, a, b, c, hu, hv, ha, hb, hc, huv, _heven, hdvd⟩
    exact hasPosSol_of_mul_eq_n_and_four_abc_dvd hp_pos hu hv ha hb hc huv hdvd

/-- Even-Product Unbranched Factorization Sum-Product Equivalence for any odd prime `p`:
`u * v = p ∧ 4 * a * b ∣ u * r + v ∧ r ∣ a + b ∧ 2 * r ∣ b * (a + b)`. -/
theorem hasPosSol_iff_even_prod_mul_eq_p_and_four_ab_dvd_ur_add_v_and_dvd_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b r : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      u * v = p ∧ 4 * a * b ∣ u * r + v ∧ r ∣ a + b ∧ 2 * r ∣ b * (a + b) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_even_prod_four_ab_dvd_add_or_mul_add_one_and_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨a, b, r, ha, hb, hr, hab_dvd | hab_dvd, hr_dvd, h2r_dvd⟩
    · refine ⟨1, p, a, b, r, le_rfl, hp_pos, ha, hb, hr, one_mul p, ?_, hr_dvd, h2r_dvd⟩
      have : 1 * r + p = p + r := by ring
      rwa [this]
    · refine ⟨p, 1, a, b, r, hp_pos, le_rfl, ha, hb, hr, mul_one p, hab_dvd, hr_dvd, h2r_dvd⟩
  · rintro ⟨u, v, a, b, r, _hu, _hv, ha, hb, hr, huv, hab_dvd, hr_dvd, h2r_dvd⟩
    have hu_dvd : u ∣ p := ⟨v, huv.symm⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = p := by nlinarith
      rw [hu_eq, hv_eq] at hab_dvd
      have h1 : 1 * r + p = p + r := by ring
      rw [h1] at hab_dvd
      exact ⟨a, b, r, ha, hb, hr, Or.inl hab_dvd, hr_dvd, h2r_dvd⟩
    · have hv_eq : v = 1 := by
        rw [hu_eq] at huv
        have : p * v = p * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      rw [hu_eq, hv_eq] at hab_dvd
      exact ⟨a, b, r, ha, hb, hr, Or.inr hab_dvd, hr_dvd, h2r_dvd⟩

/-- Even-Product Unbranched Factorization Single-Divisibility Equivalence for any odd prime `p`:
`u * v = p ∧ 2 ∣ (r * c - a) * c ∧ 4 * a * (r * c - a) ∣ u * r + v`. -/
theorem hasPosSol_iff_even_prod_mul_eq_p_and_four_mul_sub_dvd_ur_add_v_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a c r : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      u * v = p ∧ 2 ∣ (r * c - a) * c ∧ 4 * a * (r * c - a) ∣ u * r + v := by
  rw [hasPosSol_iff_even_prod_mul_eq_p_and_four_ab_dvd_ur_add_v_and_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, r, hu, hv, ha, _hb, hr, huv, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩, ⟨q, hq_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hb_sub : r * c - a = b := by omega
    have heven : 2 ∣ b * c := by
      refine ⟨q, ?_⟩
      have : r * (b * c) = r * (2 * q) := by
        calc r * (b * c) = b * (r * c) := by ring
          _ = b * (a + b) := by rw [← hc_eq]
          _ = 2 * r * q := hq_eq
          _ = r * (2 * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left hr this
    refine ⟨u, v, a, c, r, hu, hv, ha, hc_pos, hr, huv, ?_, ?_⟩
    · rwa [hb_sub]
    · rw [hb_sub]
      exact ⟨d, hd_eq⟩
  · rintro ⟨u, v, a, c, r, hu, hv, ha, _hc, hr, huv, ⟨q, hq_eq⟩, ⟨d, hd_eq⟩⟩
    set b := r * c - a
    have hb_pos : 1 ≤ b := by
      have : b ≠ 0 := by
        intro hb0
        have : 4 * a * b * d = 0 := by rw [hb0]; ring
        omega
      omega
    have hsum : a + b = r * c := by omega
    refine ⟨u, v, a, b, r, hu, hv, ha, hb_pos, hr, huv, ⟨d, hd_eq⟩, ⟨c, hsum⟩, ⟨q, ?_⟩⟩
    calc b * (a + b) = b * (r * c) := by rw [hsum]
      _ = r * (b * c) := by ring
      _ = r * (2 * q) := by rw [hq_eq]
      _ = 2 * r * q := by ring

/-- Pure Subtraction-Free Divisor-Product Sister II Equivalence:
`4 * a * b ∣ r + 1 ∧ r ∣ p * a + u * b` for any odd prime `p`. -/
theorem hasPosSol_iff_four_ab_dvd_add_one_and_dvd_pa_add_ub_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a b r : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      u ∣ p ∧ 4 * a * b ∣ r + 1 ∧ r ∣ p * a + u * b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_rosati_prime hp hp2]
  constructor
  · rintro ⟨a₀, b₀, c₀, d₀, ha₀, hb₀, hc₀, hd₀, heq | heq⟩
    · have hlt : 1 < 4 * c₀ * a₀ * d₀ := by
        have h1 : 1 ≤ c₀ * a₀ * d₀ := Nat.mul_pos (Nat.mul_pos hc₀ ha₀) hd₀
        have h2 : 4 * (c₀ * a₀ * d₀) = 4 * c₀ * a₀ * d₀ := by ring
        omega
      set r := 4 * c₀ * a₀ * d₀ - 1
      refine ⟨1, c₀, a₀, r, le_rfl, hc₀, ha₀, by omega, one_dvd p,
        ⟨d₀, by omega⟩, ⟨b₀, ?_⟩⟩
      have : (4 * c₀ * a₀ * d₀ - 1) * b₀ + b₀ = (4 * c₀ * a₀ * d₀) * b₀ := by
        calc (4 * c₀ * a₀ * d₀ - 1) * b₀ + b₀
            = ((4 * c₀ * a₀ * d₀ - 1) + 1) * b₀ := by ring
          _ = (4 * c₀ * a₀ * d₀) * b₀ := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    · have hlt : 1 < 4 * a₀ * b₀ * d₀ := by
        have h1 : 1 ≤ a₀ * b₀ * d₀ := Nat.mul_pos (Nat.mul_pos ha₀ hb₀) hd₀
        have h2 : 4 * (a₀ * b₀ * d₀) = 4 * a₀ * b₀ * d₀ := by ring
        omega
      set r := 4 * a₀ * b₀ * d₀ - 1
      refine ⟨p, a₀, b₀, r, hp_pos, ha₀, hb₀, by omega, dvd_rfl,
        ⟨d₀, by omega⟩, ⟨c₀, ?_⟩⟩
      have h1 : (4 * a₀ * b₀ * d₀ - 1) * c₀ + c₀ = (4 * a₀ * b₀ * d₀) * c₀ := by
        calc (4 * a₀ * b₀ * d₀ - 1) * c₀ + c₀
            = ((4 * a₀ * b₀ * d₀ - 1) + 1) * c₀ := by ring
          _ = (4 * a₀ * b₀ * d₀) * c₀ := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : p * (a₀ + b₀) = p * a₀ + p * b₀ := by ring
      linarith
  · rintro ⟨u, a, b, r, _hu, ha, hb, _hr, hu_dvd, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩
    have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
    have hpa_pos : 1 ≤ p * a := Nat.mul_pos hp_pos ha
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq] at hc_eq
      refine ⟨b, c, a, d, hb, hc_pos, ha, hd_pos, Or.inl ?_⟩
      calc 4 * b * c * a * d = (4 * a * b * d) * c := by ring
        _ = (r + 1) * c := by rw [← hd_eq]
        _ = r * c + c := by ring
        _ = (p * a + 1 * b) + c := by rw [← hc_eq]
        _ = b + c + p * a := by ring
    · rw [hu_eq] at hc_eq
      refine ⟨a, b, c, d, ha, hb, hc_pos, hd_pos, Or.inr ?_⟩
      calc 4 * a * b * c * d = (4 * a * b * d) * c := by ring
        _ = (r + 1) * c := by rw [← hd_eq]
        _ = r * c + c := by ring
        _ = (p * a + p * b) + c := by rw [← hc_eq]
        _ = p * (a + b) + c := by ring

/-- Auxiliary-Free Subtraction-Free Divisor-Product Sister II Equivalence:
`4 * a * b ∣ r + 1 ∧ (r ∣ p * a + b ∨ r ∣ p * (a + b))` for any odd prime `p`. -/
theorem hasPosSol_iff_four_ab_dvd_add_one_and_dvd_pa_add_b_or_p_mul_sum_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      4 * a * b ∣ r + 1 ∧ (r ∣ p * a + b ∨ r ∣ p * (a + b)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_ab_dvd_add_one_and_dvd_pa_add_ub_prime hp hp2]
  constructor
  · rintro ⟨u, a, b, r, _hu, ha, hb, hr, hu_dvd, hdvd1, hdvd2⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · rw [hu_eq, one_mul] at hdvd2
      exact ⟨a, b, r, ha, hb, hr, hdvd1, Or.inl hdvd2⟩
    · rw [hu_eq] at hdvd2
      have : p * a + p * b = p * (a + b) := by ring
      rw [this] at hdvd2
      exact ⟨a, b, r, ha, hb, hr, hdvd1, Or.inr hdvd2⟩
  · rintro ⟨a, b, r, ha, hb, hr, hdvd1, hdvd2 | hdvd2⟩
    · refine ⟨1, a, b, r, le_rfl, ha, hb, hr, one_dvd p, hdvd1, ?_⟩
      rwa [one_mul]
    · refine ⟨p, a, b, r, hp_pos, ha, hb, hr, dvd_rfl, hdvd1, ?_⟩
      have : p * a + p * b = p * (a + b) := by ring
      rwa [this]

/-- Universal Divisor Rosati Divisibility Theorem for all `n ≥ 1`:
For any divisor `u ∣ n`, if `4 * a * b * c ∣ a + u * b + n * c`, then `HasPosSol n`
via the explicit denominators `x = a * b * d`, `y = (n / u) * a * c * d`, `z = n * b * c * d`! -/
theorem hasPosSol_of_dvd_n_and_four_abc_dvd_a_add_ub_add_nc
    {n u a b c : ℕ} (hn : 1 ≤ n) (_hu : 1 ≤ u)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hu_dvd : u ∣ n) (hdvd : 4 * a * b * c ∣ a + u * b + n * c) :
    HasPosSol n := by
  rcases hu_dvd with ⟨v, hv_eq⟩
  rcases hdvd with ⟨d, hd_eq⟩
  have hv_pos : 1 ≤ v := by rcases v with _ | v <;> omega
  have hd_pos : 1 ≤ d := by rcases d with _ | d <;> omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨a * b * d, v * a * c * d, n * b * c * d,
    Nat.mul_pos (Nat.mul_pos ha hb) hd_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hv_pos ha) hc) hd_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn hb) hc) hd_pos, ?_⟩
  calc 4 * (a * b * d) * (v * a * c * d) * (n * b * c * d)
      = n * v * a * b * c * d * d * (4 * a * b * c * d) := by ring
    _ = n * v * a * b * c * d * d * (a + u * b + n * c) := by rw [← hd_eq]
    _ = n * (v * a * a * b * c * d * d + (u * v) * a * b * b * c * d * d +
             n * v * a * b * c * c * d * d) := by ring
    _ = n * (v * a * a * b * c * d * d + n * a * b * b * c * d * d +
             n * v * a * b * c * c * d * d) := by rw [← hv_eq]
    _ = n * ((a * b * d) * (v * a * c * d) +
             (a * b * d) * (n * b * c * d) +
             (v * a * c * d) * (n * b * c * d)) := by ring

/-- Complete Unbranched Single-Divisor Rosati Divisibility Equivalence for any odd prime `p`:
`HasPosSol p` holds iff there exist `u ∣ p` and `a, b, c ≥ 1` with
`4 * a * b * c ∣ a + u * b + p * c`. -/
theorem hasPosSol_iff_four_abc_dvd_a_add_ub_add_pc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a b c : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      u ∣ p ∧ 4 * a * b * c ∣ a + u * b + p * c := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_four_abc_dvd_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, c, ha, hb, hc, ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩⟩
    · refine ⟨1, a, b, c, le_rfl, ha, hb, hc, one_dvd p, ⟨d, ?_⟩⟩
      linarith
    · refine ⟨p, c, a, b, hp_pos, hc, ha, hb, dvd_rfl, ⟨d, ?_⟩⟩
      linarith
  · rintro ⟨u, a, b, c, hu, ha, hb, hc, hu_dvd, hdvd⟩
    exact hasPosSol_of_dvd_n_and_four_abc_dvd_a_add_ub_add_nc hp_pos hu ha hb hc hu_dvd hdvd

/-- Even-Product Unbranched Single-Divisor Rosati Divisibility Equivalence for any odd prime `p`:
`u ∣ p ∧ 2 ∣ a * b * c ∧ 4 * a * b * c ∣ a + u * b + p * c`. -/
theorem hasPosSol_iff_even_prod_four_abc_dvd_a_add_ub_add_pc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u a b c : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      u ∣ p ∧ 2 ∣ a * b * c ∧ 4 * a * b * c ∣ a + u * b + p * c := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_four_abc_dvd_prime hp hp2] at hsol
    rcases hsol with ⟨a, b, c, ha, hb, hc, ⟨q, hq_eq⟩, ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩⟩
    · refine ⟨1, a, b, c, le_rfl, ha, hb, hc, one_dvd p,
        ⟨a * q, by linear_combination a * hq_eq⟩, ⟨d, ?_⟩⟩
      linarith
    · refine ⟨p, c, b, a, hp_pos, hc, hb, ha, dvd_rfl,
        ⟨a * q, by linear_combination a * hq_eq⟩, ⟨d, ?_⟩⟩
      linarith
  · rintro ⟨u, a, b, c, hu, ha, hb, hc, hu_dvd, _heven, hdvd⟩
    exact hasPosSol_of_dvd_n_and_four_abc_dvd_a_add_ub_add_nc hp_pos hu ha hb hc hu_dvd hdvd

/-- Factor-8 / Factor-2r Unbranched Factorization Sum-Product Equivalence for any odd prime `p`:
Either `8 * a * b ∣ u * r + v ∧ r ∣ a + 2 * b`, or `4 * a * b ∣ u * r + v ∧ 2 * r ∣ a + b`. -/
theorem hasPosSol_iff_eight_or_two_r_mul_eq_p_and_ur_add_v_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b r : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r ∧
      u * v = p ∧
      ((8 * a * b ∣ u * r + v ∧ r ∣ a + 2 * b) ∨
       (4 * a * b ∣ u * r + v ∧ 2 * r ∣ a + b)) := by
  rw [hasPosSol_iff_even_prod_mul_eq_p_and_four_ab_dvd_ur_add_v_and_dvd_sum_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, r, hu, hv, ha, hb, hr, huv, ⟨d, hd_eq⟩, ⟨c, hc_eq⟩, ⟨q, hq_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have heven : 2 ∣ b * c := by
      refine ⟨q, ?_⟩
      have : r * (b * c) = r * (2 * q) := by
        calc r * (b * c) = b * (r * c) := by ring
          _ = b * (a + b) := by rw [← hc_eq]
          _ = 2 * r * q := hq_eq
          _ = r * (2 * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left hr this
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp heven with ⟨b₁, hb₁_eq⟩ | ⟨c₁, hc₁_eq⟩
    · have hb₁_pos : 1 ≤ b₁ := by rcases b₁ with _ | b₁ <;> omega
      refine ⟨u, v, a, b₁, r, hu, hv, ha, hb₁_pos, hr, huv, Or.inl ⟨⟨d, ?_⟩, ⟨c, ?_⟩⟩⟩
      · calc u * r + v = 4 * a * b * d := hd_eq
          _ = 4 * a * (2 * b₁) * d := by rw [hb₁_eq]
          _ = 8 * a * b₁ * d := by ring
      · calc a + 2 * b₁ = a + b := by rw [← hb₁_eq]
          _ = r * c := hc_eq
    · refine ⟨u, v, a, b, r, hu, hv, ha, hb, hr, huv, Or.inr ⟨⟨d, hd_eq⟩, ⟨c₁, ?_⟩⟩⟩
      calc a + b = r * c := hc_eq
        _ = r * (2 * c₁) := by rw [hc₁_eq]
        _ = 2 * r * c₁ := by ring
  · rintro ⟨u, v, a, b, r, hu, hv, ha, hb, hr, huv,
      ⟨⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩ | ⟨⟨d, hd_eq⟩, ⟨c₁, hc₁_eq⟩⟩⟩
    · refine ⟨u, v, a, 2 * b, r, hu, hv, ha, by omega, hr, huv,
        ⟨d, by linear_combination hd_eq⟩, ⟨c, hc_eq⟩, ⟨b * c, ?_⟩⟩
      calc (2 * b) * (a + 2 * b) = (2 * b) * (r * c) := by rw [hc_eq]
        _ = 2 * r * (b * c) := by ring
    · refine ⟨u, v, a, b, r, hu, hv, ha, hb, hr, huv,
        ⟨d, hd_eq⟩, ⟨2 * c₁, by linear_combination hc₁_eq⟩, ⟨b * c₁, ?_⟩⟩
      calc b * (a + b) = b * (2 * r * c₁) := by rw [hc₁_eq]
        _ = 2 * r * (b * c₁) := by ring

/-- Factor-8 / Factor-2r Unbranched Factorization Single-Divisibility Equivalence for any odd prime `p`:
`u * v = p ∧ (8 * a * (r * c - 2 * a) ∣ u * r + v ∨ 4 * a * (2 * r * c - a) ∣ u * r + v)`. -/
theorem hasPosSol_iff_eight_or_four_two_rc_dvd_ur_add_v_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a c r : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      u * v = p ∧
      (8 * a * (r * c - 2 * a) ∣ u * r + v ∨ 4 * a * (2 * r * c - a) ∣ u * r + v) := by
  rw [hasPosSol_iff_eight_or_two_r_mul_eq_p_and_ur_add_v_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, r, hu, hv, ha, hb, hr, huv,
      ⟨⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩ | ⟨⟨d, hd_eq⟩, ⟨c, hc_eq⟩⟩⟩
    · have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have ha_sub : r * c - 2 * b = a := by omega
      refine ⟨u, v, b, c, r, hu, hv, hb, hc_pos, hr, huv, Or.inl ?_⟩
      rw [ha_sub]
      exact ⟨d, by linear_combination hd_eq⟩
    · have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have hb_sub : 2 * r * c - a = b := by omega
      refine ⟨u, v, a, c, r, hu, hv, ha, hc_pos, hr, huv, Or.inr ?_⟩
      rw [hb_sub]
      exact ⟨d, hd_eq⟩
  · rintro ⟨u, v, a, c, r, hu, hv, ha, _hc, hr, huv, ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩⟩
    · set b := r * c - 2 * a
      have hb_pos : 1 ≤ b := by
        have : b ≠ 0 := by
          intro hb0
          have : 8 * a * b * d = 0 := by rw [hb0]; ring
          omega
        omega
      have hsum : b + 2 * a = r * c := by omega
      refine ⟨u, v, b, a, r, hu, hv, hb_pos, ha, hr, huv,
        Or.inl ⟨⟨d, by linear_combination hd_eq⟩, ⟨c, hsum⟩⟩⟩
    · set b := 2 * r * c - a
      have hb_pos : 1 ≤ b := by
        have : b ≠ 0 := by
          intro hb0
          have : 4 * a * b * d = 0 := by rw [hb0]; ring
          omega
        omega
      have hsum : a + b = 2 * r * c := by omega
      refine ⟨u, v, a, b, r, hu, hv, ha, hb_pos, hr, huv,
        Or.inr ⟨⟨d, hd_eq⟩, ⟨c, hsum⟩⟩⟩

/-- Auxiliary-Free Factor-8 / Factor-2r Single-Divisibility Equivalence for any odd prime `p`:
`8 * a * (r * c - 2 * a) ∣ p + r ∨ 8 * a * (r * c - 2 * a) ∣ p * r + 1 ∨`
`4 * a * (2 * r * c - a) ∣ p + r ∨ 4 * a * (2 * r * c - a) ∣ p * r + 1`. -/
theorem hasPosSol_iff_eight_or_four_two_rc_dvd_add_or_mul_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      (8 * a * (r * c - 2 * a) ∣ p + r ∨
       8 * a * (r * c - 2 * a) ∣ p * r + 1 ∨
       4 * a * (2 * r * c - a) ∣ p + r ∨
       4 * a * (2 * r * c - a) ∣ p * r + 1) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_eight_or_four_two_rc_dvd_ur_add_v_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, c, r, _hu, _hv, ha, hc, hr, huv, hdvd | hdvd⟩
    · have hu_dvd : u ∣ p := ⟨v, huv.symm⟩
      rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · have hv_eq : v = p := by nlinarith
        rw [hu_eq, hv_eq] at hdvd
        have h1 : 1 * r + p = p + r := by ring
        rw [h1] at hdvd
        exact ⟨a, c, r, ha, hc, hr, Or.inl hdvd⟩
      · have hv_eq : v = 1 := by
          rw [hu_eq] at huv
          have : p * v = p * 1 := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp_pos this
        rw [hu_eq, hv_eq] at hdvd
        exact ⟨a, c, r, ha, hc, hr, Or.inr (Or.inl hdvd)⟩
    · have hu_dvd : u ∣ p := ⟨v, huv.symm⟩
      rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
      · have hv_eq : v = p := by nlinarith
        rw [hu_eq, hv_eq] at hdvd
        have h1 : 1 * r + p = p + r := by ring
        rw [h1] at hdvd
        exact ⟨a, c, r, ha, hc, hr, Or.inr (Or.inr (Or.inl hdvd))⟩
      · have hv_eq : v = 1 := by
          rw [hu_eq] at huv
          have : p * v = p * 1 := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp_pos this
        rw [hu_eq, hv_eq] at hdvd
        exact ⟨a, c, r, ha, hc, hr, Or.inr (Or.inr (Or.inr hdvd))⟩
  · rintro ⟨a, c, r, ha, hc, hr, hdvd | hdvd | hdvd | hdvd⟩
    · refine ⟨1, p, a, c, r, le_rfl, hp_pos, ha, hc, hr, one_mul p, Or.inl ?_⟩
      have : 1 * r + p = p + r := by ring
      rwa [this]
    · exact ⟨p, 1, a, c, r, hp_pos, le_rfl, ha, hc, hr, mul_one p, Or.inl hdvd⟩
    · refine ⟨1, p, a, c, r, le_rfl, hp_pos, ha, hc, hr, one_mul p, Or.inr ?_⟩
      have : 1 * r + p = p + r := by ring
      rwa [this]
    · exact ⟨p, 1, a, c, r, hp_pos, le_rfl, ha, hc, hr, mul_one p, Or.inr hdvd⟩

/-- Even-`a * c` Unbranched Factorization Single-Divisibility Equivalence for any odd prime `p`:
`u * v = p ∧ 2 ∣ a * c ∧ 4 * a * (r * c - a) ∣ u * r + v`. -/
theorem hasPosSol_iff_even_ac_mul_eq_p_and_four_mul_sub_dvd_ur_add_v_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a c r : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      u * v = p ∧ 2 ∣ a * c ∧ 4 * a * (r * c - a) ∣ u * r + v := by
  rw [hasPosSol_iff_eight_or_four_two_rc_dvd_ur_add_v_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, c, r, hu, hv, ha, hc, hr, huv, ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩⟩
    · refine ⟨u, v, 2 * a, c, r, hu, hv, by omega, hc, hr, huv,
        ⟨a * c, by ring⟩, ⟨d, by linear_combination hd_eq⟩⟩
    · refine ⟨u, v, a, 2 * c, r, hu, hv, ha, by omega, hr, huv,
        ⟨a * c, by ring⟩, ⟨d, ?_⟩⟩
      have : r * (2 * c) = 2 * r * c := by ring
      rw [this]
      exact hd_eq
  · rintro ⟨u, v, a, c, r, hu, hv, ha, hc, hr, huv, heven, ⟨d, hd_eq⟩⟩
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp heven with ⟨a₁, ha₁_eq⟩ | ⟨c₁, hc₁_eq⟩
    · have ha₁_pos : 1 ≤ a₁ := by rcases a₁ with _ | a₁ <;> omega
      refine ⟨u, v, a₁, c, r, hu, hv, ha₁_pos, hc, hr, huv, Or.inl ⟨d, ?_⟩⟩
      rw [ha₁_eq] at hd_eq
      linear_combination hd_eq
    · have hc₁_pos : 1 ≤ c₁ := by rcases c₁ with _ | c₁ <;> omega
      refine ⟨u, v, a, c₁, r, hu, hv, ha, hc₁_pos, hr, huv, Or.inr ⟨d, ?_⟩⟩
      rw [hc₁_eq] at hd_eq
      have : r * (2 * c₁) = 2 * r * c₁ := by ring
      rw [this] at hd_eq
      exact hd_eq

/-- Auxiliary-Free Even-`a * c` Single-Divisibility Equivalence for any odd prime `p`:
`2 ∣ a * c ∧ (4 * a * (r * c - a) ∣ p + r ∨ 4 * a * (r * c - a) ∣ p * r + 1)`. -/
theorem hasPosSol_iff_even_ac_four_mul_sub_dvd_add_or_mul_add_one_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c r : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ r ∧
      2 ∣ a * c ∧
      (4 * a * (r * c - a) ∣ p + r ∨ 4 * a * (r * c - a) ∣ p * r + 1) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_even_ac_mul_eq_p_and_four_mul_sub_dvd_ur_add_v_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, c, r, _hu, _hv, ha, hc, hr, huv, heven, hdvd⟩
    have hu_dvd : u ∣ p := ⟨v, huv.symm⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = p := by nlinarith
      rw [hu_eq, hv_eq] at hdvd
      have h1 : 1 * r + p = p + r := by ring
      rw [h1] at hdvd
      exact ⟨a, c, r, ha, hc, hr, heven, Or.inl hdvd⟩
    · have hv_eq : v = 1 := by
        rw [hu_eq] at huv
        have : p * v = p * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      rw [hu_eq, hv_eq] at hdvd
      exact ⟨a, c, r, ha, hc, hr, heven, Or.inr hdvd⟩
  · rintro ⟨a, c, r, ha, hc, hr, heven, hdvd | hdvd⟩
    · refine ⟨1, p, a, c, r, le_rfl, hp_pos, ha, hc, hr, one_mul p, heven, ?_⟩
      have : 1 * r + p = p + r := by ring
      rwa [this]
    · exact ⟨p, 1, a, c, r, hp_pos, le_rfl, ha, hc, hr, mul_one p, heven, hdvd⟩

/-- Factor-2a / Factor-2c Pure Single-Divisibility in `(a, c, M)` for any odd prime `p`:
`2 * a * ((4 * M - p) * c - 2 * a) ∣ p * M ∨ a * (2 * (4 * M - p) * c - a) ∣ p * M`. -/
theorem hasPosSol_iff_two_a_or_two_c_mul_sub_dvd_pm_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a c M : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ M ∧
      (2 * a * ((4 * M - p) * c - 2 * a) ∣ p * M ∨
       a * (2 * (4 * M - p) * c - a) ∣ p * M) := by
  rw [hasPosSol_iff_even_prod_mul_sub_dvd_pm_prime hp hp2]
  constructor
  · rintro ⟨a, c, M, ha, hc, hM, heven, ⟨K, hK_eq⟩⟩
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp heven with ⟨a₁, ha₁_eq⟩ | ⟨c₁, hc₁_eq⟩
    · have ha₁_pos : 1 ≤ a₁ := by rcases a₁ with _ | a₁ <;> omega
      refine ⟨a₁, c, M, ha₁_pos, hc, hM, Or.inl ⟨K, ?_⟩⟩
      rw [ha₁_eq] at hK_eq
      linear_combination hK_eq
    · have hc₁_pos : 1 ≤ c₁ := by rcases c₁ with _ | c₁ <;> omega
      refine ⟨a, c₁, M, ha, hc₁_pos, hM, Or.inr ⟨K, ?_⟩⟩
      rw [hc₁_eq] at hK_eq
      have : (4 * M - p) * (2 * c₁) = 2 * (4 * M - p) * c₁ := by ring
      rwa [this] at hK_eq
  · rintro ⟨a, c, M, ha, hc, hM, ⟨K, hK_eq⟩ | ⟨K, hK_eq⟩⟩
    · refine ⟨2 * a, c, M, by omega, hc, hM, ⟨a * c, by ring⟩, ⟨K, ?_⟩⟩
      linear_combination hK_eq
    · refine ⟨a, 2 * c, M, ha, by omega, hM, ⟨a * c, by ring⟩, ⟨K, ?_⟩⟩
      have : (4 * M - p) * (2 * c) = 2 * (4 * M - p) * c := by ring
      rw [this]
      exact hK_eq

/-- Universal Factor-8 Single-Divisibility `(8 * b * c * m - (2 * b + n * c)) ∣ n * m ∨`
`(8 * b * c * m - (b + 2 * n * c)) ∣ n * m` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_eight_sub_two_b_or_two_nc_dvd_nm
    {n b c m : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hdvd : (8 * b * c * m - (2 * b + n * c)) ∣ n * m ∨
            (8 * b * c * m - (b + 2 * n * c)) ∣ n * m) :
    HasPosSol n := by
  rcases hdvd with hdvd | hdvd
  · refine hasPosSol_of_sub_dvd_nm hn (by omega : 1 ≤ 2 * b) hc hm ?_
    have : 4 * (2 * b) * c * m = 8 * b * c * m := by ring
    rwa [this]
  · refine hasPosSol_of_sub_dvd_nm hn hb (by omega : 1 ≤ 2 * c) hm ?_
    have h1 : 4 * b * (2 * c) * m = 8 * b * c * m := by ring
    have h2 : n * (2 * c) = 2 * n * c := by ring
    rwa [h1, h2]

/-- Auxiliary-Free Factor-8 Single-Divisibility `(8 * b * c * m - (2 * b + p * c)) ∣ p * m ∨`
`(8 * b * c * m - (b + 2 * p * c)) ∣ p * m` Equivalence for any odd prime `p`. -/
theorem hasPosSol_iff_eight_sub_two_b_or_two_pc_dvd_pm_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c m : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ m ∧
      ((8 * b * c * m - (2 * b + p * c)) ∣ p * m ∨
       (8 * b * c * m - (b + 2 * p * c)) ∣ p * m) := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_sub_dvd_pm_prime hp hp2] at hsol
    rcases hsol with ⟨b, c, m, hb, hc, hm, heven, hdvd⟩
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp heven with ⟨b₁, hb₁_eq⟩ | ⟨c₁, hc₁_eq⟩
    · have hb₁_pos : 1 ≤ b₁ := by rcases b₁ with _ | b₁ <;> omega
      refine ⟨b₁, c, m, hb₁_pos, hc, hm, Or.inl ?_⟩
      rw [hb₁_eq] at hdvd
      have : 4 * (2 * b₁) * c * m = 8 * b₁ * c * m := by ring
      rwa [this] at hdvd
    · have hc₁_pos : 1 ≤ c₁ := by rcases c₁ with _ | c₁ <;> omega
      refine ⟨b, c₁, m, hb, hc₁_pos, hm, Or.inr ?_⟩
      rw [hc₁_eq] at hdvd
      have h1 : 4 * b * (2 * c₁) * m = 8 * b * c₁ * m := by ring
      have h2 : p * (2 * c₁) = 2 * p * c₁ := by ring
      rwa [h1, h2] at hdvd
  · rintro ⟨b, c, m, hb, hc, hm, hdvd⟩
    exact hasPosSol_of_eight_sub_two_b_or_two_nc_dvd_nm hp_pos hb hc hm hdvd

/-- Unbranched Factorization Factor-8 Single-Divisibility Equivalence for any odd prime `p`:
`u * v = p ∧ (8 * b * c * m - (2 * u * b + v * c)) ∣ p * m`. -/
theorem hasPosSol_iff_mul_eq_p_and_eight_sub_dvd_pm_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v b c m : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ m ∧
      u * v = p ∧ (8 * b * c * m - (2 * u * b + v * c)) ∣ p * m := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_eight_sub_two_b_or_two_pc_dvd_pm_prime hp hp2]
  constructor
  · rintro ⟨b, c, m, hb, hc, hm, hdvd | hdvd⟩
    · refine ⟨1, p, b, c, m, le_rfl, hp_pos, hb, hc, hm, one_mul p, ?_⟩
      have : 2 * 1 * b + p * c = 2 * b + p * c := by ring
      rwa [this]
    · refine ⟨p, 1, c, b, m, hp_pos, le_rfl, hc, hb, hm, mul_one p, ?_⟩
      have h1 : 8 * c * b * m = 8 * b * c * m := by ring
      have h2 : 2 * p * c + 1 * b = b + 2 * p * c := by ring
      rwa [h1, h2]
  · rintro ⟨u, v, b, c, m, _hu, _hv, hb, hc, hm, huv, hdvd⟩
    have hu_dvd : u ∣ p := ⟨v, huv.symm⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = p := by nlinarith
      rw [hu_eq, hv_eq] at hdvd
      have : 2 * 1 * b + p * c = 2 * b + p * c := by ring
      rw [this] at hdvd
      exact ⟨b, c, m, hb, hc, hm, Or.inl hdvd⟩
    · have hv_eq : v = 1 := by
        rw [hu_eq] at huv
        have : p * v = p * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      rw [hu_eq, hv_eq] at hdvd
      refine ⟨c, b, m, hc, hb, hm, Or.inr ?_⟩
      have h1 : 8 * c * b * m = 8 * b * c * m := by ring
      have h2 : c + 2 * p * b = 2 * p * b + 1 * c := by ring
      rwa [h1, h2]

/-- Universal Factorization Linear `u * v = n ∧ A ∣ n * m ∧ 4 * b * c * m = A + u * b + v * c`
Theorem for all `n ≥ 1`:
Gives the explicit solution `x = u * b * m`, `y = v * c * m`, `z = b * c * K` where `n * m = A * K`! -/
theorem hasPosSol_of_mul_eq_n_and_dvd_nm_rosati
    {n u v A b c m : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (huv : u * v = n) (hA_dvd : A ∣ n * m) (heq : 4 * b * c * m = A + u * b + v * c) :
    HasPosSol n := by
  rcases hA_dvd with ⟨K, hK⟩
  have hnm_pos : 1 ≤ n * m := Nat.mul_pos hn hm
  have hK_pos : 1 ≤ K := by rcases K with _ | K <;> omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨u * b * m, v * c * m, b * c * K,
    Nat.mul_pos (Nat.mul_pos hu hb) hm,
    Nat.mul_pos (Nat.mul_pos hv hc) hm,
    Nat.mul_pos (Nat.mul_pos hb hc) hK_pos, ?_⟩
  calc 4 * (u * b * m) * (v * c * m) * (b * c * K)
      = (u * v) * b * c * m * K * (4 * b * c * m) := by ring
    _ = n * b * c * m * K * (A + u * b + v * c) := by rw [huv, heq]
    _ = n * b * c * m * (A * K) + n * u * b * b * c * m * K + n * v * b * c * c * m * K := by ring
    _ = n * b * c * m * (n * m) + n * u * b * b * c * m * K + n * v * b * c * c * m * K := by rw [← hK]
    _ = n * b * c * m * ((u * v) * m) + n * u * b * b * c * m * K + n * v * b * c * c * m * K := by rw [← huv]
    _ = n * ((u * b * m) * (v * c * m) + (u * b * m) * (b * c * K) + (v * c * m) * (b * c * K)) := by ring

/-- Universal Factorization Single-Divisibility `u * v = n ∧ (4 * b * c * m - (u * b + v * c)) ∣ n * m`
Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_mul_eq_n_and_sub_dvd_nm
    {n u v b c m : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (huv : u * v = n) (hdvd : (4 * b * c * m - (u * b + v * c)) ∣ n * m) :
    HasPosSol n := by
  rcases hdvd with ⟨K, hK_eq⟩
  have hnm_pos : 1 ≤ n * m := Nat.mul_pos hn hm
  set A := 4 * b * c * m - (u * b + v * c)
  have hA_pos : 1 ≤ A := by
    have : A ≠ 0 := by
      intro hA0
      have : A * K = 0 := by rw [hA0]; ring
      omega
    omega
  have heq : 4 * b * c * m = A + u * b + v * c := by omega
  exact hasPosSol_of_mul_eq_n_and_dvd_nm_rosati hn hu hv hb hc hm huv ⟨K, hK_eq⟩ heq

/-- Universal Factorization Factor-8 Single-Divisibility
`u * v = n ∧ (8 * b * c * m - (2 * u * b + v * c)) ∣ n * m` Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_mul_eq_n_and_eight_sub_dvd_nm
    {n u v b c m : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (huv : u * v = n) (hdvd : (8 * b * c * m - (2 * u * b + v * c)) ∣ n * m) :
    HasPosSol n := by
  refine hasPosSol_of_mul_eq_n_and_sub_dvd_nm hn hu hv (by omega : 1 ≤ 2 * b) hc hm huv ?_
  have h1 : 4 * (2 * b) * c * m = 8 * b * c * m := by ring
  have h2 : u * (2 * b) + v * c = 2 * u * b + v * c := by ring
  rwa [h1, h2]

/-- Universal 2-Variable Single-Divisibility `(4 * x * y - n * (x + y)) ∣ n * x * y`
Equivalence for all `n ≥ 1`!
Since `z` is uniquely determined by `x` and `y` via `1 / z = 4 / n - 1 / x - 1 / y`,
`HasPosSol n` reduces to a single divisibility in just two variables `x, y ≥ 1`! -/
theorem hasPosSol_iff_four_mul_sub_dvd_nxy
    {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
      (4 * x * y - n * (x + y)) ∣ n * x * y := by
  rw [hasPosSol_iff_poly n hn]
  constructor
  · rintro ⟨x, y, z, hx, hy, _hz, heq⟩
    have hsub_z : (4 * x * y - n * (x + y)) * z = n * x * y := by
      have h1 : (4 * x * y) * z = (n * (x + y)) * z + n * x * y := by
        calc (4 * x * y) * z = 4 * x * y * z := by ring
          _ = n * (x * y + x * z + y * z) := heq
          _ = (n * (x + y)) * z + n * x * y := by ring
      have hle : n * (x + y) ≤ 4 * x * y := by
        by_contra hlt
        have h0 : (4 * x * y) * z < (n * (x + y)) * z :=
          Nat.mul_lt_mul_of_pos_right (by omega) _hz
        omega
      calc (4 * x * y - n * (x + y)) * z
          = (4 * x * y) * z - (n * (x + y)) * z := Nat.sub_mul _ _ _
        _ = ((n * (x + y)) * z + n * x * y) - (n * (x + y)) * z := by rw [h1]
        _ = n * x * y := Nat.add_sub_cancel_left _ _
    exact ⟨x, y, hx, hy, ⟨z, hsub_z.symm⟩⟩
  · rintro ⟨x, y, hx, hy, ⟨z, hz_eq⟩⟩
    have hnxy_pos : 1 ≤ n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
    set D := 4 * x * y - n * (x + y)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z = 0 := by rw [hD0]; ring
        omega
      omega
    have hz_pos : 1 ≤ z := by rcases z with _ | z <;> omega
    have hsum : 4 * x * y = D + n * (x + y) := by omega
    refine ⟨x, y, z, hx, hy, hz_pos, ?_⟩
    calc 4 * x * y * z = (4 * x * y) * z := by ring
      _ = (D + n * (x + y)) * z := by rw [hsum]
      _ = D * z + n * x * z + n * y * z := by ring
      _ = n * x * y + n * x * z + n * y * z := by rw [← hz_eq]
      _ = n * (x * y + x * z + y * z) := by ring

/-- Universal 2-Variable Divisor Sufficiency Theorem for all `n ≥ 1`:
For any `u ∣ n` and `b, c ≥ 1`, if `(4 * b * c - (u * b + n * c)) ∣ n * b * c`, then `HasPosSol n`
via `x = b`, `y = (n / u) * c`, `z = n * b * c / (4 * b * c - (u * b + n * c))`! -/
theorem hasPosSol_of_dvd_n_and_four_bc_sub_dvd_nbc
    {n u b c : ℕ} (hn : 1 ≤ n) (_hu : 1 ≤ u) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hu_dvd : u ∣ n) (hdvd : (4 * b * c - (u * b + n * c)) ∣ n * b * c) :
    HasPosSol n := by
  rcases hu_dvd with ⟨v, hv_eq⟩
  rcases hdvd with ⟨z, hz_eq⟩
  have hv_pos : 1 ≤ v := by rcases v with _ | v <;> omega
  have hnbc_pos : 1 ≤ n * b * c := Nat.mul_pos (Nat.mul_pos hn hb) hc
  set D := 4 * b * c - (u * b + n * c)
  have hD_pos : 1 ≤ D := by
    have : D ≠ 0 := by
      intro hD0
      have : D * z = 0 := by rw [hD0]; ring
      omega
    omega
  have hz_pos : 1 ≤ z := by rcases z with _ | z <;> omega
  have hsum : 4 * b * c = D + u * b + n * c := by omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨b, v * c, z, hb, Nat.mul_pos hv_pos hc, hz_pos, ?_⟩
  calc 4 * b * (v * c) * z = v * (4 * b * c) * z := by ring
    _ = v * (D + u * b + n * c) * z := by rw [hsum]
    _ = v * (D * z) + (u * v) * b * z + n * v * c * z := by ring
    _ = v * (n * b * c) + n * b * z + n * v * c * z := by rw [← hz_eq, ← hv_eq]
    _ = n * (b * (v * c) + b * z + (v * c) * z) := by ring

/-- Universal 2-Variable `(4 * b * c - (b + n * c)) ∣ n * b * c` Sufficiency Theorem for all `n ≥ 1`. -/
theorem hasPosSol_of_four_bc_sub_dvd_nbc
    {n b c : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hdvd : (4 * b * c - (b + n * c)) ∣ n * b * c) :
    HasPosSol n := by
  refine hasPosSol_of_dvd_n_and_four_bc_sub_dvd_nbc hn le_rfl hb hc (one_dvd n) ?_
  rwa [one_mul]

/-- Pure 2-Variable Even-Product Single-Divisibility Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `b, c ≥ 1` with `2 ∣ b * c` and
`(4 * b * c - (b + p * c)) ∣ p * b * c`!
This characterizes `HasPosSol p` in just 2 variables with a single divisibility and no branching! -/
theorem hasPosSol_iff_even_prod_four_bc_sub_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
      2 ∣ b * c ∧ (4 * b * c - (b + p * c)) ∣ p * b * c := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_sub_dvd_pm_prime hp hp2] at hsol
    rcases hsol with ⟨b₀, c₀, m, hb₀, hc₀, hm, ⟨q, hq_eq⟩, ⟨K, hK_eq⟩⟩
    have hpm_pos : 1 ≤ p * m := Nat.mul_pos hp_pos hm
    set A := 4 * b₀ * c₀ * m - (b₀ + p * c₀)
    have hA_pos : 1 ≤ A := by
      have : A ≠ 0 := by
        intro hA0
        have : A * K = 0 := by rw [hA0]; ring
        omega
      omega
    have heq : 4 * b₀ * c₀ * m = A + b₀ + p * c₀ := by omega
    refine ⟨b₀ * m, c₀ * m, Nat.mul_pos hb₀ hm, Nat.mul_pos hc₀ hm,
      ⟨q * m * m, ?_⟩, ⟨b₀ * c₀ * K, ?_⟩⟩
    · calc (b₀ * m) * (c₀ * m) = (b₀ * c₀) * m * m := by ring
        _ = (2 * q) * m * m := by rw [hq_eq]
        _ = 2 * (q * m * m) := by ring
    · have hsub_m : 4 * (b₀ * m) * (c₀ * m) - (b₀ * m + p * (c₀ * m)) = A * m := by
        have : 4 * (b₀ * m) * (c₀ * m) = A * m + (b₀ * m + p * (c₀ * m)) := by
          calc 4 * (b₀ * m) * (c₀ * m) = (4 * b₀ * c₀ * m) * m := by ring
            _ = (A + b₀ + p * c₀) * m := by rw [heq]
            _ = A * m + (b₀ * m + p * (c₀ * m)) := by ring
        omega
      rw [hsub_m]
      calc p * (b₀ * m) * (c₀ * m) = b₀ * c₀ * m * (p * m) := by ring
        _ = b₀ * c₀ * m * (A * K) := by rw [hK_eq]
        _ = (A * m) * (b₀ * c₀ * K) := by ring
  · rintro ⟨b, c, hb, hc, _heven, hdvd⟩
    exact hasPosSol_of_four_bc_sub_dvd_nbc hp_pos hb hc hdvd

/-- Pure 2-Variable Single-Divisibility `(4 * b * c - (b + p * c)) ∣ p * b * c` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_four_bc_sub_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
      (4 * b * c - (b + p * c)) ∣ p * b * c := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_even_prod_four_bc_sub_dvd_pbc_prime hp hp2] at hsol
    rcases hsol with ⟨b, c, hb, hc, _heven, hdvd⟩
    exact ⟨b, c, hb, hc, hdvd⟩
  · rintro ⟨b, c, hb, hc, hdvd⟩
    exact hasPosSol_of_four_bc_sub_dvd_nbc hp_pos hb hc hdvd

/-- Pure 2-Variable Factor-8 Single-Divisibility Equivalence for any odd prime `p`:
`(8 * b * c - (2 * b + p * c)) ∣ 2 * p * b * c ∨ (8 * b * c - (b + 2 * p * c)) ∣ 2 * p * b * c`. -/
theorem hasPosSol_iff_eight_bc_sub_dvd_two_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
      ((8 * b * c - (2 * b + p * c)) ∣ 2 * p * b * c ∨
       (8 * b * c - (b + 2 * p * c)) ∣ 2 * p * b * c) := by
  rw [hasPosSol_iff_even_prod_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, heven, hdvd⟩
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp heven with ⟨b₁, hb₁_eq⟩ | ⟨c₁, hc₁_eq⟩
    · have hb₁_pos : 1 ≤ b₁ := by rcases b₁ with _ | b₁ <;> omega
      refine ⟨b₁, c, hb₁_pos, hc, Or.inl ?_⟩
      rw [hb₁_eq] at hdvd
      have h1 : 4 * (2 * b₁) * c = 8 * b₁ * c := by ring
      have h2 : p * (2 * b₁) * c = 2 * p * b₁ * c := by ring
      rwa [h1, h2] at hdvd
    · have hc₁_pos : 1 ≤ c₁ := by rcases c₁ with _ | c₁ <;> omega
      refine ⟨b, c₁, hb, hc₁_pos, Or.inr ?_⟩
      rw [hc₁_eq] at hdvd
      have h1 : 4 * b * (2 * c₁) = 8 * b * c₁ := by ring
      have h2 : p * (2 * c₁) = 2 * p * c₁ := by ring
      have h3 : p * b * (2 * c₁) = 2 * p * b * c₁ := by ring
      rwa [h1, h2, h3] at hdvd
  · rintro ⟨b, c, hb, hc, hdvd | hdvd⟩
    · refine ⟨2 * b, c, by omega, hc, ⟨b * c, by ring⟩, ?_⟩
      have h1 : 4 * (2 * b) * c = 8 * b * c := by ring
      have h2 : p * (2 * b) * c = 2 * p * b * c := by ring
      rwa [h1, h2]
    · refine ⟨b, 2 * c, hb, by omega, ⟨b * c, by ring⟩, ?_⟩
      have h1 : 4 * b * (2 * c) = 8 * b * c := by ring
      have h2 : p * (2 * c) = 2 * p * c := by ring
      have h3 : p * b * (2 * c) = 2 * p * b * c := by ring
      rwa [h1, h2, h3]

/-- Unbranched Factorization 2-Variable Factor-8 Single-Divisibility Equivalence for any odd prime `p`:
`u * v = p ∧ (8 * b * c - (2 * u * b + v * c)) ∣ 2 * p * b * c`. -/
theorem hasPosSol_iff_mul_eq_p_and_eight_bc_sub_dvd_two_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v b c : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ b ∧ 1 ≤ c ∧
      u * v = p ∧ (8 * b * c - (2 * u * b + v * c)) ∣ 2 * p * b * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_eight_bc_sub_dvd_two_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, hdvd | hdvd⟩
    · refine ⟨1, p, b, c, le_rfl, hp_pos, hb, hc, one_mul p, ?_⟩
      have : 2 * 1 * b + p * c = 2 * b + p * c := by ring
      rwa [this]
    · refine ⟨p, 1, c, b, hp_pos, le_rfl, hc, hb, mul_one p, ?_⟩
      have h1 : 8 * c * b = 8 * b * c := by ring
      have h2 : 2 * p * c + 1 * b = b + 2 * p * c := by ring
      have h3 : 2 * p * c * b = 2 * p * b * c := by ring
      rwa [h1, h2, h3]
  · rintro ⟨u, v, b, c, _hu, _hv, hb, hc, huv, hdvd⟩
    have hu_dvd : u ∣ p := ⟨v, huv.symm⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = p := by nlinarith
      rw [hu_eq, hv_eq] at hdvd
      have : 2 * 1 * b + p * c = 2 * b + p * c := by ring
      rw [this] at hdvd
      exact ⟨b, c, hb, hc, Or.inl hdvd⟩
    · have hv_eq : v = 1 := by
        rw [hu_eq] at huv
        have : p * v = p * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      rw [hu_eq, hv_eq] at hdvd
      refine ⟨c, b, hc, hb, Or.inr ?_⟩
      have h1 : 8 * c * b = 8 * b * c := by ring
      have h2 : c + 2 * p * b = 2 * p * b + 1 * c := by ring
      have h3 : 2 * p * c * b = 2 * p * b * c := by ring
      rwa [h1, h2, h3]

/-- Universal 2-Variable `4 ∣ (n + r) ∧ (4 * r * c - (n + r)) ∣ n * (n + r) * c` Sufficiency Theorem
for all `n ≥ 1`!
Setting `b = (n + r) / 4`, `4 * r * c - (n + r) = 4 * (4 * b * c - (b + n * c))` divides
`n * (n + r) * c = 4 * n * b * c`, hence `(4 * b * c - (b + n * c)) ∣ n * b * c`! -/
theorem hasPosSol_of_four_dvd_add_and_four_rc_sub_dvd
    {n r c : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) (hc : 1 ≤ c)
    (h4 : 4 ∣ (n + r)) (hdvd : (4 * r * c - (n + r)) ∣ n * (n + r) * c) :
    HasPosSol n := by
  rcases h4 with ⟨b, hb_eq⟩
  have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
  rcases hdvd with ⟨z, hz_eq⟩
  have hsub_eq : 4 * r * c - (n + r) = 4 * (4 * b * c - (b + n * c)) := by
    have hrc : 4 * r * c + 4 * (n * c) = 4 * (4 * b * c) := by
      calc 4 * r * c + 4 * (n * c) = 4 * ((n + r) * c) := by ring
        _ = 4 * ((4 * b) * c) := by rw [hb_eq]
        _ = 4 * (4 * b * c) := by ring
    omega
  have hrhs_eq : n * (n + r) * c = 4 * (n * b * c) := by
    calc n * (n + r) * c = n * (4 * b) * c := by rw [hb_eq]
      _ = 4 * (n * b * c) := by ring
  rw [hsub_eq, hrhs_eq] at hz_eq
  have hz_eq' : (4 * b * c - (b + n * c)) * z = n * b * c := by linarith
  exact hasPosSol_of_four_bc_sub_dvd_nbc hn hb_pos hc ⟨z, hz_eq'.symm⟩

/-- Pure 2-Variable `4 ∣ (p + r) ∧ (4 * r * c - (p + r)) ∣ p * (p + r) * c` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_four_dvd_add_and_four_rc_sub_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧
      4 ∣ (p + r) ∧ (4 * r * c - (p + r)) ∣ p * (p + r) * c := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_four_bc_sub_dvd_pbc_prime hp hp2] at hsol
    rcases hsol with ⟨b, c, hb, hc, ⟨z, hz_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z = 0 := by rw [hD0]; ring
        omega
      omega
    have h4bc : b + p * c + D = 4 * b * c := by omega
    have hlt : p < 4 * b := by
      by_contra hle
      have : 4 * b * c ≤ p * c := Nat.mul_le_mul_right c (by omega)
      omega
    refine ⟨4 * b - p, c, by omega, hc, ⟨b, by omega⟩, ⟨z, ?_⟩⟩
    have hsub_eq : 4 * (4 * b - p) * c - (p + (4 * b - p)) = 4 * D := by
      have hrc : 4 * (4 * b - p) * c = 4 * (4 * b * c - p * c) := by
        calc 4 * (4 * b - p) * c = 4 * ((4 * b - p) * c) := by ring
          _ = 4 * ((4 * b) * c - p * c) := by rw [Nat.sub_mul (4 * b) p c]
          _ = 4 * (4 * b * c - p * c) := by ring_nf
      omega
    have hrhs_eq : p * (p + (4 * b - p)) * c = 4 * (p * b * c) := by
      have : p + (4 * b - p) = 4 * b := by omega
      rw [this]
      ring
    rw [hsub_eq, hrhs_eq, hz_eq]
    ring
  · rintro ⟨r, c, hr, hc, h4, hdvd⟩
    exact hasPosSol_of_four_dvd_add_and_four_rc_sub_dvd hp_pos hr hc h4 hdvd

/-- Pure 2-Variable `4 ∣ (p + r) ∧ (r * (4 * c - 1) - p) ∣ p * (p + r) * c` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_four_dvd_add_and_mul_four_c_sub_one_sub_p_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧
      4 ∣ (p + r) ∧ (r * (4 * c - 1) - p) ∣ p * (p + r) * c := by
  rw [hasPosSol_iff_four_dvd_add_and_four_rc_sub_dvd_prime hp hp2]
  constructor
  · rintro ⟨r, c, hr, hc, h4, hdvd⟩
    have heq : r * (4 * c - 1) - p = 4 * r * c - (p + r) := by
      have : r * (4 * c - 1) = 4 * r * c - r := by
        calc r * (4 * c - 1) = r * (4 * c) - r * 1 := Nat.mul_sub_left_distrib r (4 * c) 1
          _ = 4 * r * c - r := by ring_nf
      omega
    exact ⟨r, c, hr, hc, h4, heq.symm ▸ hdvd⟩
  · rintro ⟨r, c, hr, hc, h4, hdvd⟩
    have heq : r * (4 * c - 1) - p = 4 * r * c - (p + r) := by
      have : r * (4 * c - 1) = 4 * r * c - r := by
        calc r * (4 * c - 1) = r * (4 * c) - r * 1 := Nat.mul_sub_left_distrib r (4 * c) 1
          _ = 4 * r * c - r := by ring_nf
      omega
    exact ⟨r, c, hr, hc, h4, heq ▸ hdvd⟩

/-- Pure 2-Variable Bilinear `((4 * c - 1) * b - p * c) ∣ p * b * c` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_four_c_sub_one_mul_b_sub_pc_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
      ((4 * c - 1) * b - p * c) ∣ p * b * c := by
  rw [hasPosSol_iff_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, hdvd⟩
    have heq : (4 * c - 1) * b - p * c = 4 * b * c - (b + p * c) := by
      have : (4 * c - 1) * b = 4 * b * c - b := by
        calc (4 * c - 1) * b = 4 * c * b - 1 * b := Nat.sub_mul (4 * c) 1 b
          _ = 4 * b * c - b := by ring_nf
      omega
    exact ⟨b, c, hb, hc, heq.symm ▸ hdvd⟩
  · rintro ⟨b, c, hb, hc, hdvd⟩
    have heq : (4 * c - 1) * b - p * c = 4 * b * c - (b + p * c) := by
      have : (4 * c - 1) * b = 4 * b * c - b := by
        calc (4 * c - 1) * b = 4 * c * b - 1 * b := Nat.sub_mul (4 * c) 1 b
          _ = 4 * b * c - b := by ring_nf
      omega
    exact ⟨b, c, hb, hc, heq ▸ hdvd⟩

/-- Pure 2-Variable Bilinear `((4 * b - p) * c - b) ∣ p * b * c` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_four_b_sub_p_mul_c_sub_b_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
      ((4 * b - p) * c - b) ∣ p * b * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, ⟨z, hz_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * b := by
      by_contra hle
      have : 4 * b * c ≤ p * c := Nat.mul_le_mul_right c (by omega)
      omega
    have heq : (4 * b - p) * c - b = D := by
      have : (4 * b - p) * c = 4 * b * c - p * c := by
        calc (4 * b - p) * c = (4 * b) * c - p * c := Nat.sub_mul (4 * b) p c
          _ = 4 * b * c - p * c := by ring_nf
      omega
    exact ⟨b, c, hb, hc, heq.symm ▸ ⟨z, hz_eq⟩⟩
  · rintro ⟨b, c, hb, hc, ⟨z, hz_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := (4 * b - p) * c - b
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z = 0 := by rw [hD0]; ring
        omega
      omega
    have heq : 4 * b * c - (b + p * c) = D := by
      have : (4 * b - p) * c = 4 * b * c - p * c := by
        calc (4 * b - p) * c = (4 * b) * c - p * c := Nat.sub_mul (4 * b) p c
          _ = 4 * b * c - p * c := by ring_nf
      omega
    exact ⟨b, c, hb, hc, heq.symm ▸ ⟨z, hz_eq⟩⟩

/-- Universal 2-Variable Factor-8 `(8 * x * y - n * (x + y)) ∣ 2 * n * x * y` Sufficiency Theorem
for all `n ≥ 1`!
Setting `X = 2 * x` and `Y = 2 * y`, `4 * X * Y - n * (X + Y) = 2 * (8 * x * y - n * (x + y))`
divides `n * X * Y = 4 * n * x * y`, giving `HasPosSol n`! -/
theorem hasPosSol_of_eight_mul_sub_dvd_two_nxy
    {n x y : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hdvd : (8 * x * y - n * (x + y)) ∣ 2 * n * x * y) :
    HasPosSol n := by
  rcases hdvd with ⟨z, hz_eq⟩
  rw [hasPosSol_iff_four_mul_sub_dvd_nxy hn]
  refine ⟨2 * x, 2 * y, by omega, by omega, ⟨z, ?_⟩⟩
  have hsub : 4 * (2 * x) * (2 * y) - n * (2 * x + 2 * y) = 2 * (8 * x * y - n * (x + y)) := by
    have h1 : 4 * (2 * x) * (2 * y) = 2 * (8 * x * y) := by ring
    have h2 : n * (2 * x + 2 * y) = 2 * (n * (x + y)) := by ring
    rw [h1, h2, ← Nat.mul_sub_left_distrib]
  rw [hsub]
  calc n * (2 * x) * (2 * y) = 2 * (2 * n * x * y) := by ring
    _ = 2 * ((8 * x * y - n * (x + y)) * z) := by rw [hz_eq]
    _ = 2 * (8 * x * y - n * (x + y)) * z := by ring

/-- Universal 2-Variable Factor-8 `(8 * x * y - n * (x + y)) ∣ 2 * n * x * y` Equivalence
for all odd `n` (`n % 2 = 1`)!
Since at least two of the three denominators `x, y, z` in `4 / n = 1 / x + 1 / y + 1 / z` must be even
when `n` is odd, `HasPosSol n` holds if and only if there exist `x₁, y₁ ≥ 1` with
`(8 * x₁ * y₁ - n * (x₁ + y₁)) ∣ 2 * n * x₁ * y₁`! -/
theorem hasPosSol_iff_eight_mul_sub_dvd_two_nxy
    {n : ℕ} (hn2 : n % 2 = 1) :
    HasPosSol n ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
      (8 * x * y - n * (x + y)) ∣ 2 * n * x * y := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    rcases hsol with ⟨x, y, z, hx, hy, hz, heq⟩
    have htwo_even : (x % 2 = 0 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ z % 2 = 0) ∨ (y % 2 = 0 ∧ z % 2 = 0) := by
      by_contra hnot
      obtain ⟨kn, hkn⟩ : 2 ∣ n - 1 := by omega
      have hn_e : n = 2 * kn + 1 := by omega
      have hlhs : (4 * x * y * z) % 2 = 0 := by
        have : 4 * x * y * z = 2 * (2 * x * y * z) := by ring
        omega
      rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1 <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1 <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
      · omega
      · omega
      · omega
      · obtain ⟨kx, hkx⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx0
        obtain ⟨ky, hky⟩ : 2 ∣ y - 1 := by omega
        obtain ⟨kz, hkz⟩ : 2 ∣ z - 1 := by omega
        have hy_e : y = 2 * ky + 1 := by omega
        have hz_e : z = 2 * kz + 1 := by omega
        have hrhs : (n * (x * y + x * z + y * z)) % 2 = 1 := by
          have : n * (x * y + x * z + y * z) =
              2 * ((2 * kn + 1) * (kx * (2 * ky + 1) + kx * (2 * kz + 1) + 2 * ky * kz + ky + kz) + kn) + 1 := by
            rw [hn_e, hkx, hy_e, hz_e]; ring
          omega
        omega
      · omega
      · obtain ⟨kx, hkx⟩ : 2 ∣ x - 1 := by omega
        obtain ⟨ky, hky⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy0
        obtain ⟨kz, hkz⟩ : 2 ∣ z - 1 := by omega
        have hx_e : x = 2 * kx + 1 := by omega
        have hz_e : z = 2 * kz + 1 := by omega
        have hrhs : (n * (x * y + x * z + y * z)) % 2 = 1 := by
          have : n * (x * y + x * z + y * z) =
              2 * ((2 * kn + 1) * (ky * (2 * kx + 1) + ky * (2 * kz + 1) + 2 * kx * kz + kx + kz) + kn) + 1 := by
            rw [hn_e, hx_e, hky, hz_e]; ring
          omega
        omega
      · obtain ⟨kx, hkx⟩ : 2 ∣ x - 1 := by omega
        obtain ⟨ky, hky⟩ : 2 ∣ y - 1 := by omega
        obtain ⟨kz, hkz⟩ : 2 ∣ z := Nat.dvd_of_mod_eq_zero hz0
        have hx_e : x = 2 * kx + 1 := by omega
        have hy_e : y = 2 * ky + 1 := by omega
        have hrhs : (n * (x * y + x * z + y * z)) % 2 = 1 := by
          have : n * (x * y + x * z + y * z) =
              2 * ((2 * kn + 1) * (kz * (2 * kx + 1) + kz * (2 * ky + 1) + 2 * kx * ky + kx + ky) + kn) + 1 := by
            rw [hn_e, hx_e, hy_e, hkz]; ring
          omega
        omega
      · obtain ⟨kx, hkx⟩ : 2 ∣ x - 1 := by omega
        obtain ⟨ky, hky⟩ : 2 ∣ y - 1 := by omega
        obtain ⟨kz, hkz⟩ : 2 ∣ z - 1 := by omega
        have hx_e : x = 2 * kx + 1 := by omega
        have hy_e : y = 2 * ky + 1 := by omega
        have hz_e : z = 2 * kz + 1 := by omega
        have hrhs : (n * (x * y + x * z + y * z)) % 2 = 1 := by
          have : n * (x * y + x * z + y * z) =
              2 * ((2 * kn + 1) * (2 * kx * ky + 2 * kx * kz + 2 * ky * kz + 2 * kx + 2 * ky + 2 * kz + 1) + kn) + 1 := by
            rw [hn_e, hx_e, hy_e, hz_e]; ring
          omega
        omega
    have haux : ∀ u v w : ℕ, 1 ≤ u → 1 ≤ v → 1 ≤ w →
        4 * u * v * w = n * (u * v + u * w + v * w) →
        u % 2 = 0 → v % 2 = 0 →
        ∃ x₁ y₁ : ℕ, 1 ≤ x₁ ∧ 1 ≤ y₁ ∧ (8 * x₁ * y₁ - n * (x₁ + y₁)) ∣ 2 * n * x₁ * y₁ := by
      intro u v w hu hv hw huvw hu2 hv2
      obtain ⟨x₁, hx₁_eq⟩ : 2 ∣ u := Nat.dvd_of_mod_eq_zero hu2
      obtain ⟨y₁, hy₁_eq⟩ : 2 ∣ v := Nat.dvd_of_mod_eq_zero hv2
      have hx₁_pos : 1 ≤ x₁ := by rcases x₁ with _ | x₁ <;> omega
      have hy₁_pos : 1 ≤ y₁ := by rcases y₁ with _ | y₁ <;> omega
      have h1 : (8 * x₁ * y₁) * w = (n * (x₁ + y₁)) * w + 2 * n * x₁ * y₁ := by
        have h2 : 2 * ((8 * x₁ * y₁) * w) = 2 * ((n * (x₁ + y₁)) * w + 2 * n * x₁ * y₁) := by
          calc 2 * ((8 * x₁ * y₁) * w) = 4 * (2 * x₁) * (2 * y₁) * w := by ring
            _ = 4 * u * v * w := by rw [← hx₁_eq, ← hy₁_eq]
            _ = n * (u * v + u * w + v * w) := huvw
            _ = n * ((2 * x₁) * (2 * y₁) + (2 * x₁) * w + (2 * y₁) * w) := by rw [hx₁_eq, hy₁_eq]
            _ = 2 * ((n * (x₁ + y₁)) * w + 2 * n * x₁ * y₁) := by ring
        linarith
      have hle : n * (x₁ + y₁) ≤ 8 * x₁ * y₁ := by
        by_contra hlt
        have h0 : (8 * x₁ * y₁) * w < (n * (x₁ + y₁)) * w :=
          Nat.mul_lt_mul_of_pos_right (by omega) hw
        omega
      refine ⟨x₁, y₁, hx₁_pos, hy₁_pos, ⟨w, ?_⟩⟩
      calc 2 * n * x₁ * y₁ = ((n * (x₁ + y₁)) * w + 2 * n * x₁ * y₁) - (n * (x₁ + y₁)) * w :=
          (Nat.add_sub_cancel_left _ _).symm
        _ = (8 * x₁ * y₁) * w - (n * (x₁ + y₁)) * w := by rw [← h1]
        _ = (8 * x₁ * y₁ - n * (x₁ + y₁)) * w := (Nat.sub_mul _ _ _).symm
    rcases htwo_even with ⟨hx2, hy2⟩ | ⟨hx2, hz2⟩ | ⟨hy2, hz2⟩
    · exact haux x y z hx hy hz heq hx2 hy2
    · refine haux x z y hx hz hy ?_ hx2 hz2
      calc 4 * x * z * y = 4 * x * y * z := by ring
        _ = n * (x * y + x * z + y * z) := heq
        _ = n * (x * z + x * y + z * y) := by ring
    · refine haux y z x hy hz hx ?_ hy2 hz2
      calc 4 * y * z * x = 4 * x * y * z := by ring
        _ = n * (x * y + x * z + y * z) := heq
        _ = n * (y * z + y * x + z * x) := by ring
  · rintro ⟨x, y, hx, hy, hdvd⟩
    exact hasPosSol_of_eight_mul_sub_dvd_two_nxy hn hx hy hdvd

/-- Universal Coprime 2-Variable `(4 * b * c - (b + n * c)) ∣ n * b * b` Sufficiency Theorem
for all `n ≥ 1`!
Notice that the dividend `n * b * b` is completely independent of `c`!
When `Nat.Coprime b n` and `D = 4 * b * c - (b + n * c)` divides `n * b * b`, we have
`(4 * b - n) * c = D + b`, so `gcd(D, 4 * b - n) ∣ gcd(b, n) = 1`, and since
`(4 * b - n) * (n * b * c) = n * b * D + n * b * b`, Euclid's lemma yields `D ∣ n * b * c`! -/
theorem hasPosSol_of_coprime_and_four_bc_sub_dvd_n_mul_sq
    {n b c : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcop : Nat.Coprime b n) (hdvd : (4 * b * c - (b + n * c)) ∣ n * b * b) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have hnbb_pos : 1 ≤ n * b * b := Nat.mul_pos (Nat.mul_pos hn hb) hb
  set D := 4 * b * c - (b + n * c)
  have hD_pos : 1 ≤ D := by
    have : D ≠ 0 := by
      intro hD0
      have : D * q = 0 := by rw [hD0]; ring
      omega
    omega
  have h4bc : D + b + n * c = 4 * b * c := by omega
  have hlt : n < 4 * b := by
    by_contra hle
    have : 4 * b * c ≤ n * c := Nat.mul_le_mul_right c (by omega)
    omega
  have hDb : (4 * b - n) * c = D + b := by
    calc (4 * b - n) * c = (4 * b) * c - n * c := Nat.sub_mul (4 * b) n c
      _ = 4 * b * c - n * c := by ring_nf
      _ = D + b := by omega
  have hcop_D : Nat.Coprime D (4 * b - n) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd D (4 * b - n)
    have hg_D : g ∣ D := Nat.gcd_dvd_left D (4 * b - n)
    have hg_r : g ∣ 4 * b - n := Nat.gcd_dvd_right D (4 * b - n)
    have hg_rc : g ∣ (4 * b - n) * c := dvd_mul_of_dvd_left hg_r c
    rw [hDb] at hg_rc
    have hg_b : g ∣ b := (Nat.dvd_add_right hg_D).mp hg_rc
    have hg_4b : g ∣ 4 * b := by
      have : 4 * b = b * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_b 4
    have h4b_eq : (4 * b - n) + n = 4 * b := by omega
    rw [← h4b_eq] at hg_4b
    have hg_n : g ∣ n := (Nat.dvd_add_right hg_r).mp hg_4b
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_b hg_n)
  have hdvd_mul : D ∣ (4 * b - n) * (n * b * c) := by
    refine ⟨n * b + q, ?_⟩
    calc (4 * b - n) * (n * b * c) = n * b * ((4 * b - n) * c) := by ring
      _ = n * b * (D + b) := by rw [hDb]
      _ = D * (n * b) + n * b * b := by ring
      _ = D * (n * b) + D * q := by rw [hq_eq]
      _ = D * (n * b + q) := by ring
  have hdvd_nbc : D ∣ n * b * c := hcop_D.dvd_of_dvd_mul_left hdvd_mul
  exact hasPosSol_of_four_bc_sub_dvd_nbc hn hb hc hdvd_nbc

/-- Universal Coprime Divisor-of-`n * b^2` Sufficiency Theorem for all `n ≥ 1`:
If `Nat.Coprime b n`, `n < 4 * b`, `D ∣ n * b * b`, and `(4 * b - n) ∣ D + b`,
then `HasPosSol n`! -/
theorem hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_b_sub_n_dvd
    {n b D : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (_hD : 1 ≤ D)
    (hcop : Nat.Coprime b n)
    (hdvd1 : D ∣ n * b * b) (hdvd2 : (4 * b - n) ∣ D + b) :
    HasPosSol n := by
  rcases hdvd2 with ⟨c, hc_eq⟩
  have h4b_pos : 1 ≤ 4 * b - n := by
    rcases H : 4 * b - n with _ | r
    · rw [H, zero_mul] at hc_eq
      omega
    · omega
  have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
  have hD_eq : 4 * b * c - (b + n * c) = D := by
    have : 4 * b * c - n * c = D + b := by
      calc 4 * b * c - n * c = (4 * b) * c - n * c := by ring_nf
        _ = (4 * b - n) * c := (Nat.sub_mul (4 * b) n c).symm
        _ = D + b := hc_eq.symm
    omega
  exact hasPosSol_of_coprime_and_four_bc_sub_dvd_n_mul_sq hn hb hc_pos hcop (hD_eq.symm ▸ hdvd1)

/-- Complete 2-Variable `(4 * b * c - (b + p * c)) ∣ p * b * b` Equivalence for any odd prime `p`!
Notice that the right-hand side `p * b * b` of the divisibility is completely independent of `c`! -/
theorem hasPosSol_iff_not_dvd_and_four_bc_sub_dvd_p_mul_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
      ¬ (p ∣ b) ∧ (4 * b * c - (b + p * c)) ∣ p * b * b := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly p hp_pos] at hsol
    rcases hsol with ⟨x, y, z, hx, hy, hz, heq⟩
    have hp_dvd_xyz : p ∣ x ∨ p ∣ y ∨ p ∣ z := by
      have hp4 : p ∣ 4 * x * y * z := ⟨x * y + x * z + y * z, heq⟩
      have hcop4 : Nat.Coprime p 4 := by
        have hcop2 : Nat.Coprime p 2 := by
          rw [hp.coprime_iff_not_dvd]
          intro hp_dvd_2
          have := Nat.le_of_dvd (by omega) hp_dvd_2
          have := hp.two_le
          omega
        exact hcop2.mul_right hcop2
      have hpxyz : p ∣ x * y * z := by
        have : 4 * x * y * z = 4 * (x * y * z) := by ring
        rw [this] at hp4
        exact hcop4.dvd_of_dvd_mul_left hp4
      rcases hp.dvd_mul.mp hpxyz with hpxy | hpz
      · rcases hp.dvd_mul.mp hpxy with hpx | hpy
        · exact Or.inl hpx
        · exact Or.inr (Or.inl hpy)
      · exact Or.inr (Or.inr hpz)
    have hnot_all_dvd : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
      rintro ⟨⟨x₀, rfl⟩, ⟨y₀, rfl⟩, ⟨z₀, rfl⟩⟩
      have hx₀ : 1 ≤ x₀ := by rcases x₀ with _ | x₀ <;> omega
      have hy₀ : 1 ≤ y₀ := by rcases y₀ with _ | y₀ <;> omega
      have hz₀ : 1 ≤ z₀ := by rcases z₀ with _ | z₀ <;> omega
      have h1 : x₀ * y₀ ≤ x₀ * y₀ * z₀ := by
        calc x₀ * y₀ = (x₀ * y₀) * 1 := (mul_one _).symm
          _ ≤ (x₀ * y₀) * z₀ := Nat.mul_le_mul_left _ hz₀
      have h2 : x₀ * z₀ ≤ x₀ * y₀ * z₀ := by
        calc x₀ * z₀ = (x₀ * z₀) * 1 := (mul_one _).symm
          _ ≤ (x₀ * z₀) * y₀ := Nat.mul_le_mul_left _ hy₀
          _ = x₀ * y₀ * z₀ := by ring
      have h3 : y₀ * z₀ ≤ x₀ * y₀ * z₀ := by
        calc y₀ * z₀ = (y₀ * z₀) * 1 := (mul_one _).symm
          _ ≤ (y₀ * z₀) * x₀ := Nat.mul_le_mul_left _ hx₀
          _ = x₀ * y₀ * z₀ := by ring
      have h4 : 1 ≤ x₀ * y₀ * z₀ := Nat.mul_pos (Nat.mul_pos hx₀ hy₀) hz₀
      have heq0 : p * p * p * (4 * (x₀ * y₀ * z₀)) =
          p * p * p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) := by
        calc p * p * p * (4 * (x₀ * y₀ * z₀))
            = 4 * (p * x₀) * (p * y₀) * (p * z₀) := by ring
          _ = p * ((p * x₀) * (p * y₀) + (p * x₀) * (p * z₀) + (p * y₀) * (p * z₀)) := heq
          _ = p * p * p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) := by ring
      have hp3_pos : 1 ≤ p * p * p := Nat.mul_pos (Nat.mul_pos hp_pos hp_pos) hp_pos
      have heq1 : 4 * (x₀ * y₀ * z₀) = x₀ * y₀ + x₀ * z₀ + y₀ * z₀ :=
        Nat.eq_of_mul_eq_mul_left hp3_pos heq0
      omega
    have haux : ∀ u v w : ℕ, 1 ≤ u → 1 ≤ v → 1 ≤ w →
        4 * u * v * w = p * (u * v + u * w + v * w) →
        ¬ (p ∣ u) → p ∣ v →
        ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ ¬ (p ∣ b) ∧ (4 * b * c - (b + p * c)) ∣ p * b * b := by
      intro u v w hu _hv hw huvw hnu hpv
      rcases hpv with ⟨c, rfl⟩
      have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have h1 : (4 * u * c) * w = (u + p * c) * w + p * u * c := by
        have hp_mul : p * ((4 * u * c) * w) = p * ((u + p * c) * w + p * u * c) := by
          calc p * ((4 * u * c) * w) = 4 * u * (p * c) * w := by ring
            _ = p * (u * (p * c) + u * w + (p * c) * w) := huvw
            _ = p * ((u + p * c) * w + p * u * c) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos hp_mul
      have hle : u + p * c ≤ 4 * u * c := by
        by_contra hlt
        have h0 : (4 * u * c) * w < (u + p * c) * w :=
          Nat.mul_lt_mul_of_pos_right (by omega) hw
        omega
      set D := 4 * u * c - (u + p * c)
      have hDw : D * w = p * u * c := by
        calc D * w = (4 * u * c) * w - (u + p * c) * w := Nat.sub_mul _ _ _
          _ = ((u + p * c) * w + p * u * c) - (u + p * c) * w := by rw [h1]
          _ = p * u * c := Nat.add_sub_cancel_left _ _
      have hpuc_pos : 1 ≤ p * u * c := Nat.mul_pos (Nat.mul_pos hp_pos hu) hc_pos
      have hD_pos : 1 ≤ D := by
        have : D ≠ 0 := by
          intro hD0
          have : D * w = 0 := by rw [hD0]; ring
          omega
        omega
      have hlt_p : p < 4 * u := by
        by_contra hle_p
        have : 4 * u * c ≤ p * c := Nat.mul_le_mul_right c (by omega)
        omega
      have hDu : (4 * u - p) * c = D + u := by
        calc (4 * u - p) * c = (4 * u) * c - p * c := Nat.sub_mul (4 * u) p c
          _ = 4 * u * c - p * c := by ring_nf
          _ = D + u := by omega
      have hprod : D * ((4 * u - p) * w) = D * (p * u) + p * u * u := by
        calc D * ((4 * u - p) * w) = (4 * u - p) * (D * w) := by ring
          _ = (4 * u - p) * (p * u * c) := by rw [hDw]
          _ = p * u * ((4 * u - p) * c) := by ring
          _ = p * u * (D + u) := by rw [hDu]
          _ = D * (p * u) + p * u * u := by ring
      have hle_w : p * u ≤ (4 * u - p) * w := by
        by_contra hlt_w
        have h0 : D * ((4 * u - p) * w) < D * (p * u) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hD_pos
        omega
      refine ⟨u, c, hu, hc_pos, hnu, ⟨(4 * u - p) * w - p * u, ?_⟩⟩
      calc p * u * u = (D * (p * u) + p * u * u) - D * (p * u) :=
          (Nat.add_sub_cancel_left _ _).symm
        _ = D * ((4 * u - p) * w) - D * (p * u) := by rw [← hprod]
        _ = D * ((4 * u - p) * w - p * u) := (Nat.mul_sub_left_distrib _ _ _).symm
    by_cases hpx : p ∣ x <;> by_cases hpy : p ∣ y <;> by_cases hpz : p ∣ z
    · exact False.elim (hnot_all_dvd ⟨hpx, hpy, hpz⟩)
    · refine haux z x y hz hx hy ?_ hpz hpx
      calc 4 * z * x * y = 4 * x * y * z := by ring
        _ = p * (x * y + x * z + y * z) := heq
        _ = p * (z * x + z * y + x * y) := by ring
    · refine haux y x z hy hx hz ?_ hpy hpx
      calc 4 * y * x * z = 4 * x * y * z := by ring
        _ = p * (x * y + x * z + y * z) := heq
        _ = p * (y * x + y * z + x * z) := by ring
    · refine haux y x z hy hx hz ?_ hpy hpx
      calc 4 * y * x * z = 4 * x * y * z := by ring
        _ = p * (x * y + x * z + y * z) := heq
        _ = p * (y * x + y * z + x * z) := by ring
    · exact haux x y z hx hy hz heq hpx hpy
    · exact haux x y z hx hy hz heq hpx hpy
    · refine haux x z y hx hz hy ?_ hpx hpz
      calc 4 * x * z * y = 4 * x * y * z := by ring
        _ = p * (x * y + x * z + y * z) := heq
        _ = p * (x * z + x * y + z * y) := by ring
    · rcases hp_dvd_xyz with hpx' | hpy' | hpz'
      · exact False.elim (hpx hpx')
      · exact False.elim (hpy hpy')
      · exact False.elim (hpz hpz')
  · rintro ⟨b, c, hb, hc, hnb, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    exact hasPosSol_of_coprime_and_four_bc_sub_dvd_n_mul_sq hp_pos hb hc hcop hdvd

/-- Complete Unified Divisor-of-`p * b^2` Equivalence for any odd prime `p`:
`HasPosSol p` holds if and only if there exist `b, D ≥ 1` with `¬ (p ∣ b)`,
`D ∣ p * b * b`, and `(4 * b - p) ∣ D + b`!
This single condition unifies both Type II (`D ∣ b^2`) and Type I (`p ∣ D`) divisor-pair solutions! -/
theorem hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_b_sub_p_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b D : ℕ, 1 ≤ b ∧ 1 ≤ D ∧
      ¬ (p ∣ b) ∧ D ∣ p * b * b ∧ (4 * b - p) ∣ D + b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_bc_sub_dvd_p_mul_sq_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, hnb, ⟨q, hq_eq⟩⟩
    have hpbb_pos : 1 ≤ p * b * b := Nat.mul_pos (Nat.mul_pos hp_pos hb) hb
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * q = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * b := by
      by_contra hle
      have : 4 * b * c ≤ p * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hDb : D + b = (4 * b - p) * c := by
      have : (4 * b - p) * c = 4 * b * c - p * c := by
        calc (4 * b - p) * c = (4 * b) * c - p * c := Nat.sub_mul (4 * b) p c
          _ = 4 * b * c - p * c := by ring_nf
      omega
    exact ⟨b, D, hb, hD_pos, hnb, ⟨q, hq_eq⟩, ⟨c, hDb⟩⟩
  · rintro ⟨b, D, hb, _hD, hnb, hdvd1, ⟨c, hc_eq⟩⟩
    have h4b_pos : 1 ≤ 4 * b - p := by
      rcases H : 4 * b - p with _ | r
      · rw [H, zero_mul] at hc_eq
        omega
      · omega
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hD_eq : 4 * b * c - (b + p * c) = D := by
      have : (4 * b - p) * c = 4 * b * c - p * c := by
        calc (4 * b - p) * c = (4 * b) * c - p * c := Nat.sub_mul (4 * b) p c
          _ = 4 * b * c - p * c := by ring_nf
      omega
    exact ⟨b, c, hb, hc_pos, hnb, hD_eq.symm ▸ hdvd1⟩

/-- Universal Dual Coprime `(4 * b * c - (b + n * c)) ∣ n * n * c * c` Sufficiency Theorem
for all `n ≥ 1`!
Notice that the dividend `n * n * c * c` is completely independent of `b`!
When `Nat.Coprime (4 * c - 1) n` and `D = 4 * b * c - (b + n * c)` divides `n * n * c * c`,
we have `(4 * c - 1) * b = D + n * c`, so `gcd(D, 4 * c - 1) = gcd(n * c, 4 * c - 1) = 1`,
and since `(4 * c - 1) * (n * b * c) = n * c * D + n * n * c * c`, Euclid's lemma yields `D ∣ n * b * c`! -/
theorem hasPosSol_of_coprime_four_c_sub_one_and_four_bc_sub_dvd_sq
    {n b c : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hcop : Nat.Coprime (4 * c - 1) n)
    (hdvd : (4 * b * c - (b + n * c)) ∣ n * n * c * c) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have hnncc_pos : 1 ≤ n * n * c * c :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn hn) hc) hc
  set D := 4 * b * c - (b + n * c)
  have hD_pos : 1 ≤ D := by
    have : D ≠ 0 := by
      intro hD0
      have : D * q = 0 := by rw [hD0]; ring
      omega
    omega
  have h4bc : D + b + n * c = 4 * b * c := by omega
  have hDnc : (4 * c - 1) * b = D + n * c := by
    calc (4 * c - 1) * b = (4 * c) * b - 1 * b := Nat.sub_mul (4 * c) 1 b
      _ = 4 * b * c - b := by ring_nf
      _ = D + n * c := by omega
  have hcop_c : Nat.Coprime (4 * c - 1) c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * c - 1) c
    have hg1 : g ∣ 4 * c - 1 := Nat.gcd_dvd_left (4 * c - 1) c
    have hg2 : g ∣ c := Nat.gcd_dvd_right (4 * c - 1) c
    have hg4c : g ∣ 4 * c := by
      have : 4 * c = c * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg2 4
    have h4c_eq : (4 * c - 1) + 1 = 4 * c := by omega
    rw [← h4c_eq] at hg4c
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg4c)
  have hcop_nc : Nat.Coprime (4 * c - 1) (n * c) := hcop.mul_right hcop_c
  have hcop_D : Nat.Coprime D (4 * c - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd D (4 * c - 1)
    have hg_D : g ∣ D := Nat.gcd_dvd_left D (4 * c - 1)
    have hg_s : g ∣ 4 * c - 1 := Nat.gcd_dvd_right D (4 * c - 1)
    have hg_sb : g ∣ (4 * c - 1) * b := dvd_mul_of_dvd_left hg_s b
    rw [hDnc] at hg_sb
    have hg_nc : g ∣ n * c := (Nat.dvd_add_right hg_D).mp hg_sb
    exact Nat.dvd_one.mp (hcop_nc.gcd_eq_one ▸ Nat.dvd_gcd hg_s hg_nc)
  have hdvd_mul : D ∣ (4 * c - 1) * (n * b * c) := by
    refine ⟨n * c + q, ?_⟩
    calc (4 * c - 1) * (n * b * c) = n * c * ((4 * c - 1) * b) := by ring
      _ = n * c * (D + n * c) := by rw [hDnc]
      _ = D * (n * c) + n * n * c * c := by ring
      _ = D * (n * c) + D * q := by rw [hq_eq]
      _ = D * (n * c + q) := by ring
  have hdvd_nbc : D ∣ n * b * c := hcop_D.dvd_of_dvd_mul_left hdvd_mul
  exact hasPosSol_of_four_bc_sub_dvd_nbc hn hb hc hdvd_nbc

/-- Universal Dual Coprime Divisor-of-`n^2 * c^2` Sufficiency Theorem for all `n ≥ 1`:
If `Nat.Coprime (4 * c - 1) n`, `D ∣ n * n * c * c`, and `(4 * c - 1) ∣ D + n * c`,
then `HasPosSol n`! -/
theorem hasPosSol_of_coprime_four_c_sub_one_and_dvd_sq_and_dvd
    {n c D : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (_hD : 1 ≤ D)
    (hcop : Nat.Coprime (4 * c - 1) n)
    (hdvd1 : D ∣ n * n * c * c) (hdvd2 : (4 * c - 1) ∣ D + n * c) :
    HasPosSol n := by
  rcases hdvd2 with ⟨b, hb_eq⟩
  have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
  have hD_eq : 4 * b * c - (b + n * c) = D := by
    have : 4 * b * c - b = D + n * c := by
      calc 4 * b * c - b = (4 * c) * b - 1 * b := by ring_nf
        _ = (4 * c - 1) * b := (Nat.sub_mul (4 * c) 1 b).symm
        _ = D + n * c := hb_eq.symm
    omega
  exact hasPosSol_of_coprime_four_c_sub_one_and_four_bc_sub_dvd_sq hn hb_pos hc hcop (hD_eq.symm ▸ hdvd1)

/-- Universal 2-Variable `(4 * x - n) ∣ D + n * x ∧ (4 * x - n) * D ∣ n * x * (D + n * x)` Equivalence
for all `n ≥ 1`!
Eliminating `y` via `(4 * x - n) * y = D + n * x` characterizes `HasPosSol n` for every `n ≥ 1`
in terms of `x` and `D` with zero coprimality assumptions! -/
theorem hasPosSol_iff_four_x_sub_n_dvd_and_mul_dvd
    {n : ℕ} (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ x D : ℕ, 1 ≤ x ∧ 1 ≤ D ∧
      (4 * x - n) ∣ D + n * x ∧ (4 * x - n) * D ∣ n * x * (D + n * x) := by
  rw [hasPosSol_iff_four_mul_sub_dvd_nxy hn]
  constructor
  · rintro ⟨x, y, hx, hy, ⟨z, hz_eq⟩⟩
    have hnxy_pos : 1 ≤ n * x * y := Nat.mul_pos (Nat.mul_pos hn hx) hy
    set D := 4 * x * y - n * (x + y)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z = 0 := by rw [hD0]; ring
        omega
      omega
    have h4xy : D + n * (x + y) = 4 * x * y := by omega
    have hlt : n < 4 * x := by
      by_contra hle
      have : 4 * x * y ≤ n * y := Nat.mul_le_mul_right y (by omega)
      have : n * (x + y) = n * x + n * y := by ring
      omega
    have hDnx : D + n * x = (4 * x - n) * y := by
      have : (4 * x - n) * y = 4 * x * y - n * y := by
        calc (4 * x - n) * y = (4 * x) * y - n * y := Nat.sub_mul (4 * x) n y
          _ = 4 * x * y - n * y := by ring_nf
      have : n * (x + y) = n * x + n * y := by ring
      omega
    refine ⟨x, D, hx, hD_pos, ⟨y, hDnx⟩, ⟨z, ?_⟩⟩
    calc n * x * (D + n * x) = n * x * ((4 * x - n) * y) := by rw [hDnx]
      _ = (4 * x - n) * (n * x * y) := by ring
      _ = (4 * x - n) * (D * z) := by rw [hz_eq]
      _ = (4 * x - n) * D * z := by ring
  · rintro ⟨x, D, hx, _hD, ⟨y, hy_eq⟩, ⟨z, hz_eq⟩⟩
    have h4x_pos : 1 ≤ 4 * x - n := by
      rcases H : 4 * x - n with _ | r
      · rw [H, zero_mul] at hy_eq
        have : 1 ≤ n * x := Nat.mul_pos hn hx
        omega
      · omega
    have hy_pos : 1 ≤ y := by
      rcases y with _ | y
      · rw [mul_zero] at hy_eq
        have : 1 ≤ n * x := Nat.mul_pos hn hx
        omega
      · omega
    have hD_eq : 4 * x * y - n * (x + y) = D := by
      have : (4 * x - n) * y = 4 * x * y - n * y := by
        calc (4 * x - n) * y = (4 * x) * y - n * y := Nat.sub_mul (4 * x) n y
          _ = 4 * x * y - n * y := by ring_nf
      have : n * (x + y) = n * x + n * y := by ring
      omega
    have hmul : (4 * x - n) * (D * z) = (4 * x - n) * (n * x * y) := by
      calc (4 * x - n) * (D * z) = (4 * x - n) * D * z := by ring
        _ = n * x * (D + n * x) := hz_eq.symm
        _ = n * x * ((4 * x - n) * y) := by rw [hy_eq]
        _ = (4 * x - n) * (n * x * y) := by ring
    have hz_eq' : D * z = n * x * y := Nat.eq_of_mul_eq_mul_left h4x_pos hmul
    exact ⟨x, y, hx, hy_pos, hD_eq.symm ▸ ⟨z, hz_eq'.symm⟩⟩

/-- Universal Coprimality-Free `(4 * b - n) ∣ D + b ∧ (4 * b - n) * D ∣ n * b * (D + b)`
Sufficiency Theorem for all `n ≥ 1`! -/
theorem hasPosSol_of_four_b_sub_n_dvd_and_mul_dvd
    {n b D : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (_hD : 1 ≤ D)
    (hdvd1 : (4 * b - n) ∣ D + b) (hdvd2 : (4 * b - n) * D ∣ n * b * (D + b)) :
    HasPosSol n := by
  rcases hdvd1 with ⟨c, hc_eq⟩
  rcases hdvd2 with ⟨z, hz_eq⟩
  have h4b_pos : 1 ≤ 4 * b - n := by
    rcases H : 4 * b - n with _ | r
    · rw [H, zero_mul] at hc_eq
      omega
    · omega
  have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
  have hD_eq : 4 * b * c - (b + n * c) = D := by
    have : (4 * b - n) * c = 4 * b * c - n * c := by
      calc (4 * b - n) * c = (4 * b) * c - n * c := Nat.sub_mul (4 * b) n c
        _ = 4 * b * c - n * c := by ring_nf
    omega
  have hmul : (4 * b - n) * (D * z) = (4 * b - n) * (n * b * c) := by
    calc (4 * b - n) * (D * z) = (4 * b - n) * D * z := by ring
      _ = n * b * (D + b) := hz_eq.symm
      _ = n * b * ((4 * b - n) * c) := by rw [hc_eq]
      _ = (4 * b - n) * (n * b * c) := by ring
  have hz_eq' : D * z = n * b * c := Nat.eq_of_mul_eq_mul_left h4b_pos hmul
  exact hasPosSol_of_four_bc_sub_dvd_nbc hn hb hc_pos (hD_eq.symm ▸ ⟨z, hz_eq'.symm⟩)

/-- Complete Coprimality-Free `(4 * b - p) ∣ D + b ∧ (4 * b - p) * D ∣ p * b * (D + b)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_four_b_sub_p_dvd_and_mul_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b D : ℕ, 1 ≤ b ∧ 1 ≤ D ∧
      (4 * b - p) ∣ D + b ∧ (4 * b - p) * D ∣ p * b * (D + b) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, ⟨z, hz_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * b := by
      by_contra hle
      have : 4 * b * c ≤ p * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hDb : D + b = (4 * b - p) * c := by
      have : (4 * b - p) * c = 4 * b * c - p * c := by
        calc (4 * b - p) * c = (4 * b) * c - p * c := Nat.sub_mul (4 * b) p c
          _ = 4 * b * c - p * c := by ring_nf
      omega
    refine ⟨b, D, hb, hD_pos, ⟨c, hDb⟩, ⟨z, ?_⟩⟩
    calc p * b * (D + b) = p * b * ((4 * b - p) * c) := by rw [hDb]
      _ = (4 * b - p) * (p * b * c) := by ring
      _ = (4 * b - p) * (D * z) := by rw [hz_eq]
      _ = (4 * b - p) * D * z := by ring
  · rintro ⟨b, D, hb, hD, hdvd1, hdvd2⟩
    rw [← hasPosSol_iff_four_bc_sub_dvd_pbc_prime hp hp2]
    exact hasPosSol_of_four_b_sub_n_dvd_and_mul_dvd hp_pos hb hD hdvd1 hdvd2

/-- Universal Coprimality-Free `(4 * c - 1) ∣ D + n * c ∧ (4 * c - 1) * D ∣ n * c * (D + n * c)`
Sufficiency Theorem for all `n ≥ 1`! -/
theorem hasPosSol_of_four_c_sub_one_dvd_and_mul_dvd
    {n c D : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (_hD : 1 ≤ D)
    (hdvd1 : (4 * c - 1) ∣ D + n * c) (hdvd2 : (4 * c - 1) * D ∣ n * c * (D + n * c)) :
    HasPosSol n := by
  rcases hdvd1 with ⟨b, hb_eq⟩
  rcases hdvd2 with ⟨z, hz_eq⟩
  have h4c_pos : 1 ≤ 4 * c - 1 := by omega
  have hb_pos : 1 ≤ b := by
    rcases b with _ | b
    · rw [mul_zero] at hb_eq
      have : 1 ≤ n * c := Nat.mul_pos hn hc
      omega
    · omega
  have hD_eq : 4 * b * c - (b + n * c) = D := by
    have : (4 * c - 1) * b = 4 * b * c - b := by
      calc (4 * c - 1) * b = (4 * c) * b - 1 * b := Nat.sub_mul (4 * c) 1 b
        _ = 4 * b * c - b := by ring_nf
    omega
  have hmul : (4 * c - 1) * (D * z) = (4 * c - 1) * (n * b * c) := by
    calc (4 * c - 1) * (D * z) = (4 * c - 1) * D * z := by ring
      _ = n * c * (D + n * c) := hz_eq.symm
      _ = n * c * ((4 * c - 1) * b) := by rw [hb_eq]
      _ = (4 * c - 1) * (n * b * c) := by ring
  have hz_eq' : D * z = n * b * c := Nat.eq_of_mul_eq_mul_left h4c_pos hmul
  exact hasPosSol_of_four_bc_sub_dvd_nbc hn hb_pos hc (hD_eq.symm ▸ ⟨z, hz_eq'.symm⟩)

/-- Complete Coprimality-Free `(4 * c - 1) ∣ D + p * c ∧ (4 * c - 1) * D ∣ p * c * (D + p * c)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_four_c_sub_one_dvd_and_mul_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ c D : ℕ, 1 ≤ c ∧ 1 ≤ D ∧
      (4 * c - 1) ∣ D + p * c ∧ (4 * c - 1) * D ∣ p * c * (D + p * c) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, ⟨z, hz_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z = 0 := by rw [hD0]; ring
        omega
      omega
    have hDpc : D + p * c = (4 * c - 1) * b := by
      have : (4 * c - 1) * b = 4 * b * c - b := by
        calc (4 * c - 1) * b = (4 * c) * b - 1 * b := Nat.sub_mul (4 * c) 1 b
          _ = 4 * b * c - b := by ring_nf
      omega
    refine ⟨c, D, hc, hD_pos, ⟨b, hDpc⟩, ⟨z, ?_⟩⟩
    calc p * c * (D + p * c) = p * c * ((4 * c - 1) * b) := by rw [hDpc]
      _ = (4 * c - 1) * (p * b * c) := by ring
      _ = (4 * c - 1) * (D * z) := by rw [hz_eq]
      _ = (4 * c - 1) * D * z := by ring
  · rintro ⟨c, D, hc, hD, hdvd1, hdvd2⟩
    rw [← hasPosSol_iff_four_bc_sub_dvd_pbc_prime hp hp2]
    exact hasPosSol_of_four_c_sub_one_dvd_and_mul_dvd hp_pos hc hD hdvd1 hdvd2

/-- Universal Subtraction-Free Coprimality-Free 2-Variable
`4 * r ∣ 4 * D + n + r ∧ 16 * r * D ∣ n * (n + r) * (4 * D + n + r)`
Sufficiency Theorem for all `n ≥ 1`!
Notice that `4 * r ∣ 4 * D + n + r` automatically forces `4 ∣ n + r`! -/
theorem hasPosSol_of_four_r_dvd_and_sixteen_rD_dvd
    {n r D : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hdvd1 : 4 * r ∣ 4 * D + n + r)
    (hdvd2 : 16 * r * D ∣ n * (n + r) * (4 * D + n + r)) :
    HasPosSol n := by
  rcases hdvd1 with ⟨c, hc_eq⟩
  rcases hdvd2 with ⟨z, hz_eq⟩
  have hrc : (4 * r) * c = 4 * (r * c) := by ring
  have h4b : 4 ∣ n + r := ⟨r * c - D, by omega⟩
  rcases h4b with ⟨b, hb_eq⟩
  have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
  have h4b_sub : 4 * b - n = r := by omega
  have hDb : D + b = r * c := by omega
  have hmul : 16 * ((4 * b - n) * D * z) = 16 * (n * b * (D + b)) := by
    calc 16 * ((4 * b - n) * D * z) = 16 * r * D * z := by rw [h4b_sub]; ring
      _ = n * (n + r) * (4 * D + n + r) := hz_eq.symm
      _ = n * (4 * b) * (4 * D + 4 * b) := by
        have : 4 * D + n + r = 4 * D + 4 * b := by omega
        rw [hb_eq, this]
      _ = 16 * (n * b * (D + b)) := by ring
  have hz_eq' : (4 * b - n) * D * z = n * b * (D + b) := by linarith
  exact hasPosSol_of_four_b_sub_n_dvd_and_mul_dvd hn hb_pos hD
    ⟨c, by rw [h4b_sub, hDb]⟩ ⟨z, hz_eq'.symm⟩

/-- Complete Subtraction-Free Coprimality-Free 2-Variable
`4 * r ∣ 4 * D + p + r ∧ 16 * r * D ∣ p * (p + r) * (4 * D + p + r)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_four_r_dvd_and_sixteen_rD_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r D : ℕ, 1 ≤ r ∧ 1 ≤ D ∧
      4 * r ∣ 4 * D + p + r ∧ 16 * r * D ∣ p * (p + r) * (4 * D + p + r) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_four_b_sub_p_dvd_and_mul_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, _hb, hD, ⟨c, hc_eq⟩, ⟨z, hz_eq⟩⟩
    have hr_pos : 1 ≤ 4 * b - p := by
      rcases H : 4 * b - p with _ | r
      · rw [H, zero_mul] at hc_eq
        omega
      · omega
    set r := 4 * b - p
    have hpr : p + r = 4 * b := by omega
    have hrc : (4 * r) * c = 4 * (r * c) := by ring
    refine ⟨r, D, hr_pos, hD, ⟨c, by omega⟩, ⟨z, ?_⟩⟩
    have h4Db : 4 * D + p + r = 4 * (D + b) := by omega
    calc p * (p + r) * (4 * D + p + r) = p * (4 * b) * (4 * (D + b)) := by rw [hpr, h4Db]
      _ = 16 * (p * b * (D + b)) := by ring
      _ = 16 * (r * D * z) := by rw [hz_eq]
      _ = 16 * r * D * z := by ring
  · rintro ⟨r, D, hr, hD, hdvd1, hdvd2⟩
    rw [← hasPosSol_iff_four_b_sub_p_dvd_and_mul_dvd_prime hp hp2]
    exact hasPosSol_of_four_r_dvd_and_sixteen_rD_dvd hp_pos hr hD hdvd1 hdvd2

/-- Universal Subtraction-Free Coprime Divisor-of-`n * (n + r)^2` Sufficiency Theorem
for all odd `n` (`n % 2 = 1`)!
Notice that `4 * r ∣ 4 * D + n + r` automatically forces `4 ∣ n + r`! -/
theorem hasPosSol_of_coprime_and_sixteen_D_dvd_and_four_r_dvd
    {n r D : ℕ} (hn2 : n % 2 = 1) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hcop : Nat.Coprime r n)
    (hdvd1 : 16 * D ∣ n * (n + r) * (n + r))
    (hdvd2 : 4 * r ∣ 4 * D + n + r) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd1 with ⟨q, hq_eq⟩
  rcases hdvd2 with ⟨c, hc_eq⟩
  have hrc : (4 * r) * c = 4 * (r * c) := by ring
  have h4b : 4 ∣ n + r := ⟨r * c - D, by omega⟩
  rcases h4b with ⟨b, hb_eq⟩
  have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
  have h4b_sub : 4 * b - n = r := by omega
  have hDb : D + b = r * c := by omega
  have hcop_bn : Nat.Coprime b n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd b n
    have hg_b : g ∣ b := Nat.gcd_dvd_left b n
    have hg_n : g ∣ n := Nat.gcd_dvd_right b n
    have hg_4b : g ∣ 4 * b := by
      have : 4 * b = b * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_b 4
    rw [← hb_eq] at hg_4b
    have hg_r : g ∣ r := (Nat.dvd_add_right hg_n).mp hg_4b
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_r hg_n)
  have h16 : 16 * (D * q) = 16 * (n * b * b) := by
    calc 16 * (D * q) = 16 * D * q := by ring
      _ = n * (n + r) * (n + r) := hq_eq.symm
      _ = n * (4 * b) * (4 * b) := by rw [hb_eq]
      _ = 16 * (n * b * b) := by ring
  have hdvd_nbb : D ∣ n * b * b := ⟨q, by linarith⟩
  exact hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_b_sub_n_dvd hn hb_pos hD hcop_bn hdvd_nbb
    ⟨c, by rw [h4b_sub, hDb]⟩

/-- Complete Subtraction-Free Unified Divisor-of-`p * (p + r)^2` Equivalence
for any odd prime `p`!
`HasPosSol p` holds if and only if there exist `r, D ≥ 1` with `¬ (p ∣ r)`,
`16 * D ∣ p * (p + r)^2`, and `4 * r ∣ 4 * D + p + r`! -/
theorem hasPosSol_iff_not_dvd_and_sixteen_D_dvd_and_four_r_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r D : ℕ, 1 ≤ r ∧ 1 ≤ D ∧
      ¬ (p ∣ r) ∧ 16 * D ∣ p * (p + r) * (p + r) ∧ 4 * r ∣ 4 * D + p + r := by
  rw [hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_b_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, _hb, hD, hnb, ⟨q, hq_eq⟩, ⟨c, hc_eq⟩⟩
    have hr_pos : 1 ≤ 4 * b - p := by
      rcases H : 4 * b - p with _ | r
      · rw [H, zero_mul] at hc_eq
        omega
      · omega
    set r := 4 * b - p
    have hpr : p + r = 4 * b := by omega
    have hnr : ¬ (p ∣ r) := by
      intro hpr_dvd
      have hp_4b : p ∣ 4 * b := by
        rw [← hpr]
        exact dvd_add dvd_rfl hpr_dvd
      have hcop4 : Nat.Coprime p 4 := by
        have hcop2 : Nat.Coprime p 2 := by
          rw [hp.coprime_iff_not_dvd]
          intro hp_dvd_2
          have := Nat.le_of_dvd (by omega) hp_dvd_2
          have := hp.two_le
          omega
        exact hcop2.mul_right hcop2
      exact hnb (hcop4.dvd_of_dvd_mul_left hp_4b)
    have hrc : (4 * r) * c = 4 * (r * c) := by ring
    refine ⟨r, D, hr_pos, hD, hnr, ⟨q, ?_⟩, ⟨c, by omega⟩⟩
    calc p * (p + r) * (p + r) = p * (4 * b) * (4 * b) := by rw [hpr]
      _ = 16 * (p * b * b) := by ring
      _ = 16 * (D * q) := by rw [hq_eq]
      _ = 16 * D * q := by ring
  · rintro ⟨r, D, hr, hD, hnr, hdvd1, hdvd2⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_b_sub_p_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_sixteen_D_dvd_and_four_r_dvd hp2 hr hD hcop hdvd1 hdvd2

/-- Universal Coprime 2-Variable `4 ∣ n + r ∧ 4 * (4 * r * c - (n + r)) ∣ n * (n + r)^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Notice that the right-hand side `n * (n + r) * (n + r)` is completely independent of `c`! -/
theorem hasPosSol_of_coprime_and_four_dvd_add_and_four_sub_dvd_sq
    {n r c : ℕ} (hn2 : n % 2 = 1) (hr : 1 ≤ r) (_hc : 1 ≤ c)
    (hcop : Nat.Coprime r n) (h4 : 4 ∣ n + r)
    (hdvd : 4 * (4 * r * c - (n + r)) ∣ n * (n + r) * (n + r)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases h4 with ⟨b, hb_eq⟩
  have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
  rcases hdvd with ⟨q, hq_eq⟩
  have hsub_pos : 1 ≤ 4 * r * c - (n + r) := by
    have : 4 * r * c - (n + r) ≠ 0 := by
      intro h0
      have : 4 * (4 * r * c - (n + r)) * q = 0 := by rw [h0]; ring
      have : 1 ≤ n * (n + r) * (n + r) :=
        Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega)
      omega
    omega
  have hrc : (4 * r) * c = 4 * (r * c) := by ring
  have hsub4 : 4 ∣ 4 * r * c - (n + r) := ⟨r * c - b, by omega⟩
  rcases hsub4 with ⟨D, hD_eq⟩
  have hD_pos : 1 ≤ D := by rcases D with _ | D <;> omega
  refine hasPosSol_of_coprime_and_sixteen_D_dvd_and_four_r_dvd hn2 hr hD_pos hcop ⟨q, ?_⟩ ⟨c, by omega⟩
  calc n * (n + r) * (n + r) = 4 * (4 * r * c - (n + r)) * q := hq_eq
    _ = 4 * (4 * D) * q := by rw [hD_eq]
    _ = 16 * D * q := by ring

/-- Complete 2-Variable `4 ∣ p + r ∧ 4 * (4 * r * c - (p + r)) ∣ p * (p + r)^2` Equivalence
for any odd prime `p`!
The right-hand side `p * (p + r) * (p + r)` is completely independent of `c`! -/
theorem hasPosSol_iff_not_dvd_and_four_dvd_add_and_four_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧
      ¬ (p ∣ r) ∧ 4 ∣ p + r ∧ 4 * (4 * r * c - (p + r)) ∣ p * (p + r) * (p + r) := by
  rw [hasPosSol_iff_not_dvd_and_sixteen_D_dvd_and_four_r_dvd_prime hp hp2]
  constructor
  · rintro ⟨r, D, hr, _hD, hnr, ⟨q, hq_eq⟩, ⟨c, hc_eq⟩⟩
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hrc : (4 * r) * c = 4 * (r * c) := by ring
    have h4 : 4 ∣ p + r := ⟨r * c - D, by omega⟩
    have hsub : 4 * r * c - (p + r) = 4 * D := by omega
    refine ⟨r, c, hr, hc_pos, hnr, h4, ⟨q, ?_⟩⟩
    rw [hsub]
    calc p * (p + r) * (p + r) = 16 * D * q := hq_eq
      _ = 4 * (4 * D) * q := by ring
  · rintro ⟨r, c, hr, hc, hnr, h4, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_sixteen_D_dvd_and_four_r_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_dvd_add_and_four_sub_dvd_sq hp2 hr hc hcop h4 hdvd

/-- Universal Coprime Single-Divisibility `(4 * b - n) * D ∣ n * b * (D + b)` Sufficiency Theorem
for all odd `n` (`n % 2 = 1`)!
When `n` is odd and `Nat.Coprime b n`, we have `Nat.Coprime (4 * b - n) (n * b)`, so the single
divisibility `(4 * b - n) * D ∣ n * b * (D + b)` automatically forces `(4 * b - n) ∣ D + b`! -/
theorem hasPosSol_of_coprime_and_four_b_sub_n_mul_D_dvd
    {n b D : ℕ} (hn2 : n % 2 = 1) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (hcop : Nat.Coprime b n) (hdvd : (4 * b - n) * D ∣ n * b * (D + b)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd with ⟨z, hz_eq⟩
  have hr_pos : 1 ≤ 4 * b - n := by
    rcases H : 4 * b - n with _ | r
    · rw [H, zero_mul, zero_mul] at hz_eq
      have : 1 ≤ n * b * (D + b) := Nat.mul_pos (Nat.mul_pos hn hb) (by omega)
      omega
    · omega
  have hcop_rb : Nat.Coprime (4 * b - n) b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * b - n) b
    have hg_r : g ∣ 4 * b - n := Nat.gcd_dvd_left (4 * b - n) b
    have hg_b : g ∣ b := Nat.gcd_dvd_right (4 * b - n) b
    have hg_4b : g ∣ 4 * b := by
      have : 4 * b = b * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_b 4
    have h4b_eq : (4 * b - n) + n = 4 * b := by omega
    rw [← h4b_eq] at hg_4b
    have hg_n : g ∣ n := (Nat.dvd_add_right hg_r).mp hg_4b
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_b hg_n)
  have hcop_rn : Nat.Coprime (4 * b - n) n := by
    have hcop_2n : Nat.Coprime 2 n :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop_4n : Nat.Coprime 4 n := hcop_2n.mul_left hcop_2n
    have hcop_4bn : Nat.Coprime (4 * b) n := hcop_4n.mul_left hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * b - n) n
    have hg_r : g ∣ 4 * b - n := Nat.gcd_dvd_left (4 * b - n) n
    have hg_n : g ∣ n := Nat.gcd_dvd_right (4 * b - n) n
    have hg_4b : g ∣ 4 * b := by
      have h4b_eq : (4 * b - n) + n = 4 * b := by omega
      rw [← h4b_eq]
      exact dvd_add hg_r hg_n
    exact Nat.dvd_one.mp (hcop_4bn.gcd_eq_one ▸ Nat.dvd_gcd hg_4b hg_n)
  have hcop_rnb : Nat.Coprime (4 * b - n) (n * b) := hcop_rn.mul_right hcop_rb
  have hdvd_mul : (4 * b - n) ∣ (n * b) * (D + b) := ⟨D * z, by linarith⟩
  have hdvd1 : (4 * b - n) ∣ D + b := hcop_rnb.dvd_of_dvd_mul_left hdvd_mul
  exact hasPosSol_of_four_b_sub_n_dvd_and_mul_dvd hn hb hD hdvd1 ⟨z, hz_eq⟩

/-- Complete 2-Variable Single-Divisibility `(4 * b - p) * D ∣ p * b * (D + b)` Equivalence
for any odd prime `p`!
When `¬ (p ∣ b)`, the single divisibility `(4 * b - p) * D ∣ p * b * (D + b)` both forces
`(4 * b - p) ∣ D + b` and unifies Type I and Type II solutions! -/
theorem hasPosSol_iff_not_dvd_and_four_b_sub_p_mul_D_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b D : ℕ, 1 ≤ b ∧ 1 ≤ D ∧
      ¬ (p ∣ b) ∧ (4 * b - p) * D ∣ p * b * (D + b) := by
  rw [hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_b_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, hb, hD, hnb, ⟨q, hq_eq⟩, ⟨c, hc_eq⟩⟩
    refine ⟨b, D, hb, hD, hnb, ?_⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    have hr_pos : 1 ≤ 4 * b - p := by
      rcases H : 4 * b - p with _ | r
      · rw [H, zero_mul] at hc_eq
        omega
      · omega
    have hcop_D : Nat.Coprime D (4 * b - p) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd D (4 * b - p)
      have hg_D : g ∣ D := Nat.gcd_dvd_left D (4 * b - p)
      have hg_r : g ∣ 4 * b - p := Nat.gcd_dvd_right D (4 * b - p)
      have hg_rc : g ∣ (4 * b - p) * c := dvd_mul_of_dvd_left hg_r c
      rw [← hc_eq] at hg_rc
      have hg_b : g ∣ b := (Nat.dvd_add_right hg_D).mp hg_rc
      have hg_4b : g ∣ 4 * b := by
        have : 4 * b = b * 4 := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hg_b 4
      have h4b_eq : (4 * b - p) + p = 4 * b := by omega
      rw [← h4b_eq] at hg_4b
      have hg_p : g ∣ p := (Nat.dvd_add_right hg_r).mp hg_4b
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_b hg_p)
    have hdvd_mul : D ∣ (4 * b - p) * (p * b * c) := by
      refine ⟨p * b + q, ?_⟩
      calc (4 * b - p) * (p * b * c) = p * b * ((4 * b - p) * c) := by ring
        _ = p * b * (D + b) := by rw [← hc_eq]
        _ = D * (p * b) + p * b * b := by ring
        _ = D * (p * b) + D * q := by rw [hq_eq]
        _ = D * (p * b + q) := by ring
    rcases hcop_D.dvd_of_dvd_mul_left hdvd_mul with ⟨z, hz_eq⟩
    refine ⟨z, ?_⟩
    calc p * b * (D + b) = p * b * ((4 * b - p) * c) := by rw [hc_eq]
      _ = (4 * b - p) * (p * b * c) := by ring
      _ = (4 * b - p) * (D * z) := by rw [hz_eq]
      _ = (4 * b - p) * D * z := by ring
  · rintro ⟨b, D, hb, hD, hnb, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_b_sub_p_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_b_sub_n_mul_D_dvd hp2 hb hD hcop hdvd

/-- Universal Subtraction-Free Coprime `4 ∣ n + r ∧ 16 * r * D ∣ n * (n + r) * (4 * D + n + r)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_coprime_and_four_dvd_add_and_sixteen_rD_dvd
    {n r D : ℕ} (hn2 : n % 2 = 1) (_hr : 1 ≤ r) (hD : 1 ≤ D)
    (hcop : Nat.Coprime r n) (h4 : 4 ∣ n + r)
    (hdvd : 16 * r * D ∣ n * (n + r) * (4 * D + n + r)) :
    HasPosSol n := by
  rcases h4 with ⟨b, hb_eq⟩
  have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
  rcases hdvd with ⟨z, hz_eq⟩
  have h4b_sub : 4 * b - n = r := by omega
  have hcop_bn : Nat.Coprime b n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd b n
    have hg_b : g ∣ b := Nat.gcd_dvd_left b n
    have hg_n : g ∣ n := Nat.gcd_dvd_right b n
    have hg_4b : g ∣ 4 * b := by
      have : 4 * b = b * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_b 4
    rw [← hb_eq] at hg_4b
    have hg_r : g ∣ r := (Nat.dvd_add_right hg_n).mp hg_4b
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_r hg_n)
  have h16 : 16 * ((4 * b - n) * D * z) = 16 * (n * b * (D + b)) := by
    calc 16 * ((4 * b - n) * D * z) = 16 * r * D * z := by rw [h4b_sub]; ring
      _ = n * (n + r) * (4 * D + n + r) := hz_eq.symm
      _ = n * (4 * b) * (4 * D + 4 * b) := by
        have : 4 * D + n + r = 4 * D + 4 * b := by omega
        rw [hb_eq, this]
      _ = 16 * (n * b * (D + b)) := by ring
  exact hasPosSol_of_coprime_and_four_b_sub_n_mul_D_dvd hn2 hb_pos hD hcop_bn ⟨z, by linarith⟩

/-- Complete Subtraction-Free `4 ∣ p + r ∧ 16 * r * D ∣ p * (p + r) * (4 * D + p + r)` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_dvd_add_and_sixteen_rD_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r D : ℕ, 1 ≤ r ∧ 1 ≤ D ∧
      ¬ (p ∣ r) ∧ 4 ∣ p + r ∧ 16 * r * D ∣ p * (p + r) * (4 * D + p + r) := by
  rw [hasPosSol_iff_not_dvd_and_sixteen_D_dvd_and_four_r_dvd_prime hp hp2]
  constructor
  · rintro ⟨r, D, hr, hD, hnr, hdvd1, hdvd2⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    have hsol : HasPosSol p :=
      hasPosSol_of_coprime_and_sixteen_D_dvd_and_four_r_dvd hp2 hr hD hcop hdvd1 hdvd2
    rcases hdvd2 with ⟨c, hc_eq⟩
    have hrc : (4 * r) * c = 4 * (r * c) := by ring
    have h4 : 4 ∣ p + r := ⟨r * c - D, by omega⟩
    rcases h4 with ⟨b, hb_eq⟩
    have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
    have h4b_sub : 4 * b - p = r := by omega
    have hDb : D + b = r * c := by omega
    have hcop_bp : Nat.Coprime b p := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd b p
      have hg_b : g ∣ b := Nat.gcd_dvd_left b p
      have hg_p : g ∣ p := Nat.gcd_dvd_right b p
      have hg_4b : g ∣ 4 * b := by
        have : 4 * b = b * 4 := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hg_b 4
      rw [← hb_eq] at hg_4b
      have hg_r : g ∣ r := (Nat.dvd_add_right hg_p).mp hg_4b
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_r hg_p)
    rcases hdvd1 with ⟨q, hq_eq⟩
    have h16 : 16 * (D * q) = 16 * (p * b * b) := by
      calc 16 * (D * q) = 16 * D * q := by ring
        _ = p * (p + r) * (p + r) := hq_eq.symm
        _ = p * (4 * b) * (4 * b) := by rw [hb_eq]
        _ = 16 * (p * b * b) := by ring
    have hq_eq' : p * b * b = D * q := by linarith
    have hcop_D : Nat.Coprime D r := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd D r
      have hg_D : g ∣ D := Nat.gcd_dvd_left D r
      have hg_r : g ∣ r := Nat.gcd_dvd_right D r
      have hg_rc : g ∣ r * c := dvd_mul_of_dvd_left hg_r c
      rw [← hDb] at hg_rc
      have hg_b : g ∣ b := (Nat.dvd_add_right hg_D).mp hg_rc
      have hg_4b : g ∣ 4 * b := by
        have : 4 * b = b * 4 := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hg_b 4
      rw [← hb_eq] at hg_4b
      have hg_p : g ∣ p := (Nat.dvd_add_left hg_r).mp hg_4b
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_r hg_p)
    have hdvd_mul : D ∣ r * (p * b * c) := by
      refine ⟨p * b + q, ?_⟩
      calc r * (p * b * c) = p * b * (r * c) := by ring
        _ = p * b * (D + b) := by rw [← hDb]
        _ = D * (p * b) + p * b * b := by ring
        _ = D * (p * b) + D * q := by rw [hq_eq']
        _ = D * (p * b + q) := by ring
    rcases hcop_D.dvd_of_dvd_mul_left hdvd_mul with ⟨z, hz_eq⟩
    refine ⟨r, D, hr, hD, hnr, ⟨b, hb_eq⟩, ⟨z, ?_⟩⟩
    have h4Db : 4 * D + p + r = 4 * (D + b) := by omega
    calc p * (p + r) * (4 * D + p + r) = p * (4 * b) * (4 * (D + b)) := by rw [hb_eq, h4Db]
      _ = 16 * (p * b * (D + b)) := by ring
      _ = 16 * (p * b * (r * c)) := by rw [hDb]
      _ = 16 * r * (p * b * c) := by ring
      _ = 16 * r * (D * z) := by rw [hz_eq]
      _ = 16 * r * D * z := by ring
  · rintro ⟨r, D, hr, hD, hnr, h4, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_sixteen_D_dvd_and_four_r_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_dvd_add_and_sixteen_rD_dvd hp2 hr hD hcop h4 hdvd

/-- Universal Dual Coprime Single-Divisibility `(4 * c - 1) * D ∣ n * c * (D + n * c)`
Sufficiency Theorem for all `n ≥ 1`!
When `Nat.Coprime (4 * c - 1) n`, we have `Nat.Coprime (4 * c - 1) (n * c)`, so the single
divisibility `(4 * c - 1) * D ∣ n * c * (D + n * c)` automatically forces `(4 * c - 1) ∣ D + n * c`! -/
theorem hasPosSol_of_coprime_four_c_sub_one_and_mul_D_dvd
    {n c D : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hD : 1 ≤ D)
    (hcop : Nat.Coprime (4 * c - 1) n)
    (hdvd : (4 * c - 1) * D ∣ n * c * (D + n * c)) :
    HasPosSol n := by
  rcases hdvd with ⟨z, hz_eq⟩
  have hcop_c : Nat.Coprime (4 * c - 1) c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * c - 1) c
    have hg1 : g ∣ 4 * c - 1 := Nat.gcd_dvd_left (4 * c - 1) c
    have hg2 : g ∣ c := Nat.gcd_dvd_right (4 * c - 1) c
    have hg4c : g ∣ 4 * c := by
      have : 4 * c = c * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg2 4
    have h4c_eq : (4 * c - 1) + 1 = 4 * c := by omega
    rw [← h4c_eq] at hg4c
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg4c)
  have hcop_nc : Nat.Coprime (4 * c - 1) (n * c) := hcop.mul_right hcop_c
  have hdvd_mul : (4 * c - 1) ∣ (n * c) * (D + n * c) := ⟨D * z, by linarith⟩
  have hdvd1 : (4 * c - 1) ∣ D + n * c := hcop_nc.dvd_of_dvd_mul_left hdvd_mul
  exact hasPosSol_of_four_c_sub_one_dvd_and_mul_dvd hn hc hD hdvd1 ⟨z, hz_eq⟩

/-- Universal Divisor `(4 * b - n) ∣ D + u * b ∧ (4 * b - n) * D ∣ n * b * (D + u * b)`
Sufficiency Theorem for all `n ≥ 1` and `u ∣ n`! -/
theorem hasPosSol_of_dvd_n_and_four_b_sub_n_dvd_and_mul_dvd
    {n u b D : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hb : 1 ≤ b) (_hD : 1 ≤ D)
    (hu_dvd : u ∣ n)
    (hdvd1 : (4 * b - n) ∣ D + u * b)
    (hdvd2 : (4 * b - n) * D ∣ n * b * (D + u * b)) :
    HasPosSol n := by
  rcases hdvd1 with ⟨c, hc_eq⟩
  rcases hdvd2 with ⟨z, hz_eq⟩
  have hub_pos : 1 ≤ u * b := Nat.mul_pos hu hb
  have h4b_pos : 1 ≤ 4 * b - n := by
    rcases H : 4 * b - n with _ | r
    · rw [H, zero_mul] at hc_eq
      omega
    · omega
  have hc_pos : 1 ≤ c := by
    rcases c with _ | c
    · rw [mul_zero] at hc_eq
      omega
    · omega
  have hD_eq : 4 * b * c - (u * b + n * c) = D := by
    have : (4 * b - n) * c = 4 * b * c - n * c := by
      calc (4 * b - n) * c = (4 * b) * c - n * c := Nat.sub_mul (4 * b) n c
        _ = 4 * b * c - n * c := by ring_nf
    omega
  have hmul : (4 * b - n) * (D * z) = (4 * b - n) * (n * b * c) := by
    calc (4 * b - n) * (D * z) = (4 * b - n) * D * z := by ring
      _ = n * b * (D + u * b) := hz_eq.symm
      _ = n * b * ((4 * b - n) * c) := by rw [hc_eq]
      _ = (4 * b - n) * (n * b * c) := by ring
  have hz_eq' : D * z = n * b * c := Nat.eq_of_mul_eq_mul_left h4b_pos hmul
  exact hasPosSol_of_dvd_n_and_four_bc_sub_dvd_nbc hn hu hb hc_pos hu_dvd (hD_eq.symm ▸ ⟨z, hz_eq'.symm⟩)

/-- Universal Coprime Divisor Single-Divisibility `(4 * b - n) * D ∣ n * b * (D + u * b)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`) and `u ∣ n`! -/
theorem hasPosSol_of_coprime_and_dvd_n_and_four_b_sub_n_mul_D_dvd
    {n u b D : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (hu_dvd : u ∣ n) (hcop : Nat.Coprime b n)
    (hdvd : (4 * b - n) * D ∣ n * b * (D + u * b)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd with ⟨z, hz_eq⟩
  have hcop_rb : Nat.Coprime (4 * b - n) b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * b - n) b
    have hg_r : g ∣ 4 * b - n := Nat.gcd_dvd_left (4 * b - n) b
    have hg_b : g ∣ b := Nat.gcd_dvd_right (4 * b - n) b
    have hg_4b : g ∣ 4 * b := by
      have : 4 * b = b * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_b 4
    have hub_pos : 1 ≤ u * b := Nat.mul_pos hu hb
    have hr_pos : 1 ≤ 4 * b - n := by
      rcases H : 4 * b - n with _ | r
      · rw [H, zero_mul, zero_mul] at hz_eq
        have : 1 ≤ n * b * (D + u * b) := Nat.mul_pos (Nat.mul_pos hn hb) (by omega)
        omega
      · omega
    have h4b_eq : (4 * b - n) + n = 4 * b := by omega
    rw [← h4b_eq] at hg_4b
    have hg_n : g ∣ n := (Nat.dvd_add_right hg_r).mp hg_4b
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_b hg_n)
  have hcop_rn : Nat.Coprime (4 * b - n) n := by
    have hcop_2n : Nat.Coprime 2 n :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop_4n : Nat.Coprime 4 n := hcop_2n.mul_left hcop_2n
    have hcop_4bn : Nat.Coprime (4 * b) n := hcop_4n.mul_left hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * b - n) n
    have hg_r : g ∣ 4 * b - n := Nat.gcd_dvd_left (4 * b - n) n
    have hg_n : g ∣ n := Nat.gcd_dvd_right (4 * b - n) n
    have hub_pos : 1 ≤ u * b := Nat.mul_pos hu hb
    have hr_pos : 1 ≤ 4 * b - n := by
      rcases H : 4 * b - n with _ | r
      · rw [H, zero_mul, zero_mul] at hz_eq
        have : 1 ≤ n * b * (D + u * b) := Nat.mul_pos (Nat.mul_pos hn hb) (by omega)
        omega
      · omega
    have hg_4b : g ∣ 4 * b := by
      have h4b_eq : (4 * b - n) + n = 4 * b := by omega
      rw [← h4b_eq]
      exact dvd_add hg_r hg_n
    exact Nat.dvd_one.mp (hcop_4bn.gcd_eq_one ▸ Nat.dvd_gcd hg_4b hg_n)
  have hcop_rnb : Nat.Coprime (4 * b - n) (n * b) := hcop_rn.mul_right hcop_rb
  have hdvd_mul : (4 * b - n) ∣ (n * b) * (D + u * b) := ⟨D * z, by linarith⟩
  have hdvd1 : (4 * b - n) ∣ D + u * b := hcop_rnb.dvd_of_dvd_mul_left hdvd_mul
  exact hasPosSol_of_dvd_n_and_four_b_sub_n_dvd_and_mul_dvd hn hu hb hD hu_dvd hdvd1 ⟨z, hz_eq⟩

/-- Universal Coprime Single-Divisibility `(4 * x - n) * D ∣ n * x * (D + n * x)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_coprime_and_four_x_sub_n_mul_D_dvd_add_nx
    {n x D : ℕ} (hn2 : n % 2 = 1) (hx : 1 ≤ x) (hD : 1 ≤ D)
    (hcop : Nat.Coprime x n)
    (hdvd : (4 * x - n) * D ∣ n * x * (D + n * x)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  exact hasPosSol_of_coprime_and_dvd_n_and_four_b_sub_n_mul_D_dvd hn2 hn hx hD dvd_rfl hcop hdvd

/-- Complete 2-Variable Single-Divisibility `(4 * x - p) * D ∣ p * x * (D + p * x)` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_x_sub_p_mul_D_dvd_add_px_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x D : ℕ, 1 ≤ x ∧ 1 ≤ D ∧
      ¬ (p ∣ x) ∧ (4 * x - p) * D ∣ p * x * (D + p * x) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_b_sub_p_mul_D_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, hb, hD, hnb, ⟨z, hz_eq⟩⟩
    refine ⟨b, p * D, hb, Nat.mul_pos hp_pos hD, hnb, ⟨z, ?_⟩⟩
    calc p * b * (p * D + p * b) = p * (p * b * (D + b)) := by ring
      _ = p * ((4 * b - p) * D * z) := by rw [hz_eq]
      _ = (4 * b - p) * (p * D) * z := by ring
  · rintro ⟨x, D, hx, hD, hnx, hdvd⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rw [← hasPosSol_iff_not_dvd_and_four_b_sub_p_mul_D_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_x_sub_n_mul_D_dvd_add_nx hp2 hx hD hcop hdvd

/-- Complete Unbranched Divisor Single-Divisibility `(4 * b - p) * D ∣ p * b * (D + u * b)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_four_b_sub_p_mul_D_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u b D : ℕ, 1 ≤ u ∧ 1 ≤ b ∧ 1 ≤ D ∧
      u ∣ p ∧ ¬ (p ∣ b) ∧ (4 * b - p) * D ∣ p * b * (D + u * b) := by
  rw [hasPosSol_iff_not_dvd_and_four_b_sub_p_mul_D_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, hb, hD, hnb, hdvd⟩
    refine ⟨1, b, D, le_rfl, hb, hD, one_dvd p, hnb, ?_⟩
    rwa [one_mul]
  · rintro ⟨u, b, D, hu, hb, hD, hu_dvd, hnb, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_not_dvd_and_four_b_sub_p_mul_D_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_dvd_n_and_four_b_sub_n_mul_D_dvd hp2 hu hb hD hu_dvd hcop hdvd

/-- Universal `(4 * x * y - n * (x + y)) ∣ x * y` Sufficiency Theorem for all `n ≥ 1`!
Notice that the right-hand side `x * y` is completely independent of `n`! -/
theorem hasPosSol_of_four_mul_sub_dvd_xy
    {n x y : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hdvd : (4 * x * y - n * (x + y)) ∣ x * y) :
    HasPosSol n := by
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  rw [hasPosSol_iff_four_mul_sub_dvd_nxy hn]
  refine ⟨x, y, hx, hy, ⟨n * z₀, ?_⟩⟩
  calc n * x * y = n * (x * y) := by ring
    _ = n * ((4 * x * y - n * (x + y)) * z₀) := by rw [hz₀_eq]
    _ = (4 * x * y - n * (x + y)) * (n * z₀) := by ring

/-- Universal `(4 * x - n) ∣ D + n * x ∧ (4 * x - n) * D ∣ x * (D + n * x)` Sufficiency Theorem
for all `n ≥ 1` (even or odd, prime or composite, with zero coprimality assumptions)! -/
theorem hasPosSol_of_four_x_sub_n_dvd_and_mul_D_dvd_x_mul
    {n x D : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (_hD : 1 ≤ D)
    (hdvd1 : (4 * x - n) ∣ D + n * x)
    (hdvd2 : (4 * x - n) * D ∣ x * (D + n * x)) :
    HasPosSol n := by
  rcases hdvd1 with ⟨y, hy_eq⟩
  rcases hdvd2 with ⟨z₀, hz₀_eq⟩
  have hnx_pos : 1 ≤ n * x := Nat.mul_pos hn hx
  have h4x_pos : 1 ≤ 4 * x - n := by
    rcases H : 4 * x - n with _ | r
    · rw [H, zero_mul] at hy_eq
      omega
    · omega
  have hy_pos : 1 ≤ y := by
    rcases y with _ | y
    · rw [mul_zero] at hy_eq
      omega
    · omega
  have hD_eq : 4 * x * y - n * (x + y) = D := by
    have : (4 * x - n) * y = 4 * x * y - n * y := by
      calc (4 * x - n) * y = (4 * x) * y - n * y := Nat.sub_mul (4 * x) n y
        _ = 4 * x * y - n * y := by ring_nf
    have : n * (x + y) = n * x + n * y := by ring
    omega
  have hmul : (4 * x - n) * (D * z₀) = (4 * x - n) * (x * y) := by
    calc (4 * x - n) * (D * z₀) = (4 * x - n) * D * z₀ := by ring
      _ = x * (D + n * x) := hz₀_eq.symm
      _ = x * ((4 * x - n) * y) := by rw [hy_eq]
      _ = (4 * x - n) * (x * y) := by ring
  have hz₀_eq' : D * z₀ = x * y := Nat.eq_of_mul_eq_mul_left h4x_pos hmul
  exact hasPosSol_of_four_mul_sub_dvd_xy hn hx hy_pos (hD_eq.symm ▸ ⟨z₀, hz₀_eq'.symm⟩)

/-- Universal Coprime Single-Divisibility `(4 * x - n) * D ∣ x * (D + n * x)` Sufficiency Theorem
for ALL `n ≥ 1` (even or odd, prime or composite)!
Because `gcd(4 * x - n, x) ∣ gcd(n, x) = 1`, the single divisibility `(4 * x - n) * D ∣ x * (D + n * x)`
automatically implies `(4 * x - n) ∣ D + n * x` without even needing `n` to be odd! -/
theorem hasPosSol_of_coprime_and_four_x_sub_n_mul_D_dvd_x_mul
    {n x D : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hD : 1 ≤ D)
    (hcop : Nat.Coprime x n)
    (hdvd : (4 * x - n) * D ∣ x * (D + n * x)) :
    HasPosSol n := by
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  have hnx_pos : 1 ≤ n * x := Nat.mul_pos hn hx
  have hr_pos : 1 ≤ 4 * x - n := by
    rcases H : 4 * x - n with _ | r
    · rw [H, zero_mul, zero_mul] at hz₀_eq
      have : 1 ≤ x * (D + n * x) := Nat.mul_pos hx (by omega)
      omega
    · omega
  have hcop_rx : Nat.Coprime (4 * x - n) x := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * x - n) x
    have hg_r : g ∣ 4 * x - n := Nat.gcd_dvd_left (4 * x - n) x
    have hg_x : g ∣ x := Nat.gcd_dvd_right (4 * x - n) x
    have hg_4x : g ∣ 4 * x := by
      have : 4 * x = x * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_x 4
    have h4x_eq : (4 * x - n) + n = 4 * x := by omega
    rw [← h4x_eq] at hg_4x
    have hg_n : g ∣ n := (Nat.dvd_add_right hg_r).mp hg_4x
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_x hg_n)
  have hdvd_mul : (4 * x - n) ∣ x * (D + n * x) := ⟨D * z₀, by linarith⟩
  have hdvd1 : (4 * x - n) ∣ D + n * x := hcop_rx.dvd_of_dvd_mul_left hdvd_mul
  exact hasPosSol_of_four_x_sub_n_dvd_and_mul_D_dvd_x_mul hn hx hD hdvd1 ⟨z₀, hz₀_eq⟩

/-- Complete 2-Variable `(4 * x * y - p * (x + y)) ∣ x * y` Equivalence with `¬ (p ∣ x)`
for any odd prime `p`!
Notice that the right-hand side `x * y` is completely independent of `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
      ¬ (p ∣ x) ∧ (4 * x * y - p * (x + y)) ∣ x * y := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_bc_sub_dvd_p_mul_sq_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, hnb, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rcases hdvd with ⟨q, hq_eq⟩
    have hpbb_pos : 1 ≤ p * b * b := Nat.mul_pos (Nat.mul_pos hp_pos hb) hb
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * q = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * b := by
      by_contra hle
      have : 4 * b * c ≤ p * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hDb : (4 * b - p) * c = D + b := by
      calc (4 * b - p) * c = (4 * b) * c - p * c := Nat.sub_mul (4 * b) p c
        _ = 4 * b * c - p * c := by ring_nf
        _ = D + b := by omega
    have hcop_D : Nat.Coprime D (4 * b - p) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd D (4 * b - p)
      have hg_D : g ∣ D := Nat.gcd_dvd_left D (4 * b - p)
      have hg_r : g ∣ 4 * b - p := Nat.gcd_dvd_right D (4 * b - p)
      have hg_rc : g ∣ (4 * b - p) * c := dvd_mul_of_dvd_left hg_r c
      rw [hDb] at hg_rc
      have hg_b : g ∣ b := (Nat.dvd_add_right hg_D).mp hg_rc
      have hg_4b : g ∣ 4 * b := by
        have : 4 * b = b * 4 := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hg_b 4
      have h4b_eq : (4 * b - p) + p = 4 * b := by omega
      rw [← h4b_eq] at hg_4b
      have hg_p : g ∣ p := (Nat.dvd_add_right hg_r).mp hg_4b
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_b hg_p)
    have hdvd_mul : D ∣ (4 * b - p) * (p * b * c) := by
      refine ⟨p * b + q, ?_⟩
      calc (4 * b - p) * (p * b * c) = p * b * ((4 * b - p) * c) := by ring
        _ = p * b * (D + b) := by rw [hDb]
        _ = D * (p * b) + p * b * b := by ring
        _ = D * (p * b) + D * q := by rw [hq_eq]
        _ = D * (p * b + q) := by ring
    rcases hcop_D.dvd_of_dvd_mul_left hdvd_mul with ⟨z, hz_eq⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    refine ⟨b, z, hb, by rcases z with _ | z <;> omega, hnb, ⟨c, ?_⟩⟩
    have hsub : 4 * b * z - p * (b + z) = (4 * b - p) * z - p * b := by
      have : (4 * b - p) * z = 4 * b * z - p * z := by
        calc (4 * b - p) * z = (4 * b) * z - p * z := Nat.sub_mul (4 * b) p z
          _ = 4 * b * z - p * z := by ring_nf
      have : p * (b + z) = p * b + p * z := by ring
      omega
    have hprod : ((4 * b - p) * z) * c = (p * b) * c + b * z := by
      calc ((4 * b - p) * z) * c = ((4 * b - p) * c) * z := by ring
        _ = (D + b) * z := by rw [hDb]
        _ = D * z + b * z := by ring
        _ = (p * b) * c + b * z := by rw [← hz_eq]
    have hle_z : p * b ≤ (4 * b - p) * z := by
      by_contra hlt_z
      have h0 : ((4 * b - p) * z) * c < (p * b) * c :=
        Nat.mul_lt_mul_of_pos_right (by omega) hc
      omega
    rw [hsub]
    calc b * z = ((p * b) * c + b * z) - (p * b) * c := (Nat.add_sub_cancel_left _ _).symm
      _ = ((4 * b - p) * z) * c - (p * b) * c := by rw [← hprod]
      _ = ((4 * b - p) * z - p * b) * c := (Nat.sub_mul _ _ _).symm
  · rintro ⟨x, y, hx, hy, _hnx, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_four_bc_sub_dvd_p_mul_sq_prime hp hp2]
    exact hasPosSol_of_four_mul_sub_dvd_xy hp_pos hx hy hdvd

/-- Pure 2-Variable `(4 * x * y - p * (x + y)) ∣ x * y` Equivalence for any odd prime `p`!
The right-hand side `x * y` is completely independent of `p`! -/
theorem hasPosSol_iff_four_mul_sub_dvd_xy_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
      (4 * x * y - p * (x + y)) ∣ x * y := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime hp hp2]
  constructor
  · rintro ⟨x, y, hx, hy, _hnx, hdvd⟩
    exact ⟨x, y, hx, hy, hdvd⟩
  · rintro ⟨x, y, hx, hy, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime hp hp2]
    exact hasPosSol_of_four_mul_sub_dvd_xy hp_pos hx hy hdvd

/-- Complete 2-Variable Single-Divisibility `(4 * x - p) * D ∣ x * (D + p * x)` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_x_sub_p_mul_D_dvd_x_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x D : ℕ, 1 ≤ x ∧ 1 ≤ D ∧
      ¬ (p ∣ x) ∧ (4 * x - p) * D ∣ x * (D + p * x) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime hp hp2]
  constructor
  · rintro ⟨x, y, hx, hy, hnx, ⟨z₀, hz₀_eq⟩⟩
    have hxy_pos : 1 ≤ x * y := Nat.mul_pos hx hy
    set D := 4 * x * y - p * (x + y)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z₀ = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * x := by
      by_contra hle
      have : 4 * x * y ≤ p * y := Nat.mul_le_mul_right y (by omega)
      have : p * (x + y) = p * x + p * y := by ring
      omega
    have hDpx : D + p * x = (4 * x - p) * y := by
      have : (4 * x - p) * y = 4 * x * y - p * y := by
        calc (4 * x - p) * y = (4 * x) * y - p * y := Nat.sub_mul (4 * x) p y
          _ = 4 * x * y - p * y := by ring_nf
      have : p * (x + y) = p * x + p * y := by ring
      omega
    refine ⟨x, D, hx, hD_pos, hnx, ⟨z₀, ?_⟩⟩
    calc x * (D + p * x) = x * ((4 * x - p) * y) := by rw [hDpx]
      _ = (4 * x - p) * (x * y) := by ring
      _ = (4 * x - p) * (D * z₀) := by rw [hz₀_eq]
      _ = (4 * x - p) * D * z₀ := by ring
  · rintro ⟨x, D, hx, hD, hnx, hdvd⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rw [← hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_x_sub_n_mul_D_dvd_x_mul hp_pos hx hD hcop hdvd

/-- Complete Coprimality-Free `(4 * x - p) ∣ D + p * x ∧ (4 * x - p) * D ∣ x * (D + p * x)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_four_x_sub_p_dvd_and_mul_D_dvd_x_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x D : ℕ, 1 ≤ x ∧ 1 ≤ D ∧
      (4 * x - p) ∣ D + p * x ∧ (4 * x - p) * D ∣ x * (D + p * x) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_x_sub_p_mul_D_dvd_x_mul_prime hp hp2]
  constructor
  · rintro ⟨x, D, hx, hD, hnx, hdvd⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rcases hdvd with ⟨z₀, hz₀_eq⟩
    have hpx_pos : 1 ≤ p * x := Nat.mul_pos hp_pos hx
    have hr_pos : 1 ≤ 4 * x - p := by
      rcases H : 4 * x - p with _ | r
      · rw [H, zero_mul, zero_mul] at hz₀_eq
        have : 1 ≤ x * (D + p * x) := Nat.mul_pos hx (by omega)
        omega
      · omega
    have hcop_rx : Nat.Coprime (4 * x - p) x := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd (4 * x - p) x
      have hg_r : g ∣ 4 * x - p := Nat.gcd_dvd_left (4 * x - p) x
      have hg_x : g ∣ x := Nat.gcd_dvd_right (4 * x - p) x
      have hg_4x : g ∣ 4 * x := by
        have : 4 * x = x * 4 := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hg_x 4
      have h4x_eq : (4 * x - p) + p = 4 * x := by omega
      rw [← h4x_eq] at hg_4x
      have hg_p : g ∣ p := (Nat.dvd_add_right hg_r).mp hg_4x
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_x hg_p)
    have hdvd_mul : (4 * x - p) ∣ x * (D + p * x) := ⟨D * z₀, by linarith⟩
    exact ⟨x, D, hx, hD, hcop_rx.dvd_of_dvd_mul_left hdvd_mul, ⟨z₀, hz₀_eq⟩⟩
  · rintro ⟨x, D, hx, hD, hdvd1, hdvd2⟩
    rw [← hasPosSol_iff_not_dvd_and_four_x_sub_p_mul_D_dvd_x_mul_prime hp hp2]
    exact hasPosSol_of_four_x_sub_n_dvd_and_mul_D_dvd_x_mul hp_pos hx hD hdvd1 hdvd2

/-- Universal Coprime `D ∣ n * x * x ∧ (4 * x - n) ∣ D + n * x` Sufficiency Theorem
for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_x_sub_n_dvd_add_nx
    {n x D : ℕ} (hn2 : n % 2 = 1) (hx : 1 ≤ x) (hD : 1 ≤ D)
    (hcop : Nat.Coprime x n)
    (hdvd1 : D ∣ n * x * x) (hdvd2 : (4 * x - n) ∣ D + n * x) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd1 with ⟨q, hq_eq⟩
  rcases hdvd2 with ⟨y, hy_eq⟩
  have hnx_pos : 1 ≤ n * x := Nat.mul_pos hn hx
  have hr_pos : 1 ≤ 4 * x - n := by
    rcases H : 4 * x - n with _ | r
    · rw [H, zero_mul] at hy_eq
      omega
    · omega
  have hcop_rx : Nat.Coprime (4 * x - n) x := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * x - n) x
    have hg_r : g ∣ 4 * x - n := Nat.gcd_dvd_left (4 * x - n) x
    have hg_x : g ∣ x := Nat.gcd_dvd_right (4 * x - n) x
    have hg_4x : g ∣ 4 * x := by
      have : 4 * x = x * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_x 4
    have h4x_eq : (4 * x - n) + n = 4 * x := by omega
    rw [← h4x_eq] at hg_4x
    have hg_n : g ∣ n := (Nat.dvd_add_right hg_r).mp hg_4x
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_x hg_n)
  have hcop_rn : Nat.Coprime (4 * x - n) n := by
    have hcop_2n : Nat.Coprime 2 n :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop_4n : Nat.Coprime 4 n := hcop_2n.mul_left hcop_2n
    have hcop_4xn : Nat.Coprime (4 * x) n := hcop_4n.mul_left hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (4 * x - n) n
    have hg_r : g ∣ 4 * x - n := Nat.gcd_dvd_left (4 * x - n) n
    have hg_n : g ∣ n := Nat.gcd_dvd_right (4 * x - n) n
    have hg_4x : g ∣ 4 * x := by
      have h4x_eq : (4 * x - n) + n = 4 * x := by omega
      rw [← h4x_eq]
      exact dvd_add hg_r hg_n
    exact Nat.dvd_one.mp (hcop_4xn.gcd_eq_one ▸ Nat.dvd_gcd hg_4x hg_n)
  have hcop_rnx : Nat.Coprime (4 * x - n) (n * x) := hcop_rn.mul_right hcop_rx
  have hcop_Dr : Nat.Coprime D (4 * x - n) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd D (4 * x - n)
    have hg_D : g ∣ D := Nat.gcd_dvd_left D (4 * x - n)
    have hg_r : g ∣ 4 * x - n := Nat.gcd_dvd_right D (4 * x - n)
    have hg_ry : g ∣ (4 * x - n) * y := dvd_mul_of_dvd_left hg_r y
    rw [← hy_eq] at hg_ry
    have hg_nx : g ∣ n * x := (Nat.dvd_add_right hg_D).mp hg_ry
    exact Nat.dvd_one.mp (hcop_rnx.gcd_eq_one ▸ Nat.dvd_gcd hg_r hg_nx)
  have hdvd_mul : D ∣ (4 * x - n) * (x * y) := by
    refine ⟨x + q, ?_⟩
    calc (4 * x - n) * (x * y) = x * ((4 * x - n) * y) := by ring
      _ = x * (D + n * x) := by rw [← hy_eq]
      _ = D * x + n * x * x := by ring
      _ = D * x + D * q := by rw [hq_eq]
      _ = D * (x + q) := by ring
  rcases hcop_Dr.dvd_of_dvd_mul_left hdvd_mul with ⟨z₀, hz₀_eq⟩
  refine hasPosSol_of_coprime_and_four_x_sub_n_mul_D_dvd_x_mul hn hx hD hcop ⟨z₀, ?_⟩
  calc x * (D + n * x) = x * ((4 * x - n) * y) := by rw [hy_eq]
    _ = (4 * x - n) * (x * y) := by ring
    _ = (4 * x - n) * (D * z₀) := by rw [hz₀_eq]
    _ = (4 * x - n) * D * z₀ := by ring

/-- Universal Coprime `(4 * x * y - n * (x + y)) ∣ n * x * x` Sufficiency Theorem
for all odd `n` (`n % 2 = 1`)!
The right-hand side `n * x * x` is completely independent of `y`! -/
theorem hasPosSol_of_coprime_and_four_mul_sub_dvd_n_mul_sq
    {n x y : ℕ} (hn2 : n % 2 = 1) (hx : 1 ≤ x) (_hy : 1 ≤ y)
    (hcop : Nat.Coprime x n)
    (hdvd : (4 * x * y - n * (x + y)) ∣ n * x * x) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd with ⟨q, hq_eq⟩
  have hnxx_pos : 1 ≤ n * x * x := Nat.mul_pos (Nat.mul_pos hn hx) hx
  set D := 4 * x * y - n * (x + y)
  have hD_pos : 1 ≤ D := by
    have : D ≠ 0 := by
      intro hD0
      have : D * q = 0 := by rw [hD0]; ring
      omega
    omega
  have hlt : n < 4 * x := by
    by_contra hle
    have : 4 * x * y ≤ n * y := Nat.mul_le_mul_right y (by omega)
    have : n * (x + y) = n * x + n * y := by ring
    omega
  have hDnx : D + n * x = (4 * x - n) * y := by
    have : (4 * x - n) * y = 4 * x * y - n * y := by
      calc (4 * x - n) * y = (4 * x) * y - n * y := Nat.sub_mul (4 * x) n y
        _ = 4 * x * y - n * y := by ring_nf
    have : n * (x + y) = n * x + n * y := by ring
    omega
  exact hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_x_sub_n_dvd_add_nx
    hn2 hx hD_pos hcop ⟨q, hq_eq⟩ ⟨y, hDnx⟩

/-- Complete 2-Variable `D ∣ p * x * x ∧ (4 * x - p) ∣ D + p * x` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_x_sub_p_dvd_add_px_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x D : ℕ, 1 ≤ x ∧ 1 ≤ D ∧
      ¬ (p ∣ x) ∧ D ∣ p * x * x ∧ (4 * x - p) ∣ D + p * x := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_x_sub_p_mul_D_dvd_x_mul_prime hp hp2]
  constructor
  · rintro ⟨x, D, hx, hD, hnx, hdvd⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rcases hdvd with ⟨z₀, hz₀_eq⟩
    have hpx_pos : 1 ≤ p * x := Nat.mul_pos hp_pos hx
    have hr_pos : 1 ≤ 4 * x - p := by
      rcases H : 4 * x - p with _ | r
      · rw [H, zero_mul, zero_mul] at hz₀_eq
        have : 1 ≤ x * (D + p * x) := Nat.mul_pos hx (by omega)
        omega
      · omega
    have hcop_rx : Nat.Coprime (4 * x - p) x := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd (4 * x - p) x
      have hg_r : g ∣ 4 * x - p := Nat.gcd_dvd_left (4 * x - p) x
      have hg_x : g ∣ x := Nat.gcd_dvd_right (4 * x - p) x
      have hg_4x : g ∣ 4 * x := by
        have : 4 * x = x * 4 := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hg_x 4
      have h4x_eq : (4 * x - p) + p = 4 * x := by omega
      rw [← h4x_eq] at hg_4x
      have hg_p : g ∣ p := (Nat.dvd_add_right hg_r).mp hg_4x
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_x hg_p)
    have hdvd_mul : (4 * x - p) ∣ x * (D + p * x) := ⟨D * z₀, by linarith⟩
    have hdvd2 : (4 * x - p) ∣ D + p * x := hcop_rx.dvd_of_dvd_mul_left hdvd_mul
    have hprod : D * ((4 * x - p) * z₀) = D * x + p * x * x := by
      calc D * ((4 * x - p) * z₀) = (4 * x - p) * D * z₀ := by ring
        _ = x * (D + p * x) := hz₀_eq.symm
        _ = D * x + p * x * x := by ring
    have hle_z : x ≤ (4 * x - p) * z₀ := by
      by_contra hlt_z
      have h0 : D * ((4 * x - p) * z₀) < D * x :=
        Nat.mul_lt_mul_of_pos_left (by omega) hD
      have : 1 ≤ p * x * x := Nat.mul_pos (Nat.mul_pos hp_pos hx) hx
      omega
    refine ⟨x, D, hx, hD, hnx, ⟨(4 * x - p) * z₀ - x, ?_⟩, hdvd2⟩
    calc p * x * x = (D * x + p * x * x) - D * x := (Nat.add_sub_cancel_left _ _).symm
      _ = D * ((4 * x - p) * z₀) - D * x := by rw [← hprod]
      _ = D * ((4 * x - p) * z₀ - x) := (Nat.mul_sub_left_distrib _ _ _).symm
  · rintro ⟨x, D, hx, hD, hnx, hdvd1, hdvd2⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rw [← hasPosSol_iff_not_dvd_and_four_x_sub_p_mul_D_dvd_x_mul_prime hp hp2]
    exact hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_x_sub_n_dvd_add_nx hp2 hx hD hcop hdvd1 hdvd2

/-- Complete 2-Variable `(4 * x * y - p * (x + y)) ∣ p * x * x` Equivalence
for any odd prime `p`!
The right-hand side `p * x * x` is completely independent of `y`! -/
theorem hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_p_mul_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
      ¬ (p ∣ x) ∧ (4 * x * y - p * (x + y)) ∣ p * x * x := by
  rw [hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_x_sub_p_dvd_add_px_prime hp hp2]
  constructor
  · rintro ⟨x, D, hx, _hD, hnx, hdvd1, ⟨y, hy_eq⟩⟩
    have hpx_pos : 1 ≤ p * x := Nat.mul_pos hp.pos hx
    have hy_pos : 1 ≤ y := by
      rcases y with _ | y
      · rw [mul_zero] at hy_eq
        omega
      · omega
    have hD_eq : 4 * x * y - p * (x + y) = D := by
      have : (4 * x - p) * y = 4 * x * y - p * y := by
        calc (4 * x - p) * y = (4 * x) * y - p * y := Nat.sub_mul (4 * x) p y
          _ = 4 * x * y - p * y := by ring_nf
      have : p * (x + y) = p * x + p * y := by ring
      omega
    exact ⟨x, y, hx, hy_pos, hnx, hD_eq.symm ▸ hdvd1⟩
  · rintro ⟨x, y, hx, hy, hnx, hdvd⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rw [← hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_x_sub_p_dvd_add_px_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_mul_sub_dvd_n_mul_sq hp2 hx hy hcop hdvd

/-- Universal Unbranched Factor-8 `(8 * b * y - n * (2 * b + y)) ∣ 2 * b * y` Sufficiency Theorem
for all `n ≥ 1`!
Notice that the right-hand side `2 * b * y` is completely independent of `n`! -/
theorem hasPosSol_of_eight_mul_sub_dvd_two_by
    {n b y : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hy : 1 ≤ y)
    (hdvd : (8 * b * y - n * (2 * b + y)) ∣ 2 * b * y) :
    HasPosSol n := by
  refine hasPosSol_of_four_mul_sub_dvd_xy hn (by omega : 1 ≤ 2 * b) hy ?_
  have h1 : 4 * (2 * b) * y = 8 * b * y := by ring
  rwa [h1]

/-- Complete Unbranched Factor-8 `(8 * b * y - p * (2 * b + y)) ∣ 2 * b * y` Equivalence
with `¬ (p ∣ y)` for any odd prime `p`!
In any solution `4 / p = 1 / u₁ + 1 / u₂ + 1 / u₃`, at least two denominators are even, at least one
is divisible by `p`, and at least one is not divisible by `p`; by the pigeonhole principle, there is
always a permutation `(x, y, z)` with `2 ∣ x`, `¬ (p ∣ y)`, and `p ∣ z`! -/
theorem hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b y : ℕ, 1 ≤ b ∧ 1 ≤ y ∧
      ¬ (p ∣ y) ∧ (8 * b * y - p * (2 * b + y)) ∣ 2 * b * y := by
  have hp_pos : 1 ≤ p := hp.pos
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly p hp_pos] at hsol
    rcases hsol with ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, heq₀⟩
    have htwo_even : (x₀ % 2 = 0 ∧ y₀ % 2 = 0) ∨ (x₀ % 2 = 0 ∧ z₀ % 2 = 0) ∨ (y₀ % 2 = 0 ∧ z₀ % 2 = 0) := by
      by_contra hnot
      obtain ⟨kp, hkp⟩ : 2 ∣ p - 1 := by omega
      have hp_e : p = 2 * kp + 1 := by omega
      have hlhs : (4 * x₀ * y₀ * z₀) % 2 = 0 := by
        have : 4 * x₀ * y₀ * z₀ = 2 * (2 * x₀ * y₀ * z₀) := by ring
        omega
      rcases Nat.mod_two_eq_zero_or_one x₀ with hx2 | hx1 <;>
      rcases Nat.mod_two_eq_zero_or_one y₀ with hy2 | hy1 <;>
      rcases Nat.mod_two_eq_zero_or_one z₀ with hz2 | hz1
      · omega
      · omega
      · omega
      · obtain ⟨kx, hkx⟩ : 2 ∣ x₀ := Nat.dvd_of_mod_eq_zero hx2
        obtain ⟨ky, hky⟩ : 2 ∣ y₀ - 1 := by omega
        obtain ⟨kz, hkz⟩ : 2 ∣ z₀ - 1 := by omega
        have hy_e : y₀ = 2 * ky + 1 := by omega
        have hz_e : z₀ = 2 * kz + 1 := by omega
        have hrhs : (p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀)) % 2 = 1 := by
          have : p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) =
              2 * ((2 * kp + 1) * (kx * (2 * ky + 1) + kx * (2 * kz + 1) + 2 * ky * kz + ky + kz) + kp) + 1 := by
            rw [hp_e, hkx, hy_e, hz_e]; ring
          omega
        omega
      · omega
      · obtain ⟨kx, hkx⟩ : 2 ∣ x₀ - 1 := by omega
        obtain ⟨ky, hky⟩ : 2 ∣ y₀ := Nat.dvd_of_mod_eq_zero hy2
        obtain ⟨kz, hkz⟩ : 2 ∣ z₀ - 1 := by omega
        have hx_e : x₀ = 2 * kx + 1 := by omega
        have hz_e : z₀ = 2 * kz + 1 := by omega
        have hrhs : (p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀)) % 2 = 1 := by
          have : p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) =
              2 * ((2 * kp + 1) * (ky * (2 * kx + 1) + ky * (2 * kz + 1) + 2 * kx * kz + kx + kz) + kp) + 1 := by
            rw [hp_e, hx_e, hky, hz_e]; ring
          omega
        omega
      · obtain ⟨kx, hkx⟩ : 2 ∣ x₀ - 1 := by omega
        obtain ⟨ky, hky⟩ : 2 ∣ y₀ - 1 := by omega
        obtain ⟨kz, hkz⟩ : 2 ∣ z₀ := Nat.dvd_of_mod_eq_zero hz2
        have hx_e : x₀ = 2 * kx + 1 := by omega
        have hy_e : y₀ = 2 * ky + 1 := by omega
        have hrhs : (p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀)) % 2 = 1 := by
          have : p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) =
              2 * ((2 * kp + 1) * (kz * (2 * kx + 1) + kz * (2 * ky + 1) + 2 * kx * ky + kx + ky) + kp) + 1 := by
            rw [hp_e, hx_e, hy_e, hkz]; ring
          omega
        omega
      · obtain ⟨kx, hkx⟩ : 2 ∣ x₀ - 1 := by omega
        obtain ⟨ky, hky⟩ : 2 ∣ y₀ - 1 := by omega
        obtain ⟨kz, hkz⟩ : 2 ∣ z₀ - 1 := by omega
        have hx_e : x₀ = 2 * kx + 1 := by omega
        have hy_e : y₀ = 2 * ky + 1 := by omega
        have hz_e : z₀ = 2 * kz + 1 := by omega
        have hrhs : (p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀)) % 2 = 1 := by
          have : p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) =
              2 * ((2 * kp + 1) * (2 * kx * ky + 2 * kx * kz + 2 * ky * kz + 2 * kx + 2 * ky + 2 * kz + 1) + kp) + 1 := by
            rw [hp_e, hx_e, hy_e, hz_e]; ring
          omega
        omega
    have haux : ∀ u v w : ℕ, 1 ≤ u → 1 ≤ v → 1 ≤ w →
        4 * u * v * w = p * (u * v + u * w + v * w) →
        u % 2 = 0 → ¬ (p ∣ v) → p ∣ w →
        ∃ b y : ℕ, 1 ≤ b ∧ 1 ≤ y ∧ ¬ (p ∣ y) ∧ (8 * b * y - p * (2 * b + y)) ∣ 2 * b * y := by
      intro u v w hu hv _hw huvw hu2 hnv hpw
      obtain ⟨b, rfl⟩ : 2 ∣ u := Nat.dvd_of_mod_eq_zero hu2
      obtain ⟨c, rfl⟩ := hpw
      have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      have h1 : (8 * b * v) * c = (p * (2 * b + v)) * c + 2 * b * v := by
        have hp_mul : p * ((8 * b * v) * c) = p * ((p * (2 * b + v)) * c + 2 * b * v) := by
          calc p * ((8 * b * v) * c) = 4 * (2 * b) * v * (p * c) := by ring
            _ = p * ((2 * b) * v + (2 * b) * (p * c) + v * (p * c)) := huvw
            _ = p * ((p * (2 * b + v)) * c + 2 * b * v) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos hp_mul
      have hle : p * (2 * b + v) ≤ 8 * b * v := by
        by_contra hlt
        have h0 : (8 * b * v) * c < (p * (2 * b + v)) * c :=
          Nat.mul_lt_mul_of_pos_right (by omega) hc_pos
        omega
      refine ⟨b, v, hb_pos, hv, hnv, ⟨c, ?_⟩⟩
      calc 2 * b * v = ((p * (2 * b + v)) * c + 2 * b * v) - (p * (2 * b + v)) * c :=
          (Nat.add_sub_cancel_left _ _).symm
        _ = (8 * b * v) * c - (p * (2 * b + v)) * c := by rw [← h1]
        _ = (8 * b * v - p * (2 * b + v)) * c := (Nat.sub_mul _ _ _).symm
    have hmain : ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
        4 * x * y * z = p * (x * y + x * z + y * z) →
        x % 2 = 0 → y % 2 = 0 →
        ∃ b y' : ℕ, 1 ≤ b ∧ 1 ≤ y' ∧ ¬ (p ∣ y') ∧ (8 * b * y' - p * (2 * b + y')) ∣ 2 * b * y' := by
      intro x y z hx hy hz heq hx2 hy2
      have hp_dvd_xyz : p ∣ x ∨ p ∣ y ∨ p ∣ z := by
        have hp4 : p ∣ 4 * x * y * z := ⟨x * y + x * z + y * z, heq⟩
        have hcop4 : Nat.Coprime p 4 := by
          have hcop2 : Nat.Coprime p 2 := by
            rw [hp.coprime_iff_not_dvd]
            intro hp_dvd_2
            have := Nat.le_of_dvd (by omega) hp_dvd_2
            have := hp.two_le
            omega
          exact hcop2.mul_right hcop2
        have hpxyz : p ∣ x * y * z := by
          have : 4 * x * y * z = 4 * (x * y * z) := by ring
          rw [this] at hp4
          exact hcop4.dvd_of_dvd_mul_left hp4
        rcases hp.dvd_mul.mp hpxyz with hpxy | hpz
        · rcases hp.dvd_mul.mp hpxy with hpx | hpy
          · exact Or.inl hpx
          · exact Or.inr (Or.inl hpy)
        · exact Or.inr (Or.inr hpz)
      have hnot_all_dvd : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
        rintro ⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩, ⟨z₁, rfl⟩⟩
        have hx₁ : 1 ≤ x₁ := by rcases x₁ with _ | x₁ <;> omega
        have hy₁ : 1 ≤ y₁ := by rcases y₁ with _ | y₁ <;> omega
        have hz₁ : 1 ≤ z₁ := by rcases z₁ with _ | z₁ <;> omega
        have h1 : x₁ * y₁ ≤ x₁ * y₁ * z₁ := by
          calc x₁ * y₁ = (x₁ * y₁) * 1 := (mul_one _).symm
            _ ≤ (x₁ * y₁) * z₁ := Nat.mul_le_mul_left _ hz₁
        have h2 : x₁ * z₁ ≤ x₁ * y₁ * z₁ := by
          calc x₁ * z₁ = (x₁ * z₁) * 1 := (mul_one _).symm
            _ ≤ (x₁ * z₁) * y₁ := Nat.mul_le_mul_left _ hy₁
            _ = x₁ * y₁ * z₁ := by ring
        have h3 : y₁ * z₁ ≤ x₁ * y₁ * z₁ := by
          calc y₁ * z₁ = (y₁ * z₁) * 1 := (mul_one _).symm
            _ ≤ (y₁ * z₁) * x₁ := Nat.mul_le_mul_left _ hx₁
            _ = x₁ * y₁ * z₁ := by ring
        have h4 : 1 ≤ x₁ * y₁ * z₁ := Nat.mul_pos (Nat.mul_pos hx₁ hy₁) hz₁
        have heq1 : p * p * p * (4 * (x₁ * y₁ * z₁)) =
            p * p * p * (x₁ * y₁ + x₁ * z₁ + y₁ * z₁) := by
          calc p * p * p * (4 * (x₁ * y₁ * z₁))
              = 4 * (p * x₁) * (p * y₁) * (p * z₁) := by ring
            _ = p * ((p * x₁) * (p * y₁) + (p * x₁) * (p * z₁) + (p * y₁) * (p * z₁)) := heq
            _ = p * p * p * (x₁ * y₁ + x₁ * z₁ + y₁ * z₁) := by ring
        have hp3_pos : 1 ≤ p * p * p := Nat.mul_pos (Nat.mul_pos hp_pos hp_pos) hp_pos
        have heq2 : 4 * (x₁ * y₁ * z₁) = x₁ * y₁ + x₁ * z₁ + y₁ * z₁ :=
          Nat.eq_of_mul_eq_mul_left hp3_pos heq1
        omega
      by_cases hpx : p ∣ x <;> by_cases hpy : p ∣ y <;> by_cases hpz : p ∣ z
      · exact False.elim (hnot_all_dvd ⟨hpx, hpy, hpz⟩)
      · refine haux x z y hx hz hy ?_ hx2 hpz hpy
        calc 4 * x * z * y = 4 * x * y * z := by ring
          _ = p * (x * y + x * z + y * z) := heq
          _ = p * (x * z + x * y + z * y) := by ring
      · exact haux x y z hx hy hz heq hx2 hpy hpz
      · refine haux y z x hy hz hx ?_ hy2 hpz hpx
        calc 4 * y * z * x = 4 * x * y * z := by ring
          _ = p * (x * y + x * z + y * z) := heq
          _ = p * (y * z + y * x + z * x) := by ring
      · refine haux y x z hy hx hz ?_ hy2 hpx hpz
        calc 4 * y * x * z = 4 * x * y * z := by ring
          _ = p * (x * y + x * z + y * z) := heq
          _ = p * (y * x + y * z + x * z) := by ring
      · refine haux x z y hx hz hy ?_ hx2 hpz hpy
        calc 4 * x * z * y = 4 * x * y * z := by ring
          _ = p * (x * y + x * z + y * z) := heq
          _ = p * (x * z + x * y + z * y) := by ring
      · exact haux x y z hx hy hz heq hx2 hpy hpz
      · rcases hp_dvd_xyz with hpx' | hpy' | hpz'
        · exact False.elim (hpx hpx')
        · exact False.elim (hpy hpy')
        · exact False.elim (hpz hpz')
    rcases htwo_even with ⟨hx2, hy2⟩ | ⟨hx2, hz2⟩ | ⟨hy2, hz2⟩
    · exact hmain x₀ y₀ z₀ hx₀ hy₀ hz₀ heq₀ hx2 hy2
    · refine hmain x₀ z₀ y₀ hx₀ hz₀ hy₀ ?_ hx2 hz2
      calc 4 * x₀ * z₀ * y₀ = 4 * x₀ * y₀ * z₀ := by ring
        _ = p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) := heq₀
        _ = p * (x₀ * z₀ + x₀ * y₀ + z₀ * y₀) := by ring
    · refine hmain y₀ z₀ x₀ hy₀ hz₀ hx₀ ?_ hy2 hz2
      calc 4 * y₀ * z₀ * x₀ = 4 * x₀ * y₀ * z₀ := by ring
        _ = p * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) := heq₀
        _ = p * (y₀ * z₀ + y₀ * x₀ + z₀ * x₀) := by ring
  · rintro ⟨b, y, hb, hy, _hny, hdvd⟩
    exact hasPosSol_of_eight_mul_sub_dvd_two_by hp_pos hb hy hdvd

/-- Pure 2-Variable Unbranched Factor-8 `(8 * b * y - p * (2 * b + y)) ∣ 2 * b * y` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_eight_mul_sub_dvd_two_by_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b y : ℕ, 1 ≤ b ∧ 1 ≤ y ∧
      (8 * b * y - p * (2 * b + y)) ∣ 2 * b * y := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
  constructor
  · rintro ⟨b, y, hb, hy, _hny, hdvd⟩
    exact ⟨b, y, hb, hy, hdvd⟩
  · rintro ⟨b, y, hb, hy, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
    exact hasPosSol_of_eight_mul_sub_dvd_two_by hp_pos hb hy hdvd

/-- Universal `2 * (4 * y - n) ∣ D + n * y ∧ (4 * y - n) * D ∣ y * (D + n * y)` Sufficiency Theorem
for all `n ≥ 1`! -/
theorem hasPosSol_of_two_mul_four_y_sub_n_dvd_and_mul_D_dvd
    {n y D : ℕ} (hn : 1 ≤ n) (hy : 1 ≤ y) (hD : 1 ≤ D)
    (hdvd1 : 2 * (4 * y - n) ∣ D + n * y)
    (hdvd2 : (4 * y - n) * D ∣ y * (D + n * y)) :
    HasPosSol n := by
  rcases hdvd1 with ⟨b, hb_eq⟩
  exact hasPosSol_of_four_x_sub_n_dvd_and_mul_D_dvd_x_mul hn hy hD ⟨2 * b, by linarith⟩ hdvd2

/-- Complete Unbranched `2 * (4 * y - p) ∣ D + p * y ∧ (4 * y - p) * D ∣ y * (D + p * y)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_two_mul_four_y_sub_p_dvd_and_mul_D_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ y D : ℕ, 1 ≤ y ∧ 1 ≤ D ∧
      2 * (4 * y - p) ∣ D + p * y ∧ (4 * y - p) * D ∣ y * (D + p * y) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
  constructor
  · rintro ⟨b, y, hb, hy, _hny, ⟨z₀, hz₀_eq⟩⟩
    have h2by_pos : 1 ≤ 2 * b * y := Nat.mul_pos (by omega) hy
    set D := 8 * b * y - p * (2 * b + y)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z₀ = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * y := by
      by_contra hle
      have : 8 * b * y ≤ 2 * b * p := by
        have h1 : (4 * y) * (2 * b) ≤ p * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
        linarith
      have : p * (2 * b + y) = 2 * b * p + p * y := by ring
      omega
    have hDpy : D + p * y = 2 * (4 * y - p) * b := by
      have : (4 * y - p) * (2 * b) = 8 * b * y - 2 * b * p := by
        calc (4 * y - p) * (2 * b) = (4 * y) * (2 * b) - p * (2 * b) := Nat.sub_mul (4 * y) p (2 * b)
          _ = 8 * b * y - 2 * b * p := by ring_nf
      have : 2 * (4 * y - p) * b = (4 * y - p) * (2 * b) := by ring
      have : p * (2 * b + y) = 2 * b * p + p * y := by ring
      omega
    refine ⟨y, D, hy, hD_pos, ⟨b, hDpy⟩, ⟨z₀, ?_⟩⟩
    calc y * (D + p * y) = y * (2 * (4 * y - p) * b) := by rw [hDpy]
      _ = (4 * y - p) * (2 * b * y) := by ring
      _ = (4 * y - p) * (D * z₀) := by rw [hz₀_eq]
      _ = (4 * y - p) * D * z₀ := by ring
  · rintro ⟨y, D, hy, hD, hdvd1, hdvd2⟩
    rw [← hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
    exact hasPosSol_of_two_mul_four_y_sub_n_dvd_and_mul_D_dvd hp_pos hy hD hdvd1 hdvd2

/-- Universal Coprime `D ∣ n * y * y ∧ 2 * (4 * y - n) ∣ D + n * y` Sufficiency Theorem
for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_coprime_and_dvd_n_mul_sq_and_two_mul_four_y_sub_n_dvd
    {n y D : ℕ} (hn2 : n % 2 = 1) (hy : 1 ≤ y) (hD : 1 ≤ D)
    (hcop : Nat.Coprime y n)
    (hdvd1 : D ∣ n * y * y) (hdvd2 : 2 * (4 * y - n) ∣ D + n * y) :
    HasPosSol n := by
  rcases hdvd2 with ⟨b, hb_eq⟩
  exact hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_x_sub_n_dvd_add_nx
    hn2 hy hD hcop hdvd1 ⟨2 * b, by linarith⟩

/-- Complete Unbranched `D ∣ p * y * y ∧ 2 * (4 * y - p) ∣ D + p * y` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_two_mul_four_y_sub_p_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ y D : ℕ, 1 ≤ y ∧ 1 ≤ D ∧
      ¬ (p ∣ y) ∧ D ∣ p * y * y ∧ 2 * (4 * y - p) ∣ D + p * y := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
  constructor
  · rintro ⟨b, y, hb, hy, hny, ⟨z₀, hz₀_eq⟩⟩
    have h2by_pos : 1 ≤ 2 * b * y := Nat.mul_pos (by omega) hy
    set D := 8 * b * y - p * (2 * b + y)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z₀ = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * y := by
      by_contra hle
      have : 8 * b * y ≤ 2 * b * p := by
        have h1 : (4 * y) * (2 * b) ≤ p * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
        linarith
      have : p * (2 * b + y) = 2 * b * p + p * y := by ring
      omega
    have hDpy : D + p * y = 2 * (4 * y - p) * b := by
      have : (4 * y - p) * (2 * b) = 8 * b * y - 2 * b * p := by
        calc (4 * y - p) * (2 * b) = (4 * y) * (2 * b) - p * (2 * b) := Nat.sub_mul (4 * y) p (2 * b)
          _ = 8 * b * y - 2 * b * p := by ring_nf
      have : 2 * (4 * y - p) * b = (4 * y - p) * (2 * b) := by ring
      have : p * (2 * b + y) = 2 * b * p + p * y := by ring
      omega
    have hprod : D * ((4 * y - p) * z₀) = D * y + p * y * y := by
      calc D * ((4 * y - p) * z₀) = (4 * y - p) * (D * z₀) := by ring
        _ = (4 * y - p) * (2 * b * y) := by rw [← hz₀_eq]
        _ = y * (2 * (4 * y - p) * b) := by ring
        _ = y * (D + p * y) := by rw [← hDpy]
        _ = D * y + p * y * y := by ring
    have hle_z : y ≤ (4 * y - p) * z₀ := by
      by_contra hlt_z
      have h0 : D * ((4 * y - p) * z₀) < D * y :=
        Nat.mul_lt_mul_of_pos_left (by omega) hD_pos
      have : 1 ≤ p * y * y := Nat.mul_pos (Nat.mul_pos hp_pos hy) hy
      omega
    refine ⟨y, D, hy, hD_pos, hny, ⟨(4 * y - p) * z₀ - y, ?_⟩, ⟨b, hDpy⟩⟩
    calc p * y * y = (D * y + p * y * y) - D * y := (Nat.add_sub_cancel_left _ _).symm
      _ = D * ((4 * y - p) * z₀) - D * y := by rw [← hprod]
      _ = D * ((4 * y - p) * z₀ - y) := (Nat.mul_sub_left_distrib _ _ _).symm
  · rintro ⟨y, D, hy, hD, hny, hdvd1, hdvd2⟩
    have hcop : Nat.Coprime y p := (hp.coprime_iff_not_dvd.mpr hny).symm
    rw [← hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
    exact hasPosSol_of_coprime_and_dvd_n_mul_sq_and_two_mul_four_y_sub_n_dvd hp2 hy hD hcop hdvd1 hdvd2

/-- Universal Coprime Factor-8 `(8 * b * y - n * (2 * b + y)) ∣ n * y * y` Sufficiency Theorem
for all odd `n` (`n % 2 = 1`)!
The right-hand side `n * y * y` is completely independent of `b`! -/
theorem hasPosSol_of_coprime_and_eight_mul_sub_dvd_n_mul_sq
    {n b y : ℕ} (hn2 : n % 2 = 1) (hb : 1 ≤ b) (hy : 1 ≤ y)
    (hcop : Nat.Coprime y n)
    (hdvd : (8 * b * y - n * (2 * b + y)) ∣ n * y * y) :
    HasPosSol n := by
  refine hasPosSol_of_coprime_and_four_mul_sub_dvd_n_mul_sq hn2 hy (by omega : 1 ≤ 2 * b) hcop ?_
  have h1 : 4 * y * (2 * b) = 8 * b * y := by ring
  have h2 : y + 2 * b = 2 * b + y := by ring
  rwa [h1, h2]

/-- Complete Unbranched Factor-8 `(8 * b * y - p * (2 * b + y)) ∣ p * y * y` Equivalence
for any odd prime `p`!
The right-hand side `p * y * y` is completely independent of `b`! -/
theorem hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_p_mul_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b y : ℕ, 1 ≤ b ∧ 1 ≤ y ∧
      ¬ (p ∣ y) ∧ (8 * b * y - p * (2 * b + y)) ∣ p * y * y := by
  rw [hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨y, D, hy, _hD, hny, hdvd1, ⟨b, hb_eq⟩⟩
    have hpy_pos : 1 ≤ p * y := Nat.mul_pos hp.pos hy
    have hb_pos : 1 ≤ b := by
      rcases b with _ | b
      · rw [mul_zero] at hb_eq
        omega
      · omega
    have hD_eq : 8 * b * y - p * (2 * b + y) = D := by
      have : (4 * y - p) * (2 * b) = 8 * b * y - 2 * b * p := by
        calc (4 * y - p) * (2 * b) = (4 * y) * (2 * b) - p * (2 * b) := Nat.sub_mul (4 * y) p (2 * b)
          _ = 8 * b * y - 2 * b * p := by ring_nf
      have : 2 * (4 * y - p) * b = (4 * y - p) * (2 * b) := by ring
      have : p * (2 * b + y) = 2 * b * p + p * y := by ring
      omega
    exact ⟨b, y, hb_pos, hy, hny, hD_eq.symm ▸ hdvd1⟩
  · rintro ⟨b, y, hb, hy, hny, hdvd⟩
    have hcop : Nat.Coprime y p := (hp.coprime_iff_not_dvd.mpr hny).symm
    rw [← hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_eight_mul_sub_dvd_n_mul_sq hp2 hb hy hcop hdvd

/-- Universal `2 * (4 * b * c - (b + n * c)) ∣ n * b * c` Sufficiency Theorem for all `n ≥ 1`! -/
theorem hasPosSol_of_two_mul_four_bc_sub_dvd_nbc
    {n b c : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hdvd : 2 * (4 * b * c - (b + n * c)) ∣ n * b * c) :
    HasPosSol n := by
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  exact hasPosSol_of_four_bc_sub_dvd_nbc hn hb hc ⟨2 * z₀, by linarith⟩

/-- Complete Unbranched `2 * (4 * b * c - (b + p * c)) ∣ p * b * c` Equivalence with `¬ (p ∣ b)`
for any odd prime `p`!
Notice the extra factor of `2` on the left-hand side compared to `hasPosSol_iff_four_bc_sub_dvd_pbc_prime`! -/
theorem hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
      ¬ (p ∣ b) ∧ 2 * (4 * b * c - (b + p * c)) ∣ p * b * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
  constructor
  · rintro ⟨b₀, y, hb₀, hy, hny, ⟨c, hc_eq⟩⟩
    have h2b₀y_pos : 1 ≤ 2 * b₀ * y := Nat.mul_pos (by omega) hy
    have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
    have hsub_pos : 1 ≤ 8 * b₀ * y - p * (2 * b₀ + y) := by
      have : 8 * b₀ * y - p * (2 * b₀ + y) ≠ 0 := by
        intro h0
        have : (8 * b₀ * y - p * (2 * b₀ + y)) * c = 0 := by rw [h0]; ring
        omega
      omega
    have hprod : (4 * y * c) * (2 * b₀) = (y + p * c) * (2 * b₀) + p * y * c := by
      have h1 : (8 * b₀ * y) * c = (p * (2 * b₀ + y)) * c + 2 * b₀ * y := by
        have h2 : (8 * b₀ * y - p * (2 * b₀ + y)) * c = (8 * b₀ * y) * c - (p * (2 * b₀ + y)) * c :=
          Nat.sub_mul _ _ _
        have h3 : (p * (2 * b₀ + y)) * c ≤ (8 * b₀ * y) * c :=
          Nat.mul_le_mul_right c (by omega)
        omega
      calc (4 * y * c) * (2 * b₀) = (8 * b₀ * y) * c := by ring
        _ = (p * (2 * b₀ + y)) * c + 2 * b₀ * y := h1
        _ = (y + p * c) * (2 * b₀) + p * y * c := by ring
    have hle : y + p * c ≤ 4 * y * c := by
      by_contra hlt
      have h0 : (4 * y * c) * (2 * b₀) < (y + p * c) * (2 * b₀) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    refine ⟨y, c, hy, hc_pos, hny, ⟨b₀, ?_⟩⟩
    calc p * y * c = ((y + p * c) * (2 * b₀) + p * y * c) - (y + p * c) * (2 * b₀) :=
        (Nat.add_sub_cancel_left _ _).symm
      _ = (4 * y * c) * (2 * b₀) - (y + p * c) * (2 * b₀) := by rw [← hprod]
      _ = (4 * y * c - (y + p * c)) * (2 * b₀) := (Nat.sub_mul _ _ _).symm
      _ = 2 * (4 * y * c - (y + p * c)) * b₀ := by ring
  · rintro ⟨b, c, hb, hc, _hnb, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
    exact hasPosSol_of_two_mul_four_bc_sub_dvd_nbc hp_pos hb hc hdvd

/-- Pure 2-Variable `2 * (4 * b * c - (b + p * c)) ∣ p * b * c` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_two_mul_four_bc_sub_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧
      2 * (4 * b * c - (b + p * c)) ∣ p * b * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, _hnb, hdvd⟩
    exact ⟨b, c, hb, hc, hdvd⟩
  · rintro ⟨b, c, hb, hc, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
    exact hasPosSol_of_two_mul_four_bc_sub_dvd_nbc hp_pos hb hc hdvd

/-- Universal `(4 * b - n) ∣ D + b ∧ 2 * (4 * b - n) * D ∣ n * b * (D + b)` Sufficiency Theorem
for all `n ≥ 1`! -/
theorem hasPosSol_of_four_b_sub_n_dvd_and_two_mul_D_dvd
    {n b D : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (hdvd1 : (4 * b - n) ∣ D + b)
    (hdvd2 : 2 * (4 * b - n) * D ∣ n * b * (D + b)) :
    HasPosSol n := by
  rcases hdvd2 with ⟨z₀, hz₀_eq⟩
  exact hasPosSol_of_four_b_sub_n_dvd_and_mul_dvd hn hb hD hdvd1 ⟨2 * z₀, by linarith⟩

/-- Complete `(4 * b - p) ∣ D + b ∧ 2 * (4 * b - p) * D ∣ p * b * (D + b)` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_four_b_sub_p_dvd_and_two_mul_D_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b D : ℕ, 1 ≤ b ∧ 1 ≤ D ∧
      (4 * b - p) ∣ D + b ∧ 2 * (4 * b - p) * D ∣ p * b * (D + b) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, _hnb, ⟨z₀, hz₀_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : 2 * D * z₀ = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * b := by
      by_contra hle
      have : 4 * b * c ≤ p * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hDb : D + b = (4 * b - p) * c := by
      have : (4 * b - p) * c = 4 * b * c - p * c := by
        calc (4 * b - p) * c = (4 * b) * c - p * c := Nat.sub_mul (4 * b) p c
          _ = 4 * b * c - p * c := by ring_nf
      omega
    refine ⟨b, D, hb, hD_pos, ⟨c, hDb⟩, ⟨z₀, ?_⟩⟩
    calc p * b * (D + b) = p * b * ((4 * b - p) * c) := by rw [hDb]
      _ = (4 * b - p) * (p * b * c) := by ring
      _ = (4 * b - p) * (2 * D * z₀) := by rw [hz₀_eq]
      _ = 2 * (4 * b - p) * D * z₀ := by ring
  · rintro ⟨b, D, hb, hD, hdvd1, hdvd2⟩
    rw [← hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
    exact hasPosSol_of_four_b_sub_n_dvd_and_two_mul_D_dvd hp_pos hb hD hdvd1 hdvd2

/-- Universal Coprime Single-Divisibility `2 * (4 * b - n) * D ∣ n * b * (D + b)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_coprime_and_two_mul_four_b_sub_n_mul_D_dvd
    {n b D : ℕ} (hn2 : n % 2 = 1) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (hcop : Nat.Coprime b n)
    (hdvd : 2 * (4 * b - n) * D ∣ n * b * (D + b)) :
    HasPosSol n := by
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  exact hasPosSol_of_coprime_and_four_b_sub_n_mul_D_dvd hn2 hb hD hcop ⟨2 * z₀, by linarith⟩

/-- Complete Unbranched Single-Divisibility `2 * (4 * b - p) * D ∣ p * b * (D + b)` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b D : ℕ, 1 ≤ b ∧ 1 ≤ D ∧
      ¬ (p ∣ b) ∧ 2 * (4 * b - p) * D ∣ p * b * (D + b) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, hnb, ⟨z₀, hz₀_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : 2 * D * z₀ = 0 := by rw [hD0]; ring
        omega
      omega
    have hlt : p < 4 * b := by
      by_contra hle
      have : 4 * b * c ≤ p * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hDb : D + b = (4 * b - p) * c := by
      have : (4 * b - p) * c = 4 * b * c - p * c := by
        calc (4 * b - p) * c = (4 * b) * c - p * c := Nat.sub_mul (4 * b) p c
          _ = 4 * b * c - p * c := by ring_nf
      omega
    refine ⟨b, D, hb, hD_pos, hnb, ⟨z₀, ?_⟩⟩
    calc p * b * (D + b) = p * b * ((4 * b - p) * c) := by rw [hDb]
      _ = (4 * b - p) * (p * b * c) := by ring
      _ = (4 * b - p) * (2 * D * z₀) := by rw [hz₀_eq]
      _ = 2 * (4 * b - p) * D * z₀ := by ring
  · rintro ⟨b, D, hb, hD, hnb, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
    exact hasPosSol_of_coprime_and_two_mul_four_b_sub_n_mul_D_dvd hp2 hb hD hcop hdvd

/-- Universal Subtraction-Free Coprime `4 ∣ n + r ∧ 32 * r * D ∣ n * (n + r) * (4 * D + n + r)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_coprime_and_four_dvd_add_and_thirty_two_rD_dvd
    {n r D : ℕ} (hn2 : n % 2 = 1) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hcop : Nat.Coprime r n) (h4 : 4 ∣ n + r)
    (hdvd : 32 * r * D ∣ n * (n + r) * (4 * D + n + r)) :
    HasPosSol n := by
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  exact hasPosSol_of_coprime_and_four_dvd_add_and_sixteen_rD_dvd
    hn2 hr hD hcop h4 ⟨2 * z₀, by linarith⟩

/-- Complete Subtraction-Free `4 ∣ p + r ∧ 32 * r * D ∣ p * (p + r) * (4 * D + p + r)` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_dvd_add_and_thirty_two_rD_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r D : ℕ, 1 ≤ r ∧ 1 ≤ D ∧
      ¬ (p ∣ r) ∧ 4 ∣ p + r ∧ 32 * r * D ∣ p * (p + r) * (4 * D + p + r) := by
  rw [hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, hb, hD, hnb, ⟨z₀, hz₀_eq⟩⟩
    have hr_pos : 1 ≤ 4 * b - p := by
      rcases H : 4 * b - p with _ | r
      · rw [H, mul_zero, zero_mul, zero_mul] at hz₀_eq
        have : 1 ≤ p * b * (D + b) := Nat.mul_pos (Nat.mul_pos hp.pos hb) (by omega)
        omega
      · omega
    set r := 4 * b - p
    have hpr : p + r = 4 * b := by omega
    have hnr : ¬ (p ∣ r) := by
      intro hpr_dvd
      have hp_4b : p ∣ 4 * b := by
        rw [← hpr]
        exact dvd_add dvd_rfl hpr_dvd
      have hcop4 : Nat.Coprime p 4 := by
        have hcop2 : Nat.Coprime p 2 := by
          rw [hp.coprime_iff_not_dvd]
          intro hp_dvd_2
          have := Nat.le_of_dvd (by omega) hp_dvd_2
          have := hp.two_le
          omega
        exact hcop2.mul_right hcop2
      exact hnb (hcop4.dvd_of_dvd_mul_left hp_4b)
    refine ⟨r, D, hr_pos, hD, hnr, ⟨b, hpr⟩, ⟨z₀, ?_⟩⟩
    have h4Db : 4 * D + p + r = 4 * (D + b) := by omega
    calc p * (p + r) * (4 * D + p + r) = p * (4 * b) * (4 * (D + b)) := by rw [hpr, h4Db]
      _ = 16 * (p * b * (D + b)) := by ring
      _ = 16 * (2 * r * D * z₀) := by rw [hz₀_eq]
      _ = 32 * r * D * z₀ := by ring
  · rintro ⟨r, D, hr, hD, hnr, h4, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_dvd_add_and_thirty_two_rD_dvd hp2 hr hD hcop h4 hdvd

/-- Universal Coprime `2 * D ∣ n * b * (D + b) ∧ (4 * b - n) ∣ D + b` Sufficiency Theorem
for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_coprime_and_two_mul_D_dvd_and_four_b_sub_n_dvd
    {n b D : ℕ} (hn2 : n % 2 = 1) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (hcop : Nat.Coprime b n)
    (hdvd1 : 2 * D ∣ n * b * (D + b))
    (hdvd2 : (4 * b - n) ∣ D + b) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd1 with ⟨q, hq_eq⟩
  have hprod : D * (2 * q) = D * (n * b) + n * b * b := by
    calc D * (2 * q) = 2 * D * q := by ring
      _ = n * b * (D + b) := hq_eq.symm
      _ = D * (n * b) + n * b * b := by ring
  have hle : n * b ≤ 2 * q := by
    by_contra hlt
    have h0 : D * (2 * q) < D * (n * b) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hD
    have : 1 ≤ n * b * b := Nat.mul_pos (Nat.mul_pos hn hb) hb
    omega
  have hdvd_nbb : D ∣ n * b * b := ⟨2 * q - n * b, by
    calc n * b * b = (D * (n * b) + n * b * b) - D * (n * b) :=
        (Nat.add_sub_cancel_left _ _).symm
      _ = D * (2 * q) - D * (n * b) := by rw [← hprod]
      _ = D * (2 * q - n * b) := (Nat.mul_sub_left_distrib _ _ _).symm⟩
  exact hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_b_sub_n_dvd hn hb hD hcop hdvd_nbb hdvd2

/-- Complete Unbranched `2 * D ∣ p * b * (D + b) ∧ (4 * b - p) ∣ D + b` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_two_mul_D_dvd_and_four_b_sub_p_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b D : ℕ, 1 ≤ b ∧ 1 ≤ D ∧
      ¬ (p ∣ b) ∧ 2 * D ∣ p * b * (D + b) ∧ (4 * b - p) ∣ D + b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, hb, hD, hnb, ⟨z₀, hz₀_eq⟩⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    have hr_pos : 1 ≤ 4 * b - p := by
      rcases H : 4 * b - p with _ | r
      · rw [H, mul_zero, zero_mul, zero_mul] at hz₀_eq
        have : 1 ≤ p * b * (D + b) := Nat.mul_pos (Nat.mul_pos hp_pos hb) (by omega)
        omega
      · omega
    have hcop_rb : Nat.Coprime (4 * b - p) b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd (4 * b - p) b
      have hg_r : g ∣ 4 * b - p := Nat.gcd_dvd_left (4 * b - p) b
      have hg_b : g ∣ b := Nat.gcd_dvd_right (4 * b - p) b
      have hg_4b : g ∣ 4 * b := by
        have : 4 * b = b * 4 := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hg_b 4
      have h4b_eq : (4 * b - p) + p = 4 * b := by omega
      rw [← h4b_eq] at hg_4b
      have hg_p : g ∣ p := (Nat.dvd_add_right hg_r).mp hg_4b
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_b hg_p)
    have hcop_rp : Nat.Coprime (4 * b - p) p := by
      have hcop_2p : Nat.Coprime 2 p :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hcop_4p : Nat.Coprime 4 p := hcop_2p.mul_left hcop_2p
      have hcop_4bp : Nat.Coprime (4 * b) p := hcop_4p.mul_left hcop
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd (4 * b - p) p
      have hg_r : g ∣ 4 * b - p := Nat.gcd_dvd_left (4 * b - p) p
      have hg_p : g ∣ p := Nat.gcd_dvd_right (4 * b - p) p
      have hg_4b : g ∣ 4 * b := by
        have h4b_eq : (4 * b - p) + p = 4 * b := by omega
        rw [← h4b_eq]
        exact dvd_add hg_r hg_p
      exact Nat.dvd_one.mp (hcop_4bp.gcd_eq_one ▸ Nat.dvd_gcd hg_4b hg_p)
    have hcop_rpb : Nat.Coprime (4 * b - p) (p * b) := hcop_rp.mul_right hcop_rb
    have hdvd_mul : (4 * b - p) ∣ (p * b) * (D + b) := ⟨2 * D * z₀, by linarith⟩
    exact ⟨b, D, hb, hD, hnb, ⟨(4 * b - p) * z₀, by linarith⟩,
      hcop_rpb.dvd_of_dvd_mul_left hdvd_mul⟩
  · rintro ⟨b, D, hb, hD, hnb, hdvd1, hdvd2⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_two_mul_D_dvd_and_four_b_sub_n_dvd hp2 hb hD hcop hdvd1 hdvd2

/-- Universal `(4 * c - 1) ∣ D + n * c ∧ 2 * (4 * c - 1) * D ∣ n * c * (D + n * c)`
Sufficiency Theorem for all `n ≥ 1`! -/
theorem hasPosSol_of_four_c_sub_one_dvd_and_two_mul_D_dvd
    {n c D : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hD : 1 ≤ D)
    (hdvd1 : (4 * c - 1) ∣ D + n * c)
    (hdvd2 : 2 * (4 * c - 1) * D ∣ n * c * (D + n * c)) :
    HasPosSol n := by
  rcases hdvd2 with ⟨z₀, hz₀_eq⟩
  exact hasPosSol_of_four_c_sub_one_dvd_and_mul_dvd hn hc hD hdvd1 ⟨2 * z₀, by linarith⟩

/-- Complete `(4 * c - 1) ∣ D + p * c ∧ 2 * (4 * c - 1) * D ∣ p * c * (D + p * c)` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_four_c_sub_one_dvd_and_two_mul_D_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ c D : ℕ, 1 ≤ c ∧ 1 ≤ D ∧
      (4 * c - 1) ∣ D + p * c ∧ 2 * (4 * c - 1) * D ∣ p * c * (D + p * c) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, ⟨z₀, hz₀_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := 4 * b * c - (b + p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : 2 * D * z₀ = 0 := by rw [hD0]; ring
        omega
      omega
    have hDpc : D + p * c = (4 * c - 1) * b := by
      have : (4 * c - 1) * b = 4 * b * c - b := by
        calc (4 * c - 1) * b = (4 * c) * b - 1 * b := Nat.sub_mul (4 * c) 1 b
          _ = 4 * b * c - b := by ring_nf
      omega
    refine ⟨c, D, hc, hD_pos, ⟨b, hDpc⟩, ⟨z₀, ?_⟩⟩
    calc p * c * (D + p * c) = p * c * ((4 * c - 1) * b) := by rw [hDpc]
      _ = (4 * c - 1) * (p * b * c) := by ring
      _ = (4 * c - 1) * (2 * D * z₀) := by rw [hz₀_eq]
      _ = 2 * (4 * c - 1) * D * z₀ := by ring
  · rintro ⟨c, D, hc, hD, hdvd1, hdvd2⟩
    rw [← hasPosSol_iff_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
    exact hasPosSol_of_four_c_sub_one_dvd_and_two_mul_D_dvd hp_pos hc hD hdvd1 hdvd2

/-- Universal Dual Coprime Single-Divisibility `2 * (4 * c - 1) * D ∣ n * c * (D + n * c)`
Sufficiency Theorem for all `n ≥ 1`! -/
theorem hasPosSol_of_coprime_four_c_sub_one_and_two_mul_D_dvd
    {n c D : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hD : 1 ≤ D)
    (hcop : Nat.Coprime (4 * c - 1) n)
    (hdvd : 2 * (4 * c - 1) * D ∣ n * c * (D + n * c)) :
    HasPosSol n := by
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  exact hasPosSol_of_coprime_four_c_sub_one_and_mul_D_dvd hn hc hD hcop ⟨2 * z₀, by linarith⟩

/-- Universal Coprime Divisor Single-Divisibility `2 * (4 * b - n) * D ∣ n * b * (D + u * b)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`) and `u ∣ n`! -/
theorem hasPosSol_of_coprime_and_dvd_n_and_two_mul_four_b_sub_n_mul_D_dvd
    {n u b D : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (hu_dvd : u ∣ n) (hcop : Nat.Coprime b n)
    (hdvd : 2 * (4 * b - n) * D ∣ n * b * (D + u * b)) :
    HasPosSol n := by
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  exact hasPosSol_of_coprime_and_dvd_n_and_four_b_sub_n_mul_D_dvd
    hn2 hu hb hD hu_dvd hcop ⟨2 * z₀, by linarith⟩

/-- Universal Coprime Single-Divisibility `2 * (4 * x - n) * D ∣ n * x * (D + n * x)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_coprime_and_two_mul_four_x_sub_n_mul_D_dvd_add_nx
    {n x D : ℕ} (hn2 : n % 2 = 1) (hx : 1 ≤ x) (hD : 1 ≤ D)
    (hcop : Nat.Coprime x n)
    (hdvd : 2 * (4 * x - n) * D ∣ n * x * (D + n * x)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  exact hasPosSol_of_coprime_and_dvd_n_and_two_mul_four_b_sub_n_mul_D_dvd
    hn2 hn hx hD dvd_rfl hcop hdvd

/-- Complete Unbranched Single-Divisibility `2 * (4 * x - p) * D ∣ p * x * (D + p * x)` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_two_mul_four_x_sub_p_mul_D_dvd_add_px_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x D : ℕ, 1 ≤ x ∧ 1 ≤ D ∧
      ¬ (p ∣ x) ∧ 2 * (4 * x - p) * D ∣ p * x * (D + p * x) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, hb, hD, hnb, ⟨z₀, hz₀_eq⟩⟩
    refine ⟨b, p * D, hb, Nat.mul_pos hp_pos hD, hnb, ⟨z₀, ?_⟩⟩
    calc p * b * (p * D + p * b) = p * (p * b * (D + b)) := by ring
      _ = p * (2 * (4 * b - p) * D * z₀) := by rw [hz₀_eq]
      _ = 2 * (4 * b - p) * (p * D) * z₀ := by ring
  · rintro ⟨x, D, hx, hD, hnx, hdvd⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rw [← hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_two_mul_four_x_sub_n_mul_D_dvd_add_nx hp2 hx hD hcop hdvd

/-- Complete Unbranched Divisor Single-Divisibility `2 * (4 * b - p) * D ∣ p * b * (D + u * b)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u b D : ℕ, 1 ≤ u ∧ 1 ≤ b ∧ 1 ≤ D ∧
      u ∣ p ∧ ¬ (p ∣ b) ∧ 2 * (4 * b - p) * D ∣ p * b * (D + u * b) := by
  rw [hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime hp hp2]
  constructor
  · rintro ⟨b, D, hb, hD, hnb, hdvd⟩
    refine ⟨1, b, D, le_rfl, hb, hD, one_dvd p, hnb, ?_⟩
    rwa [one_mul]
  · rintro ⟨u, b, D, hu, hb, hD, hu_dvd, hnb, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_not_dvd_and_two_mul_four_b_sub_p_mul_D_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_dvd_n_and_two_mul_four_b_sub_n_mul_D_dvd
      hp2 hu hb hD hu_dvd hcop hdvd

/-- Universal `u * v = 2` Factor-8 `(8 * b * c - (u * b + v * n * c)) ∣ n * b * c`
Sufficiency Theorem for all `n ≥ 1`! -/
theorem hasPosSol_of_mul_eq_two_and_eight_bc_sub_dvd_nbc
    {n u v b c : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (huv : u * v = 2)
    (hdvd : (8 * b * c - (u * b + v * n * c)) ∣ n * b * c) :
    HasPosSol n := by
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  refine hasPosSol_of_four_bc_sub_dvd_nbc hn (Nat.mul_pos hu hb) (Nat.mul_pos hv hc) ⟨u * v * z₀, ?_⟩
  have hsub : 4 * (u * b) * (v * c) - (u * b + n * (v * c)) = 8 * b * c - (u * b + v * n * c) := by
    have h1 : 4 * (u * b) * (v * c) = 4 * (u * v) * b * c := by ring
    have h2 : n * (v * c) = v * n * c := by ring
    rw [h1, huv, h2]
  rw [hsub]
  calc n * (u * b) * (v * c) = u * v * (n * b * c) := by ring
    _ = u * v * ((8 * b * c - (u * b + v * n * c)) * z₀) := by rw [hz₀_eq]
    _ = (8 * b * c - (u * b + v * n * c)) * (u * v * z₀) := by ring

/-- Complete `u * v = 2` Unbranched Factor-8 `(8 * b * c - (u * b + v * p * c)) ∣ p * b * c`
Equivalence with `¬ (p ∣ b)` for any odd prime `p`!
Notice that the factor of `2` on the right-hand side `2 * p * b * c` of
`hasPosSol_iff_eight_bc_sub_dvd_two_pbc_prime` is completely eliminated! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_bc_sub_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v b c : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ b ∧ 1 ≤ c ∧
      u * v = 2 ∧ ¬ (p ∣ b) ∧ (8 * b * c - (u * b + v * p * c)) ∣ p * b * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, hnb, ⟨z₀, hz₀_eq⟩⟩
    have heven_pbc : 2 ∣ p * (b * c) := ⟨(4 * b * c - (b + p * c)) * z₀, by linarith⟩
    have hcop2p : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have heven_bc : 2 ∣ b * c := hcop2p.dvd_of_dvd_mul_left heven_pbc
    rcases Nat.prime_two.dvd_mul.mp heven_bc with ⟨b₁, rfl⟩ | ⟨c₁, rfl⟩
    · have hb₁_pos : 1 ≤ b₁ := by rcases b₁ with _ | b₁ <;> omega
      have hnb₁ : ¬ (p ∣ b₁) := fun h => hnb (dvd_mul_of_dvd_right h 2)
      refine ⟨2, 1, b₁, c, by omega, le_rfl, hb₁_pos, hc, by ring, hnb₁, ⟨z₀, ?_⟩⟩
      have hmul : 2 * (p * b₁ * c) = 2 * ((8 * b₁ * c - (2 * b₁ + 1 * p * c)) * z₀) := by
        calc 2 * (p * b₁ * c) = p * (2 * b₁) * c := by ring
          _ = 2 * (4 * (2 * b₁) * c - (2 * b₁ + p * c)) * z₀ := hz₀_eq
          _ = 2 * ((8 * b₁ * c - (2 * b₁ + 1 * p * c)) * z₀) := by ring_nf
      linarith
    · have hc₁_pos : 1 ≤ c₁ := by rcases c₁ with _ | c₁ <;> omega
      refine ⟨1, 2, b, c₁, le_rfl, by omega, hb, hc₁_pos, by ring, hnb, ⟨z₀, ?_⟩⟩
      have hmul : 2 * (p * b * c₁) = 2 * ((8 * b * c₁ - (1 * b + 2 * p * c₁)) * z₀) := by
        calc 2 * (p * b * c₁) = p * b * (2 * c₁) := by ring
          _ = 2 * (4 * b * (2 * c₁) - (b + p * (2 * c₁))) * z₀ := hz₀_eq
          _ = 2 * ((8 * b * c₁ - (1 * b + 2 * p * c₁)) * z₀) := by ring_nf
      linarith
  · rintro ⟨u, v, b, c, hu, hv, hb, hc, huv, _hnb, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_two_mul_four_bc_sub_dvd_pbc_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_eight_bc_sub_dvd_nbc hp_pos hu hv hb hc huv hdvd

/-- Pure 2-Variable Factor-8 `(8 * b * c - (2 * b + p * c)) ∣ p * b * c ∨ (8 * b * c - (b + 2 * p * c)) ∣ p * b * c`
Equivalence with `¬ (p ∣ b)` for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_eight_bc_sub_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ ¬ (p ∣ b) ∧
      ((8 * b * c - (2 * b + p * c)) ∣ p * b * c ∨
       (8 * b * c - (b + 2 * p * c)) ∣ p * b * c) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨u, v, b, c, _hu, _hv, hb, hc, huv, hnb, hdvd⟩
    have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = 2 := by nlinarith
      rw [hu_eq, hv_eq] at hdvd
      rw [one_mul] at hdvd
      exact ⟨b, c, hb, hc, hnb, Or.inr hdvd⟩
    · have hv_eq : v = 1 := by nlinarith
      rw [hu_eq, hv_eq] at hdvd
      rw [ one_mul] at hdvd
      exact ⟨b, c, hb, hc, hnb, Or.inl hdvd⟩
  · rintro ⟨b, c, hb, hc, hnb, hdvd | hdvd⟩
    · refine ⟨2, 1, b, c, by omega, le_rfl, hb, hc, by ring, hnb, ?_⟩
      rwa [one_mul]
    · refine ⟨1, 2, b, c, le_rfl, by omega, hb, hc, by ring, hnb, ?_⟩
      rwa [one_mul]

/-- Unbranched `u * v = p` Factor-8 `(8 * b * c - (2 * u * b + v * c)) ∣ p * b * c` Equivalence
for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_p_and_eight_bc_sub_dvd_pbc_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v b c : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ b ∧ 1 ≤ c ∧
      u * v = p ∧ (8 * b * c - (2 * u * b + v * c)) ∣ p * b * c := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_eight_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨b, c, hb, hc, _hnb, hdvd | hdvd⟩
    · refine ⟨1, p, b, c, le_rfl, hp_pos, hb, hc, one_mul p, ?_⟩
      have : 2 * 1 * b + p * c = 2 * b + p * c := by ring
      rwa [this]
    · refine ⟨p, 1, c, b, hp_pos, le_rfl, hc, hb, mul_one p, ?_⟩
      have h1 : 8 * c * b = 8 * b * c := by ring
      have h2 : 2 * p * c + 1 * b = b + 2 * p * c := by ring
      have h3 : p * c * b = p * b * c := by ring
      rwa [h1, h2, h3]
  · rintro ⟨u, v, b, c, _hu, _hv, hb, hc, huv, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_eight_bc_sub_dvd_pbc_prime hp hp2]
    have hu_dvd : u ∣ p := ⟨v, huv.symm⟩
    rcases hp.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = p := by nlinarith
      rw [hu_eq, hv_eq] at hdvd
      have : 2 * 1 * b + p * c = 2 * b + p * c := by ring
      rw [this] at hdvd
      exact hasPosSol_of_mul_eq_two_and_eight_bc_sub_dvd_nbc hp_pos (by omega : 1 ≤ 2) le_rfl hb hc
        (by ring) (by rwa [one_mul])
    · have hv_eq : v = 1 := by
        rw [hu_eq] at huv
        have : p * v = p * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      rw [hu_eq, hv_eq] at hdvd
      refine hasPosSol_of_mul_eq_two_and_eight_bc_sub_dvd_nbc hp_pos le_rfl (by omega : 1 ≤ 2) hc hb
        (by ring) ?_
      have h1 : 8 * c * b = 8 * b * c := by ring
      have h2 : 1 * c + 2 * p * b = 2 * p * b + 1 * c := by ring
      have h3 : p * c * b = p * b * c := by ring
      rwa [h1, h2, h3]

/-- Universal Coprime `u * v = 2 ∧ D ∣ u * n * b^2 ∧ v * (4 * u * b - n) ∣ D + u * b`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_mul_eq_two_and_coprime_and_dvd_un_mul_sq_and_dvd
    {n u v b D : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (_hv : 1 ≤ v) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (huv : u * v = 2) (hcop : Nat.Coprime b n)
    (hdvd1 : D ∣ u * n * b * b)
    (hdvd2 : v * (4 * u * b - n) ∣ D + u * b) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd1 with ⟨q, hq_eq⟩
  rcases hdvd2 with ⟨c, hc_eq⟩
  have hcop_2n : Nat.Coprime 2 n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop_un : Nat.Coprime u n := by
    have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with rfl | rfl
    · exact Nat.coprime_one_left n
    · exact hcop_2n
  have hcop_ubn : Nat.Coprime (u * b) n := hcop_un.mul_left hcop
  have hdvd_sq : D ∣ n * (u * b) * (u * b) := ⟨u * q, by
    calc n * (u * b) * (u * b) = u * (u * n * b * b) := by ring
      _ = u * (D * q) := by rw [hq_eq]
      _ = D * (u * q) := by ring⟩
  have hdvd_add : (4 * (u * b) - n) ∣ D + u * b := ⟨v * c, by
    have h4ub : 4 * (u * b) = 4 * u * b := by ring
    rw [h4ub, hc_eq]
    ring⟩
  exact hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_b_sub_n_dvd
    hn (Nat.mul_pos hu hb) hD hcop_ubn hdvd_sq hdvd_add

/-- Complete Unbranched `u * v = 2 ∧ D ∣ u * p * b^2 ∧ v * (4 * u * b - p) ∣ D + u * b`
Equivalence for any odd prime `p`!
When `b` is odd (`u = 1, v = 2`), `D ∣ p * b^2` and `2 * (4 * b - p) ∣ D + b`;
when `b = 2 * b₁` is even (`u = 2, v = 1`), `D ∣ 2 * p * b₁^2` and `(8 * b₁ - p) ∣ D + 2 * b₁`! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v b D : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ b ∧ 1 ≤ D ∧
      u * v = 2 ∧ ¬ (p ∣ b) ∧ D ∣ u * p * b * b ∧ v * (4 * u * b - p) ∣ D + u * b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_two_mul_D_dvd_and_four_b_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨B, D, hB, hD, hnB, ⟨q, hq_eq⟩, ⟨c, hc_eq⟩⟩
    rcases Nat.mod_two_eq_zero_or_one B with hB0 | hB1
    · obtain ⟨b, rfl⟩ : 2 ∣ B := Nat.dvd_of_mod_eq_zero hB0
      have hb_pos : 1 ≤ b := by rcases b with _ | b <;> omega
      have hnb : ¬ (p ∣ b) := fun h => hnB (dvd_mul_of_dvd_right h 2)
      have hprod : D * q = D * (p * b) + 2 * p * b * b := by
        have h2 : 2 * (D * q) = 2 * (D * (p * b) + 2 * p * b * b) := by
          calc 2 * (D * q) = 2 * D * q := by ring
            _ = p * (2 * b) * (D + 2 * b) := hq_eq.symm
            _ = 2 * (D * (p * b) + 2 * p * b * b) := by ring
        linarith
      have hle : p * b ≤ q := by
        by_contra hlt
        have h0 : D * q < D * (p * b) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hD
        have : 1 ≤ 2 * p * b * b :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hp_pos) hb_pos) hb_pos
        omega
      refine ⟨2, 1, b, D, by omega, le_rfl, hb_pos, hD, by ring, hnb, ⟨q - p * b, ?_⟩, ⟨c, ?_⟩⟩
      · calc 2 * p * b * b = (D * (p * b) + 2 * p * b * b) - D * (p * b) :=
            (Nat.add_sub_cancel_left _ _).symm
          _ = D * q - D * (p * b) := by rw [← hprod]
          _ = D * (q - p * b) := (Nat.mul_sub_left_distrib _ _ _).symm
      · have h8b : 4 * (2 * b) = 4 * 2 * b := by ring
        rw [one_mul, hc_eq, h8b]
    · have hprod : D * (2 * q) = D * (p * B) + p * B * B := by
        calc D * (2 * q) = 2 * D * q := by ring
          _ = p * B * (D + B) := hq_eq.symm
          _ = D * (p * B) + p * B * B := by ring
      have hle : p * B ≤ 2 * q := by
        by_contra hlt
        have h0 : D * (2 * q) < D * (p * B) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hD
        have : 1 ≤ p * B * B := Nat.mul_pos (Nat.mul_pos hp_pos hB) hB
        omega
      have hdvd_pBB : D ∣ p * B * B := ⟨2 * q - p * B, by
        calc p * B * B = (D * (p * B) + p * B * B) - D * (p * B) :=
            (Nat.add_sub_cancel_left _ _).symm
          _ = D * (2 * q) - D * (p * B) := by rw [← hprod]
          _ = D * (2 * q - p * B) := (Nat.mul_sub_left_distrib _ _ _).symm⟩
      have heven_c : 2 ∣ c := by
        have h2_dvd : 2 ∣ p * B * ((4 * B - p) * c) := by
          rw [← hc_eq]
          exact ⟨D * q, by linarith⟩
        have hcop_2p : Nat.Coprime 2 p :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have hcop_2B : Nat.Coprime 2 B :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have hr_pos : 1 ≤ 4 * B - p := by
          rcases H : 4 * B - p with _ | r
          · rw [H, zero_mul] at hc_eq
            omega
          · omega
        have hcop_2r : Nat.Coprime 2 (4 * B - p) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have hcop_all : Nat.Coprime 2 (p * B * (4 * B - p)) :=
          (hcop_2p.mul_right hcop_2B).mul_right hcop_2r
        have h2_dvd' : 2 ∣ (p * B * (4 * B - p)) * c := by
          calc 2 ∣ p * B * ((4 * B - p) * c) := h2_dvd
            _ = (p * B * (4 * B - p)) * c := by ring
        exact hcop_all.dvd_of_dvd_mul_left h2_dvd'
      rcases heven_c with ⟨c₁, rfl⟩
      refine ⟨1, 2, B, D, le_rfl, by omega, hB, hD, by ring, hnB, ?_, ⟨c₁, ?_⟩⟩
      · rwa [one_mul]
      · rw [one_mul, hc_eq]
        ring
  · rintro ⟨u, v, b, D, hu, hv, hb, hD, huv, hnb, hdvd1, hdvd2⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_not_dvd_and_two_mul_D_dvd_and_four_b_sub_p_dvd_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_coprime_and_dvd_un_mul_sq_and_dvd
      hp2 hu hv hb hD huv hcop hdvd1 hdvd2

/-- Universal `u * v = 2` Coprime Factor-8 `(8 * b * c - (u * b + v * n * c)) ∣ u * n * b^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_mul_eq_two_and_coprime_and_eight_bc_sub_dvd_un_mul_sq
    {n u v b c : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (hv : 1 ≤ v) (hb : 1 ≤ b) (_hc : 1 ≤ c)
    (huv : u * v = 2) (hcop : Nat.Coprime b n)
    (hdvd : (8 * b * c - (u * b + v * n * c)) ∣ u * n * b * b) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd with ⟨q, hq_eq⟩
  have hunbb_pos : 1 ≤ u * n * b * b :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu hn) hb) hb
  set D := 8 * b * c - (u * b + v * n * c)
  have hD_pos : 1 ≤ D := by
    have : D ≠ 0 := by
      intro hD0
      have : D * q = 0 := by rw [hD0]; ring
      omega
    omega
  have h8bc : 4 * (u * b) * (v * c) = 8 * b * c := by
    calc 4 * (u * b) * (v * c) = 4 * (u * v) * b * c := by ring
      _ = 4 * 2 * b * c := by rw [huv]
      _ = 8 * b * c := by ring
  have hlt : n < 4 * u * b := by
    by_contra hle
    have h1 : (4 * u * b) * (v * c) ≤ n * (v * c) := Nat.mul_le_mul_right (v * c) (by omega)
    have h2 : (4 * u * b) * (v * c) = 8 * b * c := by linarith
    have h3 : n * (v * c) = v * n * c := by ring
    omega
  have hDub : D + u * b = v * (4 * u * b - n) * c := by
    have h1 : (4 * u * b - n) * (v * c) = (4 * u * b) * (v * c) - n * (v * c) :=
      Nat.sub_mul (4 * u * b) n (v * c)
    have h2 : (4 * u * b) * (v * c) = 8 * b * c := by linarith
    have h3 : n * (v * c) = v * n * c := by ring
    have h4 : v * (4 * u * b - n) * c = (4 * u * b - n) * (v * c) := by ring
    omega
  exact hasPosSol_of_mul_eq_two_and_coprime_and_dvd_un_mul_sq_and_dvd
    hn2 hu hv hb hD_pos huv hcop ⟨q, hq_eq⟩ ⟨c, hDub⟩

/-- Complete Unbranched `u * v = 2` Factor-8 `(8 * b * c - (u * b + v * p * c)) ∣ u * p * b^2`
Equivalence for any odd prime `p`!
Notice that the right-hand side `u * p * b * b` is completely independent of `c`! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_bc_sub_dvd_up_mul_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v b c : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ b ∧ 1 ≤ c ∧
      u * v = 2 ∧ ¬ (p ∣ b) ∧ (8 * b * c - (u * b + v * p * c)) ∣ u * p * b * b := by
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_prime hp hp2]
  constructor
  · rintro ⟨u, v, b, D, hu, hv, hb, _hD, huv, hnb, hdvd1, ⟨c, hc_eq⟩⟩
    have hub_pos : 1 ≤ u * b := Nat.mul_pos hu hb
    have hc_pos : 1 ≤ c := by
      rcases c with _ | c
      · rw [mul_zero] at hc_eq
        omega
      · omega
    have h8bc : 4 * (u * b) * (v * c) = 8 * b * c := by
      calc 4 * (u * b) * (v * c) = 4 * (u * v) * b * c := by ring
        _ = 4 * 2 * b * c := by rw [huv]
        _ = 8 * b * c := by ring
    have hD_eq : 8 * b * c - (u * b + v * p * c) = D := by
      have h1 : (4 * u * b - p) * (v * c) = (4 * u * b) * (v * c) - p * (v * c) :=
        Nat.sub_mul (4 * u * b) p (v * c)
      have h2 : (4 * u * b) * (v * c) = 8 * b * c := by linarith
      have h3 : p * (v * c) = v * p * c := by ring
      have h4 : v * (4 * u * b - p) * c = (4 * u * b - p) * (v * c) := by ring
      omega
    exact ⟨u, v, b, c, hu, hv, hb, hc_pos, huv, hnb, hD_eq.symm ▸ hdvd1⟩
  · rintro ⟨u, v, b, c, hu, hv, hb, hc, huv, hnb, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_coprime_and_eight_bc_sub_dvd_un_mul_sq
      hp2 hu hv hb hc huv hcop hdvd

/-- Universal `u * v = 2` Factor-8 `(8 * a * b - n * (a + v * b)) ∣ u * a * b`
Sufficiency Theorem for all `n ≥ 1`!
Notice that the right-hand side `u * a * b` has NO factor of `n`! -/
theorem hasPosSol_of_mul_eq_two_and_eight_ab_sub_dvd_uab
    {n u v a b : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (_hv : 1 ≤ v) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (huv : u * v = 2)
    (hdvd : (8 * a * b - n * (a + v * b)) ∣ u * a * b) :
    HasPosSol n := by
  rcases hdvd with ⟨c, hc_eq⟩
  refine hasPosSol_of_eight_mul_sub_dvd_two_by hn hb (Nat.mul_pos hu ha) ⟨v * c, ?_⟩
  have hsub : 8 * b * (u * a) - n * (2 * b + u * a) = u * (8 * a * b - n * (a + v * b)) := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : u * (8 * a * b) = 8 * b * (u * a) := by ring
    have h2 : u * (n * (a + v * b)) = n * (u * v * b + u * a) := by ring
    rw [h1, h2, huv]
  rw [hsub]
  calc 2 * b * (u * a) = (u * v) * b * (u * a) := by rw [huv]
    _ = v * u * (u * a * b) := by ring
    _ = v * u * ((8 * a * b - n * (a + v * b)) * c) := by rw [hc_eq]
    _ = u * (8 * a * b - n * (a + v * b)) * (v * c) := by ring

/-- Complete Unbranched `u * v = 2` Dividend-Independent-of-`p` Factor-8
`(8 * a * b - p * (a + v * b)) ∣ u * a * b` Equivalence with `¬ (p ∣ a)` for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧
      u * v = 2 ∧ ¬ (p ∣ a) ∧ (8 * a * b - p * (a + v * b)) ∣ u * a * b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
  constructor
  · rintro ⟨b, y, hb, hy, hny, ⟨z₀, hz₀_eq⟩⟩
    rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
    · obtain ⟨a, rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy0
      have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
      have hna : ¬ (p ∣ a) := fun h => hny (dvd_mul_of_dvd_right h 2)
      refine ⟨2, 1, a, b, by omega, le_rfl, ha_pos, hb, by ring, hna, ⟨z₀, ?_⟩⟩
      have hsub : 8 * b * (2 * a) - p * (2 * b + 2 * a) = 2 * (8 * a * b - p * (a + 1 * b)) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 : 2 * (8 * a * b) = 8 * b * (2 * a) := by ring
        have h2 : 2 * (p * (a + 1 * b)) = p * (2 * b + 2 * a) := by ring
        rw [h1, h2]
      have hmul : 2 * (2 * a * b) = 2 * ((8 * a * b - p * (a + 1 * b)) * z₀) := by
        calc 2 * (2 * a * b) = 2 * b * (2 * a) := by ring
          _ = (8 * b * (2 * a) - p * (2 * b + 2 * a)) * z₀ := hz₀_eq
          _ = 2 * (8 * a * b - p * (a + 1 * b)) * z₀ := by rw [hsub]
          _ = 2 * ((8 * a * b - p * (a + 1 * b)) * z₀) := by ring
      linarith
    · have h2by_pos : 1 ≤ 2 * b * y := Nat.mul_pos (Nat.mul_pos (by omega) hb) hy
      set D := 8 * b * y - p * (2 * b + y)
      have hlt : p * (2 * b + y) < 8 * b * y := by
        by_contra hle
        have hD0 : D = 0 := Nat.sub_eq_zero_of_le (by omega)
        have : D * z₀ = 0 := by rw [hD0, zero_mul]
        omega
      have hsum : D + p * (2 * b) + p * y = 8 * b * y := by
        have : p * (2 * b + y) = p * (2 * b) + p * y := by ring
        omega
      have hpy_odd : (p * y) % 2 = 1 := by
        rw [Nat.mul_mod, hp2, hy1]
      have hp2b_even : (p * (2 * b)) % 2 = 0 := by
        have : p * (2 * b) = 2 * (p * b) := by ring
        omega
      have h8by_even : (8 * b * y) % 2 = 0 := by
        have : 8 * b * y = 2 * (4 * b * y) := by ring
        omega
      have hD_odd : D % 2 = 1 := by omega
      have hcop_2D : Nat.Coprime 2 D :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have heven_z₀ : 2 ∣ z₀ := by
        have h2_dvd : 2 ∣ D * z₀ := ⟨b * y, by linarith⟩
        exact hcop_2D.dvd_of_dvd_mul_left h2_dvd
      rcases heven_z₀ with ⟨c, rfl⟩
      refine ⟨1, 2, y, b, le_rfl, by omega, hy, hb, by ring, hny, ⟨c, ?_⟩⟩
      have hD_eq : 8 * y * b - p * (y + 2 * b) = D := by
        have h1 : 8 * y * b = 8 * b * y := by ring
        have h2 : y + 2 * b = 2 * b + y := by ring
        rw [h1, h2]
      rw [hD_eq]
      have hmul : 2 * (1 * y * b) = 2 * (D * c) := by
        calc 2 * (1 * y * b) = 2 * b * y := by ring
          _ = D * (2 * c) := hz₀_eq
          _ = 2 * (D * c) := by ring
      linarith
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, _hna, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_two_by_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_eight_ab_sub_dvd_uab hp_pos hu hv ha hb huv hdvd

/-- Complete Unbranched `u * v = 2` Dividend-Independent-of-`p` Factor-8
`(8 * a * b - p * (a + v * b)) ∣ u * a * b` Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_eight_ab_sub_dvd_uab_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧
      u * v = 2 ∧ (8 * a * b - p * (a + v * b)) ∣ u * a * b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, _hna, hdvd⟩
    exact ⟨u, v, a, b, hu, hv, ha, hb, huv, hdvd⟩
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, hdvd⟩
    rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_eight_ab_sub_dvd_uab hp_pos hu hv ha hb huv hdvd

/-- Pure 2-Variable Dividend-Independent-of-`p` Factor-8
`(8 * a * b - p * (a + 2 * b)) ∣ a * b ∨ (8 * a * b - p * (a + b)) ∣ 2 * a * b`
Equivalence with `¬ (p ∣ a)` for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_eight_ab_sub_dvd_ab_or_two_ab_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ¬ (p ∣ a) ∧
      ((8 * a * b - p * (a + 2 * b)) ∣ a * b ∨
       (8 * a * b - p * (a + b)) ∣ 2 * a * b) := by
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, _hu, _hv, ha, hb, huv, hna, hdvd⟩
    have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = 2 := by nlinarith
      rw [hu_eq, hv_eq, one_mul] at hdvd
      exact ⟨a, b, ha, hb, hna, Or.inl hdvd⟩
    · have hv_eq : v = 1 := by nlinarith
      rw [hu_eq, hv_eq, one_mul] at hdvd
      exact ⟨a, b, ha, hb, hna, Or.inr hdvd⟩
  · rintro ⟨a, b, ha, hb, hna, hdvd | hdvd⟩
    · refine ⟨1, 2, a, b, le_rfl, by omega, ha, hb, by ring, hna, ?_⟩
      rwa [one_mul]
    · refine ⟨2, 1, a, b, by omega, le_rfl, ha, hb, by ring, hna, ?_⟩
      rwa [one_mul]

/-- Pure 2-Variable Dividend-Independent-of-`p` Factor-8
`(8 * a * b - p * (a + 2 * b)) ∣ a * b ∨ (8 * a * b - p * (a + b)) ∣ 2 * a * b`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_eight_ab_sub_dvd_ab_or_two_ab_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ((8 * a * b - p * (a + 2 * b)) ∣ a * b ∨
       (8 * a * b - p * (a + b)) ∣ 2 * a * b) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_eight_ab_sub_dvd_ab_or_two_ab_prime hp hp2]
  constructor
  · rintro ⟨a, b, ha, hb, _hna, hdvd⟩
    exact ⟨a, b, ha, hb, hdvd⟩
  · rintro ⟨a, b, ha, hb, hdvd | hdvd⟩
    · rw [← hasPosSol_iff_not_dvd_and_eight_ab_sub_dvd_ab_or_two_ab_prime hp hp2]
      exact hasPosSol_of_mul_eq_two_and_eight_ab_sub_dvd_uab hp_pos le_rfl (by omega : 1 ≤ 2) ha hb
        (by ring) (by rwa [one_mul])
    · rw [← hasPosSol_iff_not_dvd_and_eight_ab_sub_dvd_ab_or_two_ab_prime hp hp2]
      exact hasPosSol_of_mul_eq_two_and_eight_ab_sub_dvd_uab hp_pos (by omega : 1 ≤ 2) le_rfl ha hb
        (by ring) (by rwa [one_mul])

/-- Universal Coprime `u * v = 2 ∧ D ∣ u * n * a^2 ∧ v * (4 * u * a - n) ∣ D + n * a`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_mul_eq_two_and_coprime_and_dvd_un_mul_sq_and_dvd_add_na
    {n u v a D : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (_hv : 1 ≤ v) (ha : 1 ≤ a) (hD : 1 ≤ D)
    (huv : u * v = 2) (hcop : Nat.Coprime a n)
    (hdvd1 : D ∣ u * n * a * a)
    (hdvd2 : v * (4 * u * a - n) ∣ D + n * a) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd1 with ⟨q, hq_eq⟩
  rcases hdvd2 with ⟨b, hb_eq⟩
  have hcop_2n : Nat.Coprime 2 n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop_un : Nat.Coprime u n := by
    have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with rfl | rfl
    · exact Nat.coprime_one_left n
    · exact hcop_2n
  have hcop_uan : Nat.Coprime (u * a) n := hcop_un.mul_left hcop
  have hdvd_sq : (u * D) ∣ n * (u * a) * (u * a) := ⟨q, by
    calc n * (u * a) * (u * a) = u * (u * n * a * a) := by ring
      _ = u * (D * q) := by rw [hq_eq]
      _ = u * D * q := by ring⟩
  have hdvd_add : 2 * (4 * (u * a) - n) ∣ u * D + n * (u * a) := ⟨b, by
    have h1 : u * D + n * (u * a) = u * (D + n * a) := by ring
    have h4ua : 4 * (u * a) = 4 * u * a := by ring
    rw [h1, hb_eq, h4ua, ← huv]
    ring⟩
  exact hasPosSol_of_coprime_and_dvd_n_mul_sq_and_two_mul_four_y_sub_n_dvd
    hn2 (Nat.mul_pos hu ha) (Nat.mul_pos hu hD) hcop_uan hdvd_sq hdvd_add

/-- Complete Unbranched `u * v = 2 ∧ D ∣ u * p * a^2 ∧ v * (4 * u * a - p) ∣ D + p * a`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_add_pa_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a D : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ D ∧
      u * v = 2 ∧ ¬ (p ∣ a) ∧ D ∣ u * p * a * a ∧ v * (4 * u * a - p) ∣ D + p * a := by
  rw [hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨y, D, hy, hD, hny, ⟨q, hq_eq⟩, ⟨b, hb_eq⟩⟩
    rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
    · obtain ⟨a, rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy0
      have ha_pos : 1 ≤ a := by rcases a with _ | a <;> omega
      have hna : ¬ (p ∣ a) := fun h => hny (dvd_mul_of_dvd_right h 2)
      have heven_D : 2 ∣ D := by
        have hsum_even : 2 * ((4 * (2 * a) - p) * b) = D + 2 * (p * a) := by linarith
        exact ⟨(4 * (2 * a) - p) * b - p * a, by omega⟩
      rcases heven_D with ⟨D₁, rfl⟩
      have hD₁_pos : 1 ≤ D₁ := by rcases D₁ with _ | D₁ <;> omega
      refine ⟨2, 1, a, D₁, by omega, le_rfl, ha_pos, hD₁_pos, by ring, hna, ⟨q, ?_⟩, ⟨b, ?_⟩⟩
      · have hmul : 2 * (2 * p * a * a) = 2 * (D₁ * q) := by
          calc 2 * (2 * p * a * a) = p * (2 * a) * (2 * a) := by ring
            _ = 2 * D₁ * q := hq_eq
            _ = 2 * (D₁ * q) := by ring
        linarith
      · have h8a : 4 * (2 * a) = 4 * 2 * a := by ring
        have hmul : 2 * (D₁ + p * a) = 2 * (1 * (4 * 2 * a - p) * b) := by
          calc 2 * (D₁ + p * a) = 2 * D₁ + p * (2 * a) := by ring
            _ = 2 * (4 * (2 * a) - p) * b := hb_eq
            _ = 2 * (1 * (4 * 2 * a - p) * b) := by rw [h8a]; ring
        linarith
    · refine ⟨1, 2, y, D, le_rfl, by omega, hy, hD, by ring, hny, ⟨q, ?_⟩, ⟨b, ?_⟩⟩
      · rwa [one_mul]
      · rw [mul_one, hb_eq]
  · rintro ⟨u, v, a, D, hu, hv, ha, hD, huv, hna, hdvd1, hdvd2⟩
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hna).symm
    rw [← hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_coprime_and_dvd_un_mul_sq_and_dvd_add_na
      hp2 hu hv ha hD huv hcop hdvd1 hdvd2

/-- Universal Coprime `u * v = 2` Factor-8 `(8 * a * b - n * (a + v * b)) ∣ u * n * a^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_mul_eq_two_and_coprime_and_eight_ab_sub_dvd_un_mul_sq
    {n u v a b : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (hv : 1 ≤ v) (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (huv : u * v = 2) (hcop : Nat.Coprime a n)
    (hdvd : (8 * a * b - n * (a + v * b)) ∣ u * n * a * a) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd with ⟨q, hq_eq⟩
  have hunaa_pos : 1 ≤ u * n * a * a :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu hn) ha) ha
  set D := 8 * a * b - n * (a + v * b)
  have hD_pos : 1 ≤ D := by
    have : D ≠ 0 := by
      intro hD0
      have : D * q = 0 := by rw [hD0]; ring
      omega
    omega
  have h8ab : (4 * u * a) * (v * b) = 8 * a * b := by
    calc (4 * u * a) * (v * b) = 4 * (u * v) * a * b := by ring
      _ = 4 * 2 * a * b := by rw [huv]
      _ = 8 * a * b := by ring
  have hlt : n < 4 * u * a := by
    by_contra hle
    have h1 : (4 * u * a) * (v * b) ≤ n * (v * b) := Nat.mul_le_mul_right (v * b) (by omega)
    have h2 : n * (a + v * b) = n * a + n * (v * b) := by ring
    omega
  have hDna : D + n * a = v * (4 * u * a - n) * b := by
    have h1 : (4 * u * a - n) * (v * b) = (4 * u * a) * (v * b) - n * (v * b) :=
      Nat.sub_mul (4 * u * a) n (v * b)
    have h2 : n * (a + v * b) = n * a + n * (v * b) := by ring
    have h3 : v * (4 * u * a - n) * b = (4 * u * a - n) * (v * b) := by ring
    omega
  exact hasPosSol_of_mul_eq_two_and_coprime_and_dvd_un_mul_sq_and_dvd_add_na
    hn2 hu hv ha hD_pos huv hcop ⟨q, hq_eq⟩ ⟨b, hDna⟩

/-- Complete Unbranched `u * v = 2` Factor-8 `(8 * a * b - p * (a + v * b)) ∣ u * p * a^2`
Equivalence for any odd prime `p`!
Notice that the right-hand side `u * p * a * a` is completely independent of `b`! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_up_mul_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧
      u * v = 2 ∧ ¬ (p ∣ a) ∧ (8 * a * b - p * (a + v * b)) ∣ u * p * a * a := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_add_pa_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, D, hu, hv, ha, _hD, huv, hna, hdvd1, ⟨b, hb_eq⟩⟩
    have hpa_pos : 1 ≤ p * a := Nat.mul_pos hp_pos ha
    have hb_pos : 1 ≤ b := by
      rcases b with _ | b
      · rw [mul_zero] at hb_eq
        omega
      · omega
    have h8ab : (4 * u * a) * (v * b) = 8 * a * b := by
      calc (4 * u * a) * (v * b) = 4 * (u * v) * a * b := by ring
        _ = 4 * 2 * a * b := by rw [huv]
        _ = 8 * a * b := by ring
    have hD_eq : 8 * a * b - p * (a + v * b) = D := by
      have h1 : (4 * u * a - p) * (v * b) = (4 * u * a) * (v * b) - p * (v * b) :=
        Nat.sub_mul (4 * u * a) p (v * b)
      have h2 : p * (a + v * b) = p * a + p * (v * b) := by ring
      have h3 : v * (4 * u * a - p) * b = (4 * u * a - p) * (v * b) := by ring
      omega
    exact ⟨u, v, a, b, hu, hv, ha, hb_pos, huv, hna, hD_eq.symm ▸ hdvd1⟩
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, hna, hdvd⟩
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hna).symm
    rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_add_pa_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_coprime_and_eight_ab_sub_dvd_un_mul_sq
      hp2 hu hv ha hb huv hcop hdvd

/-- Universal Zero-Coprimality Dual-Divisor `u * v = 2 ∧ d₁ * d₂ = u * n * a^2 ∧
v * (4 * u * a - n) ∣ d₁ + n * a ∧ v * (4 * u * a - n) ∣ d₂ + u * a`
Sufficiency Theorem for all `n ≥ 1`!
Notice that this requires ZERO coprimality or primality assumptions on `n` or `a`! -/
theorem hasPosSol_of_mul_eq_two_and_mul_eq_un_mul_sq_and_dvd_both
    {n u v a d₁ d₂ : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v) (ha : 1 ≤ a)
    (hd₁ : 1 ≤ d₁) (_hd₂ : 1 ≤ d₂)
    (huv : u * v = 2) (hprod : d₁ * d₂ = u * n * a * a)
    (hdvd1 : v * (4 * u * a - n) ∣ d₁ + n * a)
    (hdvd2 : v * (4 * u * a - n) ∣ d₂ + u * a) :
    HasPosSol n := by
  rcases hdvd1 with ⟨b, hb_eq⟩
  rcases hdvd2 with ⟨c, hc_eq⟩
  have hna_pos : 1 ≤ n * a := Nat.mul_pos hn ha
  have hb_pos : 1 ≤ b := by
    rcases b with _ | b
    · rw [mul_zero] at hb_eq
      omega
    · omega
  have hr_pos : 1 ≤ v * (4 * u * a - n) := by
    rcases H : v * (4 * u * a - n) with _ | r
    · rw [H, zero_mul] at hb_eq
      omega
    · omega
  have h8ab : (4 * u * a) * (v * b) = 8 * a * b := by
    calc (4 * u * a) * (v * b) = 4 * (u * v) * a * b := by ring
      _ = 4 * 2 * a * b := by rw [huv]
      _ = 8 * a * b := by ring
  have hd₁_eq : 8 * a * b - n * (a + v * b) = d₁ := by
    have h1 : (4 * u * a - n) * (v * b) = (4 * u * a) * (v * b) - n * (v * b) :=
      Nat.sub_mul (4 * u * a) n (v * b)
    have h2 : n * (a + v * b) = n * a + n * (v * b) := by ring
    have h3 : v * (4 * u * a - n) * b = (4 * u * a - n) * (v * b) := by ring
    omega
  have hd₁c : d₁ * c = u * a * b := by
    have hmul : v * (4 * u * a - n) * (d₁ * c) = v * (4 * u * a - n) * (u * a * b) := by
      calc v * (4 * u * a - n) * (d₁ * c) = d₁ * (v * (4 * u * a - n) * c) := by ring
        _ = d₁ * (d₂ + u * a) := by rw [← hc_eq]
        _ = d₁ * d₂ + u * a * d₁ := by ring
        _ = u * n * a * a + u * a * d₁ := by rw [hprod]
        _ = u * a * (d₁ + n * a) := by ring
        _ = u * a * (v * (4 * u * a - n) * b) := by rw [hb_eq]
        _ = v * (4 * u * a - n) * (u * a * b) := by ring
    exact Nat.eq_of_mul_eq_mul_left hr_pos hmul
  refine hasPosSol_of_mul_eq_two_and_eight_ab_sub_dvd_uab hn hu hv ha hb_pos huv ⟨c, ?_⟩
  rw [hd₁_eq, hd₁c]

/-- Complete Unbranched Dual-Divisor `u * v = 2 ∧ d₁ * d₂ = u * p * a^2 ∧
v * (4 * u * a - p) ∣ d₁ + p * a ∧ v * (4 * u * a - p) ∣ d₂ + u * a`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_mul_eq_up_mul_sq_and_dvd_both_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a d₁ d₂ : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ ∧
      u * v = 2 ∧ d₁ * d₂ = u * p * a * a ∧
      v * (4 * u * a - p) ∣ d₁ + p * a ∧ v * (4 * u * a - p) ∣ d₂ + u * a := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_eight_ab_sub_dvd_uab_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, ⟨c, hc_eq⟩⟩
    have huab_pos : 1 ≤ u * a * b := Nat.mul_pos (Nat.mul_pos hu ha) hb
    set d₁ := 8 * a * b - p * (a + v * b)
    have hd₁_pos : 1 ≤ d₁ := by
      have : d₁ ≠ 0 := by
        intro hd0
        have : d₁ * c = 0 := by rw [hd0, zero_mul]
        omega
      omega
    have hc_pos : 1 ≤ c := by
      rcases c with _ | c
      · rw [mul_zero] at hc_eq
        omega
      · omega
    have h8ab : (4 * u * a) * (v * b) = 8 * a * b := by
      calc (4 * u * a) * (v * b) = 4 * (u * v) * a * b := by ring
        _ = 4 * 2 * a * b := by rw [huv]
        _ = 8 * a * b := by ring
    have hlt : p < 4 * u * a := by
      by_contra hle
      have h1 : (4 * u * a) * (v * b) ≤ p * (v * b) := Nat.mul_le_mul_right (v * b) (by omega)
      have h2 : p * (a + v * b) = p * a + p * (v * b) := by ring
      omega
    have hd₁pa : d₁ + p * a = v * (4 * u * a - p) * b := by
      have h1 : (4 * u * a - p) * (v * b) = (4 * u * a) * (v * b) - p * (v * b) :=
        Nat.sub_mul (4 * u * a) p (v * b)
      have h2 : p * (a + v * b) = p * a + p * (v * b) := by ring
      have h3 : v * (4 * u * a - p) * b = (4 * u * a - p) * (v * b) := by ring
      omega
    set d₂ := 8 * a * c - (u * a + v * p * c)
    have h8ac : (4 * u * a) * (v * c) = 8 * a * c := by
      calc (4 * u * a) * (v * c) = 4 * (u * v) * a * c := by ring
        _ = 4 * 2 * a * c := by rw [huv]
        _ = 8 * a * c := by ring
    have hprod_sum : d₁ * d₂ + d₁ * (u * a) = u * p * a * a + d₁ * (u * a) := by
      have h1 : (4 * u * a - p) * (v * c) = (4 * u * a) * (v * c) - p * (v * c) :=
        Nat.sub_mul (4 * u * a) p (v * c)
      have h2 : p * (v * c) = v * p * c := by ring
      have h3 : v * (4 * u * a - p) * c = (4 * u * a - p) * (v * c) := by ring
      have hd₁_le : d₁ ≤ u * a * b := by
        rw [hc_eq]
        exact Nat.le_mul_of_pos_right d₁ hc_pos
      have hua_le : u * a ≤ v * (4 * u * a - p) * c := by
        have hmul_le : d₁ * (u * a) ≤ d₁ * (v * (4 * u * a - p) * c) := by
          calc d₁ * (u * a) ≤ d₁ * (u * a) + u * p * a * a := Nat.le_add_right _ _
            _ = u * a * (d₁ + p * a) := by ring
            _ = u * a * (v * (4 * u * a - p) * b) := by rw [hd₁pa]
            _ = (u * a * b) * (v * (4 * u * a - p)) := by ring
            _ = (d₁ * c) * (v * (4 * u * a - p)) := by rw [← hc_eq]
            _ = d₁ * (v * (4 * u * a - p) * c) := by ring
        exact Nat.le_of_mul_le_mul_left hmul_le hd₁_pos
      have hd₂ua : d₂ + u * a = v * (4 * u * a - p) * c := by omega
      calc d₁ * d₂ + d₁ * (u * a) = d₁ * (d₂ + u * a) := by ring
        _ = d₁ * (v * (4 * u * a - p) * c) := by rw [hd₂ua]
        _ = (d₁ * c) * (v * (4 * u * a - p)) := by ring
        _ = (u * a * b) * (v * (4 * u * a - p)) := by rw [hc_eq]
        _ = u * a * (v * (4 * u * a - p) * b) := by ring
        _ = u * a * (d₁ + p * a) := by rw [← hd₁pa]
        _ = u * p * a * a + d₁ * (u * a) := by ring
    have hprod : d₁ * d₂ = u * p * a * a := Nat.add_right_cancel hprod_sum
    have hd₂_pos : 1 ≤ d₂ := by
      have hupaa_pos : 1 ≤ u * p * a * a :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu hp_pos) ha) ha
      have : d₂ ≠ 0 := by
        intro hd0
        have : d₁ * d₂ = 0 := by rw [hd0, mul_zero]
        omega
      omega
    have hd₂ua : d₂ + u * a = v * (4 * u * a - p) * c := by
      have h1 : (4 * u * a - p) * (v * c) = (4 * u * a) * (v * c) - p * (v * c) :=
        Nat.sub_mul (4 * u * a) p (v * c)
      have h2 : p * (v * c) = v * p * c := by ring
      have h3 : v * (4 * u * a - p) * c = (4 * u * a - p) * (v * c) := by ring
      omega
    exact ⟨u, v, a, d₁, d₂, hu, hv, ha, hd₁_pos, hd₂_pos, huv, hprod, ⟨b, hd₁pa⟩, ⟨c, hd₂ua⟩⟩
  · rintro ⟨u, v, a, d₁, d₂, hu, hv, ha, hd₁, hd₂, huv, hprod, hdvd1, hdvd2⟩
    rw [← hasPosSol_iff_mul_eq_two_and_eight_ab_sub_dvd_uab_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_mul_eq_un_mul_sq_and_dvd_both
      hp_pos hu hv ha hd₁ hd₂ huv hprod hdvd1 hdvd2

/-- Universal Coprime `u * v = 2 ∧ w ∣ n ∧ f ∣ u * a^2 ∧ v * (4 * u * a - n) ∣ f + w * a`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Notice that `f` divides `u * a * a`, which is completely independent of `n`! -/
theorem hasPosSol_of_mul_eq_two_and_dvd_n_and_coprime_and_dvd_ua_sq_and_dvd
    {n u v w a f : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (hv : 1 ≤ v) (_hw : 1 ≤ w)
    (ha : 1 ≤ a) (hf : 1 ≤ f)
    (huv : u * v = 2) (hw_dvd : w ∣ n) (hcop : Nat.Coprime a n)
    (hf_dvd : f ∣ u * a * a)
    (hdvd : v * (4 * u * a - n) ∣ f + w * a) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hw_dvd with ⟨w', rfl⟩
  have hw'_pos : 1 ≤ w' := by rcases w' with _ | w' <;> omega
  rcases hf_dvd with ⟨q, hq_eq⟩
  rcases hdvd with ⟨b, hb_eq⟩
  refine hasPosSol_of_mul_eq_two_and_coprime_and_dvd_un_mul_sq_and_dvd_add_na
    hn2 hu hv ha (Nat.mul_pos hw'_pos hf) huv hcop ⟨w * q, ?_⟩ ⟨w' * b, ?_⟩
  · calc u * (w * w') * a * a = w * w' * (u * a * a) := by ring
      _ = w * w' * (f * q) := by rw [hq_eq]
      _ = w' * f * (w * q) := by ring
  · calc w' * f + w * w' * a = w' * (f + w * a) := by ring
      _ = w' * (v * (4 * u * a - w * w') * b) := by rw [hb_eq]
      _ = v * (4 * u * a - w * w') * (w' * b) := by ring

/-- Complete Unbranched `u * v = 2 ∧ w ∣ p ∧ f ∣ u * a^2 ∧ v * (4 * u * a - p) ∣ f + w * a`
Equivalence for any odd prime `p`!
Notice that `f` is a divisor of `u * a^2` (which has NO factor of `p`!)! -/
theorem hasPosSol_iff_mul_eq_two_and_dvd_p_and_not_dvd_and_dvd_ua_sq_and_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v w a f : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ 1 ≤ a ∧ 1 ≤ f ∧
      u * v = 2 ∧ w ∣ p ∧ ¬ (p ∣ a) ∧ f ∣ u * a * a ∧ v * (4 * u * a - p) ∣ f + w * a := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_add_pa_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, D, hu, hv, ha, hD, huv, hna, hdvd1, hdvd2⟩
    by_cases hpD : p ∣ D
    · rcases hpD with ⟨f, rfl⟩
      have hf_pos : 1 ≤ f := by rcases f with _ | f <;> omega
      rcases hdvd1 with ⟨q, hq_eq⟩
      have hf_dvd : f ∣ u * a * a := ⟨q, by
        have hmul : p * (u * a * a) = p * (f * q) := by
          calc p * (u * a * a) = u * p * a * a := by ring
            _ = p * f * q := hq_eq
            _ = p * (f * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos hmul⟩
      rcases hdvd2 with ⟨b, hb_eq⟩
      have hpa_pos : 1 ≤ p * a := Nat.mul_pos hp_pos ha
      have hlt : p < 4 * u * a := by
        rcases H : 4 * u * a - p with _ | r
        · rw [H, mul_zero, zero_mul] at hb_eq
          omega
        · omega
      have hcop_p2 : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hcop_pu : Nat.Coprime p u := by
        have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
        rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with rfl | rfl
        · exact Nat.coprime_one_right p
        · exact hcop_p2
      have hcop_pv : Nat.Coprime p v := by
        have hv_dvd : v ∣ 2 := ⟨u, by linarith⟩
        rcases Nat.prime_two.eq_one_or_self_of_dvd v hv_dvd with rfl | rfl
        · exact Nat.coprime_one_right p
        · exact hcop_p2
      have hcop_pa : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hna
      have hcop_p4ua : Nat.Coprime p (4 * u * a) := by
        have hcop_p4 : Nat.Coprime p 4 := hcop_p2.mul_right hcop_p2
        exact (hcop_p4.mul_right hcop_pu).mul_right hcop_pa
      have hcop_pr : Nat.Coprime p (4 * u * a - p) := by
        rw [hp.coprime_iff_not_dvd]
        intro hpr
        have hp4ua : p ∣ 4 * u * a := by
          have : 4 * u * a = (4 * u * a - p) + p := (Nat.sub_add_cancel (by omega)).symm
          rw [this]
          exact dvd_add hpr (dvd_refl p)
        exact (hp.coprime_iff_not_dvd.mp hcop_p4ua) hp4ua
      have hcop_pvr : Nat.Coprime (v * (4 * u * a - p)) p :=
        (hcop_pv.mul_right hcop_pr).symm
      have hdvd_pfa : v * (4 * u * a - p) ∣ p * (f + a) := ⟨b, by linarith⟩
      have hdvd_fa : v * (4 * u * a - p) ∣ f + 1 * a := by
        rw [one_mul]
        exact hcop_pvr.dvd_of_dvd_mul_left hdvd_pfa
      exact ⟨u, v, 1, a, f, hu, hv, le_rfl, ha, hf_pos, huv, one_dvd p, hna, hf_dvd, hdvd_fa⟩
    · have hcop_Dp : Nat.Coprime D p := (hp.coprime_iff_not_dvd.mpr hpD).symm
      have hdvd1' : D ∣ p * (u * a * a) := by
        have : u * p * a * a = p * (u * a * a) := by ring
        rwa [← this]
      have hf_dvd : D ∣ u * a * a := hcop_Dp.dvd_of_dvd_mul_left hdvd1'
      exact ⟨u, v, p, a, D, hu, hv, hp_pos, ha, hD, huv, dvd_refl p, hna, hf_dvd, hdvd2⟩
  · rintro ⟨u, v, w, a, f, hu, hv, hw, ha, hf, huv, hw_dvd, hna, hf_dvd, hdvd⟩
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hna).symm
    rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_add_pa_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_dvd_n_and_coprime_and_dvd_ua_sq_and_dvd
      hp2 hu hv hw ha hf huv hw_dvd hcop hf_dvd hdvd

/-- Universal Coprime `u * v = 2 ∧ w ∣ n ∧ (8 * a * b - (w * a + v * n * b)) ∣ u * a^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Notice that the right-hand side `u * a * a` has NO factor of `n` AND NO factor of `b`! -/
theorem hasPosSol_of_mul_eq_two_and_dvd_n_and_coprime_and_eight_ab_sub_dvd_ua_sq
    {n u v w a b : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (huv : u * v = 2) (hw_dvd : w ∣ n) (hcop : Nat.Coprime a n)
    (hdvd : (8 * a * b - (w * a + v * n * b)) ∣ u * a * a) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have huaa_pos : 1 ≤ u * a * a := Nat.mul_pos (Nat.mul_pos hu ha) ha
  set f := 8 * a * b - (w * a + v * n * b)
  have hf_pos : 1 ≤ f := by
    have : f ≠ 0 := by
      intro hf0
      have : f * q = 0 := by rw [hf0, zero_mul]
      omega
    omega
  have h8ab : (4 * u * a) * (v * b) = 8 * a * b := by
    calc (4 * u * a) * (v * b) = 4 * (u * v) * a * b := by ring
      _ = 4 * 2 * a * b := by rw [huv]
      _ = 8 * a * b := by ring
  have hlt : n < 4 * u * a := by
    by_contra hle
    have h1 : (4 * u * a) * (v * b) ≤ n * (v * b) := Nat.mul_le_mul_right (v * b) (by omega)
    have h2 : n * (v * b) = v * n * b := by ring
    omega
  have hfwa : f + w * a = v * (4 * u * a - n) * b := by
    have h1 : (4 * u * a - n) * (v * b) = (4 * u * a) * (v * b) - n * (v * b) :=
      Nat.sub_mul (4 * u * a) n (v * b)
    have h2 : n * (v * b) = v * n * b := by ring
    have h3 : v * (4 * u * a - n) * b = (4 * u * a - n) * (v * b) := by ring
    omega
  exact hasPosSol_of_mul_eq_two_and_dvd_n_and_coprime_and_dvd_ua_sq_and_dvd
    hn2 hu hv hw ha hf_pos huv hw_dvd hcop ⟨q, hq_eq⟩ ⟨b, hfwa⟩

/-- Complete Unbranched `u * v = 2 ∧ w ∣ p ∧ (8 * a * b - (w * a + v * p * b)) ∣ u * a^2`
Equivalence for any odd prime `p`!
Notice that the right-hand side `u * a * a` has NO factor of `p` AND NO factor of `b`! -/
theorem hasPosSol_iff_mul_eq_two_and_dvd_p_and_not_dvd_and_eight_ab_sub_dvd_ua_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v w a b : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ 1 ≤ a ∧ 1 ≤ b ∧
      u * v = 2 ∧ w ∣ p ∧ ¬ (p ∣ a) ∧ (8 * a * b - (w * a + v * p * b)) ∣ u * a * a := by
  rw [hasPosSol_iff_mul_eq_two_and_dvd_p_and_not_dvd_and_dvd_ua_sq_and_dvd_prime hp hp2]
  constructor
  · rintro ⟨u, v, w, a, f, hu, hv, hw, ha, _hf, huv, hw_dvd, hna, hf_dvd, ⟨b, hb_eq⟩⟩
    have hwa_pos : 1 ≤ w * a := Nat.mul_pos hw ha
    have hb_pos : 1 ≤ b := by
      rcases b with _ | b
      · rw [mul_zero] at hb_eq
        omega
      · omega
    have h8ab : (4 * u * a) * (v * b) = 8 * a * b := by
      calc (4 * u * a) * (v * b) = 4 * (u * v) * a * b := by ring
        _ = 4 * 2 * a * b := by rw [huv]
        _ = 8 * a * b := by ring
    have hf_eq : 8 * a * b - (w * a + v * p * b) = f := by
      have h1 : (4 * u * a - p) * (v * b) = (4 * u * a) * (v * b) - p * (v * b) :=
        Nat.sub_mul (4 * u * a) p (v * b)
      have h2 : p * (v * b) = v * p * b := by ring
      have h3 : v * (4 * u * a - p) * b = (4 * u * a - p) * (v * b) := by ring
      omega
    exact ⟨u, v, w, a, b, hu, hv, hw, ha, hb_pos, huv, hw_dvd, hna, hf_eq.symm ▸ hf_dvd⟩
  · rintro ⟨u, v, w, a, b, hu, hv, hw, ha, hb, huv, hw_dvd, hna, hdvd⟩
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hna).symm
    rw [← hasPosSol_iff_mul_eq_two_and_dvd_p_and_not_dvd_and_dvd_ua_sq_and_dvd_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_dvd_n_and_coprime_and_eight_ab_sub_dvd_ua_sq
      hp2 hu hv hw ha hb huv hw_dvd hcop hdvd

/-- Universal Coprime `u * v = 2 ∧ w ∣ n ∧ f ∣ u * b^2 ∧ v * (4 * u * b - n) ∣ w * f + u * b`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_mul_eq_two_and_dvd_n_and_coprime_and_dvd_ub_sq_and_dvd
    {n u v w b f : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hb : 1 ≤ b) (hf : 1 ≤ f)
    (huv : u * v = 2) (hw_dvd : w ∣ n) (hcop : Nat.Coprime b n)
    (hf_dvd : f ∣ u * b * b)
    (hdvd : v * (4 * u * b - n) ∣ w * f + u * b) :
    HasPosSol n := by
  rcases hw_dvd with ⟨w', rfl⟩
  rcases hf_dvd with ⟨q, hq_eq⟩
  refine hasPosSol_of_mul_eq_two_and_coprime_and_dvd_un_mul_sq_and_dvd
    hn2 hu hv hb (Nat.mul_pos hw hf) huv hcop ⟨w' * q, ?_⟩ hdvd
  calc u * (w * w') * b * b = w * w' * (u * b * b) := by ring
    _ = w * w' * (f * q) := by rw [hq_eq]
    _ = w * f * (w' * q) := by ring

/-- Complete Unbranched `u * v = 2 ∧ w ∣ p ∧ f ∣ u * b^2 ∧ v * (4 * u * b - p) ∣ w * f + u * b`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_dvd_p_and_not_dvd_and_dvd_ub_sq_and_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v w b f : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ f ∧
      u * v = 2 ∧ w ∣ p ∧ ¬ (p ∣ b) ∧ f ∣ u * b * b ∧ v * (4 * u * b - p) ∣ w * f + u * b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_prime hp hp2]
  constructor
  · rintro ⟨u, v, b, D, hu, hv, hb, hD, huv, hnb, hdvd1, hdvd2⟩
    by_cases hpD : p ∣ D
    · rcases hpD with ⟨f, rfl⟩
      have hf_pos : 1 ≤ f := by rcases f with _ | f <;> omega
      rcases hdvd1 with ⟨q, hq_eq⟩
      have hf_dvd : f ∣ u * b * b := ⟨q, by
        have hmul : p * (u * b * b) = p * (f * q) := by
          calc p * (u * b * b) = u * p * b * b := by ring
            _ = p * f * q := hq_eq
            _ = p * (f * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos hmul⟩
      exact ⟨u, v, p, b, f, hu, hv, hp_pos, hb, hf_pos, huv, dvd_refl p, hnb, hf_dvd, hdvd2⟩
    · have hcop_Dp : Nat.Coprime D p := (hp.coprime_iff_not_dvd.mpr hpD).symm
      have hdvd1' : D ∣ p * (u * b * b) := by
        have : u * p * b * b = p * (u * b * b) := by ring
        rwa [← this]
      have hf_dvd : D ∣ u * b * b := hcop_Dp.dvd_of_dvd_mul_left hdvd1'
      refine ⟨u, v, 1, b, D, hu, hv, le_rfl, hb, hD, huv, one_dvd p, hnb, hf_dvd, ?_⟩
      rwa [one_mul]
  · rintro ⟨u, v, w, b, f, hu, hv, hw, hb, hf, huv, hw_dvd, hnb, hf_dvd, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_dvd_up_mul_sq_and_dvd_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_dvd_n_and_coprime_and_dvd_ub_sq_and_dvd
      hp2 hu hv hw hb hf huv hw_dvd hcop hf_dvd hdvd

/-- Universal Coprime Pure-Square-Divisor `w ∣ n ∧ F ∣ x^2 ∧ (4 * x - n) ∣ F + w * x`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Notice that `F` divides the pure square `x * x` (completely independent of `n`!)! -/
theorem hasPosSol_of_dvd_n_and_coprime_and_dvd_sq_and_four_x_sub_n_dvd
    {n w x F : ℕ} (hn2 : n % 2 = 1) (_hw : 1 ≤ w) (hx : 1 ≤ x) (hF : 1 ≤ F)
    (hw_dvd : w ∣ n) (hcop : Nat.Coprime x n)
    (hF_dvd : F ∣ x * x)
    (hdvd : (4 * x - n) ∣ F + w * x) :
    HasPosSol n := by
  rcases hw_dvd with ⟨w', rfl⟩
  have hw'_pos : 1 ≤ w' := by rcases w' with _ | w' <;> omega
  rcases hF_dvd with ⟨q, hq_eq⟩
  rcases hdvd with ⟨y, hy_eq⟩
  refine hasPosSol_of_coprime_and_dvd_n_mul_sq_and_four_x_sub_n_dvd_add_nx
    hn2 hx (Nat.mul_pos hw'_pos hF) hcop ⟨w * q, ?_⟩ ⟨w' * y, ?_⟩
  · calc (w * w') * x * x = w * w' * (x * x) := by ring
      _ = w * w' * (F * q) := by rw [hq_eq]
      _ = w' * F * (w * q) := by ring
  · calc w' * F + w * w' * x = w' * (F + w * x) := by ring
      _ = w' * ((4 * x - w * w') * y) := by rw [hy_eq]
      _ = (4 * x - w * w') * (w' * y) := by ring

/-- Complete Unbranched Pure-Square-Divisor `w ∣ p ∧ ¬ (p ∣ x) ∧ F ∣ x^2 ∧ (4 * x - p) ∣ F + w * x`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_dvd_sq_and_four_x_sub_p_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ w x F : ℕ, 1 ≤ w ∧ 1 ≤ x ∧ 1 ≤ F ∧
      w ∣ p ∧ ¬ (p ∣ x) ∧ F ∣ x * x ∧ (4 * x - p) ∣ F + w * x := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_x_sub_p_dvd_add_px_prime hp hp2]
  constructor
  · rintro ⟨x, D, hx, hD, hnx, hdvd1, hdvd2⟩
    by_cases hpD : p ∣ D
    · rcases hpD with ⟨F, rfl⟩
      have hF_pos : 1 ≤ F := by rcases F with _ | F <;> omega
      rcases hdvd1 with ⟨q, hq_eq⟩
      have hF_dvd : F ∣ x * x := ⟨q, by
        have hmul : p * (x * x) = p * (F * q) := by
          calc p * (x * x) = p * x * x := by ring
            _ = p * F * q := hq_eq
            _ = p * (F * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos hmul⟩
      rcases hdvd2 with ⟨y, hy_eq⟩
      have hpx_pos : 1 ≤ p * x := Nat.mul_pos hp_pos hx
      have hlt : p < 4 * x := by
        rcases H : 4 * x - p with _ | r
        · rw [H, zero_mul] at hy_eq
          omega
        · omega
      have hcop_p2 : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hcop_px : Nat.Coprime p x := hp.coprime_iff_not_dvd.mpr hnx
      have hcop_p4x : Nat.Coprime p (4 * x) := by
        have hcop_p4 : Nat.Coprime p 4 := hcop_p2.mul_right hcop_p2
        exact hcop_p4.mul_right hcop_px
      have hcop_rp : Nat.Coprime (4 * x - p) p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hpr
        have hp4x : p ∣ 4 * x := by
          have : 4 * x = (4 * x - p) + p := (Nat.sub_add_cancel (by omega)).symm
          rw [this]
          exact dvd_add hpr (dvd_refl p)
        exact (hp.coprime_iff_not_dvd.mp hcop_p4x) hp4x
      have hdvd_pFx : (4 * x - p) ∣ p * (F + x) := ⟨y, by linarith⟩
      have hdvd_Fx : (4 * x - p) ∣ F + 1 * x := by
        rw [one_mul]
        exact hcop_rp.dvd_of_dvd_mul_left hdvd_pFx
      exact ⟨1, x, F, le_rfl, hx, hF_pos, one_dvd p, hnx, hF_dvd, hdvd_Fx⟩
    · have hcop_Dp : Nat.Coprime D p := (hp.coprime_iff_not_dvd.mpr hpD).symm
      have hdvd1' : D ∣ p * (x * x) := by
        have : p * x * x = p * (x * x) := by ring
        rwa [← this]
      have hF_dvd : D ∣ x * x := hcop_Dp.dvd_of_dvd_mul_left hdvd1'
      exact ⟨p, x, D, hp_pos, hx, hD, dvd_refl p, hnx, hF_dvd, hdvd2⟩
  · rintro ⟨w, x, F, hw, hx, hF, hw_dvd, hnx, hF_dvd, hdvd⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rw [← hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_four_x_sub_p_dvd_add_px_prime hp hp2]
    exact hasPosSol_of_dvd_n_and_coprime_and_dvd_sq_and_four_x_sub_n_dvd
      hp2 hw hx hF hw_dvd hcop hF_dvd hdvd

/-- Pure 2-Variable Pure-Square-Divisor
`¬ (p ∣ x) ∧ F ∣ x^2 ∧ ((4 * x - p) ∣ F + x ∨ (4 * x - p) ∣ F + p * x)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_dvd_sq_and_four_x_sub_p_dvd_add_x_or_px_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x F : ℕ, 1 ≤ x ∧ 1 ≤ F ∧ ¬ (p ∣ x) ∧ F ∣ x * x ∧
      ((4 * x - p) ∣ F + x ∨ (4 * x - p) ∣ F + p * x) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_dvd_sq_and_four_x_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨w, x, F, _hw, hx, hF, hw_dvd, hnx, hF_dvd, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd w hw_dvd with rfl | rfl
    · rw [one_mul] at hdvd
      exact ⟨x, F, hx, hF, hnx, hF_dvd, Or.inl hdvd⟩
    · exact ⟨x, F, hx, hF, hnx, hF_dvd, Or.inr hdvd⟩
  · rintro ⟨x, F, hx, hF, hnx, hF_dvd, hdvd | hdvd⟩
    · refine ⟨1, x, F, le_rfl, hx, hF, one_dvd p, hnx, hF_dvd, ?_⟩
      rwa [one_mul]
    · exact ⟨p, x, F, hp_pos, hx, hF, dvd_refl p, hnx, hF_dvd, hdvd⟩

/-- Universal Coprime Pure-Square `(4 * x * y - (w * x + n * y)) ∣ x^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Notice that the right-hand side `x * x` is a pure square with NO factor of `n` or `y`! -/
theorem hasPosSol_of_dvd_n_and_coprime_and_four_xy_sub_dvd_sq
    {n w x y : ℕ} (hn2 : n % 2 = 1) (hw : 1 ≤ w) (hx : 1 ≤ x) (_hy : 1 ≤ y)
    (hw_dvd : w ∣ n) (hcop : Nat.Coprime x n)
    (hdvd : (4 * x * y - (w * x + n * y)) ∣ x * x) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have hxx_pos : 1 ≤ x * x := Nat.mul_pos hx hx
  set F := 4 * x * y - (w * x + n * y)
  have hF_pos : 1 ≤ F := by
    have : F ≠ 0 := by
      intro hF0
      have : F * q = 0 := by rw [hF0, zero_mul]
      omega
    omega
  have hlt : n < 4 * x := by
    by_contra hle
    have : 4 * x * y ≤ n * y := Nat.mul_le_mul_right y (by omega)
    omega
  have hFwx : F + w * x = (4 * x - n) * y := by
    have : (4 * x - n) * y = 4 * x * y - n * y := Nat.sub_mul (4 * x) n y
    omega
  exact hasPosSol_of_dvd_n_and_coprime_and_dvd_sq_and_four_x_sub_n_dvd
    hn2 hw hx hF_pos hw_dvd hcop ⟨q, hq_eq⟩ ⟨y, hFwx⟩

/-- Complete Unbranched Pure-Square `w ∣ p ∧ ¬ (p ∣ x) ∧ (4 * x * y - (w * x + p * y)) ∣ x^2`
Equivalence for any odd prime `p`!
Notice that the right-hand side `x * x` is a pure square with NO factor of `p` or `y`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_four_xy_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ w x y : ℕ, 1 ≤ w ∧ 1 ≤ x ∧ 1 ≤ y ∧
      w ∣ p ∧ ¬ (p ∣ x) ∧ (4 * x * y - (w * x + p * y)) ∣ x * x := by
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_dvd_sq_and_four_x_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨w, x, F, hw, hx, _hF, hw_dvd, hnx, hF_dvd, ⟨y, hy_eq⟩⟩
    have hwx_pos : 1 ≤ w * x := Nat.mul_pos hw hx
    have hy_pos : 1 ≤ y := by
      rcases y with _ | y
      · rw [mul_zero] at hy_eq
        omega
      · omega
    have hF_eq : 4 * x * y - (w * x + p * y) = F := by
      have : (4 * x - p) * y = 4 * x * y - p * y := Nat.sub_mul (4 * x) p y
      omega
    exact ⟨w, x, y, hw, hx, hy_pos, hw_dvd, hnx, hF_eq.symm ▸ hF_dvd⟩
  · rintro ⟨w, x, y, hw, hx, hy, hw_dvd, hnx, hdvd⟩
    have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnx).symm
    rw [← hasPosSol_iff_dvd_p_and_not_dvd_and_dvd_sq_and_four_x_sub_p_dvd_prime hp hp2]
    exact hasPosSol_of_dvd_n_and_coprime_and_four_xy_sub_dvd_sq
      hp2 hw hx hy hw_dvd hcop hdvd

/-- Pure 2-Variable Pure-Square
`¬ (p ∣ x) ∧ ((4 * x * y - (x + p * y)) ∣ x^2 ∨ (4 * x * y - p * (x + y)) ∣ x^2)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_xy_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ ¬ (p ∣ x) ∧
      ((4 * x * y - (x + p * y)) ∣ x * x ∨ (4 * x * y - p * (x + y)) ∣ x * x) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_four_xy_sub_dvd_sq_prime hp hp2]
  constructor
  · rintro ⟨w, x, y, _hw, hx, hy, hw_dvd, hnx, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd w hw_dvd with rfl | hw_eq
    · rw [one_mul] at hdvd
      exact ⟨x, y, hx, hy, hnx, Or.inl hdvd⟩
    · rw [hw_eq] at hdvd
      have : p * x + p * y = p * (x + y) := by ring
      rw [this] at hdvd
      exact ⟨x, y, hx, hy, hnx, Or.inr hdvd⟩
  · rintro ⟨x, y, hx, hy, hnx, hdvd | hdvd⟩
    · refine ⟨1, x, y, le_rfl, hx, hy, one_dvd p, hnx, ?_⟩
      rwa [one_mul]
    · refine ⟨p, x, y, hp_pos, hx, hy, dvd_refl p, hnx, ?_⟩
      have : p * x + p * y = p * (x + y) := by ring
      rwa [this]

/-- Universal Coprime Pure-Square-Divisor Factor-8 `w ∣ n ∧ F ∣ y^2 ∧ 2 * (4 * y - n) ∣ F + w * y`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_dvd_n_and_coprime_and_dvd_sq_and_two_mul_four_y_sub_n_dvd
    {n w y F : ℕ} (hn2 : n % 2 = 1) (_hw : 1 ≤ w) (hy : 1 ≤ y) (hF : 1 ≤ F)
    (hw_dvd : w ∣ n) (hcop : Nat.Coprime y n)
    (hF_dvd : F ∣ y * y)
    (hdvd : 2 * (4 * y - n) ∣ F + w * y) :
    HasPosSol n := by
  rcases hw_dvd with ⟨w', rfl⟩
  have hw'_pos : 1 ≤ w' := by rcases w' with _ | w' <;> omega
  rcases hF_dvd with ⟨q, hq_eq⟩
  rcases hdvd with ⟨b, hb_eq⟩
  refine hasPosSol_of_coprime_and_dvd_n_mul_sq_and_two_mul_four_y_sub_n_dvd
    hn2 hy (Nat.mul_pos hw'_pos hF) hcop ⟨w * q, ?_⟩ ⟨w' * b, ?_⟩
  · calc (w * w') * y * y = w * w' * (y * y) := by ring
      _ = w * w' * (F * q) := by rw [hq_eq]
      _ = w' * F * (w * q) := by ring
  · calc w' * F + w * w' * y = w' * (F + w * y) := by ring
      _ = w' * (2 * (4 * y - w * w') * b) := by rw [hb_eq]
      _ = 2 * (4 * y - w * w') * (w' * b) := by ring

/-- Complete Unbranched Pure-Square-Divisor Factor-8
`w ∣ p ∧ ¬ (p ∣ y) ∧ F ∣ y^2 ∧ 2 * (4 * y - p) ∣ F + w * y`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_dvd_sq_and_two_mul_four_y_sub_p_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ w y F : ℕ, 1 ≤ w ∧ 1 ≤ y ∧ 1 ≤ F ∧
      w ∣ p ∧ ¬ (p ∣ y) ∧ F ∣ y * y ∧ 2 * (4 * y - p) ∣ F + w * y := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨y, D, hy, hD, hny, hdvd1, hdvd2⟩
    by_cases hpD : p ∣ D
    · rcases hpD with ⟨F, rfl⟩
      have hF_pos : 1 ≤ F := by rcases F with _ | F <;> omega
      rcases hdvd1 with ⟨q, hq_eq⟩
      have hF_dvd : F ∣ y * y := ⟨q, by
        have hmul : p * (y * y) = p * (F * q) := by
          calc p * (y * y) = p * y * y := by ring
            _ = p * F * q := hq_eq
            _ = p * (F * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp_pos hmul⟩
      rcases hdvd2 with ⟨b, hb_eq⟩
      have hpy_pos : 1 ≤ p * y := Nat.mul_pos hp_pos hy
      have hlt : p < 4 * y := by
        rcases H : 4 * y - p with _ | r
        · rw [H, mul_zero, zero_mul] at hb_eq
          omega
        · omega
      have hcop_p2 : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hcop_py : Nat.Coprime p y := hp.coprime_iff_not_dvd.mpr hny
      have hcop_p4y : Nat.Coprime p (4 * y) := by
        have hcop_p4 : Nat.Coprime p 4 := hcop_p2.mul_right hcop_p2
        exact hcop_p4.mul_right hcop_py
      have hcop_pr : Nat.Coprime p (4 * y - p) := by
        rw [hp.coprime_iff_not_dvd]
        intro hpr
        have hp4y : p ∣ 4 * y := by
          have : 4 * y = (4 * y - p) + p := (Nat.sub_add_cancel (by omega)).symm
          rw [this]
          exact dvd_add hpr (dvd_refl p)
        exact (hp.coprime_iff_not_dvd.mp hcop_p4y) hp4y
      have hcop_2rp : Nat.Coprime (2 * (4 * y - p)) p :=
        (hcop_p2.mul_right hcop_pr).symm
      have hdvd_pFy : 2 * (4 * y - p) ∣ p * (F + y) := ⟨b, by linarith⟩
      have hdvd_Fy : 2 * (4 * y - p) ∣ F + 1 * y := by
        rw [one_mul]
        exact hcop_2rp.dvd_of_dvd_mul_left hdvd_pFy
      exact ⟨1, y, F, le_rfl, hy, hF_pos, one_dvd p, hny, hF_dvd, hdvd_Fy⟩
    · have hcop_Dp : Nat.Coprime D p := (hp.coprime_iff_not_dvd.mpr hpD).symm
      have hdvd1' : D ∣ p * (y * y) := by
        have : p * y * y = p * (y * y) := by ring
        rwa [← this]
      have hF_dvd : D ∣ y * y := hcop_Dp.dvd_of_dvd_mul_left hdvd1'
      exact ⟨p, y, D, hp_pos, hy, hD, dvd_refl p, hny, hF_dvd, hdvd2⟩
  · rintro ⟨w, y, F, hw, hy, hF, hw_dvd, hny, hF_dvd, hdvd⟩
    have hcop : Nat.Coprime y p := (hp.coprime_iff_not_dvd.mpr hny).symm
    rw [← hasPosSol_iff_not_dvd_and_dvd_p_mul_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
    exact hasPosSol_of_dvd_n_and_coprime_and_dvd_sq_and_two_mul_four_y_sub_n_dvd
      hp2 hw hy hF hw_dvd hcop hF_dvd hdvd

/-- Pure 2-Variable Pure-Square-Divisor Factor-8
`¬ (p ∣ y) ∧ F ∣ y^2 ∧ (2 * (4 * y - p) ∣ F + y ∨ 2 * (4 * y - p) ∣ F + p * y)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_dvd_sq_and_two_mul_four_y_sub_p_dvd_add_y_or_py_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ y F : ℕ, 1 ≤ y ∧ 1 ≤ F ∧ ¬ (p ∣ y) ∧ F ∣ y * y ∧
      (2 * (4 * y - p) ∣ F + y ∨ 2 * (4 * y - p) ∣ F + p * y) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_dvd_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨w, y, F, _hw, hy, hF, hw_dvd, hny, hF_dvd, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd w hw_dvd with rfl | rfl
    · rw [one_mul] at hdvd
      exact ⟨y, F, hy, hF, hny, hF_dvd, Or.inl hdvd⟩
    · exact ⟨y, F, hy, hF, hny, hF_dvd, Or.inr hdvd⟩
  · rintro ⟨y, F, hy, hF, hny, hF_dvd, hdvd | hdvd⟩
    · refine ⟨1, y, F, le_rfl, hy, hF, one_dvd p, hny, hF_dvd, ?_⟩
      rwa [one_mul]
    · exact ⟨p, y, F, hp_pos, hy, hF, dvd_refl p, hny, hF_dvd, hdvd⟩

/-- Universal Coprime Pure-Square Factor-8 `(8 * b * y - (w * y + 2 * n * b)) ∣ y^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Notice that the right-hand side `y * y` is a pure square with NO factor of `n`, `2`, or `b`! -/
theorem hasPosSol_of_dvd_n_and_coprime_and_eight_by_sub_dvd_sq
    {n w b y : ℕ} (hn2 : n % 2 = 1) (hw : 1 ≤ w) (_hb : 1 ≤ b) (hy : 1 ≤ y)
    (hw_dvd : w ∣ n) (hcop : Nat.Coprime y n)
    (hdvd : (8 * b * y - (w * y + 2 * n * b)) ∣ y * y) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have hyy_pos : 1 ≤ y * y := Nat.mul_pos hy hy
  set F := 8 * b * y - (w * y + 2 * n * b)
  have hF_pos : 1 ≤ F := by
    have : F ≠ 0 := by
      intro hF0
      have : F * q = 0 := by rw [hF0, zero_mul]
      omega
    omega
  have hlt : n < 4 * y := by
    by_contra hle
    have h1 : (4 * y) * (2 * b) ≤ n * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
    have h2 : (4 * y) * (2 * b) = 8 * b * y := by ring
    have h3 : n * (2 * b) = 2 * n * b := by ring
    omega
  have hFwy : F + w * y = 2 * (4 * y - n) * b := by
    have h1 : (4 * y - n) * (2 * b) = (4 * y) * (2 * b) - n * (2 * b) :=
      Nat.sub_mul (4 * y) n (2 * b)
    have h2 : (4 * y) * (2 * b) = 8 * b * y := by ring
    have h3 : n * (2 * b) = 2 * n * b := by ring
    have h4 : 2 * (4 * y - n) * b = (4 * y - n) * (2 * b) := by ring
    omega
  exact hasPosSol_of_dvd_n_and_coprime_and_dvd_sq_and_two_mul_four_y_sub_n_dvd
    hn2 hw hy hF_pos hw_dvd hcop ⟨q, hq_eq⟩ ⟨b, hFwy⟩

/-- Complete Unbranched Pure-Square Factor-8
`w ∣ p ∧ ¬ (p ∣ y) ∧ (8 * b * y - (w * y + 2 * p * b)) ∣ y^2`
Equivalence for any odd prime `p`!
Notice that the right-hand side `y * y` is a pure square with NO factor of `p`, `2`, or `b`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_eight_by_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ w b y : ℕ, 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ y ∧
      w ∣ p ∧ ¬ (p ∣ y) ∧ (8 * b * y - (w * y + 2 * p * b)) ∣ y * y := by
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_dvd_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
  constructor
  · rintro ⟨w, y, F, hw, hy, _hF, hw_dvd, hny, hF_dvd, ⟨b, hb_eq⟩⟩
    have hwy_pos : 1 ≤ w * y := Nat.mul_pos hw hy
    have hb_pos : 1 ≤ b := by
      rcases b with _ | b
      · rw [mul_zero] at hb_eq
        omega
      · omega
    have hF_eq : 8 * b * y - (w * y + 2 * p * b) = F := by
      have h1 : (4 * y - p) * (2 * b) = (4 * y) * (2 * b) - p * (2 * b) :=
        Nat.sub_mul (4 * y) p (2 * b)
      have h2 : (4 * y) * (2 * b) = 8 * b * y := by ring
      have h3 : p * (2 * b) = 2 * p * b := by ring
      have h4 : 2 * (4 * y - p) * b = (4 * y - p) * (2 * b) := by ring
      omega
    exact ⟨w, b, y, hw, hb_pos, hy, hw_dvd, hny, hF_eq.symm ▸ hF_dvd⟩
  · rintro ⟨w, b, y, hw, hb, hy, hw_dvd, hny, hdvd⟩
    have hcop : Nat.Coprime y p := (hp.coprime_iff_not_dvd.mpr hny).symm
    rw [← hasPosSol_iff_dvd_p_and_not_dvd_and_dvd_sq_and_two_mul_four_y_sub_p_dvd_prime hp hp2]
    exact hasPosSol_of_dvd_n_and_coprime_and_eight_by_sub_dvd_sq
      hp2 hw hb hy hw_dvd hcop hdvd

/-- Pure 2-Variable Pure-Square Factor-8
`¬ (p ∣ y) ∧ ((8 * b * y - (y + 2 * p * b)) ∣ y^2 ∨ (8 * b * y - p * (2 * b + y)) ∣ y^2)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_eight_by_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b y : ℕ, 1 ≤ b ∧ 1 ≤ y ∧ ¬ (p ∣ y) ∧
      ((8 * b * y - (y + 2 * p * b)) ∣ y * y ∨ (8 * b * y - p * (2 * b + y)) ∣ y * y) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_eight_by_sub_dvd_sq_prime hp hp2]
  constructor
  · rintro ⟨w, b, y, _hw, hb, hy, hw_dvd, hny, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd w hw_dvd with rfl | hw_eq
    · rw [one_mul] at hdvd
      exact ⟨b, y, hb, hy, hny, Or.inl hdvd⟩
    · rw [hw_eq] at hdvd
      have : p * y + 2 * p * b = p * (2 * b + y) := by ring
      rw [this] at hdvd
      exact ⟨b, y, hb, hy, hny, Or.inr hdvd⟩
  · rintro ⟨b, y, hb, hy, hny, hdvd | hdvd⟩
    · refine ⟨1, b, y, le_rfl, hb, hy, one_dvd p, hny, ?_⟩
      rwa [one_mul]
    · refine ⟨p, b, y, hp_pos, hb, hy, dvd_refl p, hny, ?_⟩
      have : p * y + 2 * p * b = p * (2 * b + y) := by ring
      rwa [this]

/-- Universal Congruence-Free Coprime `w ∣ n ∧ 4 * (4 * r * y - w * (n + r)) ∣ (n + r)^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Remarkably, the congruence condition `4 ∣ n + r` is 100% automatic from the divisibility! -/
theorem hasPosSol_of_dvd_n_and_coprime_and_four_mul_four_ry_sub_dvd_sq
    {n w r y : ℕ} (hn2 : n % 2 = 1) (hw : 1 ≤ w) (hr : 1 ≤ r) (hy : 1 ≤ y)
    (hw_dvd : w ∣ n) (hcop : Nat.Coprime r n)
    (hdvd : 4 * (4 * r * y - w * (n + r)) ∣ (n + r) * (n + r)) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have h2_sq : 2 ∣ (n + r) * (n + r) := ⟨2 * (4 * r * y - w * (n + r)) * q, by linarith⟩
  have h2_nr : 2 ∣ n + r := by
    rcases Nat.prime_two.dvd_mul.mp h2_sq with h | h <;> exact h
  rcases h2_nr with ⟨m, hm_eq⟩
  have hF1 : 4 * r * y - w * (2 * m) = 2 * (2 * r * y - w * m) := by
    have h1 : 4 * r * y = 2 * (2 * r * y) := by ring
    have h2 : w * (2 * m) = 2 * (w * m) := by ring
    rw [h1, h2, ← Nat.mul_sub_left_distrib]
  rw [hm_eq, hF1] at hq_eq
  have hm_sq : m * m = 2 * (2 * r * y - w * m) * q := by linarith
  have h2_m_sq : 2 ∣ m * m := ⟨(2 * r * y - w * m) * q, by linarith⟩
  have h2_m : 2 ∣ m := by
    rcases Nat.prime_two.dvd_mul.mp h2_m_sq with h | h <;> exact h
  rcases h2_m with ⟨x, rfl⟩
  have hx_pos : 1 ≤ x := by rcases x with _ | x <;> omega
  have hF2 : 2 * r * y - w * (2 * x) = 2 * (r * y - w * x) := by
    have h1 : 2 * r * y = 2 * (r * y) := by ring
    have h2 : w * (2 * x) = 2 * (w * x) := by ring
    rw [h1, h2, ← Nat.mul_sub_left_distrib]
  rw [hF2] at hm_sq
  have hx_sq : x * x = (r * y - w * x) * q := by linarith
  have hnr_eq : n + r = 4 * x := by linarith
  have hcop_xn : Nat.Coprime x n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd x n
    have hg_x : g ∣ x := Nat.gcd_dvd_left x n
    have hg_n : g ∣ n := Nat.gcd_dvd_right x n
    have hg_4x : g ∣ n + r := by
      rw [hnr_eq]
      have : 4 * x = x * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_x 4
    have hg_r : g ∣ r := (Nat.dvd_add_right hg_n).mp hg_4x
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_r hg_n)
  have hsub_eq : 4 * x * y - (w * x + n * y) = r * y - w * x := by
    have h1 : r * y = 4 * x * y - n * y := by
      have hr_eq : r = 4 * x - n := by omega
      rw [hr_eq, Nat.sub_mul]
    omega
  exact hasPosSol_of_dvd_n_and_coprime_and_four_xy_sub_dvd_sq
    hn2 hw hx_pos hy hw_dvd hcop_xn ⟨q, by rw [hsub_eq, hx_sq]⟩

/-- Complete Congruence-Free Unbranched
`w ∣ p ∧ ¬ (p ∣ r) ∧ 4 * (4 * r * y - w * (p + r)) ∣ (p + r)^2`
Equivalence for any odd prime `p`!
Notice that `4 ∣ p + r` is completely eliminated! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_four_mul_four_ry_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ w r y : ℕ, 1 ≤ w ∧ 1 ≤ r ∧ 1 ≤ y ∧
      w ∣ p ∧ ¬ (p ∣ r) ∧ 4 * (4 * r * y - w * (p + r)) ∣ (p + r) * (p + r) := by
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_four_xy_sub_dvd_sq_prime hp hp2]
  constructor
  · rintro ⟨w, x, y, hw, hx, hy, hw_dvd, hnx, ⟨q, hq_eq⟩⟩
    have hxx_pos : 1 ≤ x * x := Nat.mul_pos hx hx
    set F := 4 * x * y - (w * x + p * y)
    have hF_pos : 1 ≤ F := by
      have : F ≠ 0 := by
        intro hF0
        have : F * q = 0 := by rw [hF0, zero_mul]
        omega
      omega
    have hlt : p < 4 * x := by
      by_contra hle
      have : 4 * x * y ≤ p * y := Nat.mul_le_mul_right y (by omega)
      omega
    set r := 4 * x - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * x := by omega
    have hnr : ¬ (p ∣ r) := by
      intro hpr
      have hp4x : p ∣ 4 * x := by
        rw [← hpr_eq]
        exact dvd_add (dvd_refl p) hpr
      have hcop_p2 : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hcop_p4 : Nat.Coprime p 4 := hcop_p2.mul_right hcop_p2
      exact hnx (hcop_p4.dvd_of_dvd_mul_left hp4x)
    refine ⟨w, r, y, hw, hr_pos, hy, hw_dvd, hnr, ⟨q, ?_⟩⟩
    rw [hpr_eq]
    have hry : 4 * r * y - w * (4 * x) = 4 * F := by
      have h1 : r * y = 4 * x * y - p * y := Nat.sub_mul (4 * x) p y
      have h2 : 4 * r * y = 4 * (r * y) := by ring
      have h3 : w * (4 * x) = 4 * (w * x) := by ring
      omega
    rw [hry]
    calc (4 * x) * (4 * x) = 16 * (x * x) := by ring
      _ = 16 * (F * q) := by rw [hq_eq]
      _ = 4 * (4 * F) * q := by ring
  · rintro ⟨w, r, y, hw, hr, hy, hw_dvd, hnr, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_dvd_p_and_not_dvd_and_four_xy_sub_dvd_sq_prime hp hp2]
    exact hasPosSol_of_dvd_n_and_coprime_and_four_mul_four_ry_sub_dvd_sq
      hp2 hw hr hy hw_dvd hcop hdvd

/-- Pure 2-Variable Congruence-Free
`¬ (p ∣ r) ∧ (4 * (4 * r * y - (p + r)) ∣ (p + r)^2 ∨ 4 * (4 * r * y - p * (p + r)) ∣ (p + r)^2)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_mul_four_ry_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r y : ℕ, 1 ≤ r ∧ 1 ≤ y ∧ ¬ (p ∣ r) ∧
      (4 * (4 * r * y - (p + r)) ∣ (p + r) * (p + r) ∨
       4 * (4 * r * y - p * (p + r)) ∣ (p + r) * (p + r)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_four_mul_four_ry_sub_dvd_sq_prime hp hp2]
  constructor
  · rintro ⟨w, r, y, _hw, hr, hy, hw_dvd, hnr, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd w hw_dvd with rfl | hw_eq
    · rw [one_mul] at hdvd
      exact ⟨r, y, hr, hy, hnr, Or.inl hdvd⟩
    · rw [hw_eq] at hdvd
      exact ⟨r, y, hr, hy, hnr, Or.inr hdvd⟩
  · rintro ⟨r, y, hr, hy, hnr, hdvd | hdvd⟩
    · refine ⟨1, r, y, le_rfl, hr, hy, one_dvd p, hnr, ?_⟩
      rwa [one_mul]
    · exact ⟨p, r, y, hp_pos, hr, hy, dvd_refl p, hnr, hdvd⟩

/-- Universal Congruence-Free Coprime Factor-8 `w ∣ n ∧ 4 * (8 * r * b - w * (n + r)) ∣ (n + r)^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Remarkably, the congruence condition `4 ∣ n + r` is 100% automatic from the divisibility! -/
theorem hasPosSol_of_dvd_n_and_coprime_and_four_mul_eight_rb_sub_dvd_sq
    {n w r b : ℕ} (hn2 : n % 2 = 1) (hw : 1 ≤ w) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hw_dvd : w ∣ n) (hcop : Nat.Coprime r n)
    (hdvd : 4 * (8 * r * b - w * (n + r)) ∣ (n + r) * (n + r)) :
    HasPosSol n := by
  have hdvd' : 4 * (4 * r * (2 * b) - w * (n + r)) ∣ (n + r) * (n + r) := by
    have : 4 * r * (2 * b) = 8 * r * b := by ring
    rwa [this]
  exact hasPosSol_of_dvd_n_and_coprime_and_four_mul_four_ry_sub_dvd_sq
    hn2 hw hr (by omega : 1 ≤ 2 * b) hw_dvd hcop hdvd'

/-- Complete Congruence-Free Unbranched Factor-8
`w ∣ p ∧ ¬ (p ∣ r) ∧ 4 * (8 * r * b - w * (p + r)) ∣ (p + r)^2`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_four_mul_eight_rb_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ w r b : ℕ, 1 ≤ w ∧ 1 ≤ r ∧ 1 ≤ b ∧
      w ∣ p ∧ ¬ (p ∣ r) ∧ 4 * (8 * r * b - w * (p + r)) ∣ (p + r) * (p + r) := by
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_eight_by_sub_dvd_sq_prime hp hp2]
  constructor
  · rintro ⟨w, b, y, hw, hb, hy, hw_dvd, hny, ⟨q, hq_eq⟩⟩
    have hyy_pos : 1 ≤ y * y := Nat.mul_pos hy hy
    set F := 8 * b * y - (w * y + 2 * p * b)
    have hF_pos : 1 ≤ F := by
      have : F ≠ 0 := by
        intro hF0
        have : F * q = 0 := by rw [hF0, zero_mul]
        omega
      omega
    have hlt : p < 4 * y := by
      by_contra hle
      have h1 : (4 * y) * (2 * b) ≤ p * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
      have h2 : (4 * y) * (2 * b) = 8 * b * y := by ring
      have h3 : p * (2 * b) = 2 * p * b := by ring
      omega
    set r := 4 * y - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * y := by omega
    have hnr : ¬ (p ∣ r) := by
      intro hpr
      have hp4y : p ∣ 4 * y := by
        rw [← hpr_eq]
        exact dvd_add (dvd_refl p) hpr
      have hcop_p2 : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hcop_p4 : Nat.Coprime p 4 := hcop_p2.mul_right hcop_p2
      exact hny (hcop_p4.dvd_of_dvd_mul_left hp4y)
    refine ⟨w, r, b, hw, hr_pos, hb, hw_dvd, hnr, ⟨q, ?_⟩⟩
    rw [hpr_eq]
    have hrb : 8 * r * b - w * (4 * y) = 4 * F := by
      have h1 : r * (2 * b) = (4 * y) * (2 * b) - p * (2 * b) :=
        Nat.sub_mul (4 * y) p (2 * b)
      have h2 : (4 * y) * (2 * b) = 8 * b * y := by ring
      have h3 : p * (2 * b) = 2 * p * b := by ring
      have h4 : 8 * r * b = 4 * (r * (2 * b)) := by ring
      have h5 : w * (4 * y) = 4 * (w * y) := by ring
      omega
    rw [hrb]
    calc (4 * y) * (4 * y) = 16 * (y * y) := by ring
      _ = 16 * (F * q) := by rw [hq_eq]
      _ = 4 * (4 * F) * q := by ring
  · rintro ⟨w, r, b, hw, hr, hb, hw_dvd, hnr, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_dvd_p_and_not_dvd_and_eight_by_sub_dvd_sq_prime hp hp2]
    exact hasPosSol_of_dvd_n_and_coprime_and_four_mul_eight_rb_sub_dvd_sq
      hp2 hw hr hb hw_dvd hcop hdvd

/-- Pure 2-Variable Congruence-Free Factor-8
`¬ (p ∣ r) ∧ (4 * (8 * r * b - (p + r)) ∣ (p + r)^2 ∨ 4 * (8 * r * b - p * (p + r)) ∣ (p + r)^2)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_mul_eight_rb_sub_dvd_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r b : ℕ, 1 ≤ r ∧ 1 ≤ b ∧ ¬ (p ∣ r) ∧
      (4 * (8 * r * b - (p + r)) ∣ (p + r) * (p + r) ∨
       4 * (8 * r * b - p * (p + r)) ∣ (p + r) * (p + r)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_dvd_p_and_not_dvd_and_four_mul_eight_rb_sub_dvd_sq_prime hp hp2]
  constructor
  · rintro ⟨w, r, b, _hw, hr, hb, hw_dvd, hnr, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd w hw_dvd with rfl | hw_eq
    · rw [one_mul] at hdvd
      exact ⟨r, b, hr, hb, hnr, Or.inl hdvd⟩
    · rw [hw_eq] at hdvd
      exact ⟨r, b, hr, hb, hnr, Or.inr hdvd⟩
  · rintro ⟨r, b, hr, hb, hnr, hdvd | hdvd⟩
    · refine ⟨1, r, b, le_rfl, hr, hb, one_dvd p, hnr, ?_⟩
      rwa [one_mul]
    · exact ⟨p, r, b, hp_pos, hr, hb, dvd_refl p, hnr, hdvd⟩

/-- Universal Congruence-Free Coprime Unbranched `4 * (4 * r * c - (n + r)) ∣ n * (n + r)^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Remarkably, `4 ∣ n + r` is 100% automatic from the divisibility! -/
theorem hasPosSol_of_coprime_and_four_mul_four_rc_sub_dvd_n_mul_sq
    {n r c : ℕ} (hn2 : n % 2 = 1) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hcop : Nat.Coprime r n)
    (hdvd : 4 * (4 * r * c - (n + r)) ∣ n * (n + r) * (n + r)) :
    HasPosSol n := by
  have hdvd' := hdvd
  rcases hdvd' with ⟨q, hq_eq⟩
  have h2_nsq : 2 ∣ n * ((n + r) * (n + r)) :=
    ⟨2 * (4 * r * c - (n + r)) * q, by linarith⟩
  have hcop_2n : Nat.Coprime 2 n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h2_sq : 2 ∣ (n + r) * (n + r) := hcop_2n.dvd_of_dvd_mul_left h2_nsq
  have h2_nr : 2 ∣ n + r := by
    rcases Nat.prime_two.dvd_mul.mp h2_sq with h | h <;> exact h
  rcases h2_nr with ⟨m, hm_eq⟩
  have hF1 : 4 * r * c - 2 * m = 2 * (2 * r * c - m) := by
    have h1 : 4 * r * c = 2 * (2 * r * c) := by ring
    rw [h1, ← Nat.mul_sub_left_distrib]
  rw [hm_eq, hF1] at hq_eq
  have hm_sq : n * (m * m) = 2 * ((2 * r * c - m) * q) := by linarith
  have h2_nmsq : 2 ∣ n * (m * m) := ⟨(2 * r * c - m) * q, hm_sq⟩
  have h2_msq : 2 ∣ m * m := hcop_2n.dvd_of_dvd_mul_left h2_nmsq
  have h2_m : 2 ∣ m := by
    rcases Nat.prime_two.dvd_mul.mp h2_msq with h | h <;> exact h
  rcases h2_m with ⟨b, rfl⟩
  have h4_nr : 4 ∣ n + r := ⟨b, by linarith⟩
  exact hasPosSol_of_coprime_and_four_dvd_add_and_four_sub_dvd_sq
    hn2 hr hc hcop h4_nr hdvd

/-- Complete Congruence-Free Unbranched Pure 2-Variable
`¬ (p ∣ r) ∧ 4 * (4 * r * c - (p + r)) ∣ p * (p + r)^2`
Equivalence for any odd prime `p`!
Notice that there is NO `4 ∣ p + r` condition, NO `∨`, and ONLY 2 variables `r, c`! -/
theorem hasPosSol_iff_not_dvd_and_four_mul_four_rc_sub_dvd_p_mul_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧ ¬ (p ∣ r) ∧
      4 * (4 * r * c - (p + r)) ∣ p * (p + r) * (p + r) := by
  rw [hasPosSol_iff_not_dvd_and_four_dvd_add_and_four_sub_dvd_sq_prime hp hp2]
  constructor
  · rintro ⟨r, c, hr, hc, hnr, _h4, hdvd⟩
    exact ⟨r, c, hr, hc, hnr, hdvd⟩
  · rintro ⟨r, c, hr, hc, hnr, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_four_dvd_add_and_four_sub_dvd_sq_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_mul_four_rc_sub_dvd_n_mul_sq
      hp2 hr hc hcop hdvd

/-- Universal Congruence-Free Coprime Unbranched Factor-8
`4 * (8 * r * b - n * (n + r)) ∣ n * (n + r)^2`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Remarkably, `4 ∣ n + r` is 100% automatic from the divisibility! -/
theorem hasPosSol_of_coprime_and_four_mul_eight_rb_sub_dvd_n_mul_sq
    {n r b : ℕ} (hn2 : n % 2 = 1) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hcop : Nat.Coprime r n)
    (hdvd : 4 * (8 * r * b - n * (n + r)) ∣ n * (n + r) * (n + r)) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have h2_nsq : 2 ∣ n * ((n + r) * (n + r)) :=
    ⟨2 * (8 * r * b - n * (n + r)) * q, by linarith⟩
  have hcop_2n : Nat.Coprime 2 n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h2_sq : 2 ∣ (n + r) * (n + r) := hcop_2n.dvd_of_dvd_mul_left h2_nsq
  have h2_nr : 2 ∣ n + r := by
    rcases Nat.prime_two.dvd_mul.mp h2_sq with h | h <;> exact h
  rcases h2_nr with ⟨m, hm_eq⟩
  have hF1 : 8 * r * b - n * (2 * m) = 2 * (4 * r * b - n * m) := by
    have h1 : 8 * r * b = 2 * (4 * r * b) := by ring
    have h2 : n * (2 * m) = 2 * (n * m) := by ring
    rw [h1, h2, ← Nat.mul_sub_left_distrib]
  rw [hm_eq, hF1] at hq_eq
  have hm_sq : n * (m * m) = 2 * ((4 * r * b - n * m) * q) := by linarith
  have h2_nmsq : 2 ∣ n * (m * m) := ⟨(4 * r * b - n * m) * q, hm_sq⟩
  have h2_msq : 2 ∣ m * m := hcop_2n.dvd_of_dvd_mul_left h2_nmsq
  have h2_m : 2 ∣ m := by
    rcases Nat.prime_two.dvd_mul.mp h2_msq with h | h <;> exact h
  rcases h2_m with ⟨y, rfl⟩
  have hy_pos : 1 ≤ y := by rcases y with _ | y <;> omega
  have hF2 : 4 * r * b - n * (2 * y) = 2 * (2 * r * b - n * y) := by
    have h1 : 4 * r * b = 2 * (2 * r * b) := by ring
    have h2 : n * (2 * y) = 2 * (n * y) := by ring
    rw [h1, h2, ← Nat.mul_sub_left_distrib]
  rw [hF2] at hm_sq
  have hy_sq : n * y * y = (2 * r * b - n * y) * q := by linarith
  have hnr_eq : n + r = 4 * y := by linarith
  have hcop_yn : Nat.Coprime y n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd y n
    have hg_y : g ∣ y := Nat.gcd_dvd_left y n
    have hg_n : g ∣ n := Nat.gcd_dvd_right y n
    have hg_4y : g ∣ n + r := by
      rw [hnr_eq]
      have : 4 * y = y * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_y 4
    have hg_r : g ∣ r := (Nat.dvd_add_right hg_n).mp hg_4y
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_r hg_n)
  have hsub_eq : 8 * b * y - n * (2 * b + y) = 2 * r * b - n * y := by
    have h1 : r * (2 * b) = (4 * y) * (2 * b) - n * (2 * b) := by
      have hr_eq : r = 4 * y - n := by omega
      rw [hr_eq, Nat.sub_mul]
    have h2 : (4 * y) * (2 * b) = 8 * b * y := by ring
    have h3 : n * (2 * b + y) = n * (2 * b) + n * y := by ring
    have h4 : r * (2 * b) = 2 * r * b := by ring
    omega
  exact hasPosSol_of_coprime_and_eight_mul_sub_dvd_n_mul_sq
    hn2 hb hy_pos hcop_yn ⟨q, by rw [hsub_eq, hy_sq]⟩

/-- Complete Congruence-Free Unbranched Factor-8 Pure 2-Variable
`¬ (p ∣ r) ∧ 4 * (8 * r * b - p * (p + r)) ∣ p * (p + r)^2`
Equivalence for any odd prime `p`!
Notice that there is NO `4 ∣ p + r` condition, NO `∨`, and ONLY 2 variables `r, b`! -/
theorem hasPosSol_iff_not_dvd_and_four_mul_eight_rb_sub_dvd_p_mul_sq_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r b : ℕ, 1 ≤ r ∧ 1 ≤ b ∧ ¬ (p ∣ r) ∧
      4 * (8 * r * b - p * (p + r)) ∣ p * (p + r) * (p + r) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_p_mul_sq_prime hp hp2]
  constructor
  · rintro ⟨b, y, hb, hy, hny, ⟨q, hq_eq⟩⟩
    have hpyy_pos : 1 ≤ p * y * y := Nat.mul_pos (Nat.mul_pos hp_pos hy) hy
    set D := 8 * b * y - p * (2 * b + y)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * q = 0 := by rw [hD0, zero_mul]
        omega
      omega
    have hlt : p < 4 * y := by
      by_contra hle
      have h1 : (4 * y) * (2 * b) ≤ p * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
      have h2 : (4 * y) * (2 * b) = 8 * b * y := by ring
      have h3 : p * (2 * b + y) = p * (2 * b) + p * y := by ring
      omega
    set r := 4 * y - p
    have hr_pos : 1 ≤ r := by omega
    have hpr_eq : p + r = 4 * y := by omega
    have hnr : ¬ (p ∣ r) := by
      intro hpr
      have hp4y : p ∣ 4 * y := by
        rw [← hpr_eq]
        exact dvd_add (dvd_refl p) hpr
      have hcop_p2 : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hcop_p4 : Nat.Coprime p 4 := hcop_p2.mul_right hcop_p2
      exact hny (hcop_p4.dvd_of_dvd_mul_left hp4y)
    refine ⟨r, b, hr_pos, hb, hnr, ⟨q, ?_⟩⟩
    rw [hpr_eq]
    have hrb : 8 * r * b - p * (4 * y) = 4 * D := by
      have h1 : r * (2 * b) = (4 * y) * (2 * b) - p * (2 * b) :=
        Nat.sub_mul (4 * y) p (2 * b)
      have h2 : (4 * y) * (2 * b) = 8 * b * y := by ring
      have h3 : p * (2 * b + y) = p * (2 * b) + p * y := by ring
      have h4 : 8 * r * b = 4 * (r * (2 * b)) := by ring
      have h5 : p * (4 * y) = 4 * (p * y) := by ring
      omega
    rw [hrb]
    calc p * (4 * y) * (4 * y) = 16 * (p * y * y) := by ring
      _ = 16 * (D * q) := by rw [hq_eq]
      _ = 4 * (4 * D) * q := by ring
  · rintro ⟨r, b, hr, hb, hnr, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_eight_mul_sub_dvd_p_mul_sq_prime hp hp2]
    exact hasPosSol_of_coprime_and_four_mul_eight_rb_sub_dvd_n_mul_sq
      hp2 hr hb hcop hdvd

/-- Universal Coprime Single-Divisibility `u * v = 2 ∧ v * (4 * u * a - n) * D ∣ u * a * (D + n * a)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_mul_eq_two_and_coprime_and_mul_D_dvd_ua_mul
    {n u v a D : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (_hv : 1 ≤ v) (ha : 1 ≤ a) (hD : 1 ≤ D)
    (huv : u * v = 2) (hcop : Nat.Coprime a n)
    (hdvd : v * (4 * u * a - n) * D ∣ u * a * (D + n * a)) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have hcop_2n : Nat.Coprime 2 n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop_un : Nat.Coprime u n := by
    have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with rfl | rfl
    · exact Nat.coprime_one_left n
    · exact hcop_2n
  have hcop_uan : Nat.Coprime (u * a) n := hcop_un.mul_left hcop
  refine hasPosSol_of_coprime_and_four_x_sub_n_mul_D_dvd_x_mul
    (by omega) (Nat.mul_pos hu ha) (Nat.mul_pos hu hD) hcop_uan ⟨v * q, ?_⟩
  have h4ua : 4 * (u * a) = 4 * u * a := by ring
  calc (u * a) * (u * D + n * (u * a)) = u * (u * a * (D + n * a)) := by ring
    _ = u * (v * (4 * u * a - n) * D * q) := by rw [hq_eq]
    _ = (4 * (u * a) - n) * (u * D) * (v * q) := by rw [h4ua]; ring

/-- Complete Unbranched Single-Divisibility
`u * v = 2 ∧ ¬ (p ∣ a) ∧ v * (4 * u * a - p) * D ∣ u * a * (D + p * a)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_mul_D_dvd_ua_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a D : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ D ∧
      u * v = 2 ∧ ¬ (p ∣ a) ∧ v * (4 * u * a - p) * D ∣ u * a * (D + p * a) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, hna, ⟨c, hc_eq⟩⟩
    have huab_pos : 1 ≤ u * a * b := Nat.mul_pos (Nat.mul_pos hu ha) hb
    set D := 8 * a * b - p * (a + v * b)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * c = 0 := by rw [hD0, zero_mul]
        omega
      omega
    have h8ab : (4 * u * a) * (v * b) = 8 * a * b := by
      calc (4 * u * a) * (v * b) = 4 * (u * v) * a * b := by ring
        _ = 4 * 2 * a * b := by rw [huv]
        _ = 8 * a * b := by ring
    have hlt : p < 4 * u * a := by
      by_contra hle
      have h1 : (4 * u * a) * (v * b) ≤ p * (v * b) := Nat.mul_le_mul_right (v * b) (by omega)
      have h2 : p * (a + v * b) = p * a + p * (v * b) := by ring
      omega
    have hDpa : D + p * a = v * (4 * u * a - p) * b := by
      have h1 : (4 * u * a - p) * (v * b) = (4 * u * a) * (v * b) - p * (v * b) :=
        Nat.sub_mul (4 * u * a) p (v * b)
      have h2 : p * (a + v * b) = p * a + p * (v * b) := by ring
      have h3 : v * (4 * u * a - p) * b = (4 * u * a - p) * (v * b) := by ring
      omega
    refine ⟨u, v, a, D, hu, hv, ha, hD_pos, huv, hna, ⟨c, ?_⟩⟩
    calc u * a * (D + p * a) = u * a * (v * (4 * u * a - p) * b) := by rw [hDpa]
      _ = v * (4 * u * a - p) * (u * a * b) := by ring
      _ = v * (4 * u * a - p) * (D * c) := by rw [hc_eq]
      _ = v * (4 * u * a - p) * D * c := by ring
  · rintro ⟨u, v, a, D, hu, hv, ha, hD, huv, hna, hdvd⟩
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hna).symm
    rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_coprime_and_mul_D_dvd_ua_mul
      hp2 hu hv ha hD huv hcop hdvd

/-- Pure 2-Variable Single-Divisibility
`¬ (p ∣ a) ∧ (2 * (4 * a - p) * D ∣ a * (D + p * a) ∨ (8 * a - p) * D ∣ 2 * a * (D + p * a))`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_mul_D_dvd_a_or_two_a_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ a D : ℕ, 1 ≤ a ∧ 1 ≤ D ∧ ¬ (p ∣ a) ∧
      (2 * (4 * a - p) * D ∣ a * (D + p * a) ∨
       (8 * a - p) * D ∣ 2 * a * (D + p * a)) := by
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_mul_D_dvd_ua_mul_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, D, _hu, _hv, ha, hD, huv, hna, hdvd⟩
    have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = 2 := by nlinarith
      rw [hu_eq, hv_eq, mul_one, one_mul] at hdvd
      exact ⟨a, D, ha, hD, hna, Or.inl hdvd⟩
    · have hv_eq : v = 1 := by nlinarith
      rw [hu_eq, hv_eq, one_mul] at hdvd
      have h8a : 4 * 2 * a = 8 * a := by ring
      rw [h8a] at hdvd
      exact ⟨a, D, ha, hD, hna, Or.inr hdvd⟩
  · rintro ⟨a, D, ha, hD, hna, hdvd | hdvd⟩
    · refine ⟨1, 2, a, D, le_rfl, by omega, ha, hD, by ring, hna, ?_⟩
      rwa [mul_one, one_mul]
    · refine ⟨2, 1, a, D, by omega, le_rfl, ha, hD, by ring, hna, ?_⟩
      have h8a : 4 * 2 * a = 8 * a := by ring
      rwa [one_mul, h8a]

/-- Universal Coprime Single-Divisibility `u * v = 2 ∧ v * (4 * u * b - n) * D ∣ n * b * (D + u * b)`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_mul_eq_two_and_coprime_and_mul_D_dvd_nb_mul
    {n u v b D : ℕ} (hn2 : n % 2 = 1) (hu : 1 ≤ u) (_hv : 1 ≤ v) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (huv : u * v = 2) (hcop : Nat.Coprime b n)
    (hdvd : v * (4 * u * b - n) * D ∣ n * b * (D + u * b)) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  have hcop_2n : Nat.Coprime 2 n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop_un : Nat.Coprime u n := by
    have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with rfl | rfl
    · exact Nat.coprime_one_left n
    · exact hcop_2n
  have hcop_ubn : Nat.Coprime (u * b) n := hcop_un.mul_left hcop
  refine hasPosSol_of_coprime_and_two_mul_four_b_sub_n_mul_D_dvd
    hn2 (Nat.mul_pos hu hb) hD hcop_ubn ⟨q, ?_⟩
  have h4ub : 4 * (u * b) = 4 * u * b := by ring
  calc n * (u * b) * (D + u * b) = u * (n * b * (D + u * b)) := by ring
    _ = u * (v * (4 * u * b - n) * D * q) := by rw [hq_eq]
    _ = (u * v) * (4 * u * b - n) * D * q := by ring
    _ = 2 * (4 * (u * b) - n) * D * q := by rw [huv, h4ub]

/-- Complete Unbranched Single-Divisibility
`u * v = 2 ∧ ¬ (p ∣ b) ∧ v * (4 * u * b - p) * D ∣ p * b * (D + u * b)`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_mul_D_dvd_pb_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v b D : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ b ∧ 1 ≤ D ∧
      u * v = 2 ∧ ¬ (p ∣ b) ∧ v * (4 * u * b - p) * D ∣ p * b * (D + u * b) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_bc_sub_dvd_pbc_prime hp hp2]
  constructor
  · rintro ⟨u, v, b, c, hu, hv, hb, hc, huv, hnb, ⟨z₀, hz₀_eq⟩⟩
    have hpbc_pos : 1 ≤ p * b * c := Nat.mul_pos (Nat.mul_pos hp_pos hb) hc
    set D := 8 * b * c - (u * b + v * p * c)
    have hD_pos : 1 ≤ D := by
      have : D ≠ 0 := by
        intro hD0
        have : D * z₀ = 0 := by rw [hD0, zero_mul]
        omega
      omega
    have h8bc : (4 * u * b) * (v * c) = 8 * b * c := by
      calc (4 * u * b) * (v * c) = 4 * (u * v) * b * c := by ring
        _ = 4 * 2 * b * c := by rw [huv]
        _ = 8 * b * c := by ring
    have hlt : p < 4 * u * b := by
      by_contra hle
      have h1 : (4 * u * b) * (v * c) ≤ p * (v * c) := Nat.mul_le_mul_right (v * c) (by omega)
      have h2 : p * (v * c) = v * p * c := by ring
      omega
    have hDub : D + u * b = v * (4 * u * b - p) * c := by
      have h1 : (4 * u * b - p) * (v * c) = (4 * u * b) * (v * c) - p * (v * c) :=
        Nat.sub_mul (4 * u * b) p (v * c)
      have h2 : p * (v * c) = v * p * c := by ring
      have h3 : v * (4 * u * b - p) * c = (4 * u * b - p) * (v * c) := by ring
      omega
    refine ⟨u, v, b, D, hu, hv, hb, hD_pos, huv, hnb, ⟨z₀, ?_⟩⟩
    calc p * b * (D + u * b) = p * b * (v * (4 * u * b - p) * c) := by rw [hDub]
      _ = v * (4 * u * b - p) * (p * b * c) := by ring
      _ = v * (4 * u * b - p) * (D * z₀) := by rw [hz₀_eq]
      _ = v * (4 * u * b - p) * D * z₀ := by ring
  · rintro ⟨u, v, b, D, hu, hv, hb, hD, huv, hnb, hdvd⟩
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hnb).symm
    rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_bc_sub_dvd_pbc_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_coprime_and_mul_D_dvd_nb_mul
      hp2 hu hv hb hD huv hcop hdvd

/-- Pure 2-Variable Single-Divisibility
`¬ (p ∣ b) ∧ (2 * (4 * b - p) * D ∣ p * b * (D + b) ∨ (8 * b - p) * D ∣ p * b * (D + 2 * b))`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_mul_D_dvd_pb_mul_add_b_or_two_b_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ b D : ℕ, 1 ≤ b ∧ 1 ≤ D ∧ ¬ (p ∣ b) ∧
      (2 * (4 * b - p) * D ∣ p * b * (D + b) ∨
       (8 * b - p) * D ∣ p * b * (D + 2 * b)) := by
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_mul_D_dvd_pb_mul_prime hp hp2]
  constructor
  · rintro ⟨u, v, b, D, _hu, _hv, hb, hD, huv, hnb, hdvd⟩
    have hu_dvd : u ∣ 2 := ⟨v, huv.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd u hu_dvd with hu_eq | hu_eq
    · have hv_eq : v = 2 := by nlinarith
      rw [hu_eq, hv_eq, mul_one, one_mul] at hdvd
      exact ⟨b, D, hb, hD, hnb, Or.inl hdvd⟩
    · have hv_eq : v = 1 := by nlinarith
      rw [hu_eq, hv_eq, one_mul] at hdvd
      have h8b : 4 * 2 * b = 8 * b := by ring
      rw [h8b] at hdvd
      exact ⟨b, D, hb, hD, hnb, Or.inr hdvd⟩
  · rintro ⟨b, D, hb, hD, hnb, hdvd | hdvd⟩
    · refine ⟨1, 2, b, D, le_rfl, by omega, hb, hD, by ring, hnb, ?_⟩
      rwa [mul_one, one_mul]
    · refine ⟨2, 1, b, D, by omega, le_rfl, hb, hD, by ring, hnb, ?_⟩
      have h8b : 4 * 2 * b = 8 * b := by ring
      rwa [one_mul, h8b]

/-- Universal Zero-Coprimality `w ∣ n ∧ (4 * x * y - (w * x + n * y)) ∣ x * y`
Sufficiency Theorem for all `n ≥ 1`!
Notice that this requires ZERO coprimality or parity assumptions on `n, x, y`! -/
theorem hasPosSol_of_dvd_n_and_four_xy_sub_dvd_xy
    {n w x y : ℕ} (hn : 1 ≤ n) (_hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hw_dvd : w ∣ n)
    (hdvd : (4 * x * y - (w * x + n * y)) ∣ x * y) :
    HasPosSol n := by
  rcases hw_dvd with ⟨w', rfl⟩
  have hw'_pos : 1 ≤ w' := by rcases w' with _ | w' <;> omega
  rcases hdvd with ⟨z₀, hz₀_eq⟩
  refine hasPosSol_of_four_mul_sub_dvd_xy hn hx (Nat.mul_pos hw'_pos hy) ⟨z₀, ?_⟩
  have hsub : 4 * x * (w' * y) - w * w' * (x + w' * y) = w' * (4 * x * y - (w * x + w * w' * y)) := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : w' * (4 * x * y) = 4 * x * (w' * y) := by ring
    have h2 : w' * (w * x + w * w' * y) = w * w' * (x + w' * y) := by ring
    rw [h1, h2]
  rw [hsub]
  calc x * (w' * y) = w' * (x * y) := by ring
    _ = w' * ((4 * x * y - (w * x + w * w' * y)) * z₀) := by rw [hz₀_eq]
    _ = w' * (4 * x * y - (w * x + w * w' * y)) * z₀ := by ring

/-- Complete Unbranched `w ∣ p ∧ ¬ (p ∣ x) ∧ (4 * x * y - (w * x + p * y)) ∣ x * y`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_four_xy_sub_dvd_xy_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ w x y : ℕ, 1 ≤ w ∧ 1 ≤ x ∧ 1 ≤ y ∧
      w ∣ p ∧ ¬ (p ∣ x) ∧ (4 * x * y - (w * x + p * y)) ∣ x * y := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime hp hp2]
  constructor
  · rintro ⟨x, y, hx, hy, hnx, hdvd⟩
    refine ⟨p, x, y, hp_pos, hx, hy, dvd_refl p, hnx, ?_⟩
    have : p * x + p * y = p * (x + y) := by ring
    rwa [this]
  · rintro ⟨w, x, y, hw, hx, hy, hw_dvd, _hnx, hdvd⟩
    rw [← hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime hp hp2]
    exact hasPosSol_of_dvd_n_and_four_xy_sub_dvd_xy hp_pos hw hx hy hw_dvd hdvd

/-- Pure 2-Variable Coprime-Separated
`¬ (p ∣ x) ∧ ((4 * x * y - (x + p * y)) ∣ x * y ∨ (¬ (p ∣ y) ∧ (4 * x * y - p * (x + y)) ∣ x * y))`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_four_xy_sub_dvd_xy_both_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ ¬ (p ∣ x) ∧
      ((4 * x * y - (x + p * y)) ∣ x * y ∨
       (¬ (p ∣ y) ∧ (4 * x * y - p * (x + y)) ∣ x * y)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime hp hp2]
  constructor
  · rintro ⟨x, y, hx, hy, hnx, hdvd⟩
    by_cases hpy : p ∣ y
    · rcases hpy with ⟨c, rfl⟩
      have hc_pos : 1 ≤ c := by rcases c with _ | c <;> omega
      rcases hdvd with ⟨z₀, hz₀_eq⟩
      refine ⟨x, c, hx, hc_pos, hnx, Or.inl ⟨z₀, ?_⟩⟩
      have hsub : 4 * x * (p * c) - p * (x + p * c) = p * (4 * x * c - (x + p * c)) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 : p * (4 * x * c) = 4 * x * (p * c) := by ring
        rw [h1]
      have hmul : p * (x * c) = p * ((4 * x * c - (x + p * c)) * z₀) := by
        calc p * (x * c) = x * (p * c) := by ring
          _ = (4 * x * (p * c) - p * (x + p * c)) * z₀ := hz₀_eq
          _ = p * (4 * x * c - (x + p * c)) * z₀ := by rw [hsub]
          _ = p * ((4 * x * c - (x + p * c)) * z₀) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
    · exact ⟨x, y, hx, hy, hnx, Or.inr ⟨hpy, hdvd⟩⟩
  · rintro ⟨x, y, hx, hy, hnx, hdvd | ⟨_hny, hdvd⟩⟩
    · rw [← hasPosSol_iff_not_dvd_and_four_mul_sub_dvd_xy_prime hp hp2]
      exact hasPosSol_of_dvd_n_and_four_xy_sub_dvd_xy hp_pos le_rfl hx hy (one_dvd p) (by rwa [one_mul])
    · exact ⟨x, y, hx, hy, hnx, hdvd⟩

/-- Universal Zero-Coprimality `u * v = 2 ∧ w ∣ n ∧ (8 * a * b - (w * a + v * n * b)) ∣ u * a * b`
Sufficiency Theorem for all `n ≥ 1`!
Notice that this requires ZERO coprimality or parity assumptions on `n, a, b`! -/
theorem hasPosSol_of_mul_eq_two_and_dvd_n_and_eight_ab_sub_dvd_uab
    {n u v w a b : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v) (_hw : 1 ≤ w)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (huv : u * v = 2) (hw_dvd : w ∣ n)
    (hdvd : (8 * a * b - (w * a + v * n * b)) ∣ u * a * b) :
    HasPosSol n := by
  rcases hw_dvd with ⟨w', rfl⟩
  have hw'_pos : 1 ≤ w' := by rcases w' with _ | w' <;> omega
  rcases hdvd with ⟨c, hc_eq⟩
  refine hasPosSol_of_mul_eq_two_and_eight_ab_sub_dvd_uab
    hn hu hv ha (Nat.mul_pos hw'_pos hb) huv ⟨c, ?_⟩
  have hsub : 8 * a * (w' * b) - w * w' * (a + v * (w' * b)) =
      w' * (8 * a * b - (w * a + v * (w * w') * b)) := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : w' * (8 * a * b) = 8 * a * (w' * b) := by ring
    have h2 : w' * (w * a + v * (w * w') * b) = w * w' * (a + v * (w' * b)) := by ring
    rw [h1, h2]
  rw [hsub]
  calc u * a * (w' * b) = w' * (u * a * b) := by ring
    _ = w' * ((8 * a * b - (w * a + v * (w * w') * b)) * c) := by rw [hc_eq]
    _ = w' * (8 * a * b - (w * a + v * (w * w') * b)) * c := by ring

/-- Complete Unbranched `u * v = 2 ∧ w ∣ p ∧ ¬ (p ∣ a) ∧ (8 * a * b - (w * a + v * p * b)) ∣ u * a * b`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_dvd_p_and_not_dvd_and_eight_ab_sub_dvd_uab_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v w a b : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ 1 ≤ a ∧ 1 ≤ b ∧
      u * v = 2 ∧ w ∣ p ∧ ¬ (p ∣ a) ∧ (8 * a * b - (w * a + v * p * b)) ∣ u * a * b := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, hna, hdvd⟩
    refine ⟨u, v, p, a, b, hu, hv, hp_pos, ha, hb, huv, dvd_refl p, hna, ?_⟩
    have : p * a + v * p * b = p * (a + v * b) := by ring
    rwa [this]
  · rintro ⟨u, v, w, a, b, hu, hv, hw, ha, hb, huv, hw_dvd, _hna, hdvd⟩
    rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
    exact hasPosSol_of_mul_eq_two_and_dvd_n_and_eight_ab_sub_dvd_uab
      hp_pos hu hv hw ha hb huv hw_dvd hdvd

/-- Complete Coprime-Separated `u * v = 2` Factor-8
`¬ (p ∣ a) ∧ ((8 * a * b - (a + v * p * b)) ∣ u * a * b ∨ (¬ (p ∣ b) ∧ (8 * a * b - p * (a + v * b)) ∣ u * a * b))`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_both_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ u v a b : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ a ∧ 1 ≤ b ∧
      u * v = 2 ∧ ¬ (p ∣ a) ∧
      ((8 * a * b - (a + v * p * b)) ∣ u * a * b ∨
       (¬ (p ∣ b) ∧ (8 * a * b - p * (a + v * b)) ∣ u * a * b)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
  constructor
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, hna, hdvd⟩
    by_cases hpb : p ∣ b
    · rcases hpb with ⟨b₁, rfl⟩
      have hb₁_pos : 1 ≤ b₁ := by rcases b₁ with _ | b₁ <;> omega
      rcases hdvd with ⟨c, hc_eq⟩
      refine ⟨u, v, a, b₁, hu, hv, ha, hb₁_pos, huv, hna, Or.inl ⟨c, ?_⟩⟩
      have hsub : 8 * a * (p * b₁) - p * (a + v * (p * b₁)) =
          p * (8 * a * b₁ - (a + v * p * b₁)) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 : p * (8 * a * b₁) = 8 * a * (p * b₁) := by ring
        have h2 : p * (a + v * p * b₁) = p * (a + v * (p * b₁)) := by ring
        rw [h1, h2]
      have hmul : p * (u * a * b₁) = p * ((8 * a * b₁ - (a + v * p * b₁)) * c) := by
        calc p * (u * a * b₁) = u * a * (p * b₁) := by ring
          _ = (8 * a * (p * b₁) - p * (a + v * (p * b₁))) * c := hc_eq
          _ = p * (8 * a * b₁ - (a + v * p * b₁)) * c := by rw [hsub]
          _ = p * ((8 * a * b₁ - (a + v * p * b₁)) * c) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
    · exact ⟨u, v, a, b, hu, hv, ha, hb, huv, hna, Or.inr ⟨hpb, hdvd⟩⟩
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, huv, hna, hdvd | ⟨_hnb, hdvd⟩⟩
    · rw [← hasPosSol_iff_mul_eq_two_and_not_dvd_and_eight_ab_sub_dvd_uab_prime hp hp2]
      exact hasPosSol_of_mul_eq_two_and_dvd_n_and_eight_ab_sub_dvd_uab
        hp_pos hu hv le_rfl ha hb huv (one_dvd p) (by rwa [one_mul])
    · exact ⟨u, v, a, b, hu, hv, ha, hb, huv, hna, hdvd⟩

/-- Universal Congruence-Free Subtraction-Free Coprime
`16 * r * D ∣ n * (n + r) * (4 * D + n + r)` Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Remarkably, `4 ∣ n + r` is 100% automatic from the divisibility! -/
theorem hasPosSol_of_coprime_and_sixteen_rD_dvd
    {n r D : ℕ} (hn2 : n % 2 = 1) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hcop : Nat.Coprime r n)
    (hdvd : 16 * r * D ∣ n * (n + r) * (4 * D + n + r)) :
    HasPosSol n := by
  have hdvd' := hdvd
  rcases hdvd' with ⟨q, hq_eq⟩
  have hcop_2n : Nat.Coprime 2 n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h2_nprod : 2 ∣ n * ((n + r) * (4 * D + n + r)) :=
    ⟨8 * r * D * q, by linarith⟩
  have h2_prod : 2 ∣ (n + r) * (4 * D + n + r) :=
    hcop_2n.dvd_of_dvd_mul_left h2_nprod
  have h2_nr : 2 ∣ n + r := by
    rcases Nat.prime_two.dvd_mul.mp h2_prod with h | ⟨k, hk⟩
    · exact h
    · exact ⟨k - 2 * D, by omega⟩
  rcases h2_nr with ⟨m, hm_eq⟩
  have h2_nm : 2 ∣ n * (m * (2 * D + m)) := ⟨2 * r * D * q, by
    have : 4 * D + n + r = 2 * (2 * D + m) := by omega
    rw [hm_eq, this] at hq_eq
    linarith⟩
  have h2_mprod : 2 ∣ m * (2 * D + m) :=
    hcop_2n.dvd_of_dvd_mul_left h2_nm
  have h2_m : 2 ∣ m := by
    rcases Nat.prime_two.dvd_mul.mp h2_mprod with h | ⟨k, hk⟩
    · exact h
    · exact ⟨k - D, by omega⟩
  rcases h2_m with ⟨b, rfl⟩
  have h4_nr : 4 ∣ n + r := ⟨b, by linarith⟩
  exact hasPosSol_of_coprime_and_four_dvd_add_and_sixteen_rD_dvd
    hn2 hr hD hcop h4_nr hdvd

/-- Complete Congruence-Free Subtraction-Free Unbranched
`¬ (p ∣ r) ∧ 16 * r * D ∣ p * (p + r) * (4 * D + p + r)`
Equivalence for any odd prime `p`!
Notice that there is NO `4 ∣ p + r` condition, NO subtraction, NO `∨`, and ONLY 2 variables `r, D`! -/
theorem hasPosSol_iff_not_dvd_and_sixteen_rD_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r D : ℕ, 1 ≤ r ∧ 1 ≤ D ∧ ¬ (p ∣ r) ∧
      16 * r * D ∣ p * (p + r) * (4 * D + p + r) := by
  rw [hasPosSol_iff_not_dvd_and_four_dvd_add_and_sixteen_rD_dvd_prime hp hp2]
  constructor
  · rintro ⟨r, D, hr, hD, hnr, _h4, hdvd⟩
    exact ⟨r, D, hr, hD, hnr, hdvd⟩
  · rintro ⟨r, D, hr, hD, hnr, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_four_dvd_add_and_sixteen_rD_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_sixteen_rD_dvd hp2 hr hD hcop hdvd

/-- Universal Congruence-Free Subtraction-Free Coprime
`32 * r * D ∣ n * (n + r) * (4 * D + n + r)` Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Remarkably, `4 ∣ n + r` is 100% automatic from the divisibility! -/
theorem hasPosSol_of_coprime_and_thirty_two_rD_dvd
    {n r D : ℕ} (hn2 : n % 2 = 1) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hcop : Nat.Coprime r n)
    (hdvd : 32 * r * D ∣ n * (n + r) * (4 * D + n + r)) :
    HasPosSol n := by
  rcases hdvd with ⟨q, hq_eq⟩
  exact hasPosSol_of_coprime_and_sixteen_rD_dvd hn2 hr hD hcop ⟨2 * q, by linarith⟩

/-- Complete Congruence-Free Subtraction-Free Unbranched Factor-32
`¬ (p ∣ r) ∧ 32 * r * D ∣ p * (p + r) * (4 * D + p + r)`
Equivalence for any odd prime `p`!
Notice that there is NO `4 ∣ p + r` condition, NO subtraction, NO `∨`, and ONLY 2 variables `r, D`! -/
theorem hasPosSol_iff_not_dvd_and_thirty_two_rD_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r D : ℕ, 1 ≤ r ∧ 1 ≤ D ∧ ¬ (p ∣ r) ∧
      32 * r * D ∣ p * (p + r) * (4 * D + p + r) := by
  rw [hasPosSol_iff_not_dvd_and_four_dvd_add_and_thirty_two_rD_dvd_prime hp hp2]
  constructor
  · rintro ⟨r, D, hr, hD, hnr, _h4, hdvd⟩
    exact ⟨r, D, hr, hD, hnr, hdvd⟩
  · rintro ⟨r, D, hr, hD, hnr, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_four_dvd_add_and_thirty_two_rD_dvd_prime hp hp2]
    exact hasPosSol_of_coprime_and_thirty_two_rD_dvd hp2 hr hD hcop hdvd

/-- Universal Congruence-Free Subtraction-Free Coprime
`16 * r * D ∣ (n + r) * (4 * D + n * (n + r))` Sufficiency Theorem for all odd `n` (`n % 2 = 1`)!
Notice that there is NO outer factor of `n` in front of `(n + r)`, and `4 ∣ n + r` is automatic! -/
theorem hasPosSol_of_coprime_and_sixteen_rD_dvd_add_mul
    {n r D : ℕ} (hn2 : n % 2 = 1) (_hr : 1 ≤ r) (hD : 1 ≤ D)
    (hcop : Nat.Coprime r n)
    (hdvd : 16 * r * D ∣ (n + r) * (4 * D + n * (n + r))) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd with ⟨q, hq_eq⟩
  have h2_prod : 2 ∣ (n + r) * (4 * D + n * (n + r)) :=
    ⟨8 * r * D * q, by linarith⟩
  have h2_nr : 2 ∣ n + r := by
    rcases Nat.prime_two.dvd_mul.mp h2_prod with h | ⟨k, hk⟩
    · exact h
    · have h2_nm : 2 ∣ n * (n + r) := ⟨k - 2 * D, by omega⟩
      have hcop_2n : Nat.Coprime 2 n :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      exact hcop_2n.dvd_of_dvd_mul_left h2_nm
  rcases h2_nr with ⟨m, hm_eq⟩
  have h2_mprod : 2 ∣ m * (2 * D + n * m) := ⟨2 * r * D * q, by
    rw [hm_eq] at hq_eq
    linarith⟩
  have h2_m : 2 ∣ m := by
    rcases Nat.prime_two.dvd_mul.mp h2_mprod with h | ⟨k, hk⟩
    · exact h
    · have h2_nm : 2 ∣ n * m := ⟨k - D, by omega⟩
      have hcop_2n : Nat.Coprime 2 n :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      exact hcop_2n.dvd_of_dvd_mul_left h2_nm
  rcases h2_m with ⟨x, rfl⟩
  have hx_pos : 1 ≤ x := by rcases x with _ | x <;> omega
  have hnr_eq : n + r = 4 * x := by linarith
  have h4x_sub : 4 * x - n = r := by omega
  have hcop_xn : Nat.Coprime x n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd x n
    have hg_x : g ∣ x := Nat.gcd_dvd_left x n
    have hg_n : g ∣ n := Nat.gcd_dvd_right x n
    have hg_4x : g ∣ n + r := by
      rw [hnr_eq]
      have : 4 * x = x * 4 := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hg_x 4
    have hg_r : g ∣ r := (Nat.dvd_add_right hg_n).mp hg_4x
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_r hg_n)
  have h16 : 16 * ((4 * x - n) * D * q) = 16 * (x * (D + n * x)) := by
    calc 16 * ((4 * x - n) * D * q) = 16 * r * D * q := by rw [h4x_sub]; ring
      _ = (n + r) * (4 * D + n * (n + r)) := hq_eq.symm
      _ = (4 * x) * (4 * D + n * (4 * x)) := by rw [hnr_eq]
      _ = 16 * (x * (D + n * x)) := by ring
  exact hasPosSol_of_coprime_and_four_x_sub_n_mul_D_dvd_x_mul
    hn hx_pos hD hcop_xn ⟨q, by linarith⟩

/-- Complete Congruence-Free Subtraction-Free Unbranched
`¬ (p ∣ r) ∧ 16 * r * D ∣ (p + r) * (4 * D + p * (p + r))`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_not_dvd_and_sixteen_rD_dvd_add_mul_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ r D : ℕ, 1 ≤ r ∧ 1 ≤ D ∧ ¬ (p ∣ r) ∧
      16 * r * D ∣ (p + r) * (4 * D + p * (p + r)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_four_x_sub_p_mul_D_dvd_x_mul_prime hp hp2]
  constructor
  · rintro ⟨x, D, hx, hD, hnx, ⟨q, hq_eq⟩⟩
    have hr_pos : 1 ≤ 4 * x - p := by
      rcases H : 4 * x - p with _ | r
      · rw [H, zero_mul, zero_mul] at hq_eq
        have : 1 ≤ x * (D + p * x) := Nat.mul_pos hx (by omega)
        omega
      · omega
    set r := 4 * x - p
    have hpr_eq : p + r = 4 * x := by omega
    have hnr : ¬ (p ∣ r) := by
      intro hpr
      have hp4x : p ∣ 4 * x := by
        rw [← hpr_eq]
        exact dvd_add (dvd_refl p) hpr
      have hcop_p2 : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hcop_p4 : Nat.Coprime p 4 := hcop_p2.mul_right hcop_p2
      exact hnx (hcop_p4.dvd_of_dvd_mul_left hp4x)
    refine ⟨r, D, hr_pos, hD, hnr, ⟨q, ?_⟩⟩
    rw [hpr_eq]
    calc (4 * x) * (4 * D + p * (4 * x)) = 16 * (x * (D + p * x)) := by ring
      _ = 16 * (r * D * q) := by rw [hq_eq]
      _ = 16 * r * D * q := by ring
  · rintro ⟨r, D, hr, hD, hnr, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_four_x_sub_p_mul_D_dvd_x_mul_prime hp hp2]
    exact hasPosSol_of_coprime_and_sixteen_rD_dvd_add_mul hp2 hr hD hcop hdvd

/-- Universal Congruence-Free Subtraction-Free Coprime
`w ∣ n ∧ 16 * r * D ∣ (n + r) * (4 * D + w * (n + r))`
Sufficiency Theorem for all odd `n` (`n % 2 = 1`)! -/
theorem hasPosSol_of_dvd_n_and_coprime_and_sixteen_rD_dvd
    {n w r D : ℕ} (hn2 : n % 2 = 1) (_hw : 1 ≤ w) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hw_dvd : w ∣ n) (hcop : Nat.Coprime r n)
    (hdvd : 16 * r * D ∣ (n + r) * (4 * D + w * (n + r))) :
    HasPosSol n := by
  rcases hw_dvd with ⟨w', rfl⟩
  have hw'_pos : 1 ≤ w' := by rcases w' with _ | w' <;> omega
  rcases hdvd with ⟨q, hq_eq⟩
  refine hasPosSol_of_coprime_and_sixteen_rD_dvd_add_mul
    hn2 hr (Nat.mul_pos hw'_pos hD) hcop ⟨q, ?_⟩
  calc (w * w' + r) * (4 * (w' * D) + w * w' * (w * w' + r)) =
      w' * ((w * w' + r) * (4 * D + w * (w * w' + r))) := by ring
    _ = w' * (16 * r * D * q) := by rw [hq_eq]
    _ = 16 * r * (w' * D) * q := by ring

/-- Complete Congruence-Free Subtraction-Free Unbranched
`w ∣ p ∧ ¬ (p ∣ r) ∧ 16 * r * D ∣ (p + r) * (4 * D + w * (p + r))`
Equivalence for any odd prime `p`! -/
theorem hasPosSol_iff_dvd_p_and_not_dvd_and_sixteen_rD_dvd_prime
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p % 2 = 1) :
    HasPosSol p ↔ ∃ w r D : ℕ, 1 ≤ w ∧ 1 ≤ r ∧ 1 ≤ D ∧
      w ∣ p ∧ ¬ (p ∣ r) ∧ 16 * r * D ∣ (p + r) * (4 * D + w * (p + r)) := by
  have hp_pos : 1 ≤ p := hp.pos
  rw [hasPosSol_iff_not_dvd_and_sixteen_rD_dvd_add_mul_prime hp hp2]
  constructor
  · rintro ⟨r, D, hr, hD, hnr, hdvd⟩
    exact ⟨p, r, D, hp_pos, hr, hD, dvd_refl p, hnr, hdvd⟩
  · rintro ⟨w, r, D, hw, hr, hD, hw_dvd, hnr, hdvd⟩
    have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hnr).symm
    rw [← hasPosSol_iff_not_dvd_and_sixteen_rD_dvd_add_mul_prime hp hp2]
    exact hasPosSol_of_dvd_n_and_coprime_and_sixteen_rD_dvd
      hp2 hw hr hD hw_dvd hcop hdvd

end Erdos242
