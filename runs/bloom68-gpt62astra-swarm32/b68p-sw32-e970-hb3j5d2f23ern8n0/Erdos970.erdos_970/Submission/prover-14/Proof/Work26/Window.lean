import FormalConjecturesUtil

/-! # A signed cofactor window for the rational probe -/

namespace Erdos970.RationalProbe

/-- Below an endpoint at least half the span `N - v`, take a cofactor interval of
width `N / 8` ending at `E.toNat / m`. -/
private lemma window_at_endpoint {N v m : ℕ} (E : ℤ) (hN : 32 ≤ N) (hv : 32 * v ≤ N)
    (hE : (N : ℤ) - v ≤ 2 * E) (hm : m = 1 ∨ m = 2) :
    ∃ l h : ℕ, l ≤ h ∧ N ≤ 16 * (h - l) ∧ N ≤ 16 * l ∧ h ≤ E.toNat ∧
      ∀ t ∈ Finset.Ioc l h, E - ((N : ℤ) - v) ≤ (m : ℤ) * t ∧ (m : ℤ) * t ≤ E := by
  let h := E.toNat / m
  refine ⟨h - N / 8, h, Nat.sub_le .., ?_, ?_, Nat.div_le_self .., ?_⟩
  · dsimp only [h]; rcases hm with rfl | rfl <;> omega
  · dsimp only [h]; rcases hm with rfl | rfl <;> omega
  · intro t ht
    obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp ht
    dsimp only [h] at hlt hle
    rcases hm with rfl | rfl <;> norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul] <;> omega

/-- For either unsigned multiplier `m = 1, 2`, choose its sign and an `Ioc` window
whose width and distance from zero are both at least `v * X / 16` (before rounding).
The signed probe `b * t` stays between the translated endpoints on the whole window. -/
theorem exists_signed_window (X v m : ℕ) (u : ℤ) (hX : 32 ≤ X) (hv : 1 ≤ v)
    (hm₁ : 1 ≤ m) (hm₂ : m ≤ 2) :
    ∃ (b : ℤ) (l h : ℕ), (b = (m : ℤ) ∨ b = -(m : ℤ)) ∧ l ≤ h ∧
      v * X ≤ 16 * (h - l) ∧ v * X ≤ 16 * l ∧ h ≤ v * X + u.natAbs ∧
      ∀ t ∈ Finset.Ioc l h, (v : ℤ) - u ≤ b * t ∧ b * t ≤ (v : ℤ) * X - u := by
  let N := v * X
  have hscale : 32 * v ≤ N := by simpa [N, Nat.mul_comm] using Nat.mul_le_mul_left v hX
  let E : ℤ := max ((N : ℤ) - u) (u - v)
  have hE : (N : ℤ) - v ≤ 2 * E := by
    have h₁ : (N : ℤ) - u ≤ E := le_max_left ..
    have h₂ : u - (v : ℤ) ≤ E := le_max_right ..
    linarith only [h₁, h₂]
  have hcap : E ≤ (N : ℤ) + u.natAbs := by
    have hu : u ≤ (u.natAbs : ℤ) := Int.le_natAbs
    have hnu : -u ≤ (u.natAbs : ℤ) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -u))
    exact max_le (by omega) (by omega)
  obtain ⟨l, h, hlh, hwidth, hdist, hle, hwindow⟩ :=
    window_at_endpoint E (by omega : 32 ≤ N) hscale hE (by omega : m = 1 ∨ m = 2)
  have hhi : h ≤ N + u.natAbs := by omega
  rw [show (v : ℤ) * X = (N : ℤ) from (Nat.cast_mul v X).symm]
  by_cases hs : u - (v : ℤ) ≤ (N : ℤ) - u
  · have he : E = (N : ℤ) - u := max_eq_left hs
    refine ⟨m, l, h, Or.inl rfl, hlh, hwidth, hdist, hhi, ?_⟩
    intro t ht
    obtain ⟨hlo, hup⟩ := hwindow t ht
    rw [he] at hlo hup
    exact ⟨by linarith only [hlo], hup⟩
  · have he : E = u - (v : ℤ) := max_eq_right (le_of_not_ge hs)
    refine ⟨-(m : ℤ), l, h, Or.inr rfl, hlh, hwidth, hdist, hhi, ?_⟩
    intro t ht
    obtain ⟨hlo, hup⟩ := hwindow t ht
    rw [he] at hlo hup
    rw [neg_mul]
    constructor <;> linarith only [hlo, hup]


end Erdos970.RationalProbe
