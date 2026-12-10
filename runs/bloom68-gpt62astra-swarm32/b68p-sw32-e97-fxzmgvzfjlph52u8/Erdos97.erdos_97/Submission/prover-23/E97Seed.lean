import Submission.E97Interface

/-! # A self-polar four-incidence seed -/

namespace E97D

private abbrev I := Fin 35
private def Xpart : I → ℤ := ![14, 22, 26, 28, 38, 42, 44, 50, 52, 56, 70, 74, 76, 82, 84, 88, 98, 100, 104, 112, 134, 138, 140, 146, 148, 152, 162, 164, 168, 176, 194, 196, 200, 208, 224]
private def Hpart : I → ℤ := ![7252, 5460, 4564, 4116, 2260, 1428, 1012, -140, -540, -1316, -2604, -3308, -3660, -4620, -4956, -5604, -6860, -7164, -7748, -8820, -6188, -6636, -6860, -7436, -7644, -8036, -8652, -8828, -9156, -9716, -9548, -9660, -9860, -10164, -10388]
private def Ws : I → Fin 4 → I := ![
  ![19, 29, 33, 34],
  ![18, 28, 32, 34],
  ![17, 27, 31, 34],
  ![16, 26, 30, 34],
  ![15, 25, 32, 33],
  ![14, 24, 31, 33],
  ![13, 23, 30, 33],
  ![12, 22, 31, 32],
  ![11, 21, 30, 32],
  ![10, 20, 30, 31],
  ![9, 25, 28, 29],
  ![8, 24, 27, 29],
  ![7, 23, 26, 29],
  ![6, 22, 27, 28],
  ![5, 21, 26, 28],
  ![4, 20, 26, 27],
  ![3, 22, 24, 25],
  ![2, 21, 23, 25],
  ![1, 20, 23, 24],
  ![0, 20, 21, 22],
  ![9, 15, 18, 19],
  ![8, 14, 17, 19],
  ![7, 13, 16, 19],
  ![6, 12, 17, 18],
  ![5, 11, 16, 18],
  ![4, 10, 16, 17],
  ![3, 12, 14, 15],
  ![2, 11, 13, 15],
  ![1, 10, 13, 14],
  ![0, 10, 11, 12],
  ![3, 6, 8, 9],
  ![2, 5, 7, 9],
  ![1, 4, 7, 8],
  ![0, 4, 5, 6],
  ![0, 1, 2, 3]]

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem injXP : ∀ i j : I, Xpart i = Xpart j → i = j := by decide
private theorem injWs : ∀ i : I, ∀ a b : Fin 4, Ws i a = Ws i b → a = b := by decide
private theorem neWs : ∀ i : I, ∀ a : Fin 4, i ≠ Ws i a := by decide
private theorem eqWs : ∀ i : I, ∀ a : Fin 4,
    Hpart (Ws i a) + Hpart i = - Xpart (Ws i a) * Xpart i := by decide

/-- Model from the disjointness graph on triples of seven indices. -/
theorem explicitSelfpolarSeed : ∃ (X H : Fin 35 → ℝ) (w : Fin 35 → Fin 4 → Fin 35),
    Function.Injective X ∧ (∀ i, Function.Injective (w i)) ∧ (∀ i a, i ≠ w i a) ∧
    ∀ i a, H (w i a) + H i = - X (w i a) * X i := by
  refine ⟨fun i => (Xpart i : ℝ), fun i => (Hpart i : ℝ), Ws, ?_, ?_, neWs, ?_⟩
  · intro i j hij
    apply injXP i j
    change ((Xpart i : ℝ) = (Xpart j : ℝ)) at hij
    exact_mod_cast hij
  · exact fun i a b h => injWs i a b h
  · intro i a
    change (Hpart (Ws i a) : ℝ) + (Hpart i : ℝ) = - (Xpart (Ws i a) : ℝ) * (Xpart i : ℝ)
    exact_mod_cast eqWs i a

theorem seed_exists : ∃ n : ℕ, 0 < n ∧ Nonempty (Seed n) := by
  obtain ⟨X, H, w, hx, hw, hn, hp⟩ := explicitSelfpolarSeed
  exact ⟨35, by decide, ⟨⟨X, H, w, hx, hw, fun i s => (hn i s).symm,
    fun i s => by simpa only [neg_mul] using hp i s⟩⟩⟩

end E97D
