import Submission.Upper.RichTree

/-! Uniform integral constants for the finite rich-tree theorem. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Erdos571.Upper
open Finset Function SimpleGraph CompleteTree

private theorem quotient_twice (n a : ℕ) (ha : 0 < a) (hn : 2 * a ≤ n) :
    n ≤ 2 * a * (n / a) := by
  have hrem := Nat.mod_lt n ha
  have he := Nat.mod_add_div n a
  have hq : 2 ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  nlinarith

/-- Uniform bounded-avoidance extraction with a natural reciprocal density.
The input rows already avoid the forbidden set; this convention is preserved
under iteration. All constants precede the host graph and the row sets. -/
theorem uniform_rich_tree (K A b p a z : ℕ)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hb : 1 ≤ b) (he : 1 ≤ p + a) :
    ∃ Q d₀ N₀ C : ℕ, 0 < C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ) (X Y Z : Finset V) (R : V → V → Prop) [DecidableRel R],
        d₀ ≤ d → N₀ ≤ X.card → Z.card ≤ z →
        (∀ v, G.degree v ≤ K * d) →
        (∀ x ∈ X, x ∉ Z) →
        Y.card ≤ (K * d) ^ (p + a) →
        (∀ x ∈ X, d ^ (p + a) ≤ A * (Y.filter (R x)).card) →
        (∀ x ∈ X, ∀ y ∈ Y, R x y →
          Q ≤ FPath.countBetween G (p + a + 1) x y) →
        ∃ (f : (CompleteTree.graph b (a + 1)).Copy G) (X' : Finset V),
          X' ⊆ X ∧ (∀ s, f s ∉ Z) ∧
          (∀ x ∈ X', ∀ s, x ≠ f s) ∧
          (∀ x ∈ X', ∀ w, R x (f (leaf b (a + 1) w))) ∧
          (∀ w, f (leaf b (a + 1) w) ∈ Y) ∧
          X.card ≤ C * X'.card := by
  classical
  let E := 8 * A * K ^ (p + a)
  let D := 4 * E * (a + 1) * b + 1
  let B := size b (a + 1)
  let C₀ := size D (a + 1) ^ B
  let C := 8 * E * C₀
  let M := z + size D (a + 1)
  let U := (z * (p + a + 1) + (a + 1) * M) * K ^ (p + a)
  let Q := 8 * A * (U + 1)
  have hE : 0 < E := by dsimp [E]; positivity
  have hD : 0 < D := by dsimp [D]; omega
  have hC₀ : 0 < C₀ := pow_pos (size_pos _ _) _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Q, 2 * A + 1, C * B + 2 * E + 1, C, hC, ?_⟩
  intro V _ _ G _ d X Y Z R _ hd hN hZ hΔ hXZ hY hrow hpaths
  let n := d ^ (p + a)
  let r := n / A
  let t := n / (8 * A)
  let q := X.card / E
  have hdpos : 0 < d := by omega
  have hn : 2 * A ≤ n := by
    have hp := Nat.pow_le_pow_right hdpos he
    have hp' : d ≤ n := by simpa only [pow_one] using hp
    exact (show 2 * A ≤ d from by omega).trans hp'
  have hNpos : 0 < X.card := by omega
  have hnpos : 0 < n := by dsimp [n]; positivity
  have hApos : 0 < A := by omega
  have hAr : n ≤ 2 * A * r := quotient_twice n A hApos hn
  have hEq : X.card ≤ 2 * E * q := quotient_twice X.card E hE (by omega)
  have hq : 0 < q := by nlinarith
  have ht : 8 * A * t ≤ n := by
    simpa [t, Nat.mul_comm] using Nat.div_mul_le_self n (8 * A)
  have hqN : E * q ≤ X.card := by
    simpa [q, Nat.mul_comm] using Nat.div_mul_le_self X.card E
  have ht' : n < 8 * A * (t + 1) := by
    have hr := Nat.mod_lt n (show 0 < 8 * A by positivity)
    have hh := Nat.mod_add_div n (8 * A)
    dsimp [t]
    nlinarith
  have hY' : Y.card ≤ K ^ (p + a) * n := by
    simpa only [mul_pow] using hY
  have hrow' : ∀ x ∈ X, r ≤ (Y.filter (R x)).card := by
    intro x hx
    exact (Nat.div_le_div_right (hrow x hx)).trans (by simp [hApos.ne'])
  have hgap : X.card * t + Y.card * q < X.card * r := by
    have h₁ := Nat.mul_le_mul_left X.card ht
    have h₂ := Nat.mul_le_mul_right q hY'
    have h₃ := Nat.mul_le_mul_left n hqN
    have h₄ := Nat.mul_le_mul_left X.card hAr
    have h₂' : 8 * A * (Y.card * q) ≤ n * X.card := by
      dsimp [E] at h₃
      nlinarith
    nlinarith
  have hbudget : Z.card + size D (a + 1) ≤ M := by dsimp [M]; omega
  have hpathgap : Z.card * (p + a + 1) * (K * d) ^ (p + a) +
      (K * d) ^ p * ((a + 1) * M * (K * d) ^ a) < Q * (t + 1) := by
    have h₁ : Z.card * (p + a + 1) * (K * d) ^ (p + a) +
        (K * d) ^ p * ((a + 1) * M * (K * d) ^ a) ≤ U * n := by
      calc
        _ = (Z.card * (p + a + 1) + (a + 1) * M) * (K * d) ^ (p + a) := by
          rw [pow_add]; ring
        _ ≤ (z * (p + a + 1) + (a + 1) * M) * (K * d) ^ (p + a) := by gcongr
        _ = U * n := by dsimp [U, n]; rw [mul_pow]; ring
    have h₂ := Nat.mul_le_mul_left U (Nat.le_of_lt ht')
    dsimp [Q]
    nlinarith
  let F := leafThreshold b D (a + 1)
  let L := D ^ (a + 1)
  have hL : 0 < L := pow_pos hD _
  have hsparse : 2 * (2 * E) * F ≤ L := by
    have hh : 4 * E * (a + 1) * (b - 1) ≤ D := by
      exact (Nat.mul_le_mul_left _ (Nat.sub_le b 1)).trans (by dsimp [D]; omega)
    have hh' := Nat.mul_le_mul_right (D ^ a) hh
    dsimp [F, L, leafThreshold]
    simp only [pow_succ]
    nlinarith only [hh']
  have hleaf : X.card * F < q * L := by
    have h₁ := Nat.mul_le_mul_right F hEq
    have h₂ := Nat.mul_le_mul_left q hsparse
    have h₃ : 0 < q * L := Nat.mul_pos hq hL
    nlinarith
  obtain ⟨f, X', hsub, havoid, hdisj, hrel, hterm, hmass⟩ :=
    rich_tree G X Y Z R b D a p (K * d) M r q t Q hb hΔ hXZ hrow'
      hgap hpaths hpathgap hbudget hleaf
  refine ⟨f, X', hsub, havoid, hdisj, hrel, hterm, ?_⟩
  have hlarge : 4 * (2 * E) * C₀ * B ≤ X.card := by
    have : C * B ≤ X.card := by omega
    convert this using 1
    dsimp [C]
    ring
  have hf := common_row_fraction X.card q L F C₀ B X'.card (2 * E)
    hL hEq hsparse hlarge hmass
  convert hf using 1
  dsimp [C]
  ring

end Erdos571.Upper
