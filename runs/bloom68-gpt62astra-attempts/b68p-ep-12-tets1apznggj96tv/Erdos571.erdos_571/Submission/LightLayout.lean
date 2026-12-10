import Submission.Interfaces
import Submission.LightLayoutShape
import Submission.LightLayoutEmbedding

/-!
# A light path family forces a capped layout

The packed endpoint graph has at most `2D` vertices, but at least
`D^(k+3)/(M N)` edges for a fixed packing loss `M`. Comparing with the upper
bound for the original shape on that graph gives the regular forcing exponent
`1/(k+2-x)`. All constants are chosen before the host graph.
-/

namespace E571

open LightLayoutAux

/-- The numerical comparison, including the lower cutoff needed to invoke `Clean`. -/
private theorem degree_threshold (k M D₀ : ℕ) {x C : ℝ} (hx : x < 1) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ N D : ℕ, 0 < N →
      A * (N : ℝ)^(1 / ((k : ℝ)+2-x)) < D → D₀ ≤ D ∧ 0 < D ∧
        (M : ℝ)*N*(C * (2*(D : ℝ))^(1+x)) < (D : ℝ)^(k+3) := by
  let s : ℝ := (k : ℝ)+2-x
  let y := 1/s
  have hs : 0 < s := by dsimp [s]; have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hy : 0 ≤ y := (one_div_pos.mpr hs).le
  let Z := (M : ℝ)*C*(2 : ℝ)^(1+x)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let A := (D₀ : ℝ)+1+Z^y
  have hA₀ : (D₀ : ℝ) < A := by dsimp [A]; linarith [Real.rpow_nonneg hZ y]
  have hA : 0 < A := (Nat.cast_nonneg _).trans_lt hA₀
  refine ⟨A, hA, ?_⟩
  intro N D hN h
  have hN₀ : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd₀ : (D₀ : ℝ) < D := hA₀.trans_le (le_mul_of_one_le_right hA.le (Real.one_le_rpow hN₁ hy)) |>.trans h
  have hd : 0 < (D : ℝ) := (Nat.cast_nonneg _).trans_lt hd₀
  refine ⟨by exact_mod_cast hd₀.le, by exact_mod_cast hd, ?_⟩
  have hsmall : (Z*N)^y < D := by
    rw [Real.mul_rpow hZ hN₀]
    have ha : Z^y ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) D₀]
    exact (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hN₀ _)).trans_lt h
  have hbig := Real.rpow_lt_rpow (Real.rpow_nonneg (mul_nonneg hZ hN₀) y) hsmall hs
  rw [← Real.rpow_mul (mul_nonneg hZ hN₀), show y*s = 1 from one_div_mul_cancel hs.ne', Real.rpow_one] at hbig
  calc
    _ = Z*N * (D : ℝ)^(1+x) := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]; dsimp [Z]; ring
    _ < (D : ℝ)^s * (D : ℝ)^(1+x) := mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hd _)
    _ = (D : ℝ)^(k+3) := by
      rw [← Real.rpow_add hd, ← Real.rpow_natCast _ (k+3)]
      congr 1
      push_cast; dsimp [s]; ring

/-- A uniform supply of clean `(k+3)`-paths in layout-free almost regular graphs
upgrades a color-respecting upper bound for `H` to regular forcing of its layout. -/
theorem regular_forces_of_clean (H : Shape) (k : ℕ) (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hupper : H.Upper x) (hclean : ∀ K, Clean H k K) :
    RegularForces H k (1 / ((k : ℝ)+2-x)) := by
  classical
  obtain ⟨C, hC, hup⟩ := hupper
  intro K
  obtain ⟨U, L, D₀, clean⟩ := hclean K
  let M := packingLoss k U L
  obtain ⟨A, hA, hlarge⟩ := degree_threshold k M D₀ hx₁ hC
  refine ⟨A, hA, ?_⟩
  intro W inst ne G dec D hmax hreg hD
  let N := Fintype.card W
  obtain ⟨hd₀, hd, hgap⟩ := hlarge N D Fintype.card_pos hD
  by_contra hno
  obtain ⟨S, hS, hmass, hshort⟩ := clean W G D hd₀ hmax hreg hno
  obtain ⟨T, F, hcount⟩ := large_packed hS hmass hshort
  have hne : T.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hcount
    exact (Nat.pow_pos hd).not_ge hcount
  obtain ⟨P, hV, hE, ⟨l⟩⟩ := packed_shape F hne hmax
  have hcount' : (D : ℝ)^(k+3) ≤ (M : ℝ)*N*T.card := by exact_mod_cast hcount
  have ht : C * (2*(D : ℝ))^(1+x) < T.card := lt_of_mul_lt_mul_left (hgap.trans_le hcount') (by positivity)
  have hgraph : C * (Fintype.card P.V : ℝ)^(1+x) < P.graph.edgeFinset.card := calc
    _ ≤ C * (2*(D : ℝ))^(1+x) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hV) (by linarith)) hC.le
    _ < (T.card : ℝ) := ht
    _ ≤ P.graph.edgeFinset.card := by exact_mod_cast hE.le.trans (edge_lower P)
  obtain ⟨f, ha, flip, hc⟩ := hup P.V P.graph P.col (proper_colors P) hgraph
  exact hno (pull_layout H P l f ha flip hc)

end E571
