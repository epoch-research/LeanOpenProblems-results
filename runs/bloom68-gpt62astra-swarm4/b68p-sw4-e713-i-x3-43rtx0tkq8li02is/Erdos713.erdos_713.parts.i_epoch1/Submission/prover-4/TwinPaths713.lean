import Submission.Twin713

/-!
# A local lower bound on the twin second moment

`twin_square_lower` counts ordered pairs of neighbors of one vertex `x`. The
square counts the diagonal as well; the two local exceptional masses only count
pairs with distinct endpoints. No symmetry or global bounds on `T` are needed.
-/

namespace Erdos713.Compress

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → Finset V)

/-- Count `(y,b,c)` by `y ∈ T x` or by `(b,c) ∈ N(x)²`, including `b = c`. -/
private theorem twinSquare_eq_sum_inter (x : V) :
    twinSquare G T x = ∑ b ∈ G.neighborFinset x, ∑ c ∈ G.neighborFinset x,
      ((G.neighborFinset b ∩ G.neighborFinset c ∩ T x).card : ℝ) := by
  let N := G.neighborFinset x
  let f (p : V × V) (y : V) : ℝ :=
    if p.1 ∈ G.neighborFinset y ∧ p.2 ∈ G.neighborFinset y then 1 else 0
  have hrow (y : V) : (satCodeg G x y : ℝ) ^ 2 = ∑ p ∈ N ×ˢ N, f p y := by
    simp only [f, Finset.sum_boole, Finset.filter_product, Finset.filter_mem_eq_inter,
      Finset.card_product, Nat.cast_mul, satCodeg, pow_two, N]
  have hcol (p : V × V) : (T x).filter (fun y =>
      p.1 ∈ G.neighborFinset y ∧ p.2 ∈ G.neighborFinset y) =
        G.neighborFinset p.1 ∩ G.neighborFinset p.2 ∩ T x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      G.adj_comm y p.1, G.adj_comm y p.2]
    exact and_comm
  calc
    _ = ∑ y ∈ T x, ∑ p ∈ N ×ˢ N, f p y := Finset.sum_congr rfl fun y _ => hrow y
    _ = ∑ p ∈ N ×ˢ N, ∑ y ∈ T x, f p y := Finset.sum_comm
    _ = _ := by simp only [f, Finset.sum_boole, hcol, Finset.sum_product, N]

/-- Charge one pair for each diagonal, low-codegree or leaking occurrence.
If both exceptional events occur, subtracting the pair twice is a lower bound. -/
private theorem twinSquare_ge_local (x : V) {a t : ℝ} (hta : t ≤ a) :
    ((G.degree x : ℝ) ^ 2 - G.degree x -
      satLocalMass G (fun b c => (satCodeg G b c : ℝ) < a) x - twinLeak G T t x) * (a - t) ≤
      twinSquare G T x := by
  let N := G.neighborFinset x
  let low (b c : V) : ℝ := if b ≠ c ∧ (satCodeg G b c : ℝ) < a then 1 else 0
  let leak (b c : V) : ℝ := if b ≠ c ∧ t < (twinOff G T x b c : ℝ) then 1 else 0
  let inside (b c : V) : ℝ := (G.neighborFinset b ∩ G.neighborFinset c ∩ T x).card
  have hpair (b c : V) :
      (1 - (if b = c then 1 else 0) - low b c - leak b c) * (a - t) ≤ inside b c := by
    have hn : 0 ≤ inside b c := Nat.cast_nonneg _
    have hsplit : inside b c + (twinOff G T x b c : ℝ) = satCodeg G b c := by
      dsimp only [inside, twinOff, satCodeg]
      exact_mod_cast Finset.card_inter_add_card_sdiff (G.neighborFinset b ∩ G.neighborFinset c) (T x)
    rcases eq_or_ne b c with rfl | hbc
    · simpa [low, leak] using hn
    · by_cases hl : (satCodeg G b c : ℝ) < a <;> by_cases he : t < (twinOff G T x b c : ℝ) <;>
        simp [hbc, low, leak, hl, he] <;> linarith only [hta, hn, hsplit, hl, he]
  have hdiag : (∑ b ∈ N, ∑ c ∈ N, if b = c then (1 : ℝ) else 0) = G.degree x := by
    calc
      _ = ∑ _b ∈ N, (1 : ℝ) := Finset.sum_congr rfl fun b hb => by simp [hb]
      _ = _ := by simp [N]
  calc
    _ = ∑ b ∈ N, ∑ c ∈ N,
        (1 - (if b = c then 1 else 0) - low b c - leak b c) * (a - t) := by
      simp only [← Finset.sum_mul, Finset.sum_sub_distrib, hdiag]
      simp [N, satLocalMass, twinLeak, low, leak, pow_two]
    _ ≤ ∑ b ∈ N, ∑ c ∈ N, inside b c :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hpair b c
    _ = _ := (twinSquare_eq_sum_inter G T x).symm

/-- A vertex of near-target degree with few low-codegree or leaking two-paths
has nearly `s * (G.degree x)²` twin second moment. Both exceptions are measured
at `x`; no hypotheses on other vertices or on the size of the host are required. -/
theorem twin_square_lower (x : V) {s d u : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) (hu_small : u ≤ 1 / 1000)
    (habsorb : 1 ≤ u ^ 2 * d) (hdeg : |(G.degree x : ℝ) - d| ≤ u * d)
    (hlow : satLocalMass G (fun b c => (satCodeg G b c : ℝ) < (1 - u ^ 2) * s) x ≤ u ^ 2 * d ^ 2)
    (hleak : twinLeak G T (u ^ 2 * s) x ≤ u ^ 2 * d ^ 2) :
    (1 - 20 * u ^ 2) * s * (G.degree x : ℝ) ^ 2 ≤ twinSquare G T x := by
  let D : ℝ := G.degree x
  have hD : 0 ≤ D := Nat.cast_nonneg _
  change |D - d| ≤ u * d at hdeg
  have hd₂ : d ≤ 2 * D := by
    linarith only [(abs_le.mp hdeg).1,
      mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith only [hu_small]) hd.le]
  -- The diagonal costs at most `2 u² D²`; each exceptional mass costs `4 u² D²`.
  have hdiag : D ≤ 2 * u ^ 2 * D ^ 2 := calc
    D ≤ D * (u ^ 2 * (2 * D)) := le_mul_of_one_le_right hD
      (habsorb.trans (mul_le_mul_of_nonneg_left hd₂ (sq_nonneg u)))
    _ = _ := by ring
  have herr : u ^ 2 * d ^ 2 ≤ 4 * u ^ 2 * D ^ 2 := calc
    _ ≤ u ^ 2 * (2 * D) ^ 2 := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hd.le (by positivity)).mpr hd₂) (sq_nonneg u)
    _ = _ := by ring
  have hgood : (1 - 10 * u ^ 2) * D ^ 2 ≤ D ^ 2 - D -
      satLocalMass G (fun b c => (satCodeg G b c : ℝ) < (1 - u ^ 2) * s) x -
      twinLeak G T (u ^ 2 * s) x := by
    linarith only [hdiag, hlow.trans herr, hleak.trans herr]
  have hcut : u ^ 2 * s ≤ (1 - u ^ 2) * s := by
    apply mul_le_mul_of_nonneg_right _ hs.le
    linarith only [(sq_le_sq₀ hu.le (by norm_num : (0 : ℝ) ≤ 1 / 1000)).mpr hu_small]
  have hcoeff : 1 - 20 * u ^ 2 ≤ (1 - 10 * u ^ 2) * (1 - 2 * u ^ 2) := by
    nlinarith only [sq_nonneg u, sq_nonneg (u ^ 2)]
  calc
    (1 - 20 * u ^ 2) * s * D ^ 2 ≤ ((1 - 10 * u ^ 2) * (1 - 2 * u ^ 2)) * s * D ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hs.le) (sq_nonneg D)
    _ = ((1 - 10 * u ^ 2) * D ^ 2) * ((1 - u ^ 2) * s - u ^ 2 * s) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hgood (sub_nonneg.mpr hcut)).trans
      (twinSquare_ge_local G T x hcut)

end Erdos713.Compress
