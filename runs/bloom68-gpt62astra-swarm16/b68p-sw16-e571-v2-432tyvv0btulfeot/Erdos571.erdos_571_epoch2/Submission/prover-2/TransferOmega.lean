import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Nat.Log

/-!
# Transferring geometric lower bounds for extremal numbers

`isBigO_extremalNumber` transfers eventual edge lower bounds along the sample sizes
`2 * (p^j)^b` to a lower bound of order `n^(2-a/b)` for all sufficiently large `n`.
It assumes that the forbidden graph has no isolated vertices; `isBigO_extremalNumber_of_connected`
is the connected version. `isBigO_extremalNumber_of_graphs` takes finite graph witnesses directly.

Embedding a host graph into a larger vertex type adds only isolated vertices. If every vertex
of the forbidden graph has a neighbor, this preserves freeness, so its extremal number is
monotone in the number of vertices.
-/

namespace Erdos571.TransferOmega

universe u

open Asymptotics Filter SimpleGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Padding by isolated vertices preserves `H`-freeness when `H` has no isolated vertices. -/
theorem free_map_of_noIsolated {V U : Type*} {G : SimpleGraph V}
    (hH : ∀ w, ¬ H.IsIsolated w) (e : V ↪ U) (hG : H.Free G) : H.Free (G.map e) := by
  rintro ⟨f⟩
  -- Each vertex of the copy is an endpoint of a mapped edge, hence belongs to `range e`.
  have hr (w : W) : ∃ v, e v = f w := by
    obtain ⟨w', hw⟩ := exists_adj_iff_not_isIsolated.mpr (hH w)
    obtain ⟨v, _, _, hv, _⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hw)
    exact ⟨v, hv⟩
  choose g hg using hr
  apply hG
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro x y hxy
    apply (map_adj_apply (f := e)).mp
    rw [hg, hg]
    exact f.toHom.map_adj hxy
  · intro x y hxy
    exact f.injective ((hg x).symm.trans ((congrArg e hxy).trans (hg y)))

/-- The extremal number is monotone in the vertex count for a forbidden graph without isolates. -/
theorem monotone_extremalNumber (hH : ∀ w, ¬ H.IsIsolated w) :
    Monotone (fun n : ℕ ↦ extremalNumber n H) := by
  classical
  intro m n hmn
  change extremalNumber m H ≤ extremalNumber n H
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG
  let e := Fin.castLEEmb hmn
  calc
    G.edgeFinset.card = (G.map e).edgeFinset.card := by convert! (card_edgeFinset_map e G).symm
    _ ≤ extremalNumber (Fintype.card (Fin n)) H :=
      card_edgeFinset_le_extremalNumber (free_map_of_noIsolated hH e hG)
    _ = extremalNumber n H := by rw [Fintype.card_fin]

/-- Vertex-count monotonicity also holds for a connected forbidden graph, including a singleton. -/
theorem monotone_extremalNumber_of_connected (hH : H.Connected) :
    Monotone (fun n : ℕ ↦ extremalNumber n H) := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · -- With at most one forbidden vertex, the empty host has no edges, and any nonempty
    -- host contains a constant copy of `H`.
    intro m n _
    change extremalNumber m H ≤ extremalNumber n H
    rw [← Fintype.card_fin m, extremalNumber_le_iff]
    intro G _ hG
    cases m with
    | zero => exact (card_edgeFinset_le_card_choose_two (G := G)).trans (by simp)
    | succ m =>
      apply False.elim
      apply hG
      exact ⟨⟨⟨fun _ ↦ 0, fun {x y} hxy ↦ (hxy.ne (Subsingleton.elim x y)).elim⟩,
        fun x y _ ↦ Subsingleton.elim x y⟩⟩
  · exact monotone_extremalNumber hH.preconnected.not_isIsolated

/-- Bracket a large integer by consecutive elements of the geometric progression `c * B^j`.
The left index stays in the tail starting at `j₀`. -/
private theorem exists_geometric_bracket {B c j₀ n : ℕ} (hB : 1 < B) (hc : 0 < c)
    (hn : c * B ^ j₀ ≤ n) : ∃ j ≥ j₀, c * B ^ j ≤ n ∧ n < c * B ^ (j + 1) := by
  have h₀ : B ^ j₀ ≤ n / c := (Nat.le_div_iff_mul_le hc).mpr (by simpa only [mul_comm] using hn)
  have hpos : n / c ≠ 0 := ((pow_pos (zero_lt_one.trans hB) j₀).trans_le h₀).ne'
  refine ⟨Nat.log B (n / c), Nat.le_log_of_pow_le hB h₀, ?_, ?_⟩
  · rw [mul_comm, ← Nat.le_div_iff_mul_le hc]
    exact Nat.pow_log_le_self B hpos
  · rw [mul_comm c, ← Nat.div_lt_iff_lt_mul hc]
    exact Nat.lt_pow_succ_log_self hB _

/-- Transfer a power lower bound at sizes `2 * (p^j)^b` to all sufficiently large sizes
for any monotone natural-valued function. The constant is `(2 * p^b)^(2 - a/b)` over `ℝ`.
It suffices that `a ≤ 2*b`, to avoid truncated subtraction and make the real exponent nonnegative. -/
theorem isBigO_of_geometric_lower {f : ℕ → ℕ} (hf : Monotone f) {p a b : ℕ}
    (hp : 1 < p) (hb : 0 < b) (hdeg : a ≤ 2 * b)
    (h : ∀ᶠ j : ℕ in atTop, (p ^ j) ^ (2 * b - a) ≤ f (2 * (p ^ j) ^ b)) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop] (fun n ↦ (f n : ℝ)) := by
  let B := p ^ b
  let s : ℝ := 2 - (a : ℝ) / b
  have hB : 1 < B := one_lt_pow₀ hp hb.ne'
  have hbr : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hs : 0 ≤ s := sub_nonneg.mpr <| (div_le_iff₀ hbr).mpr (by exact_mod_cast hdeg)
  have he : (b : ℝ) * s = ((2 * b - a : ℕ) : ℝ) := by
    simp only [s, Nat.cast_sub hdeg, Nat.cast_mul, Nat.cast_ofNat, mul_sub,
      mul_div_cancel₀ _ hbr.ne', mul_comm (b : ℝ) 2]
  have hpow (q : ℕ) : ((q ^ b : ℕ) : ℝ) ^ s = ((q ^ (2 * b - a) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg q), he, Real.rpow_natCast,
      Nat.cast_pow]
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp h
  refine isBigO_iff.mpr ⟨((2 * B : ℕ) : ℝ) ^ s, eventually_atTop.mpr ⟨2 * B ^ j₀, ?_⟩⟩
  intro n hn
  obtain ⟨j, hj, hlo, hhi⟩ := exists_geometric_bracket hB (by decide : 0 < 2) hn
  have hq : B ^ j = (p ^ j) ^ b := pow_right_comm p b j
  have hsmall : (p ^ j) ^ (2 * b - a) ≤ f n := (hj₀ j hj).trans (hf (hq ▸ hlo))
  have hlarge : n ≤ (2 * B) * B ^ j := by
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hhi.le
  change ‖(n : ℝ) ^ s‖ ≤ _ * ‖(f n : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ s ≤ (((2 * B : ℕ) : ℝ) * ((B ^ j : ℕ) : ℝ)) ^ s :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlarge) hs
    _ = ((2 * B : ℕ) : ℝ) ^ s * (((p ^ j) ^ (2 * b - a) : ℕ) : ℝ) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hq, hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The geometric lower bound on `extremalNumber` implies the all-`n` asymptotic lower bound.
No finiteness instance on the forbidden graph is required. -/
theorem isBigO_extremalNumber {p a b : ℕ} (hp : 1 < p) (hb : 0 < b) (hab : a ≤ b)
    (hH : ∀ w, ¬ H.IsIsolated w)
    (h : ∀ᶠ j : ℕ in atTop, (p ^ j) ^ (2 * b - a) ≤ extremalNumber (2 * (p ^ j) ^ b) H) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
      (fun n ↦ (extremalNumber n H : ℝ)) :=
  isBigO_of_geometric_lower (monotone_extremalNumber hH) hp hb (by omega) h

/-- The same transfer with connectedness in place of the no-isolates hypothesis. -/
theorem isBigO_extremalNumber_of_connected {p a b : ℕ} (hp : 1 < p) (hb : 0 < b) (hab : a ≤ b)
    (hH : H.Connected)
    (h : ∀ᶠ j : ℕ in atTop, (p ^ j) ^ (2 * b - a) ≤ extremalNumber (2 * (p ^ j) ^ b) H) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
      (fun n ↦ (extremalNumber n H : ℝ)) :=
  isBigO_of_geometric_lower (monotone_extremalNumber_of_connected hH) hp hb (by omega) h

/-- The graph-existence form, allowing the finite host vertex type to vary with `j`. -/
theorem isBigO_extremalNumber_of_graphs {p a b : ℕ} (hp : 1 < p) (hb : 0 < b) (hab : a ≤ b)
    (hH : ∀ w, ¬ H.IsIsolated w)
    (h : ∀ᶠ j : ℕ in atTop,
      ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * (p ^ j) ^ b ∧ H.Free G ∧ (p ^ j) ^ (2 * b - a) ≤ G.edgeFinset.card) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
      (fun n ↦ (extremalNumber n H : ℝ)) := by
  apply isBigO_extremalNumber hp hb hab hH
  filter_upwards [h] with j hj
  obtain ⟨V, _, G, _, hV, hf, he⟩ := hj
  rw [← hV]
  exact he.trans (card_edgeFinset_le_extremalNumber hf)

end Erdos571.TransferOmega
