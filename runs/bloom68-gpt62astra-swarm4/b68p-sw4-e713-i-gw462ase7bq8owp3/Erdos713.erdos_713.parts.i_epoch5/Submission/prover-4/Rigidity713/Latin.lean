import Submission.Rigidity713.Defs
import Submission.Rigidity713.LatinAssociative

/-! # Finite near-Latin to rounding-data extraction

`nearLatin_round_at` exposes the absolute error budget: order `n`, hole count
`H` and scale `t` suffice when `H ≤ t²` and `40 n H ≤ t³`. Its specialization
`nearLatin_round` chooses `t = n / 10000` and uses the explicit exponent `18`.
-/

open Finset Fintype
open scoped Classical
namespace Rigidity713

variable {V : Type*} [Fintype V]

namespace Latin

theorem Stats.round_at {g : V → Equiv.Perm V} {m : V → ℕ} {H t : ℕ}
    (s : Stats g m H) (ht : 0 < t) (hn : 2*t < card V) (hm : H ≤ t^2)
    (ha : 40 * card V * H ≤ t^3) : ∃ S, RoundData g S (4*t) := by
  let B := univ.filter (fun x => t < m x)
  let C := univ.filter (fun x => t^2 < assocRow g x)
  let S := univ \ (B ∪ C)
  have hB : B.card ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ ht
    exact (threshold_bound m t).trans (s.total.le.trans (by simpa only [pow_two] using hm))
  have hC : C.card ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ht 2)
    exact (threshold_bound (assocRow g) (t^2)).trans (s.assoc.trans (by simpa only [pow_succ t 2] using ha))
  have few : (univ \ S).card ≤ 2*t := by
    calc
      _ = (B ∪ C).card := by simp [S]
      _ ≤ B.card + C.card := card_union_le _ _
      _ ≤ _ := by omega
  have memS (x : V) : x ∈ S ↔ m x ≤ t ∧ assocRow g x ≤ t^2 := by
    simp [S, B, C, not_or]
  have nonemptyS : S.Nonempty := by
    apply Finset.card_pos.mp
    have eqn := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at eqn
    omega
  have hf : (univ \ S).card ≤ 4*t := by omega
  refine ⟨S, hf, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have := s.sep hxy
    have := ((memS x).mp hx).1
    have := ((memS y).mp hy).1
    omega
  · intro x hx
    have hx' := ((memS x).mp hx).2
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t by omega)
    exact (threshold_bound (fun y => ham (g x * g y) (g (g x y))) (4*t)).trans
      (hx'.trans (by nlinarith))
  · obtain ⟨y, hy⟩ := nonemptyS
    refine ⟨y, hy, (card_le_card ?_).trans hf⟩
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun hxs => ?_⟩
    have hbad := (mem_filter.mp hx).2
    have := ((memS y).mp hy).1
    have := ((memS x).mp hxs).1
    have := s.square x y
    omega

end Latin

variable {f : V → Equiv.Perm V} {present : V → V → Prop}

/-- Extraction at a specified scale; the error is exactly `4*t` in absolute counts. -/
theorem nearLatin_round_at (h : NearLatin f present) {t : ℕ} (ht : 0 < t)
    (hn : 2*t < card V) (hm : holes present ≤ t^2)
    (ha : 40 * card V * holes present ≤ t^3) :
    ∃ (g : V → Equiv.Perm V) (S : Finset V), RoundData g S (4*t) := by
  have : Nonempty V := card_pos_iff.mp (by omega)
  obtain ⟨g, m, s⟩ := Latin.exists_stats h
  obtain ⟨S, hS⟩ := s.round_at ht hn hm ha
  exact ⟨g, S, hS⟩

/-- A near-Latin square of sufficiently large order with at most `10⁻¹⁸` of
its cells missing yields rounding data with fewer than `n / 1000` errors. -/
theorem nearLatin_round (h : NearLatin f present)
    (hh : holes present ≤ (card V)^2 / 10^18) (hn : 10^18 ≤ card V) :
    ∃ (g : V → Equiv.Perm V) (S : Finset V) (e : ℕ), RoundData g S e ∧ 1000*e < card V := by
  let n := card V
  let t := n / 10000
  change 10^18 ≤ n at hn
  have ht : 0 < t := by dsimp [t]; omega
  have hnt : n ≤ 20000*t := by dsimp [t]; omega
  have hsmall : 1000 * (4*t) < n := by dsimp [t]; omega
  have hH : holes present * 10^18 ≤ n^2 := (Nat.le_div_iff_mul_le (by decide)).mp hh
  have hsq := Nat.mul_le_mul hnt hnt
  have hm : holes present ≤ t^2 := by nlinarith
  have ha : 40 * n * holes present ≤ t^3 := by
    have := Nat.mul_le_mul hsq hnt
    have := Nat.mul_le_mul_left n hH
    nlinarith
  obtain ⟨g, S, hS⟩ := nearLatin_round_at h ht (by change 2*t < n; omega) hm ha
  exact ⟨g, S, 4*t, hS, hsmall⟩

end Rigidity713
