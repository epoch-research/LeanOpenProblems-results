import Submission.MooreFrame
import Mathlib.Data.Nat.Dist

/-!
# A relative-error interface to graph-to-frame extraction

Use any positive inverse tolerance `q`. All comparisons, including the square-scale
comparison, are natural-number inequalities; no choice of a real square root or
conversions between cardinal counts and reals are needed.
-/

namespace Erdos713.Moore

open Erdos713.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Alphabet error, missed vertex fraction, and missing square fraction are each
at most `1/q`. Nonemptiness is included for using the finite alphabet directly. -/
structure DenseAt (F : Frame G) (k q : ℕ) : Prop where
  occupied : F.S.Nonempty
  order : q * Nat.dist F.K k ≤ k
  vertices : q * (Fintype.card V - F.S.card) ≤ Fintype.card V
  holes : q * (F.K^2 - F.T.card) ≤ F.K^2

private theorem scale_cutoff {n q E : ℕ} (hn : 0 < n) (hE : 100000*q*E ≤ n^2) :
    100*q*cutoff n E ≤ n := by
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc
    100*q*cutoff n E*n = (100*q)*(cutoff n E*n) := by ring
    _ ≤ (100*q)*(1000*E) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ ≤ n*n := by nlinarith only [hE]

/-- An arbitrary tolerance for the post-trimming graph. With `n=card V`,
`100 q |k²−n| ≤ n` is a symmetric square-scale error, `100 q a ≤ k` is the
degree-window error, and `J,R ≤ n²/(100000 q)` are ordered pair/path budgets.
There is no forbidden-graph hypothesis. -/
theorem extract_frame_relative (k a q : ℕ) (hq : 0 < q) (hn : 0 < Fintype.card V)
    (hk : 1000*q ≤ k) (ha : 100*q*a ≤ k)
    (hscale : 100*q*Nat.dist (k^2) (Fintype.card V) ≤ Fintype.card V)
    (hd : ∀ u, G.degree u ≤ 2*k)
    (hb : 1000 * (degreeBad G k a).card ≤ Fintype.card V)
    (hJ : 100000*q*missTotal G ≤ Fintype.card V ^ 2)
    (hR : 100000*q*repeatMass G ≤ Fintype.card V ^ 2) :
    ∃ F : Frame G, ExactAxes G F ∧ DenseAt G F k q := by
  let n := Fintype.card V
  let e := Nat.dist (k^2) n
  let m := cutoff n (missTotal G)
  let t := cutoff n (repeatMass G)
  let loss := 4 + 8*k + 3*m + 3*t
  change 100*q*e ≤ n at hscale
  have mulq (x : ℕ) : x ≤ q*x := by simpa using Nat.mul_le_mul_right x hq
  have hE : 100*e ≤ n := by nlinarith only [mulq e, hscale]
  have hkn : k^2 ≤ n+e := Nat.dist_tri_right' ..
  have hnk : n ≤ k^2+e := Nat.dist_tri_right ..
  have hk2 : k^2 ≤ 2*n := by omega
  have hn2 : n ≤ 2*k^2 := by omega
  have ha' : 2*a ≤ k := by nlinarith only [mulq a, ha]
  have hr : 1000*repeatMass G ≤ n*k^2 := by
    change 100000*q*repeatMass G ≤ n^2 at hR
    nlinarith only [mulq (repeatMass G), hR, Nat.mul_le_mul_left n hn2]
  obtain ⟨F, hex, hs⟩ := extract_frame G k a hn (by omega) ha' hd hb hr
  change Sizes G F (k-a-4) (k+a) loss at hs
  have hqm : 100*q*m ≤ n := scale_cutoff hn hJ
  have hqt : 100*q*t ≤ n := scale_cutoff hn hR
  have hloss : 10*q*loss ≤ n := by
    have hqk : q ≤ q*k := by simpa using Nat.mul_le_mul_left q (by omega : 1 ≤ k)
    dsimp only [loss]
    nlinarith only [hqm, hqt, hqk, Nat.mul_le_mul_right k hk, hk2]
  have hKA : Nat.dist F.K k ≤ a+4 := by
    have := hs.K_bounds
    unfold Nat.dist; omega
  have hK : q*Nat.dist F.K k ≤ k := by
    nlinarith only [Nat.mul_le_mul_left q hKA, ha, hk]
  have hC := hs.coverage
  change n ≤ F.S.card + loss at hC
  have herr : n - F.S.card ≤ loss := by omega
  have hcov : q*(n-F.S.card) ≤ n := by
    nlinarith only [Nat.mul_le_mul_left q herr, hloss]
  have hpos : F.S.Nonempty := Finset.card_pos.mp (by
    have hsmall : loss < n := by nlinarith only [hn, hloss, mulq loss]
    omega)
  have hhi : (k+a)^2 - n ≤ e + 2*k*a + a^2 := by
    have : (k+a)^2 ≤ n + (e + 2*k*a + a^2) := by nlinarith only [hkn]
    omega
  have hsq : 10*q*((k+a)^2 - n) ≤ n := by
    have hqa : q*a^2 ≤ q*(k*a) := Nat.mul_le_mul_left q
      (by simpa [sq] using Nat.mul_le_mul_right a (by omega : a ≤ k))
    nlinarith only [Nat.mul_le_mul_left (10*q) hhi, hscale, Nat.mul_le_mul_right k ha, hqa, hk2]
  have hh := hs.holes_le
  change F.K^2 - F.T.card ≤ ((k+a)^2 - n) + loss at hh
  have hhole : 10*(q*(F.K^2-F.T.card)) ≤ 2*n := by
    nlinarith only [Nat.mul_le_mul_left (10*q) hh, hsq, hloss]
  have hS := card_T_le_sq G F
  rw [F.card_T] at hS
  exact ⟨F, hex, ⟨hpos, hK, hcov, by
    have : 10*loss ≤ n := by nlinarith only [hloss, mulq loss]
    omega⟩⟩

end Erdos713.Moore
