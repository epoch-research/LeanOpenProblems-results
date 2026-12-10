import Submission.LCCoarse
import Submission.LCProbCoarse
import Submission.LCCross
import Submission.LCInverse
import Submission.LCBlock
import Submission.LCShellResidue
import Submission.LCProbRecolor

/-! # A weak coarse baseline gives one uninterrupted shell chart

A separated ordinary-clock stride forces balance on the whole time interval.
If instead the multiplied step is small, a crossing in any coordinate gives a
rectangle of `L * n` slots, where `n = k / (16 * L)`.  The residue classes of
that rectangle are *exactly* injective length-`L` words, with no discarded
remainder.  Both counts work without any divisibility assumption on `k`.
-/

namespace LogCut

open Finset

/-- Each color occurs in at least a quarter of each injective length-`L` word
from a pair of affine clocks.  Offsets and slopes of the clocks are independent. -/
def CoarseRobust {D : ℕ} (m L : ℕ) (e : State D → Bool) : Prop :=
  ∀ x y z v : Fin D → ℝ,
    let w := fun i : Fin L => state m (fun j => x j + (i.val : ℝ)*y j)
      (fun j => z j + (i.val : ℝ)*v j)
    Function.Injective w → ∀ c : Bool, L ≤ 4 * (bitSites (fun i => e (w i)) c).card

private noncomputable def comboState {D : ℕ} (m : ℕ) (x y z v : Fin D → ℝ) (q : ℕ) : State D :=
  state m (fun j => x j + (q : ℝ)*y j) (fun j => z j + (q : ℝ)*v j)

private theorem combo_reindex (x y : ℝ) (b i s : ℕ) :
    x + ((b+i*s : ℕ) : ℝ)*y = (x+(b : ℝ)*y) + (i : ℝ)*((s : ℝ)*y) := by
  push_cast; ring

/-- Passing to a subprogression changes the offsets and slopes, not the
observable.  In particular `radbin` is still applied *after* reindexing. -/
private theorem combo_subap {D L m : ℕ} {e : State D → Bool} (he : CoarseRobust m L e)
    (x y z v : Fin D → ℝ) (b s : ℕ)
    (hinj : Function.Injective (fun i : Fin L => comboState m x y z v (b+i.val*s))) :
    ∀ c : Bool, L ≤ 4 * (univ.filter (fun i : Fin L => e (comboState m x y z v (b+i.val*s)) = c)).card := by
  simp only [comboState, combo_reindex] at hinj ⊢
  exact he (fun j => x j+(b : ℝ)*y j) (fun j => (s : ℝ)*y j)
    (fun j => z j+(b : ℝ)*v j) (fun j => (s : ℝ)*v j) hinj

/-- General clock version: the second offset `z` is arbitrary; only its slope
is constrained to be `M*y`.  The threshold is independent of the offsets,
slopes, coloring, and dimension. -/
theorem weak_tstate_chart_of_bounds {D L m M k : ℕ}
    (hL : 0 < L) (hm : 32*L ≤ m) (hM : ∀ h : ℕ, 0 < h → h < L → h ∣ M)
    (hk : max (16*L) (M*L) ≤ k) {e : State D → Bool} (he : CoarseRobust m L e)
    (x y z : Fin D → ℝ)
    (hweak : ∃ c : Bool, 128 * (bitSites (fun t : Fin k => e (state m
      (fun j => x j + (t.val : ℝ)*y j) (fun j => z j + (t.val : ℝ)*((M : ℝ)*y j)))) c).card < k) :
    ShellChart (fun t : Fin k => fun j => z j + (t.val : ℝ)*((M : ℝ)*y j)) := by
  let v (j : Fin D) : ℝ := (M : ℝ)*y j
  let f (q : ℕ) : Bool := e (comboState m x y z v q)
  obtain ⟨c,hc⟩ := hweak
  change 128 * (univ.filter (fun t : Fin k => f t.val = c)).card < k at hc
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  rcases short_return_inverse_of_bounds D L m M k hL (by omega) hM (by omega) hk₂ y with
    small | ⟨s,hs,hsk,hpair⟩
  · -- In the small-step case every coordinate stays in one chart, or its
    -- radial buckets already force balance on one entire rectangle.
    let n := k / (16*L)
    have hden : 0 < 16*L := by omega
    have hn : 1 ≤ n := Nat.div_pos hk₁ hden
    have hlo : 16*(L*n) ≤ k := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le k _
    have hhi : k ≤ 32*(L*n) := calc
      k ≤ 16*L*(n+1) := (Nat.lt_mul_div_succ k hden).le
      _ ≤ 16*L*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    have hkm : k ≤ m*n := hhi.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n hm)
    apply (shellChart_iff_coord _).2
    intro j
    rcases scalar_crossing_dichotomy_of_bounds m L k n hL hn (by omega) (by omega) hkm
        (z j) (v j) (small j) with hchart | ⟨lo,_,hfit,hrect⟩
    · exact hchart
    exfalso
    have hspan : (L-1)*n+n = L*n := by rw [← Nat.succ_mul, show (L-1).succ = L by omega]
    have hcount := block_balance_mod f (L := L) (u := n) hfit hL (fun b hb hend => by
      apply combo_subap he x y z v b n
      intro i i' H
      apply hrect (b-lo) (by omega)
      simpa only [comboState, state, show lo+(b-lo) = b by omega] using congrArg (fun S : State D => S.2.2 j) H) c
    rw [Nat.mod_self, Nat.add_zero] at hcount
    omega
  · -- A well-separated ordinary-clock stride works at *every* offset.
    exfalso
    have hfit : 0 + k ≤ k := by simp
    have hcount := block_balance f (L := L) (u := s) hfit hL hs (fun b _ _ => by
      apply combo_subap he x y z v b s
      intro i i' H
      apply hpair (fun j => x j + (b : ℝ)*y j) (fun j => z j + (b : ℝ)*v j)
      have hshift (a d : ℝ) (q : ℕ) : a + ((b+q : ℕ) : ℝ)*d = (a+(b : ℝ)*d)+(q : ℝ)*d := by
        push_cast; ring
      simpa only [comboState, state, hshift, v] using congrArg (fun S : State D => (S.1,S.2.1)) H) c
    rw [Nat.mul_assoc] at hsk
    omega

/-- The genuine, factorial-multiplied path.  The strict weakness test is
`128 * count < k` (not a truncated quotient). -/
theorem weak_tstate_chart {D L k : ℕ} (hL : 0 < L)
    (hk : max (16*L) (L.factorial*L) ≤ k) {e : State D → Bool} (he : CoarseRobust (1024*L^3) L e)
    (x y : Fin D → ℝ)
    (hweak : ∃ c : Bool, 128 * (bitSites (fun t : Fin k => e (state (1024*L^3)
      (fun j => x j+(t.val : ℝ)*y j) (fun j => (L.factorial : ℝ)*(x j+(t.val : ℝ)*y j)))) c).card < k) :
    ShellChart (fun t : Fin k => fun j => (L.factorial : ℝ)*(x j+(t.val : ℝ)*y j)) := by
  have hpow : L ≤ L^3 := le_self_pow₀ hL (by decide)
  have hmul (t : Fin k) (j : Fin D) : (L.factorial : ℝ)*(x j+(t.val : ℝ)*y j) =
      (L.factorial : ℝ)*x j+(t.val : ℝ)*((L.factorial : ℝ)*y j) := by ring
  simp only [hmul] at hweak ⊢
  exact weak_tstate_chart_of_bounds hL (by omega) (fun _ h₀ hlt => Nat.dvd_factorial h₀ hlt.le)
    hk he x y (fun j => (L.factorial : ℝ)*x j) hweak

/-- Direct application to the global arithmetic clock. No positivity of a
modulus or progression step is needed for this chart implication. -/
theorem weak_tstate_chart_clock {D L k : ℕ} (hL : 0 < L)
    (hk : max (16*L) (L.factorial*L) ≤ k) {e : State D → Bool} (he : CoarseRobust (1024*L^3) L e)
    (P : Fin D → ℕ) (a d : ℕ)
    (hweak : ∃ c : Bool, 128 * (bitSites (fun t : Fin k => e (state (1024*L^3)
      (shellClock 1 P (a+t.val*d)) (shellClock L.factorial P (a+t.val*d)))) c).card < k) :
    ShellChart (fun t : Fin k => shellClock L.factorial P (a+t.val*d)) := by
  have h₁ (t : Fin k) : shellClock 1 P (a+t.val*d) =
      fun j => shellClock 1 P a j + (t.val : ℝ)*shellClock 1 P d j :=
    funext (shellClock_AP 1 P a d t)
  have h₂ (t : Fin k) : shellClock L.factorial P (a+t.val*d) =
      fun j => (L.factorial : ℝ)*(shellClock 1 P a j + (t.val : ℝ)*shellClock 1 P d j) := by
    funext j
    simp only [shellClock, Nat.cast_mul, Nat.cast_add, one_mul]; ring
  simp only [h₁, h₂] at hweak
  simp only [h₂]
  exact weak_tstate_chart hL hk he (shellClock 1 P a) (shellClock 1 P d) hweak

/-- Fix the table *before* `k,x,y`.  The one numerical budget is exactly the
`65*D` coarse dictionary budget; it is independent of `k`. -/
theorem exists_tstate_weak_chart (D L : ℕ) (hL : 0 < L)
    (hbudget : (((128*(1024*L^3+1)*(L+1))^(65*D) : ℕ) : ℚ) * 2 * (99/100 : ℚ)^L < 1) :
    ∃ e : State D → Bool, CoarseRobust (1024*L^3) L e ∧
      ∀ k : ℕ, max (16*L) (L.factorial*L) ≤ k → ∀ x y : Fin D → ℝ,
        (∃ c : Bool, 128 * (bitSites (fun t : Fin k => e (state (1024*L^3)
          (fun j => x j+(t.val : ℝ)*y j) (fun j => (L.factorial : ℝ)*(x j+(t.val : ℝ)*y j)))) c).card < k) →
        ShellChart (fun t : Fin k => fun j => (L.factorial : ℝ)*(x j+(t.val : ℝ)*y j)) := by
  classical
  obtain ⟨F,hF,hmem⟩ := stateDictionary (1024*L^3) L D (by positivity) hL
  have hsmall : (F.card : ℚ)*2*(99/100 : ℚ)^L < 1 := by
    apply lt_of_le_of_lt _ hbudget
    gcongr
  obtain ⟨e,he⟩ := exists_coarse_balance F hsmall
  have hr : CoarseRobust (1024*L^3) L e := by
    intro x y z v
    dsimp only
    intro hinj c
    exact he _ (hmem x y z v) hinj c
  exact ⟨e,hr,fun _ hk => weak_tstate_chart hL hk hr⟩

end LogCut
