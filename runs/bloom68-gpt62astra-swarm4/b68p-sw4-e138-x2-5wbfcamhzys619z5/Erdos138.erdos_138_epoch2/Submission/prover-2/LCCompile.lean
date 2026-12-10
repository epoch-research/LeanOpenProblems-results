import Submission.LCCoarseCombo
import Submission.LCState2
import Submission.LCParams

/-! # Two-color avoidance on every fixed exponential scale

For the interval `[1,B^k]`, use the deterministic vector of nested rational
clocks, a coarse bit on the two clock vectors and their dyadic cut detectors,
and a sparse common bit table on radius tags. Every genuinely weak coarse word
lies in a single Euclidean chart and so is covered by the small zipped
dictionary. All (including non-weak) progressions have tag multiplicity ≤ 2.
-/

namespace LogCut
open Filter Finset

/-- Actual positive starts and positive steps in `[1,N]`. -/
private def intervalPaths (N k : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun u => u.1 + (k-1)*u.2 ≤ N)

private theorem intervalPaths_card (N k : ℕ) : (intervalPaths N k).card ≤ N^2 := by
  apply card_filter_le .. |>.trans
  simp [card_product, Nat.card_Icc, pow_two]

private theorem mem_intervalPaths {N k a d : ℕ} (hk : 2 ≤ k) :
    (a,d) ∈ intervalPaths N k ↔ 0 < a ∧ 0 < d ∧ a+(k-1)*d ≤ N := by
  simp only [intervalPaths, mem_filter, mem_product, mem_Icc]
  have h : d ≤ (k-1)*d := Nat.le_mul_of_pos_left d (by omega)
  omega

/-- Every fixed natural exponential scale eventually has a coloring in which
all ordinary length-`k` arithmetic progressions see both colors. -/
theorem eventually_avoid (B : ℕ) (hB : 2 ≤ B) :
    ∀ᶠ k : ℕ in atTop, ∃ f : ℕ → Bool,
      ∀ a d, 0 < a → 0 < d → a+(k-1)*d ≤ B^k →
        ∀ c : Bool, ∃ t : Fin k, f (a+t.val*d) = c := by
  classical
  obtain ⟨p,hp0,hp1,D,_,hbudget⟩ := exists_sparse_params B hB
  obtain ⟨L,hL,hcoarse⟩ := exists_coarse_length D
  have hL' : 0 < L := by omega
  let M := L.factorial
  let m := 1024*L^3
  have hM : 0 < M := Nat.factorial_pos _
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨e,he,_⟩ := exists_tstate_weak_chart D L hL' hcoarse
  obtain ⟨H,J,hdict⟩ := tstate_tagDictionary D m hm e
  filter_upwards [hbudget J H, eventually_ge_atTop (max (16*L) (M*L)),
    eventually_ge_atTop (max M 2)] with k hbudget hk hk'
  obtain ⟨P,hP,hperiod,hsmall⟩ := hbudget
  let N := B^k
  let R := 2*P
  let Q := shellNestedModuli P D
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk'
  have hMN : M*N < P^D :=
    (Nat.mul_le_mul_right N ((le_max_left _ _).trans hk')).trans_lt hperiod
  have hPR : P ≤ R := by dsimp [R]; omega
  obtain ⟨W,hW,hwords⟩ := hdict k R (by omega) (by dsimp only [R]; omega)
  let baseBit (n : ℕ) := e (state m (shellClock 1 Q n) (shellClock M Q n))
  let tagAt (n : ℕ) := shellRealTag k R (shellClock M Q n)
  let base (u : ℕ × ℕ) (t : Fin k) := baseBit (u.1+t.val*u.2)
  let tag (u : ℕ × ℕ) (t : Fin k) := tagAt (u.1+t.val*u.2)
  have hread (i : ℕ × ℕ) (hi : i ∈ intervalPaths N k) (q : (Fin D → ℤ) × ℤ) :
      (univ.filter (fun j => tag i j = q)).card ≤ 2 := by
    rcases i with ⟨a,d⟩
    obtain ⟨_,hd,had⟩ := (mem_intervalPaths hk2).mp hi
    apply shellNestedTag_read hP hPR hM hd hMN _ q
    intro t
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : t.val ≤ k-1)) a).trans had
  have hweak (i : ℕ × ℕ) (_hi : i ∈ intervalPaths N k)
      (hw : ∃ c : Bool, 128*(bitSites (base i) c).card < k) :
      (fun j => (base i j,tag i j)) ∈ W := by
    rcases i with ⟨a,d⟩
    have hc := weak_tstate_chart_clock hL' hk he Q a d hw
    have aff (S : ℕ) (t : Fin k) : shellClock S Q (a+t.val*d) =
        fun j => shellClock S Q a j + (t.val : ℝ)*shellClock S Q d j :=
      funext (shellClock_AP S Q a d t)
    change (fun t : Fin k => (e (tstate m (shellClock 1 Q (a+t.val*d)) (shellClock M Q (a+t.val*d))),
      shellRealTag k R (shellClock M Q (a+t.val*d)))) ∈ W
    simp only [aff] at hc ⊢
    exact hwords _ _ _ _ hc
  have hsmall' : ((intervalPaths N k).card : ℚ)*2^k*p^(k/512) +
      (W.card : ℚ)*(1-p)^(k/4) < 1 := by
    apply lt_of_le_of_lt _ hsmall
    have hpaths := intervalPaths_card N k
    have hcap : ((intervalPaths N k).card : ℚ) ≤ ((B^k)^2 : ℕ) := by exact_mod_cast hpaths
    have hzip : (W.card : ℚ) ≤ (H*(k+1)^J*(2*P)^6 : ℕ) := by exact_mod_cast hW
    gcongr
  obtain ⟨mask,_,hboth⟩ := exists_logcut_recolor (intervalPaths N k) base tag W hp0.le hp1.le hread hweak hsmall'
  refine ⟨fun n => baseBit n ^^ mask (tagAt n), ?_⟩
  intro a d ha hd hend c
  exact hboth (a,d) ((mem_intervalPaths hk2).2 ⟨ha,hd,hend⟩) c

end LogCut
