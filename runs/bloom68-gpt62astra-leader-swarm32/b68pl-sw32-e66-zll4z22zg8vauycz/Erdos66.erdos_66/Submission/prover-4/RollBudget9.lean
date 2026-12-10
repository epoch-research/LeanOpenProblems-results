import Submission.RollGrid9

/-! Diagonalization of all large-dimension, large-layer, large-prefix estimates
in this order. The result tolerates one round of lookahead or lookbehind and
six windows of loss in the prefix index. -/

namespace Erdos66.Roll
open Filter

/-- The uniform numerical promise of the constructed rolling clock. -/
def IndexAfter9 (G : Grid9) (P : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ᶠ t in atTop, ∀ d, G.width t - 1 ≤ d → d ≤ G.width t + 1 →
    ∀ j, G.round t - 1 ≤ j → j ≤ G.round t + 1 →
    ∀ x : ℝ, ((t - G.radius (G.round t) : ℕ) : ℝ) * Real.log 2 ≤ x → P d j x

/-- The same promise in terms of the actual mixed-radix prefixes. -/
def PrefixAfter9 (G : Grid9) (M : Model) (P : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ᶠ t in atTop, ∀ d, G.width t - 1 ≤ d → d ≤ G.width t + 1 →
    ∀ j, G.round t - 1 ≤ j → j ≤ G.round t + 1 →
    ∀ x : ℝ, Real.log (M.U (t - G.radius (G.round t))) ≤ x → P d j x

theorem auxCost9 (P : ℕ → ℕ → ℝ → Prop)
    (hP : ∀ᶠ d in atTop, ∀ᶠ j in atTop, ∀ᶠ x in atTop, P d j x) :
    ∃ W : Width9, (∀ᶠ j in atTop, 64 + 8 * W.d j ≤ j) ∧
    ∃ C : ℕ → ℕ, ∀ C' : ℕ → ℕ, (∀ j, C j ≤ C' j) → IndexAfter9 ⟨W,C'⟩ P := by
  classical
  obtain ⟨b,hb⟩ := eventually_atTop.mp hP
  let Q : ℕ → ℕ → Prop := fun d j => 64+8*d ≤ j ∧
    (b ≤ d → ∀ r : ℕ, j-1 ≤ r → ∀ᶠ x in atTop, P d r x)
  have hQ (d : ℕ) : ∀ᶠ j in atTop, Q d j := by
    by_cases h : b ≤ d
    · obtain ⟨m,hm⟩ := eventually_atTop.mp (hb d h)
      filter_upwards [eventually_ge_atTop (max (m+1) (64+8*d))] with j hj
      exact ⟨by omega, fun _ r hr => hm r (by omega)⟩
    · filter_upwards [eventually_ge_atTop (64+8*d)] with j hj
      exact ⟨hj,fun hh => (h hh).elim⟩
  obtain ⟨W,hW⟩ := Width9.exists_for Q hQ 1
  have hW' : ∀ᶠ j in atTop, ∀ d ≤ W.d j + 1, Q d j := by
    filter_upwards [hW] with j hj
    exact hj _ le_rfl
  have hden (j : ℕ) : Tendsto (fun u : ℕ => ((u - (6*W.d j+10) : ℕ) : ℝ) * Real.log 2)
      atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat _)).atTop_mul_const
      (Real.log_pos (by norm_num))
  have hrow (j : ℕ) : ∃ n : ℕ, ∀ t ≥ n, ∀ d : Fin (W.d j+2), ∀ r : Fin (j+2),
      (∀ᶠ x in atTop, P d r x) → ∀ x : ℝ, ((t-(6*W.d j+10) : ℕ) : ℝ) * Real.log 2 ≤ x →
        P d r x := by
    apply eventually_atTop.mp
    refine eventually_all.mpr (fun d => eventually_all.mpr (fun r => ?_))
    by_cases h : ∀ᶠ x in atTop, P d r x
    · obtain ⟨a,ha⟩ := eventually_atTop.mp h
      filter_upwards [(hden j).eventually_ge_atTop a] with t ht
      exact fun _ x hx => ha x (ht.trans hx)
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  choose C hC using hrow
  refine ⟨W, hW'.mono (fun j hj => (hj (W.d j) (Nat.le_succ _)).1), C, ?_⟩
  intro C' hCC
  let G : Grid9 := ⟨W,C'⟩
  change IndexAfter9 G P
  filter_upwards [G.tendsto_round.eventually hW', G.tendsto_round.eventually_ge_atTop 1,
      G.tendsto_width.eventually_ge_atTop (b+1)] with t hj hjpos hwidth
  intro d hd1 hd2 r hr1 hr2 x hx
  have hdt : d < W.d (G.round t) + 2 := by
    change d ≤ W.d (G.round t) + 1 at hd2; omega
  have hrt : r < G.round t + 2 := by omega
  have hgood : ∀ᶠ z in atTop, P d r z := (hj d hd2).2 (by omega) r hr1
  exact hC (G.round t) t ((hCC _).trans (G.cost_le_round t hjpos)) ⟨d,hdt⟩ ⟨r,hrt⟩ hgood x hx

/-- The existential clock estimates are independent of the particular realized local
primes, because every factor multiplies the total prefix by at least two. -/
theorem IndexAfter9.to_prefix {G : Grid9} {P : ℕ → ℕ → ℝ → Prop} (h : IndexAfter9 G P)
    (M : Model) (h2 : ∀ t, 2^t ≤ M.U t) : PrefixAfter9 G M P := by
  filter_upwards [h] with t ht
  intro d hd hd' j hj hj' x hx
  apply ht d hd hd' j hj hj' x
  refine le_trans ?_ hx
  let i := t - G.radius (G.round t)
  have hh : Real.log ((2:ℝ)^i) ≤ Real.log (M.U i) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h2 i)
  simpa only [Real.log_pow] using hh

end Erdos66.Roll
