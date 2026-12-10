import Submission.Proof.SeedAmplifyHits

/-! Quantifier and scale bookkeeping shared by the marked and rational
amplifiers. If n ≤ m^(r+1), use k = floor(n/m). The entire small-scale
branch costs at most K*m, even if m grossly overestimates the true root. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

abbrev Scheme := ℝ → Table → ℕ → Finset ℂ → Prop

def Budget (Q : Scheme) (d : ℝ) (T : Table) (l : ℕ) (s : ℝ) :=
  ∃ S ⊆ T.pins, (S.card : ℝ) ≤ s ∧ Q d T l S

/-- A reusable single-scale *lemma interface*. Both applications prove this
interface, including selection/costs; it is not a client hypothesis. -/
def TwoScale (Q : Scheme) := ∀ d > (0:ℝ), ∃ e > (0:ℝ), ∃ B > (0:ℝ), ∃ A ≥ (0:ℝ),
  ∃ V ≥ (0:ℝ), ∃ K : ℕ, ∀ (T : Table) (k l : ℕ) (s : ℝ), 0 < k → K ≤ k → k ≤ T.pins.card/2 →
    0 ≤ s → Dense T d → (∀ U : Table, vol U ≤ B*k → Dense U e → Budget Q e U l s) →
      Budget Q d T (l+2) (A*s+V*(vol T/k))

theorem iterate_scale (Q : Scheme) (buy : ∀ d T l, Q d T l T.pins) (step : TwoScale Q) (r : ℕ) :
    ∀ d > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (T : Table) (m : ℕ), 0 < m → T.pins.card ≤ m^(r+1) →
      Dense T d → Budget Q d T (2*r) (C*m) := by
  induction r with
  | zero =>
    intro d _; refine ⟨1,by norm_num,fun T m _ hm _ => ⟨T.pins,Subset.rfl,?_,buy ..⟩⟩
    simpa using (Nat.cast_le (α := ℝ)).mpr hm
  | succ r ih =>
    intro d hd; obtain ⟨e,he,B,hB,A,_hA,V,hV,K,next⟩ := step d hd
    obtain ⟨C,hC,rec⟩ := ih e he
    let M := max 1 ⌈B⌉₊
    have Mpos : 0 < M := Nat.zero_lt_one.trans_le (le_max_left ..)
    have BM : B ≤ (M:ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right ..))
    let K' := max 2 K
    let C' : ℝ := max K' (A*(C*M)+2*V)
    have lK : (K':ℝ) ≤ C' := le_max_left ..
    have lC : A*(C*M)+2*V ≤ C' := le_max_right ..
    refine ⟨C',(Nat.cast_nonneg _).trans lK,?_⟩
    intro T m hm hN D
    let k := T.pins.card/m
    by_cases small : k < K'
    · have z : T.pins.card ≤ K'*m := ((Nat.div_lt_iff_lt_mul hm).mp small).le
      exact ⟨T.pins,Subset.rfl,(show vol T ≤ K'*(m:ℝ) by exact_mod_cast z).trans
        (mul_le_mul_of_nonneg_right lK (Nat.cast_nonneg _)),buy ..⟩
    have two : 2 ≤ k := (le_max_left ..).trans (le_of_not_gt small)
    have hk : 0 < k := by omega
    have m2 : 2 ≤ m := by
      by_contra! nh; have eq : m = 1 := by omega
      subst m; simp at hN; simp [k] at two; omega
    have half : k ≤ T.pins.card/2 := Nat.div_le_div_left m2 (by decide)
    have kp : k ≤ m^(r+1) := Nat.div_le_of_le_mul (by simpa only [pow_succ' _ (r+1)] using hN)
    have rat : vol T / k ≤ 2*m := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr
      have lt := Nat.lt_mul_div_succ T.pins.card hm
      change T.pins.card < m*(k+1) at lt
      have z : T.pins.card ≤ (2*m)*k := by nlinarith only [lt.le,Nat.mul_le_mul_left m (show k+1 ≤ 2*k by omega)]
      exact_mod_cast z
    have child (U : Table) (hw : vol U ≤ B*k) (de : Dense U e) : Budget Q e U (2*r) (C*((M*m : ℕ):ℝ)) := by
      have cb : U.pins.card ≤ M*k := by exact_mod_cast hw.trans (mul_le_mul_of_nonneg_right BM (Nat.cast_nonneg _))
      have sz : U.pins.card ≤ (M*m)^(r+1) := by
        rw [mul_pow]; exact cb.trans (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero r) M) kp)
      exact rec U _ (Nat.mul_pos Mpos hm) sz de
    obtain ⟨S,hS,cs,prog⟩ := next T k (2*r) _ hk ((le_max_right ..).trans (le_of_not_gt small)) half
      (mul_nonneg hC (Nat.cast_nonneg _)) D child
    refine ⟨S,hS,?_,by simpa only [Nat.mul_succ] using prog⟩
    push_cast at cs
    linarith only [cs,mul_le_mul_of_nonneg_left rat hV,mul_le_mul_of_nonneg_right lC (Nat.cast_nonneg m)]

end
end SeedAmplify
