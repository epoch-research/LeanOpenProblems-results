import Submission.LFFiniteModel
import Submission.LFActualWords
import Submission.LFStageBounds
import Submission.LFPrimes
import Submission.LFRadixModel
import Submission.LFFiberSplit
import Submission.LFProbeProfiles

/-! Putting the parameter and finite-model certificates together. -/
namespace Erdos138.LF

open Finset Filter

set_option maxHeartbeats 4000000 in
/-- For every fixed exponential rate, late sixteenth-power lengths admit the
required interval coloring. -/
theorem stage_synthesis (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ c : ℕ → Bool, ∀ a d : ℕ, 0 < d →
      (∀ t : Fin (n^16), a+t.val*d < 2^(A*n^16)) →
        ∀ y : Bool, ∃ t : Fin (n^16), c (a+t.val*d) = y := by
  classical
  let σ : ℝ := 1/80
  obtain ⟨δF,δG,hF,hF',hG,hG',budgets⟩ := exists_stage_budgets A (σ:=σ) (by norm_num [σ])
  filter_upwards [budgets, eventually_stage_primes, stage_gamma_upper A, eventually_ge_atTop (2:ℕ)] with n budget pool γbd hn
  let k := stageLen n
  let h := stageHeight n
  let b := stageRadix A n
  let M := stageMod n
  let N := b^h
  let J := stageJ A n
  have hk : 2 ≤ k := by exact hn.trans (Nat.le_self_pow (by decide) _)
  have hnpos : 0<n := by omega
  have hh : 0<h := pow_pos hnpos _
  have hb : 0<b := by have := stage_radix_ge_two A n; dsimp [b]; omega
  have hJ : 0<J := by dsimp [J,stageJ]; positivity
  letI : NeZero M := ⟨(stage_mod_pos n).ne'⟩
  let Z := Fin h → ZMod M
  have hzcard : Fintype.card Z = stageKeys n := by simp [Z,h,M,stageKeys]
  obtain ⟨r,hr⟩ := pool Z (le_of_eq hzcard)
  let pt (j : ℕ × ℕ) (t : Fin k) := j.1 + t.val * j.2
  let ℓ := digitLabel b h M
  let x := digitVec b h
  let Q (a : ℕ) := normRead (x a)
  let Y (a : ℕ) := Q a % r (ℓ a)
  let T := ordinaryAPs k N
  let W := actualRadixCatalog k h M b
  let D (j : ℕ × ℕ) := modExcep (ℓ ∘ pt j) (Q ∘ pt j) (⇑r)
  let P₁ := fun (z : Z) (I : Finset (Fin k)) => modProfilesNat (r z) I
  let P₂ := fun (_ : Z) (I : Finset (Fin k)) => intProfilesNat (stageNormCap A n) I
  have hQ (a : ℕ) : Q a < stageNormCap A n := Nat.lt_succ_of_le (radix_norm_bound hb h a)
  have hT (j : ℕ × ℕ) (hj : j ∈ T) := (mem_ordinaryAPs hk).mp hj
  have model (j : ℕ × ℕ) (hj : j ∈ T) := radix_model hb hh (by omega : 0<k) (hT j hj).1 (stage_coprime A n) (stage_mod_gt n) (hT j hj).2
  have hW : W.card ≤ stageWordCap n := actualRadixCatalog_card k h M b
  have hTc : T.card ≤ N^2 := card_ordinaryAPs k N
  have hP₀ : 2*((W.card*k:ℕ):ℝ)*Real.exp (-(stageThreshold n:ℝ)/8) < 1 := by
    have hb₀ := budget.primary (W.card*k) (Nat.mul_le_mul_right k hW)
    convert hb₀ using 3 <;> ring
  have hP₁ := budget.firstMask T.card (W.card*Fintype.card Z*stagePrimeCap n^3) hTc
    (show W.card*Fintype.card Z*stagePrimeCap n^3 ≤ stageFBound n by rw [hzcard]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW))
  have hP₂ := budget.secondMask T.card (W.card*Fintype.card Z*stageNormCap A n^3) hTc
    (show W.card*Fintype.card Z*stageNormCap A n^3 ≤ stageGBound A n by rw [hzcard]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW))
  have hs : 0 < stageThreshold n := pow_pos hnpos _
  have hc := finite_model_split T pt ℓ Y Q D W P₁ P₂ (stagePrimeCap n ^ 3) (stageNormCap A n ^ 3)
    (stageThreshold n) J σ δF δG (by omega) hs hJ (by norm_num [σ]) le_rfl hF hF' hG hG'
  obtain ⟨c,split⟩ : ∃ c : ℕ → Bool, ∀ j ∈ T, ∀ u : Bool, ∃ t : Fin k, c (pt j t) = u := by
    apply hc <;> try assumption
    · intro j _; exact actualRadixCatalog_mem hb k h j.1 j.2
    · intro j hj
      obtain ⟨g,v,hg,hgk,hv,hbound,H⟩ := model j hj
      apply card_le_stageJ_of_primes_dvd (D j) r n A (slopeNorm v) hnpos hv (fun z => (hr z).1) (fun z => (hr z).2.2.1)
      · intro z hz
        exact (modExcep_dvd_static H (fun z => (hr z).1) (fun z => (hr z).2.1) hg hgk hz).1
      · apply le_trans _ γbd
        exact_mod_cast (hbound.trans (Nat.mul_le_mul_right _ <| Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0<k) 2)))
    · intro j hj z hz
      obtain ⟨g,v,hg,hgk,_,_,H⟩ := model j hj
      obtain ⟨y,hy⟩ := (modExcep_dvd_static H (fun z => (hr z).1) (fun z => (hr z).2.1) hg hgk hz).2
      exact ⟨y,fun t ht => by change Q (pt j t) % r (ℓ (pt j t)) = y; rw [ht]; exact hy t ht⟩
    · intro j _ q; exact filtered_modAddr_cap (ℓ ∘ pt j) (Q ∘ pt j) (⇑r) q
    · intro j hj q
      obtain ⟨g,v,hg,_,hv,_,H⟩ := model j hj
      exact intAddr_cap H hg hv q
    · intro j hj z
      letI : Fact (r z).Prime := ⟨(hr z).1⟩
      obtain ⟨g,v,hg,hgk,_,_,H⟩ := model j hj
      exact modProfilesNat_mem_var (⇑r) H hg (hgk.trans_lt (hr z).2.1) (fun t ht => (mem_filter.mp ht).2)
    · intro j hj z
      obtain ⟨g,v,hg,_,_,_,H⟩ := model j hj
      exact intProfilesNat_mem H hg (fun t ht => (mem_filter.mp ht).2) (fun t _ => hQ (pt j t))
    · intro z I; exact (modProfilesNat_card I).trans (Nat.pow_le_pow_left (le_stagePrimeCap _ _ (hr z).2.2.2) 3)
    · intro _ I; exact intProfilesNat_card (by unfold stageNormCap; positivity) I
  refine ⟨c, fun a d hd hend => split (a,d) ((mem_ordinaryAPs hk).2 ⟨hd,fun t => (hend t).trans_le (stage_width_lower A n)⟩)⟩

end Erdos138.LF
