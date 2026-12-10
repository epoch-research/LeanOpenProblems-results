import Submission.R970.RosserFinite2
import Submission.R970.EulerLoss

namespace Erdos970.EulerBridge
open EulerLoss Rosser
noncomputable section

def after : List ℕ → ℕ → List ℕ
  | [],_ => []
  | p::ps,q => if q=p then ps else after ps q

abbrev CostMap := ℕ → List ℕ

def cost (sm : CostMap) (p : ℕ) : ℝ := a (sm p)

def spent (sm : CostMap) (d : ℕ) : ℝ := ∑ p ∈ d.primeFactors, cost sm p

def available (S : ℝ) (sm : CostMap) (d : ℕ) := S-spent sm d

private lemma factors_mul_prime {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    (d*p).primeFactors = insert p d.primeFactors := by
  rw [Nat.primeFactors_mul hd hp.ne_zero,hp.primeFactors,Finset.union_comm,Finset.singleton_union]

lemma available_mul_prime {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (hpd : ¬ p ∣ d)
    (S : ℝ) (sm : CostMap) : available S sm (d*p) = available S sm d - cost sm p := by
  have hh : p ∉ d.primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
  simp only [available,spent,factors_mul_prime hp hd,Finset.sum_insert hh]
  ring

lemma depth_mul_prime {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (hpd : ¬ p ∣ d) :
    (d*p).primeFactors.card = d.primeFactors.card+1 := by
  simp [factors_mul_prime hp hd,show p ∉ d.primeFactors from fun h => hpd (Nat.dvd_of_mem_primeFactors h)]

def optCut (S : ℝ) (sm : CostMap) : Cutoff := fun d p =>
  decide (3*cost sm p ≤ available S sm d ∧ W (sm p) false (available S sm d - cost sm p) ≤ v (sm p))

def depthCut (R : ℕ) (T : Cutoff) : Cutoff := fun d p => decide (d.primeFactors.card < R) && T d p

abbrev recip (p : ℕ) : ℝ := 1/p

def raw (T : Cutoff) (ps : List ℕ) (d : ℕ) (b : Bool) : ℝ := v ps * loss T recip ps d b

lemma mass_eq (ps : List ℕ) : mass recip ps = v ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [mass,v,ih,recip]

lemma one_sub_recip_pos (p : ℕ) (hp : p.Prime) : 0 < 1-recip p := by
  apply sub_pos.mpr
  simpa [recip] using one_div_lt_one_div_of_lt (by norm_num : 0 < (1:ℝ)) (by exact_mod_cast hp.one_lt : (1:ℝ)<p)

private lemma undo_div (u x y : ℝ) (hu : u ≠ 0) : u*x*(y/u) = x*y := by field_simp

lemma raw_lo (T : Cutoff) (p : ℕ) (ps : List ℕ) (d : ℕ) (hp : p.Prime) :
    raw T (p::ps) d false = raw T ps d false + recip p * raw T ps (d*p) true := by
  unfold raw
  simp only [v,loss,show 1/(p:ℝ)=recip p by rfl]
  rw [undo_div _ _ _ (one_sub_recip_pos p hp).ne']; ring

lemma raw_hi (T : Cutoff) (p : ℕ) (ps : List ℕ) (d : ℕ) (hp : p.Prime) :
    raw T (p::ps) d true = raw T ps d true + recip p * (if T d p then raw T ps (d*p) false else v ps) := by
  unfold raw
  simp only [v,loss,show 1/(p:ℝ)=recip p by rfl]
  rw [undo_div _ _ _ (one_sub_recip_pos p hp).ne']; split_ifs <;> ring

lemma tailFacts {ps : List ℕ} {p d : ℕ} (hnd : (p::ps).Nodup)
    (hp : p.Prime) (hP : ∀ q ∈ ps, q.Prime ∧ ¬ q ∣ d) : ∀ q ∈ ps, q.Prime ∧ ¬q ∣ (d*p) := by
  intro q hq
  have H := hP q hq
  refine ⟨H.1, H.1.not_dvd_mul H.2 ?_⟩
  intro hf
  have e := (Nat.prime_dvd_prime_iff_eq H.1 hp).mp hf
  exact (List.nodup_cons.mp hnd).1 (e ▸ hq)

private theorem optCut_raw_aux (ps : List ℕ) (d : ℕ) (b : Bool) (S : ℝ) (sm : CostMap)
    (hsm : ∀ t ∈ ps, sm t = after ps t) (hnd : ps.Nodup) (hd : d ≠ 0)
    (hP : ∀ p ∈ ps, p.Prime ∧ ¬p ∣ d) :
    raw (optCut S sm) ps d b = W ps b (available S sm d) := by
  induction ps generalizing d b with
  | nil => cases b <;> simp [raw,W,v,loss]
  | cons p ps ih =>
    have hp := hP p (.head _)
    have ht := fun q hq => hP q (.tail _ hq)
    have ht' := tailFacts hnd hp.1 ht
    obtain ⟨hnp,hnd'⟩ := List.nodup_cons.mp hnd
    have hsp : sm p = ps := by simpa [after] using hsm p (.head _)
    have hst (t) (hm : t ∈ ps) : sm t = after ps t := by
      simpa [after,show t≠p from fun h => hnp (h ▸ hm)] using hsm t (.tail _ hm)
    have h₀ := ih d b hst hnd' hd ht
    have h₁ := ih (d*p) (!b) hst hnd' (Nat.mul_ne_zero hd hp.1.ne_zero) ht'
    have hs := available_mul_prime hp.1 hd hp.2 S sm
    rw [hs] at h₁
    cases b with
    | false =>
      simp only [Bool.not_false,cost,hsp] at h₁
      rw [raw_lo _ _ _ _ hp.1,W,h₀,h₁]
    | true =>
      simp only [Bool.not_true] at h₁
      rw [raw_hi _ _ _ _ hp.1,h₀,h₁,W]
      simp only [optCut,cost,hsp,decide_eq_true_eq,recip]
      by_cases h : 3*a ps ≤ available S sm d
      · simp only [h,true_and,if_true]
        by_cases h' : W ps false (available S sm d - a ps) ≤ v ps
        · simp [h']
        · simp [h',min_eq_left (le_of_not_ge h')]
      · simp [h]

/-- The optimal-cut loss at the natural root, with either sign. -/
theorem optCut_raw_root (ps : List ℕ) (S : ℝ) (b : Bool) (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) : raw (optCut S (after ps)) ps 1 b = W ps b S := by
  simpa [available,spent] using optCut_raw_aux ps 1 b S (after ps) (fun _ _ => rfl)
    hnd one_ne_zero (fun p hm => ⟨hp p hm,(hp p hm).not_dvd_one⟩)

theorem optCut_raw (ps : List ℕ) (S : ℝ) (hnd : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) :
    raw (optCut S (after ps)) ps 1 false = W ps false S := by
  simpa [available,spent] using optCut_raw_aux ps 1 false S (after ps) (fun _ _ => rfl)
    hnd one_ne_zero (fun p hm => ⟨hp p hm,(hp p hm).not_dvd_one⟩)

end
end Erdos970.EulerBridge
