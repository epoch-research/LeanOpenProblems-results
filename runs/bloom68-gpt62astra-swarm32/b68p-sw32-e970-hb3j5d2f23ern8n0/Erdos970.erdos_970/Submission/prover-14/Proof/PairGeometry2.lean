import Submission.Proof.W31.Paths

/-! Actual accepted two-prime prefixes and dyadic square room at a real two-marker root. -/
namespace PairGeometry2
open Pass31 Real Finset
noncomputable section

def root (X : ℝ) : State := ⟨X,⌈√X⌉₊,false⟩

theorem prefix_bounds {X H : ℝ} {p q P Q : ℕ} (hX : 0<X) (hL : 100≤log X) (hH : 1≤H)
    (hp : p.Prime) (hq : q.Prime) (hP : 0<P) (hQ : 0<Q)
    (hp1 : X^(39/100:ℝ) ≤ p) (hp2 : (p:ℝ) ≤ X^(40/100:ℝ)) (hq2 : (q:ℝ) ≤ X^(16/100:ℝ))
    (hpP : P ≤ p) (hqQ : Q ≤ q) (hqQ' : q ≤ 2*Q) :
    [p,q] ∈ (root X).paths ∧ (q ≤ 2*Q ∧ 2*Q ≤ p ∧
      ((2*Q : ℕ) : ℝ)^2 ≤ X*H^(1/100:ℝ)/(4*((P:ℝ)*Q))) := by
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have pq : 0<(q:ℝ) := Nat.cast_pos.mpr hq.pos
  have pP : 0<(P:ℝ) := Nat.cast_pos.mpr hP
  have pQ : 0<(Q:ℝ) := Nat.cast_pos.mpr hQ
  have lp1 := log_le_log (rpow_pos_of_pos hX _) hp1
  have lp2 := log_le_log pp hp2
  have lq2 := log_le_log pq hq2
  rw [log_rpow hX] at lp1 lp2 lq2
  have hsp : (p:ℝ)^2 < X := by
    apply (log_lt_log_iff (by positivity) hX).mp
    rw [log_pow]; norm_num; linarith
  have hsq : (q:ℝ)^3 ≤ X/(p:ℝ) := by
    apply (log_le_log_iff (by positivity) (div_pos hX pp)).mp
    rw [log_pow,log_div hX.ne' pp.ne']; norm_num; linarith
  have hqp : q<p := Nat.cast_lt.mp <| (log_lt_log_iff pq pp).mp (by linarith)
  have hh : (2:ℝ)*Q ≤ p := by
    apply (log_le_log_iff (by positivity) pp).mp
    rw [log_mul two_ne_zero pQ.ne']
    linarith [log_le_log pQ (Nat.cast_le.mpr hqQ),log_two_lt_d9]
  have hx : (2*(Q:ℝ))^2*(4*((P:ℝ)*Q)) ≤ X := by
    apply (log_le_log_iff (by positivity) hX).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_mul two_ne_zero pQ.ne',
      log_mul (by norm_num) (by positivity),log_mul pP.ne' pQ.ne',
      show log 4 = 2*log 2 by rw [show (4:ℝ) = 2^2 by norm_num,log_pow];norm_num]
    norm_num; linarith [log_le_log pP (Nat.cast_le.mpr hpP),log_le_log pQ (Nat.cast_le.mpr hqQ),log_two_lt_d9]
  have hz : (2*(Q:ℝ))^2 ≤ X*H^(1/100:ℝ)/(4*((P:ℝ)*Q)) := by
    apply (le_div_iff₀ (by positivity)).2
    exact hx.trans (le_mul_of_one_le_right hX.le (one_le_rpow hH (by norm_num)))
  refine ⟨?_,hqQ',by exact_mod_cast hh,by exact_mod_cast hz⟩
  rw [cons_mem_paths,cons_mem_paths]
  exact ⟨mem_kids.mpr ⟨Nat.lt_ceil.mpr (lt_sqrt_of_sq_lt hsp),hp,hsp.le⟩,
    mem_kids.mpr ⟨hqp,hq,hsq⟩,nil_mem_paths _⟩

end
end PairGeometry2
