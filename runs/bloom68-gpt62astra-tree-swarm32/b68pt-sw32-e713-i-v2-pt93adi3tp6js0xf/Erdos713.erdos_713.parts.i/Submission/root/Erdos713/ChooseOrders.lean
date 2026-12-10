import Submission.Erdos713.Gap

/-! # Orders with prescribed divisibilities, a fixed distance from every Boolean order -/
namespace Erdos713.BoolNet
open Filter SimpleGraph
open scoped Classical

def oddOrder (a : ℕ) := 3*2^a

lemma oddOrder_gap {j : ℕ} {z : ℝ} (hlo : (9/10:ℝ)*(oddOrder j) ≤ z)
    (hhi : z ≤ (11/10:ℝ)*(oddOrder j)) : ¬Near2 z (1/10) := by
  rintro ⟨d,ha,hb⟩
  simp only [oddOrder, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hlo hhi
  by_cases hd : d ≤ j+1
  · have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd
    rw [pow_succ] at h
    linarith [pow_pos (by norm_num : (0:ℝ)<2) j]
  · have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j+2 ≤ d by omega)
    rw [pow_succ, pow_succ] at h
    linarith [pow_pos (by norm_num : (0:ℝ)<2) j]

lemma odd_divisibility {j k : ℕ} (h : k ≤ j) : 2^k ∣ oddOrder j :=
  dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

lemma odd_atTop : Tendsto oddOrder atTop atTop :=
  tendsto_atTop_mono (f:=fun a : ℕ => 2^a) (fun i => Nat.le_mul_of_pos_left _ (by decide : 0<3))
    (tendsto_pow_atTop_atTop_of_one_lt (by decide))

/-- Powers of two can be chosen after every constant has been set. -/
lemma large_pow_two (N : ℕ) : ∃ a : ℕ, N ≤ 2^a := ⟨N,(Nat.lt_pow_self (by decide)).le⟩

/-- With `t` fixed (but arbitrarily large), take `q` an arbitrarily large multiple of any
prescribed power of two. These cannot be close to a Boolean order. -/
lemma dense_midpoint (h : AllPure) (k t Q J0 N : ℕ) (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∃ j q n : ℕ, J0 ≤ j ∧ Q≤q ∧ N≤n ∧ q=oddOrder j ∧ n=t*q^2 ∧
      ∃ G : SimpleGraph (Fin n), (test.graph k t).Free G ∧
        (1-ε)*(n:ℝ)*Real.sqrt ((t:ℝ)*n) < 2*(G.edgeFinset.card:ℝ) := by
  have hl : Tendsto (fun i => t*(oddOrder i)^2) atTop atTop := by
    apply tendsto_atTop_mono _ odd_atTop
    exact fun i => (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ ht)
  obtain ⟨i,hi,hq,hn,hd⟩ := ((eventually_ge_atTop J0).and ((odd_atTop.eventually_ge_atTop Q).and
    ((hl.eventually_ge_atTop N).and (hl.eventually (req_dense h k t ht ε hε))))).exists
  exact ⟨i,_,_,hi,hq,hn,rfl,rfl,hd⟩

set_option maxHeartbeats 400000 in
lemma hand_lower {t q n : ℕ} (ht : 0 < t) (hq : 0<q) (hn : n=t*q^2)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ)
    (h : (1-ε)*(n:ℝ)*Real.sqrt ((t:ℝ)*n) ≤ 2*(G.edgeFinset.card:ℝ)) :
    (1-ε)*(n:ℝ)*t*q ≤ ∑ v, (G.degree v:ℝ) := by
  have e : Real.sqrt ((t:ℝ)*n) = t*q := by
    rw [hn]; push_cast
    rw [show (t:ℝ)*((t:ℝ)*q^2) = (t*q)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [e] at h
  rw [←Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  linarith
end Erdos713.BoolNet
