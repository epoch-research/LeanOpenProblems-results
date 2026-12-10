import Submission.Proof.SmallAP128Class

/-! The log-weighted and unweighted Mertens laws on actual polynomial-width
prime bands, uniform over *all* units of a fixed modulus. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter
open scoped Classical Topology
noncomputable section

def classBand {q : ℕ} (a : ZMod q) (u v : ℕ) := (Nat.primesLE v \ Nat.primesLE u).filter (fun n : ℕ => (n : ZMod q)=a)

theorem band_difference {q : ℕ} (a : ZMod q) {u v : ℕ} (uv : u≤v) :
    ∑ p∈classBand a u v,log (p:ℝ)/p=primeLogClass v a-primeLogClass u a := by
  let P (x : ℕ) := (Nat.primesLE x).filter fun n : ℕ => (n:ZMod q)=a
  have sub : P u ⊆ P v := filter_subset_filter _ (Nat.primesLE_mono uv)
  have eq : classBand a u v = P v \ P u := by
    ext p; simp only [classBand,P,mem_filter,Finset.mem_sdiff]; tauto
  rw [eq]; exact eq_sub_of_add_eq (sum_sdiff sub)

theorem AP_log_band {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {u v : ℕ} (up : 1≤u) (uv : u≤v) :
    |(q.totient:ℝ)*(∑ p∈classBand a u v,log (p:ℝ)/p)-(log v-log u)| ≤ 2*headCost q := by
  rw [band_difference a uv]; have hv := AP_log_estimate ha (up.trans uv); have hu := AP_log_estimate ha up
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hv).1,(abs_le.mp hu).2],by linarith only [(abs_le.mp hv).2,(abs_le.mp hu).1]⟩

/-- Upper bound with real unfloored endpoints. The log weight, not the
unweighted count, is averaged on the exponent band. -/
theorem AP_power_band {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {N v w : ℝ}
    (np : 1<N) (_vp : 0<v) (vw : v≤w) (two : 2≤N^v) :
    |(q.totient:ℝ)*(∑ p∈classBand a ⌊N^v⌋₊ ⌊N^w⌋₊,log (p:ℝ)/p)-(w-v)*log N| ≤ 2*headCost q+2 := by
  have cmp := rpow_le_rpow_of_exponent_le np.le vw
  have floorLog (t : ℝ) (ht : 2≤t) : log t - 1 ≤ log ⌊t⌋₊ ∧ log ⌊t⌋₊ ≤ log t := by
    have pos : 1≤⌊t⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith only [ht])
    have po : (0:ℝ)<⌊t⌋₊ := Nat.cast_pos.mpr pos
    have step := Nat.lt_floor_add_one t
    have up : t ≤ (2:ℝ)*⌊t⌋₊ := step.le.trans (by linarith only [show (1:ℝ)≤⌊t⌋₊ from Nat.one_le_cast.mpr pos])
    have ll := log_le_log (by linarith : 0<t) up; rw [log_mul (by norm_num) po.ne'] at ll
    exact ⟨by linarith only [ll,log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))],log_le_log po (Nat.floor_le (by linarith))⟩
  have Q := AP_log_band ha ((Nat.one_le_floor_iff _).mpr (by linarith only [two] : 1≤N^v)) (Nat.floor_mono cmp)
  obtain ⟨l,u⟩ := floorLog _ two; obtain ⟨l',u'⟩ := floorLog _ (two.trans cmp)
  rw [log_rpow (zero_lt_one.trans np)] at l u l' u'
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp Q).1,l',u],by linarith only [(abs_le.mp Q).2,l,u']⟩

/-- At fixed modulus the absolute error in the *sum* is O_q(1), not just `o(log N)`;
this is uniform in the class and even in moving band endpoints above 2. -/
theorem AP_power_band_eventually (q : ℕ) [NeZero q] {v w ε : ℝ} (vp : 0<v) (vw : v≤w) (ep : 0<ε) :
    ∀ᶠ N : ℝ in atTop, ∀ a : ZMod q, IsUnit a →
      |(q.totient:ℝ)*(∑ p∈classBand a ⌊N^v⌋₊ ⌊N^w⌋₊,log (p:ℝ)/p)/log N-(w-v)| < ε := by
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop vp).eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_gt_atTop ((2*headCost q+2)/ε)] with N big two larg
  intro a ha; have h := AP_power_band ha big vp vw two
  rw [div_sub' (log_pos big).ne',mul_comm (log N) (w-v),abs_div,abs_of_pos (log_pos big),div_lt_iff₀ (log_pos big)]
  exact h.trans_lt (by linarith only [(div_lt_iff₀ ep).mp larg])

end
end Erdos970.Research.SmallAP128
