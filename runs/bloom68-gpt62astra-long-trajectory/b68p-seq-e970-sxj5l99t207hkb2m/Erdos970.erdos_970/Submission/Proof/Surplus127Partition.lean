import Submission.Proof.Surplus127Physical
import Submission.Proof.Surplus127Poles
import Submission.Proof.Surplus127Costs

/-! Exact signed partition on the original family; bounds on the three
errors use only geometry of the dyad, bank heights and the integer cutoff.
There are no error or expansion hypotheses. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 ClassSmooth126
noncomputable section
namespace Family
variable (F : Family)

abbrev Good (i : Mix) : Prop := i.2.2=F.block i.1.2 ∧ i.1.1.Coprime (F.block i.1.2)
instance goodDec (i : Mix) : Decidable (F.Good i) := by unfold Good; infer_instance

def kept := F.mixI.filter F.Good
def dropped := F.mixI.filter fun i => ¬F.Good i

def ordinaryError (N b k p R : ℕ) := ∑ i ∈ F.ordI, F.coeff (.inl i) * dev N b k R (p*cond (.inl i))
def droppedError (N b k p R : ℕ) := ∑ i ∈ F.dropped, F.coeff (.inr i) * dev N b k R (p*cond (.inr i))
def truncatedError (N b k H p R : ℕ) := ∑ i ∈ F.kept, F.coeff (.inr i) *
    (dev N b k R (p*cond (.inr i)) - lowSum N b k H R (p*cond (.inr i)))

/-- One original signed parent, before any triangle inequality on the signal.
`R` is a *physical* lift, not an index in an owner-specific progression. -/
def parent (N b k p R d : ℕ) (a : Name) (e : ℕ) (h : ℤ) : ℝ :=
  F.left d * single (F.rest a) e * single (F.block a) (F.block a) *
    (mode N b k R (p*m d e a*a.1*F.slotProd a) h).re

def retainedSum (N b k H p R : ℕ) :=
  ∑ d ∈ divs F.J, ∑ a ∈ F.names, ∑ e ∈ (F.rest a).divisors,
    if d.Coprime (F.block a) then ∑ h ∈ (band H).erase 0, F.parent N b k p R d a e h else 0

theorem retained_original (N b k H p R : ℕ) : ∑ i ∈ F.kept, F.coeff (.inr i)*lowSum N b k H R (p*cond (.inr i)) =
    F.retainedSum N b k H p R := by
  rw [kept,sum_filter,mixI,sum_sigma,sum_product,retainedSum]; simp only [sum_product]
  apply sum_congr rfl; intro d _; apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro e he
  dsimp only [goodDec,Good,coeff,cond]; by_cases cp : d.Coprime (F.block a)
  · rw [if_pos cp,sum_eq_single (F.block a)]
    · rw [if_pos (show F.block a=F.block a ∧ d.Coprime (F.block a) from ⟨rfl,cp⟩)]
      rw [F.kept_cond ha he cp,show p*(m d e a*a.1*F.slotProd a) = p*m d e a*a.1*F.slotProd a by ring,lowSum,mul_sum]; rfl
    · intro g _ hn; exact if_neg fun hh => hn hh.1
    · exact fun hn => (hn (Nat.mem_divisors.mpr ⟨dvd_refl _,(F.factor_spec ha).2.2.ne_zero⟩)).elim
  · rw [if_neg cp]; apply sum_eq_zero; intro g _; exact if_neg fun hh => cp hh.2

theorem partition {p : ℕ} (hp : p.Prime) (above : F.cap < p) (N b k H R : ℕ) (ρ : (s : ℕ) → ZMod s)
    (row : (R:ZMod p)=ρ p) (digits : ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (R:ZMod l)=ρ l) :
    energy N b k p F.J ρ - (width N b k:ℝ)/p*phiMass F.J = F.ordinaryError N b k p R + F.droppedError N b k p R +
      F.truncatedError N b k H p R + F.retainedSum N b k H p R := by
  have eqn := F.centered_eq hp above N b k R ρ row digits
  simp only [indices,sum_disjSum,← Nat.cast_mul] at eqn
  rw [eqn,← F.retained_original,ordinaryError,droppedError,truncatedError]
  let z (i : Mix) := F.coeff (.inr i)*dev N b k R (p*cond (.inr i))
  have hh : ∑ i ∈ F.kept, z i + ∑ i ∈ F.dropped, z i = ∑ i ∈ F.mixI, z i := sum_filter_add_sum_filter_not ..
  change _ + ∑ i ∈ F.mixI, z i = _; rw [← hh]
  have he : ∑ i ∈ F.kept, F.coeff (.inr i)*(dev N b k R (p*cond (.inr i))-lowSum N b k H R (p*cond (.inr i))) =
      ∑ i ∈ F.kept, z i - ∑ i ∈ F.kept, F.coeff (.inr i)*lowSum N b k H R (p*cond (.inr i)) := by simp only [z,mul_sub,sum_sub_distrib]
  rw [he]; dsimp only [z,dev]; ring

/-- `scale` follows from `X=√(N/P_owner)` and `p<2P_owner`; alternatively
any tighter finite bound works. All three lower height tests refer to banks,
not to moduli or error sizes. -/
structure Tests (N p H : ℕ) (L V : ℝ) : Prop where
  hN : 0<N
  hL : 1≤L
  hV : 0<V
  hH : 1≤H
  sep : 2*H<p
  cut : F.W^4/2 ≤ H
  scale : (p:ℝ)*F.X^2 ≤ 2*N
  target : ∀ s ∈ F.Q, V ≤ (s:ℝ)
  slot : ∀ s ∈ F.S, V ≤ (s:ℝ)
  defect : ∀ s ∈ F.P, s≠1 → V ≤ (s:ℝ)

theorem scale_cap {N p H : ℕ} {L V : ℝ} (t : F.Tests N p H L V) : (p:ℝ)*(F.cap:ℝ)^2 ≤ 8*N*F.W^2 := calc
  _ ≤ (p:ℝ)*(2*F.X*F.W)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) F.cap_le _) (by positivity)
  _ = 4*((p:ℝ)*F.X^2)*F.W^2 := by ring
  _ ≤ 4*(2*(N:ℝ))*F.W^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.scale (by norm_num)) (sq_nonneg _)
  _ = _ := by ring

theorem ordinary_error_le (N b k p R : ℕ) (hp : 0<p) : |F.ordinaryError N b k p R| ≤ (8*(F.Z:ℝ))^2 := by
  apply (abs_sum_le_sum_abs ..).trans (le_trans ?_ F.ord_cost); apply sum_le_sum; intro i hi
  have hm := F.cond_pos (mem_disjSum.mpr (Or.inl ⟨i,hi,rfl⟩))
  let _ : NeZero (p*cond (.inl i)) := ⟨(Nat.mul_pos hp hm).ne'⟩
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (cell_rounding N b k (R:ZMod (p*cond (.inl i))))

private theorem sub_cost (U : Finset Mix) (hu : U ⊆ F.mixI) : ∑ i ∈ U, |F.coeff (.inr i)| ≤ 512*F.X^2*F.W^2 := calc
  _ ≤ ∑ i ∈ F.mixI, |F.coeff (.inr i)| := sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => abs_nonneg _
  _ ≤ _ := F.mix_cost
  _ ≤ 128*(2*F.X*F.W)^2 := by gcongr; exact F.cap_le
  _ = _ := by ring

private theorem charge_real {ι : Type*} (U : Finset ι) (c z : ι → ℝ) {K price : ℝ}
    (oneNorm : ∑ i ∈ U, |c i| ≤ K) (nonneg : 0 ≤ price) (bound : ∀ i ∈ U, |z i| ≤ price) :
    |∑ i ∈ U, c i*z i| ≤ K*price := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans ?_ (mul_le_mul_of_nonneg_right oneNorm nonneg); rw [sum_mul]
  exact sum_le_sum fun i hi => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound i hi) (abs_nonneg _)

theorem dropped_error_le {N H p : ℕ} {L V : ℝ} (t : F.Tests N p H L V) {k : ℕ} (hk : 1≤k) (R : ℕ) :
    |F.droppedError N (radius N L) k p R| ≤ 512*F.X^2*F.W^2 * (4*(8*L^3*F.W^2/V)^k) := by
  have hL := t.hL; have hV := t.hV
  apply charge_real _ _ _ (F.sub_cost _ (filter_subset ..)) (by positivity)
  rintro ⟨⟨d,a⟩,e,g⟩ hi
  obtain ⟨hm,hbad⟩ := mem_filter.mp hi
  have hpos := F.cond_pos (mem_disjSum.mpr (Or.inr ⟨_,hm,rfl⟩))
  have hpp : 0<p := lt_of_le_of_lt (Nat.zero_le _) t.sep
  obtain ⟨s,hs,hle⟩ := F.saving hm hbad
  have hv : V ≤ (s:ℝ) := by
    rcases F.block_prime (F.mix_mem.mp hm).1.2 hs with hh | ⟨hh,hn⟩ | hh
    exacts [t.target _ hh,t.defect _ hh hn,t.slot _ hh]
  apply drop_price (Nat.mul_pos hpp hpos) _ _ t.hN t.hL t.hV hk
  rw [le_div_iff₀ t.hV]; dsimp only [cond]; push_cast
  calc _ ≤ (p:ℝ)*d.lcm (e*g)*s := by gcongr
       _ = (p:ℝ)*(d.lcm (e*g)*s) := by ring
       _ ≤ (p:ℝ)*((F.cap:ℝ)*F.cap) := mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
       _ ≤ _ := by simpa only [sq] using F.scale_cap t

theorem truncated_error_le {N H p : ℕ} {L V : ℝ} (t : F.Tests N p H L V) {k : ℕ} (hk : 1≤k) (R : ℕ) :
    |F.truncatedError N (radius N L) k H p R| ≤ 512*F.X^2*F.W^2 * (2*(16*L^3/F.W^2)^k) := by
  have hL := t.hL
  apply charge_real _ _ _ (F.sub_cost _ (filter_subset ..)) (by positivity)
  intro i hi; have hx : Sum.inr i ∈ F.indices := mem_disjSum.mpr (Or.inr ⟨_,(mem_filter.mp hi).1,rfl⟩)
  have hc := F.cond_pos hx; have hpp := lt_of_le_of_lt (Nat.zero_le _) t.sep
  have sep := t.sep.trans_le (Nat.le_mul_of_pos_right p hc)
  apply keep_price (Nat.mul_pos hpp hc) _ _ t.hN t.hL (zero_lt_one.trans_le F.hW) hk t.hH sep _ t.cut
  rw [Nat.cast_mul]; apply le_trans _ (F.scale_cap t)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p); exact_mod_cast (show cond (.inr i) ≤ F.cap^2 by simpa only [sq] using F.cond_le hx)

/-- Two-sided control of surplus minus the *signed* retained sum. In particular
the sum itself (not its unsigned envelope) is forced by a rich owner. -/
theorem surplus_bound {N p H k : ℕ} {L V : ℝ} (t : F.Tests N p H L V) (hk : 1≤k) (hp : p.Prime) (above : F.cap < p)
    (R : ℕ) (ρ : (s : ℕ) → ZMod s) (row : (R:ZMod p)=ρ p) (digits : ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (R:ZMod l)=ρ l) :
    let b := radius N L
    |energy N b k p F.J ρ - (width N b k:ℝ)/p*phiMass F.J - F.retainedSum N b k H p R| ≤
      (8*(F.Z:ℝ))^2 + 512*F.X^2*F.W^2*(4*(8*L^3*F.W^2/V)^k) + 512*F.X^2*F.W^2*(2*(16*L^3/F.W^2)^k) := by
  dsimp only; rw [F.partition hp above N _ k H R ρ row digits,add_sub_cancel_right]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (F.ordinary_error_le _ _ _ _ _ hp.pos) (F.dropped_error_le t hk R))) (F.truncated_error_le t hk R))

end Family
end
end Erdos970.Research.Surplus127
