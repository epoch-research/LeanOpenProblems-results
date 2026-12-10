import Submission.Proof.Coherent128Deletion
import Submission.Proof.Coherent128Group

/-! # Actual matched-pole reruns and deletion of the *whole* moving defect interval -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 Supply126 LinePack125
open scoped Classical Topology
noncomputable section

/-- Numerical prime interval, both endpoints included. There is no preselected
mask in this definition, nor are primes dividing a denominator discarded. -/
def interval (lo hi : ℝ) : Finset ℕ := (Nat.primesLE ⌊hi⌋₊).filter fun p => lo ≤ (p:ℝ)

theorem mem_interval {lo hi : ℝ} {p : ℕ} (hn : 0≤hi) : p ∈ interval lo hi ↔ p.Prime ∧ lo≤(p:ℝ) ∧ (p:ℝ)≤hi := by
  rw [interval,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hn]; tauto

/-- All primes of every compact owner band and of the entire defect interval
really are installed. This costs no new primes on a full parent. -/
theorem interval_installed {z : Square} (bn : 1≤(z.N:ℝ)) (lo : ℝ) {u : ℝ} (hu : u≤1/2) :
    interval lo ((z.N:ℝ)^u) ⊆ z.n.primeFactors := by
  intro t ht
  obtain ⟨pr,_,ub⟩ := (mem_interval (rpow_nonneg (Nat.cast_nonneg _) _)).mp ht
  have one := ub.trans (rpow_le_rpow_of_exponent_le bn hu)
  rw [←sqrt_eq_rpow,show sqrt (z.N:ℝ)=(z.x:ℝ) by simp [sqrt_sq]] at one
  exact z.full.installed (Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp one,pr⟩)

/-- All slot exponents and the target exponent are fixed at once, *after*
obtaining a common lower cut for the original chart's log-power deletion. -/
theorem matching_masks {K C K' ε : ℝ} (kp : 0≤K) (cp : 0≤C) (k' : 0≤K') (ep : 0<ε) :
    ∃ s : Params, Ready s ∧ K'+12≤ε*s.A/2048 ∧
      ∀ᶠ z in large, ∀ f, Seed K C z f → InMasks z s f := by
  obtain ⟨m₀,mp,loss⟩ := seed_deletion kp cp (by norm_num : (0:ℝ)<1/10)
  obtain ⟨s,ready,alo,mlo,amp⟩ := make_params k' ep m₀
  have each : ∀ᶠ z in large, ∀ i ∈ range s.s, ∀ f, Seed K C z f → recip (bad z f (slotBank z s i))≤1/10 := by
    apply (range s.s).eventually_all.mpr; intro i _
    have wide : s.α ≤ s.α*2^i := le_mul_of_one_le_right (mp.trans_le alo).le (one_le_pow₀ (by norm_num))
    filter_upwards [loss _ (alo.trans wide)] with z run
    intro f seed; simpa only [slotBank,pow_succ,mul_left_comm,mul_comm,mul_assoc] using (run f seed).le
  refine ⟨s,ready,amp,?_⟩; filter_upwards [each,loss s.M mlo] with z slots targ
  intro f seed; exact ⟨(targ f seed).le,fun i hi => slots i (mem_range.mpr hi) f seed⟩

/-- Output of the veto on the actual word, uniform in all subsequently chosen
legal pole sets. The matched cohort need not be chosen before the square. -/
theorem matched_tests {K C K' d ε : ℝ} (kp : 0≤K) (cp : 0≤C) (k' : 0≤K') (dp : 0<d) (ep : 0<ε) (small : ε≤1/2000) :
    ∃ s : Params, Ready s ∧ ∀ᶠ z in large, ∀ f, Seed K C z f → (∃ P O, Cohort z f K' d P O) →
      ∀ D U, PoleCase D U ε → (∀ t ∈ D, t.Prime ∧ z.L^(2*s.M)<(t:ℝ) ∧ (t:ℝ)≤(z.N:ℝ)^u₀) →
        (f.den:ℝ)≤z.L^s.J ∧ 1+|(f:ℝ)|/z.N≤z.L^s.J ∧ ∃ t ∈ U, t=1 ∨ Hit z f t ∨ (t:ℝ)≤z.L^(2*s.M) := by
  obtain ⟨s,ready,amp,masks⟩ := matching_masks kp cp k' ep
  refine ⟨s,ready,?_⟩
  filter_upwards [make_columns ready ep small amp,veto_columns ready k' dp,masks] with z cols veto hit
  intro f seed ⟨P,O,c⟩ D U pole defect
  obtain ⟨F,eq,_,fam⟩ := cols P O f d c (hit f seed) D U pole defect
  exact eq ▸ veto P O f F c seed.1 fam

/-- Ordinary (unplanted) matched-family test. Fix `J` once, independently
of *every* accuracy to be requested of the subsequent planted tests. -/
theorem ordinary_height {K C K' d : ℝ} (kp : 0≤K) (cp : 0≤C) (k' : 0≤K') (dp : 0<d) :
    ∃ J : ℕ, ∀ᶠ z in large, ∀ f, Seed K C z f → (∃ P O, Cohort z f K' d P O) →
      (f.den:ℝ)≤z.L^J ∧ 1+|(f:ℝ)|/z.N≤z.L^J := by
  obtain ⟨s,_,test⟩ := matched_tests kp cp k' dp (by norm_num : (0:ℝ)<1/2000) le_rfl
  refine ⟨s.J,?_⟩; filter_upwards [test] with z run; intro f seed cohort
  have h := run f seed cohort ∅ {1} (Or.inl ⟨rfl,rfl⟩) (by simp)
  exact ⟨h.1,h.2.1⟩

/-- Planted test. Thin the *full actual mismatch set*, paying at most one
atom, then force an element of exactly that throttled set into the common
modulus. The final interval is closed even at its moving lower endpoint. -/
theorem defect_deletion {K C K' d ε : ℝ} (kp : 0≤K) (cp : 0≤C) (k' : 0≤K') (dp : 0<d) (ep : 0<ε) (small : ε≤1/2000) :
    ∃ c : ℕ, 0<c ∧ ∀ᶠ z in large, ∀ f, Seed K C z f → (∃ P O, Cohort z f K' d P O) →
      recip (bad z f (interval (z.L^c) ((z.N:ℝ)^u₀))) < ε := by
  obtain ⟨s,ready,test⟩ := matched_tests kp cp k' dp ep small
  have mp : 0<2*s.M := by linarith only [ready.sep,ready.floorExp,ready.height]
  let c := ⌈2*s.M⌉₊+1
  have cut : 2*s.M < (c:ℝ) := by dsimp [c]; push_cast; linarith only [Nat.le_ceil (2*s.M)]
  refine ⟨c,Nat.succ_pos _,?_⟩
  filter_upwards [test,log_grows.eventually_gt_atTop 1,(tendsto_rpow_atTop mp |>.comp log_grows).eventually_ge_atTop ε⁻¹] with z run hl room
  intro f seed cohort; by_contra! mass
  let B := bad z f (interval (z.L^c) ((z.N:ℝ)^u₀))
  have gt : z.L^(2*s.M)<z.L^c := by rw [←rpow_natCast]; exact rpow_lt_rpow_of_exponent_lt hl cut
  have spec {t : ℕ} (ht : t ∈ B) := (mem_interval (rpow_nonneg (Nat.cast_nonneg _) _)).mp (mem_bad.mp ht).1
  obtain ⟨D,sub,low,high⟩ := thin_recip B (half_pos ep).le ep.le (fun t ht => inv_le_of_inv_le₀ ep (room.trans (gt.le.trans (spec ht).2.1)))
    (le_trans (by linarith only [ep] : ε/2≤ε) mass)
  have ds : ∀ t ∈ D, t.Prime ∧ z.L^(2*s.M)<(t:ℝ) ∧ (t:ℝ)≤(z.N:ℝ)^u₀ := fun t ht => And.intro (spec (sub ht)).1 (And.intro (gt.trans_le (spec (sub ht)).2.1) (spec (sub ht)).2.2)
  obtain ⟨_,_,t,ht,which⟩ := run f seed cohort D D (Or.inr ⟨rfl,low,by linarith only [high,ep]⟩) ds
  exact which.elim (ds t ht).1.ne_one (fun h => h.elim (mem_bad.mp (sub ht)).2 (ds t ht).2.1.not_ge)

end
end Erdos970.Research.Coherent128
