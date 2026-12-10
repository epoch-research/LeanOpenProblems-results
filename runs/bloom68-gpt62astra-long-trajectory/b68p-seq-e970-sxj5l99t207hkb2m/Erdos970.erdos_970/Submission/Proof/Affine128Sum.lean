import Submission.Proof.Affine128Fiber
import Submission.Proof.Supply126Scales

/-! # Sum the actual fibers. Absolute SW endpoint errors carry the inverse
of the whole multiplier, including the first prime in the ordered pair. -/
namespace Erdos970.Research.Affine128
open Finset Real Filter Supply126
open scoped Classical
noncomputable section

private theorem sum_fibers {S : Finset ℤ} {K : Finset ℕ} (f : ℤ → ℕ) (ok : ∀ i∈S,f i∈K) :
    (S.card:ℝ) = ∑ j∈K,((S.filter fun i => f i=j).card:ℝ) := by exact_mod_cast card_eq_sum_card_fiberwise ok

/-- All geometric and congruence data still refer to the *same* original
row. This interface has no hypothesis about the density of primes or products. -/
theorem sum_residual {N L z Z U X H lo hi : ℝ} {m t s : ℤ → ℕ} {E : Finset ℕ} {S : Finset ℤ}
    {b D : ℕ} {c : ℤ} {P : Finset ℕ} {ε : ℝ} (read : Reading E S b) (bp : 0<b) (lp : 0<L)
    (ep : 0≤ε) (xp : 0≤X) (xt : X≤N^2) (h0 : 0≤H) (width : hi-lo≤b*H) (ord : lo≤hi)
    (L1 : N^(1/5:ℝ)≤Z) (Z1 : 1<Z) (l1 : N^(1/5:ℝ)≤z) (z1 : 1<z) (up : 1≤U)
    (bank : ∀ q∈P, q.Prime ∧ ¬q∣b ∧ ∀ r∈E, r≠q)
    (cap : ∀ (m : ℕ) (k : ℤ), m∈Nat.factoredNumbers E →
      (∀ q∈E, ¬q∣m → ¬q∣k.natAbs) → ∀ h : IsUnit (k:ZMod (modulus b)), LastCap N L ε D E m b c k h)
    (data : ∀ i∈S, m i ∈ Nat.factoredNumbers E ∧ (m i:ℝ)≤U ∧
      (t i=1 ∨ t i∈P) ∧ (s i).Prime ∧ (if t i=1 then Z else z) ≤ s i ∧
      (m i*t i)*(s i)=(valAt b c i).natAbs ∧ ((valAt b c i).natAbs:ℝ)≤X ∧
      lo≤(valAt b c i:ℝ) ∧ (valAt b c i:ℝ)≤hi) :
    (S.card:ℝ) ≤ (1+ε)*H*(1/log Z+recip P/log z)+
      (2*X/L^D)*(1+log U)*(1+recip P) := by
  let M := (Icc 1 ⌊U⌋₊).filter (·∈Nat.factoredNumbers E)
  let T := insert 1 P
  let Zt := fun t : ℕ => if t=1 then Z else z
  have pr (q) (hq : q∈E) := (read.head q hq).1
  have supp (m) (hm : m∈M) := (mem_filter.mp hm).2
  have em := euler_budget pr supp
  have harm : ∑ m∈M, (m:ℝ)⁻¹ ≤ 1+log U := calc
    _ ≤ ∑ m∈Icc 1 ⌊U⌋₊,(m:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
    _ = harmonic ⌊U⌋₊ := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_floor_le_one_add_log _ up
  have none : 1∉P := fun h => (bank 1 h).1.ne_one rfl
  have ts : ∑ r∈T,(r:ℝ)⁻¹/log (Zt r)=1/log Z+recip P/log z := by
    rw [sum_insert none]; simp only [Zt,if_pos rfl,Nat.cast_one,inv_one]; congr 1
    rw [recip,sum_div]; exact sum_congr rfl fun q hq => by rw [if_neg (bank q hq).1.ne_one]
  have th : ∑ r∈T,(r:ℝ)⁻¹=1+recip P := by rw [sum_insert none]; simp [recip]
  have tinfo (r) (hr : r∈T) : 0<r ∧ r.Coprime b ∧ (∀ q∈E,¬q∣r) ∧ 1<Zt r ∧ N^(1/5:ℝ)≤Zt r := by
    rcases mem_insert.mp hr with rfl|hp
    · exact ⟨Nat.one_pos,Nat.coprime_one_left _,fun q hq => (pr q hq).not_dvd_one,Z1,L1⟩
    · have pp := (bank r hp).1
      exact ⟨pp.pos,pp.coprime_iff_not_dvd.mpr (bank r hp).2.1,fun q hq h => (bank r hp).2.2 q hq ((Nat.prime_dvd_prime_iff_eq (pr q hq) pp).mp h),by simpa only [Zt,if_neg pp.ne_one] using z1,by simpa only [Zt,if_neg pp.ne_one] using l1⟩
  have mrow := sum_fibers m (S:=S) (K:=M) (fun i h => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (data i h).1.1,Nat.le_floor (data i h).2.1⟩,(data i h).1⟩)
  let A := (1+ε)*H; let G := 2*X/L^D
  have grow (j) (hj : j∈M) : ((S.filter fun i => m i=j).card:ℝ) ≤
      A*(V E j/j)*(1/log Z+recip P/log z)+G*(j:ℝ)⁻¹*(1+recip P) := by
    let F := S.filter (fun i => m i=j)
    have sp := supp j hj; have jp := Nat.pos_of_ne_zero sp.1
    have jc : j.Coprime b := Nat.coprime_of_dvd fun q hq qj qb => (read.head q (Nat.primeFactors_subset_of_mem_factoredNumbers sp (hq.mem_primeFactors qj sp.1))).2 qb
    have split := sum_fibers t (S:=F) (K:=T) (fun i h => mem_insert.mpr (data i (mem_filter.mp h).1).2.2.1)
    rw [split,← ts,← th,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro r hr; obtain ⟨rp,rc,rfree,zz,lb⟩ := tinfo r hr
    let T' := F.filter fun i => t i=r
    have dp := Nat.mul_pos jp rp; have dr : 0<((j*r:ℕ):ℝ) := Nat.cast_pos.mpr dp
    have mx := div_le_self xp (by exact_mod_cast dp : (1:ℝ)≤(j*r:ℕ))
    have sub : T'⊆S := (filter_subset ..).trans (filter_subset ..)
    have hs := two_signs (m:=j) (d:=j*r) (S:=T') (X:=X/(j*r:ℕ)) (L:=L) (lo:=lo) (hi:=hi)
      ⟨read.head,fun i h => read.avoid i (sub h),fun i h => read.den i (sub h)⟩ (jc.mul_left rc) bp dp ep lb zz (div_nonneg xp dr.le) (mx.trans xt) lp ord
      (fun k ke un => cap j k sp (fun q hq qj => ke ▸ (pr q hq).dvd_mul.not.mpr (not_or.mpr ⟨qj,rfree q hq⟩)) un)
      s (fun i h => by
        obtain ⟨hm,tr⟩ := mem_filter.mp h; obtain ⟨hi',mj⟩ := mem_filter.mp hm
        obtain ⟨_,_,_,ps,low,eqn,ub,la,ua⟩ := data i hi'
        rw [mj,tr] at eqn; rw [tr] at low
        have dmax : ((j*r:ℕ):ℝ)*(s i:ℝ)≤X := by exact (by exact_mod_cast eqn : ((j*r:ℕ):ℝ)*(s i:ℝ)=_) |>.le.trans ub
        exact ⟨ps,low,(le_div_iff₀ dr).mpr (by simpa only [mul_comm (s i:ℝ)] using dmax),eqn,la,ua⟩)
    have hn := V_nonneg pr j; have ln := (log_pos zz).le
    apply hs.trans; apply add_le_add
    · calc
        _ ≤ (1+ε)*V E j/b*((b*H)/(j*r:ℕ)/log (Zt r)) := by gcongr
        _ = _ := by dsimp only [A]; rw [Nat.cast_mul]; field_simp
    · apply le_of_eq; dsimp only [G]; rw [Nat.cast_mul]; ring
  have co : 0≤recip P := sum_nonneg fun _ _ => by positivity
  have pos : 0≤1/log Z+recip P/log z := by positivity [log_pos Z1,log_pos z1]
  rw [mrow]; calc
    _ ≤ _ := sum_le_sum grow
    _ = A*(∑ j∈M,V E j/j)*(1/log Z+recip P/log z)+G*(∑ j∈M,(j:ℝ)⁻¹)*(1+recip P) := by simp only [sum_add_distrib,←sum_mul,←mul_sum]
    _ ≤ _ := add_le_add (by exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left em (show 0≤A by dsimp [A]; positivity)) pos).trans_eq (by ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harm (by dsimp [G]; positivity)) (by linarith))

end
end Erdos970.Research.Affine128
