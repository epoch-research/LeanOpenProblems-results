import Submission.Proof.SmallAP128Bands

/-! Abel reweighting on the log-exponent band. We compare the class with
all primes, so the constant term cancels before Abel summation. -/
namespace Erdos970.Research.SmallAP128
open Finset Real Filter
open scoped Classical Topology
noncomputable section

def classCoeff {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime then ((if (n:ZMod q)=a then (q.totient:ℝ) else 0)-1)*(log n/(n:ℝ)) else 0

private theorem classCoeff_prefix {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (m : ℕ) :
    |∑ n∈Ioc 0 m,classCoeff a n| ≤ headCost q + Brun.Edge.primeLogBound := by
  have eqn : (∑ n∈Ioc 0 m,classCoeff a n) = (q.totient:ℝ)*primeLogClass m a - ∑ p∈Nat.primesLE m,log (p:ℝ)/p := by
    rw [primeLogClass,sum_filter,mul_sum,←sum_sub_distrib,show Nat.primesLE m=(Ioc 0 m).filter Nat.Prime by ext p; simp only [Nat.mem_primesLE,mem_filter,mem_Ioc];exact ⟨fun ⟨h,pr⟩ => ⟨⟨pr.pos,h⟩,pr⟩,fun ⟨⟨_,h⟩,pr⟩ => ⟨h,pr⟩⟩, sum_filter]
    apply sum_congr rfl; intro n _; by_cases h : n.Prime <;> by_cases v : (n:ZMod q)=a <;> simp [classCoeff,h,v,sub_mul]
  have big := AP_log_estimate (X:=max m 1) ha (le_max_right ..)
  have plain := Brun.Edge.prime_log_prefix_estimate (t:=((max m 1:ℕ):ℝ)) (Nat.one_le_cast.mpr (le_max_right ..))
  rw [Nat.floor_natCast] at plain
  rcases Nat.eq_zero_or_pos m with rfl|mp
  · simpa [eqn,primeLogClass] using add_nonneg ((abs_nonneg _).trans big) Brun.Edge.primeLogBound_pos.le
  · rw [max_eq_left mp] at big plain; rw [eqn]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp big).1,(abs_le.mp plain).2],by linarith only [(abs_le.mp big).2,(abs_le.mp plain).1]⟩

/-- Fully quantitative reciprocal norm, uniform in each unit and both endpoints, valid for any modulus. -/
theorem AP_recip_band {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {m n : ℕ} (hm : 2 ≤ m) (mn : m≤n) :
    |(q.totient:ℝ)*(∑ p∈classBand a m n,(p:ℝ)⁻¹) - log (log n / log m)| ≤
      (2*(headCost q+Brun.Edge.primeLogBound)+Brun.Edge.primeReciprocalConst)/log m := by
  let C := headCost q + Brun.Edge.primeLogBound
  let f := classCoeff a
  let j := fun i : ℕ => m+1+i
  let z := fun i : ℕ => ((f (j i)):ℂ)
  have part (k : ℕ) : ‖∑ i∈range k,z i‖ ≤ 2*C := by
    rw [show ∑ i∈range k,z i = ((∑ i∈Ioc m (m+k),f i:ℝ):ℂ) by
      rw [Complex.ofReal_sum]; apply sum_nbij' j (fun i : ℕ => i-(m+1))
      · intro i hi; simp only [mem_range] at hi; dsimp [j]; exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro i hi; simp only [mem_Ioc] at hi; exact mem_range.mpr (by omega)
      · intro _ _; dsimp [j]; omega
      · intro _ hi; simp only [mem_Ioc] at hi; dsimp [j]; omega
      · intro _ _; rfl, Complex.norm_real,Real.norm_eq_abs]
    have eqn := sum_Ioc_consecutive f (Nat.zero_le m) (Nat.le_add_right m k)
    have up := classCoeff_prefix ha (m+k); have lo := classCoeff_prefix ha m
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp up).1,(abs_le.mp lo).2,eqn],by linarith only [(abs_le.mp up).2,(abs_le.mp lo).1,eqn]⟩
  let W := fun i : ℕ => (log (j i))⁻¹
  have jl (i : ℕ) : m≤j i := by dsimp [j]; omega
  have ml : 1<(m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hj (i : ℕ) : 1<(j i:ℝ) := ml.trans_le (Nat.cast_le.mpr (jl i))
  have wa : Antitone W := fun k h le => inv_anti₀ (log_pos (hj k)) (log_le_log (zero_lt_one.trans (hj k)) (Nat.cast_le.mpr (by dsimp [j]; omega)))
  have ab := abel_cap (w:=W) (z:=z) (fun i => inv_nonneg.mpr (log_pos (hj i)).le) wa part (n-m)
  let S := Nat.primesLE n \ Nat.primesLE m
  have formula : (∑ i∈range (n-m),W i • z i) = (((q.totient:ℝ)*(∑ p∈classBand a m n,(p:ℝ)⁻¹) -∑ p∈S,(p:ℝ)⁻¹:ℝ):ℂ) := by
    calc _ = ∑ k∈Ioc m n, (((log k)⁻¹*f k:ℝ):ℂ) := by
              apply sum_nbij' j (fun k : ℕ => k-(m+1))
              · intro i hi; simp only [mem_range] at hi; exact mem_Ioc.mpr ⟨by dsimp [j]; omega,by dsimp [j]; omega⟩
              · intro k hk; simp only [mem_Ioc] at hk; exact mem_range.mpr (by omega)
              · intro _ _; dsimp [j]; omega
              · intro _ hi; simp only [mem_Ioc] at hi; dsimp [j]; omega
              · intro i _; simp [W,z,Complex.real_smul]
         _ = _ := by
              rw [←Complex.ofReal_sum]
              congr 1
              dsimp only [S,classBand]
              rw [sum_filter,mul_sum,←sum_sub_distrib,Brun.Edge.primesLE_sdiff_eq_filter_Ioc,sum_filter]
              refine sum_congr rfl fun p _ => ?_
              by_cases hp : p.Prime <;> by_cases he : (p:ZMod q)=a <;> simp [f,classCoeff,hp,he,sub_mul,div_eq_mul_inv] <;>
                field_simp [(log_pos (Nat.one_lt_cast.mpr hp.one_lt)).ne']
  rw [formula,Complex.norm_real,Real.norm_eq_abs] at ab
  have nn : 0≤2*C := (norm_nonneg _).trans (part 0)
  have ub := ab.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (log_pos ml) (log_le_log (zero_lt_one.trans ml) (Nat.cast_le.mpr (jl 0)))) nn)
  have plain := Brun.Edge.prime_reciprocal_interval_bound_nat hm mn
  apply abs_le.mpr; dsimp only [S,C] at ub
  rw [add_div]; simp only [←div_eq_inv_mul] at ub
  constructor <;> linarith only [(abs_le.mp plain).1,(abs_le.mp plain).2,(abs_le.mp ub).1,(abs_le.mp ub).2]

end
end Erdos970.Research.SmallAP128
