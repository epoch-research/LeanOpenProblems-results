import Submission.Proof.SpecFiscal2
import Submission.Proof.BuildSchedule2

/-! Uniform transfer of cancellation from the unrestricted Möbius function to an
arbitrary prime subset, lastly restoring the factor `n/φ(n)`. All progressions and
all cutoffs in the two hyperbolas use actual floor-rounded natural endpoints. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shelf2
open Restrict30 Filter Finset Real
open scoped ArithmeticFunction.Moebius Classical
noncomputable section

private lemma frac_half {v : ℝ} (hv : 4 ≤ v) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2/v^a + 2/v^b ≤ 1 := by
  have h (n : ℕ) (hn : n≠0) : 2/v^n ≤ 1/2 := by
    have hp : 4 ≤ v^n := hv.trans (le_self_pow₀ (by linarith) hn)
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  linarith only [h a ha,h b hb]

private lemma budget {v Z k a b : ℝ} (hv : 4 ≤ v) (hZ : 0 ≤ Z) (hk : 0 ≤ k) (hkv : k ≤ v)
    (ha : a ≤ 2*v^100) (hb : b ≤ v^6) :
    (Z/v^150)*a+(2*k*Z/v^44)*b ≤ Z/v^35 := by
  have hv0 : 0 < v := by linarith
  calc _ ≤ (Z/v^150)*(2*v^100)+(2*k*Z/v^44)*(v^6) := by gcongr
       _ ≤ (Z/v^150)*(2*v^100)+(2*v*Z/v^44)*(v^6) := by gcongr
       _ = (Z/v^35)*(2/v^15+2/v^2) := by field_simp
       _ ≤ (Z/v^35)*1 := mul_le_mul_of_nonneg_left (frac_half hv (by decide) (by decide)) (by positivity)
       _ = _ := mul_one _

private lemma dyad_div {x y m : ℕ} (hm : 0 < m) (hy : y ≤ 2*x) :
    y/m ≤ 2*(x/m)+1 := by
  have hc := Nat.lt_mul_div_succ x hm
  have ho : 2*x < (2*(x/m)+2)*m := by nlinarith only [hc]
  have he := (Nat.div_lt_iff_lt_mul hm).2 (hy.trans_lt ho)
  omega

/-- The arbitrary log power in the unrestricted estimate pays for both the
shortness of the original interval and the full modulus. -/
private lemma first_price {v H : ℝ} {x q d b z F K : ℕ}
    (hv : 4 ≤ v) (hL : log x = v^100) (hh : 0 ≤ H)
    (hd : 0<d) (hb : 0<b) (hq : 0<q) (hQ : (q:ℝ) ≤ (log x)^K)
    (hU : (x:ℝ)/(log x)^F ≤ H) (hz : (z:ℝ) ≤ (x:ℝ)/((d:ℝ)*b))
    (hl : v^4 ≤ log z) :
    (z:ℝ)/(log z)^(100*(F+K+2)) ≤ (H/((q:ℝ)*d)/v^150)/b := by
  have hv0 : 0 < v := by linarith
  have hv1 : 1 ≤ v := by linarith
  have hvz : v ≤ log z := (le_self_pow₀ hv1 (by decide:4≠0)).trans hl
  have hl0 : 0 < log z := hv0.trans_le hvz
  rw [hL,←pow_mul] at hQ hU
  have hU' := (div_le_iff₀ (by positivity)).mp hU
  have hmain : (x:ℝ)*(q:ℝ)*v^150 ≤ H*(log z)^(100*(F+K+2)) := by
    calc _ ≤ (H*v^(100*F))*v^(100*K)*v^150 := by gcongr
         _ = H*v^(100*F+100*K+150) := by rw [pow_add,pow_add]; ring
         _ ≤ H*v^(100*(F+K+2)) := by gcongr; omega
         _ ≤ H*(log z)^(100*(F+K+2)) := by gcongr
  calc _ ≤ (x/((d:ℝ)*b))/(log z)^(100*(F+K+2)) := by gcongr
       _ ≤ _ := by
         have hd' : (0:ℝ)<d := by exact_mod_cast hd
         have hb' : (0:ℝ)<b := by exact_mod_cast hb
         have hq' : (0:ℝ)<q := by exact_mod_cast hq
         field_simp [ne_of_gt hv0, ne_of_gt hl0]
         simpa only [mul_comm H] using hmain

private lemma log_unit {x : ℕ} {v : ℝ} (hv : v = (log x)^(0.01:ℝ)) (n : ℕ) :
    v^n = (log x)^((0.01:ℝ)*n) := by
  rw [hv,←rpow_natCast,←rpow_mul (log_natCast_nonneg _)]

/-- Finite weighted transfer on any fiscal pack and any individual dyadic cell. -/
theorem consume {x y q N F K : ℕ} {v k : ℝ}
    (hvdef : v=(log x)^(0.01:ℝ)) (hv : 4 ≤ v) (hk : 0 < k) (hkv : k ≤ v)
    (hxy : x ≤ y) (hy : y ≤ 2*x) (hq : 0<q) (hQ : (q:ℝ) ≤ (log x)^K)
    (hU : (x:ℝ)/(log x)^F ≤ (y:ℝ)-x)
    (P : Pack x y q N v) (S : Set ℕ) (r : (ZMod q)ˣ)
    (Hfull : ∀ z≥N, (q:ℝ) ≤ (log z)^(100*K) → ∀ (u : (ZMod q)ˣ) (z' : ℕ), z ≤ z' → z' ≤ 2*z+1 →
      |∑ n∈ap z z' u, ((μ n:ℤ):ℝ)| ≤ (z:ℝ)/(log z)^(100*(F+K+2)))
    (Hthin : ∀ S' : Set ℕ, Thin S' x q k ∨ Thin S'ᶜ x q k) :
    |∑ n∈ap x y r,mu S n*((n:ℝ)/n.totient)| ≤ ((y:ℝ)-x)/((q:ℝ)*(log x)^(0.25:ℝ)) := by
  let H := (y:ℝ)-x
  have hH : 0 ≤ H := sub_nonneg.mpr (Nat.cast_le.mpr hxy)
  have hv0 : 0 < v := by linarith
  have hv1 : 1 ≤ v := by linarith
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hL : log x = v^100 := by rw [log_unit hvdef 100]; norm_num
  have hv44 : (log x)^(0.44:ℝ) = v^44 := by rw [log_unit hvdef 44]; norm_num
  have hv25 : (log x)^(0.25:ℝ) = v^25 := by rw [log_unit hvdef 25]; norm_num
  let A := H/((q:ℝ)*v^35)
  have hdA : 0 ≤ A := by dsimp [A]; positivity
  have hsmall (d:ℕ) (hd:d∈Ioc 0 P.D) (u:(ZMod q)ˣ) :
      |∑ t∈ap (x/d) (y/d) u, mu (S \ (d.primeFactors : Set ℕ)) t| ≤ A/d := by
    let S' := S \ (d.primeFactors : Set ℕ)
    let Z := H / ((q:ℝ)*d)
    have hd0 := (mem_Ioc.mp hd).1
    have hd' : (0:ℝ)<d := Nat.cast_pos.2 hd0
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    have hAZ : A/(d:ℝ)=Z/v^35 := by dsimp [A,Z]; ring
    let α := Z/v^150
    let γ := 2*k*Z/v^44
    have hα : 0≤α := by dsimp [α]; positivity
    have hγ : 0≤γ := by dsimp [γ]; positivity
    have first (b:ℕ) (hb:b∈Ioc 0 (P.B d)) (u':(ZMod q)ˣ) :
        |∑ t∈ap ((x/d)/b) ((y/d)/b) u', ((μ t:ℤ):ℝ)| ≤ α/b := by
      have hb0 := (mem_Ioc.mp hb).1
      obtain ⟨hz,hl⟩ := P.first d hd b hb
      have hvz := (le_self_pow₀ hv1 (by decide:4≠0)).trans hl
      have hQ' : (q:ℝ) ≤ (log ((x/d)/b:ℕ))^(100*K) := by
        rw [hL,←pow_mul] at hQ
        exact hQ.trans (pow_le_pow_left₀ hv0.le hvz _)
      apply (Hfull _ hz hQ' u' _ (Nat.div_le_div_right (Nat.div_le_div_right hxy)) ?_).trans
      · apply first_price hv hL hH hd0 hb0 hq hQ hU _ hl
        rw [Nat.div_div_eq_div_mul]; simpa only [Nat.cast_mul] using Nat.cast_div_le (α:=ℝ) (m:=x) (n:=d*b)
      · simpa only [Nat.div_div_eq_div_mul] using dyad_div (Nat.mul_pos hd0 hb0) hy
    have tail (R:Set ℕ) (htn : Thin R x q k) (t:ℕ) (ht:t∈Ioc 0 P.T) (u':(ZMod q)ˣ) :
        (((ap ((x/d)/t) ((y/d)/t) u').filter (All R)).card:ℝ) ≤ γ/t := by
      obtain ⟨h₁,h₂⟩ := P.second d hd t ht
      apply (htn _ _ u' h₁).trans
      rw [hv44]
      calc _ ≤ k*(2*H/((d:ℝ)*t))/((q:ℝ)*v^44) := by gcongr
           _ = γ/t := by dsimp [γ,Z]; ring
    have hbudget := budget hv hZ hk.le hkv (P.logB d hd) P.logT
    rw [hAZ]
    rcases Hthin S' with ht | ht
    · have hh1 := tail S' ht 1 (mem_Ioc.mpr ⟨by decide,P.tpos⟩) u
      simp only [Nat.div_one,Nat.cast_one,div_one] at hh1
      apply (direct S' u).trans hh1 |>.trans
      apply le_trans _ hbudget
      change γ ≤ α*(1+log (P.B d))+γ*(1+log P.T)
      have h := log_natCast_nonneg (P.B d); have h' := log_natCast_nonneg P.T
      nlinarith only [mul_nonneg hα (show 0≤1+log (P.B d) by linarith),mul_nonneg hγ h']
    · exact (transfer S' u hα hγ (P.cover d hd) first (tail _ ht)).trans hbudget
  have hwt := weighted_transfer S r P.dpos hdA hsmall
  rw [hv25]
  apply hwt.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left P.logD hdA) P.sqrtTail)
  change (H/((q:ℝ)*v^35))*v^4+H/((q:ℝ)*v^30) ≤ H/((q:ℝ)*v^25)
  calc _ = (H/((q:ℝ)*v^25))*(1/v^6+1/v^5) := by field_simp
       _ ≤ (H/((q:ℝ)*v^25))*(2/v^6+2/v^5) := by gcongr <;> norm_num
       _ ≤ (H/((q:ℝ)*v^25))*1 := mul_le_mul_of_nonneg_left (frac_half hv (by decide) (by decide)) (by positivity)
       _ = _ := mul_one _

/-- Uniform relative estimate for all prime subsets and all primitive classes on
all logarithmically short intervals. Only unrestricted dyadic cancellation and the
rich-shelf alternative are analytic inputs. -/
theorem weighted (hfull : Full) (hshelf : Shelves) (F K : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ y q : ℕ, x ≤ y → y ≤ 2*x → 0<q → (q:ℝ) ≤ (log x)^K →
      (x:ℝ)/(log x)^F ≤ (y:ℝ)-x → ∀ (S : Set ℕ) (r : (ZMod q)ˣ),
      |∑ n∈ap x y r,mu S n*((n:ℝ)/n.totient)| ≤ ((y:ℝ)-x)/((q:ℝ)*(log x)^(0.25:ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hfull (100*K) (100*(F+K+2)))
  obtain ⟨k,hk,hs⟩ := hshelf K
  have htop : Tendsto (fun x : ℕ ↦ (log x)^(0.01:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0<(0.01:ℝ))).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [pack_eventually F K N,hs,htop.eventually_ge_atTop k,htop.eventually_ge_atTop 4]
    with x hP hthin hkv hv
  intro y q hxy hy hq hQ hU S r
  obtain ⟨P⟩ := hP _ _ hxy hy hq hQ hU
  exact consume rfl hv hk hkv hxy hy hq hQ hU P S r (fun z hz hzq ↦ hN z hz q hq hzq) (hthin q hq hQ)

end
end Erdos970.Shelf2
