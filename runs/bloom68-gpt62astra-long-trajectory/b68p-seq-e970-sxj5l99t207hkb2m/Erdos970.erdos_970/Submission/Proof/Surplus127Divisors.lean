import Submission.Proof.Supply126Period
import Submission.Proof.SharpCost
import Submission.Proof.ClassSmooth126Raw

/-! Literal numerical monomials of a flat Selberg column. All indicators here
are on the *same* translated integer; collection is by divisor, not by column. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 Brun Brun.Sharp
noncomputable section

def sign (d : ℕ) : ℝ := (-1:ℝ)^d.primeFactors.card
def single (j d : ℕ) : ℝ := sign d * d / j.totient
def flat (J : Finset ℕ) (d : ℕ) : ℝ := ∑ j ∈ J with d ∣ j, single j d
def divs (J : Finset ℕ) := J.biUnion Nat.divisors
def hit (n d : ℕ) : ℝ := if d ∣ n then 1 else 0
def dist (R : ℕ) (x : ℤ) : ℕ := ((R:ℤ)-x).natAbs

theorem test_iff (R d : ℕ) (x : ℤ) : (x:ZMod d)=(R:ZMod d) ↔ d ∣ dist R x := by
  simpa only [Int.cast_natCast,dist,← Int.natCast_dvd_natCast,Int.dvd_natAbs] using ZMod.intCast_eq_intCast_iff_dvd_sub x (R:ℤ) d

theorem hit_lcm (n d e : ℕ) : hit n d * hit n e = hit n (d.lcm e) := by
  by_cases h : d ∣ n <;> by_cases k : e ∣ n <;> simp [hit,Nat.lcm_dvd_iff,h,k]

theorem divisor_sum {j : ℕ} (hj : Squarefree j) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ d ∈ j.divisors, f d = ∑ A ∈ j.primeFactors.powerset, f (denom A) := by
  symm
  apply sum_bij' (fun A _ => denom A) (fun d _ => d.primeFactors)
  · intro A hA; apply Nat.mem_divisors.mpr; refine ⟨?_,hj.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hj]; exact prod_dvd_prod_of_subset A _ id (mem_powerset.mp hA)
  · intro d hd; exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hj.ne_zero)
  · intro A hA; exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hp)
  · intro d hd; exact Nat.prod_primeFactors_of_squarefree (hj.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intros; rfl

theorem abs_single (j d : ℕ) : |single j d| = (d:ℝ)/j.totient := by simp [single, sign,abs_mul,abs_div,abs_pow]

theorem Xterm_expansion {j : ℕ} (hj : Squarefree j) (n : ℕ) :
    Xterm (· ∣ n) j = ∑ d ∈ j.divisors, single j d * hit n d := by
  classical
  unfold Xterm; rw [prod_mul_distrib, ← wt,← weight_support hj, divisor_sum hj]
  trans (∏ p ∈ j.primeFactors, (1+(if p ∣ n then -(p:ℝ) else 0))) * (j.totient:ℝ)⁻¹
  · congr 1; apply prod_congr rfl; intro p _
    by_cases h : p ∣ n <;> simp [h,sub_eq_add_neg]
  rw [prod_one_add,sum_mul]; apply sum_congr rfl; intro A hA
  have pr {p : ℕ} (hp : p ∈ A) := Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hp)
  have hd : (∀ p ∈ A, p ∣ n) ↔ denom A ∣ n := ⟨prod_primes_dvd n (fun _ hp => (pr hp).prime),fun h _ hp => (dvd_prod_of_mem id hp).trans h⟩
  have pf : (denom A).primeFactors = A := Nat.primeFactors_prod fun _ hp => pr hp
  simp only [prod_ite_zero,hd,single,sign,pf,hit]; split_ifs <;> simp only [mul_zero,zero_mul,mul_one]
  rw [prod_neg,denom,Nat.cast_prod]; ring

theorem Xterm_mul {a b : ℕ} (cp : a.Coprime b) (tst : ℕ → Prop) :
    Xterm tst (a*b) = Xterm tst a * Xterm tst b := by
  classical
  rw [Xterm,Xterm,Xterm,cp.primeFactors_mul,prod_union cp.disjoint_primeFactors]

theorem regroup {J U : Finset ℕ} (sub : divs J ⊆ U) (sf : ∀ j ∈ J, Squarefree j) (g : ℕ → ℝ) :
    ∑ j ∈ J, ∑ d ∈ j.divisors, single j d * g d = ∑ d ∈ U, flat J d * g d := by
  simp only [flat,sum_mul]; apply sum_comm'
  intro j d; simp only [mem_filter,Nat.mem_divisors,and_comm, and_left_comm, and_assoc]
  constructor
  · rintro hh; have hj : j ∈ J := by tauto
    have hd : d ∣ j := by tauto
    have hm := sub (mem_biUnion.mpr ⟨j,hj,Nat.mem_divisors.mpr ⟨hd,(sf j hj).ne_zero⟩⟩); tauto
  · rintro hh; have hj : j ∈ J := by tauto
    have := (sf j hj).ne_zero; tauto

theorem score_flat {J U : Finset ℕ} (sub : divs J ⊆ U) (sf : ∀ j ∈ J, Squarefree j) (n : ℕ) :
    ∑ j ∈ J, Xterm (· ∣ n) j = ∑ d ∈ U, flat J d * hit n d :=
  (sum_congr rfl fun j hj => Xterm_expansion (sf j hj) n).trans (regroup sub sf _)

/-- A single CRT installation for an arbitrary *finite* set of prime digits.
Include every owner in this set before applying the row bounds. -/
theorem global_lift (U : Finset ℕ) (pr : ∀ s ∈ U, Nat.Prime s) (ρ : (s : ℕ) → ZMod s) :
    ∃ R : ℕ, R < denom U ∧ ∀ s ∈ U, (R:ZMod s)=ρ s := by
  let a (s : ℕ) := (ρ s).val
  let u := Nat.chineseRemainderOfFinset a id U (fun s hs => (pr s hs).ne_zero)
    (fun s hs t ht h => (Nat.coprime_primes (pr s hs) (pr t ht)).mpr h)
  refine ⟨u.val,Nat.chineseRemainderOfFinset_lt_prod _ _ _ _,fun s hs => ?_⟩
  let _ : NeZero s := ⟨(pr s hs).ne_zero⟩
  exact ((ZMod.natCast_eq_natCast_iff ..).mpr (u.property s hs)).trans (ZMod.natCast_zmod_val _)

end
end Erdos970.Research.Surplus127
