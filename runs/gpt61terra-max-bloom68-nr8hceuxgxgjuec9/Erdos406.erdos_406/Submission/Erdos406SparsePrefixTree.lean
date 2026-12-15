import Submission.Erdos406SparseFour

/-!
A generic, nonregular 3-adic prefix-tree certificate for exponents with a
bounded ternary digit sum.  A finite empty prefix tree, together with a
symbolic stable-tail lemma, can rule out an infinite family of exponents.
This file makes no assertion about the unrestricted Erdős problem.
-/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace Erdos406SparsePrefixTree
open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseCertificates Erdos406SparseObstructions Erdos406Normalized
open Erdos406SparseThree

/-- Digit sum in the lowest `k` trits, with high zeros added. -/
def weight (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => n % 3 + weight (n/3) k

lemma weight_succ (n k : ℕ) :
    weight n (k+1) = weight n k + (n/3^k)%3 := by
  induction k generalizing n with
  | zero => simp [weight]
  | succ k ih =>
    change n%3 + weight (n/3) (k+1) =
      (n%3 + weight (n/3) k) + (n/3^(k+1))%3
    rw [ih (n/3)]
    have hdiv : (n / 3) / 3^k = n / 3^(k+1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
      congr 1
      ring
    rw [hdiv]
    omega

lemma weight_zero (k : ℕ) : weight 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [weight, ih]

/-- Every padded prefix costs at most the ordinary ternary digit sum. -/
theorem weight_le_digit_sum (n k : ℕ) :
    weight n k ≤ (Nat.digits 3 n).sum := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [weight_zero]
    · cases k with
      | zero => simp [weight]
      | succ k =>
        have hd := Nat.digits_def' (by decide : 1 < 3) hn
        have hrec := ih (n/3) (Nat.div_lt_self hn (by decide)) k
        rw [hd]
        simp only [List.sum_cons, weight]
        omega

/-- Adding the next digit to the low prefix of `n`. -/
lemma residue_step (n k : ℕ) :
    n % 3^(k+1) = n % 3^k + ((n/3^k)%3)*3^k := by
  let p := 3^k
  have hdvd : p ∣ p*3 := dvd_mul_right p 3
  have hm := Nat.mod_mod_of_dvd n hdvd
  have hq := Nat.mod_mul_right_div_self n p 3
  have hs := Nat.mod_add_div (n%(p*3)) p
  rw [hm, hq] at hs
  have hh : n % (p*3) = n%p + (n/p)%3*p := by nlinarith [hs]
  simpa [p, pow_succ] using hh

structure Row where
  r : ℕ
  cost : ℕ
  deriving DecidableEq, Repr

/-- Test is indexed by the zero-based new digit position. -/
def next (B k : ℕ) (test : ℕ → ℕ → Bool) (xs : List Row) : List Row :=
  xs.flatMap fun s => [0,1,2].filterMap fun d =>
    let r := s.r+d*3^k
    let c := s.cost+d
    if (k > 0 || d > 0) && c ≤ B && test k r then some ⟨r,c⟩ else none

def tree (B : ℕ) (test : ℕ → ℕ → Bool) : ℕ → List Row
  | 0 => [⟨0,0⟩]
  | k+1 => next B k test (tree B test k)

/-- Completeness: every unit-prefix whose digits pass the tests and whose
padded digit costs are bounded occurs in the computed tree. -/
theorem mem_tree (B R n : ℕ) (test : ℕ → ℕ → Bool)
    (hnunit : n%3 ≠ 0) (hcost : ∀ k ≤ R, weight n k ≤ B)
    (hpass : ∀ k < R, test k (n%3^(k+1)) = true) :
    (⟨n%3^R,weight n R⟩ : Row) ∈ tree B test R := by
  induction R with
  | zero => simp [tree, weight, Nat.mod_one]
  | succ R ih =>
    have hi : (⟨n%3^R,weight n R⟩ : Row) ∈ tree B test R :=
      ih (fun k hk => hcost k (by omega)) (fun k hk => hpass k (by omega))
    let d := (n/3^R)%3
    have hd : d < 3 := Nat.mod_lt _ (by decide)
    have hdmem : d ∈ [0,1,2] := by interval_cases d <;> simp_all
    have hdpos : R > 0 ∨ d > 0 := by
      by_cases hr : R = 0
      · right
        subst R
        dsimp [d]
        simp only [pow_zero, Nat.div_one]
        omega
      · exact Or.inl (Nat.pos_of_ne_zero hr)
    have hc : weight n R + d ≤ B := by
      have hh := hcost (R+1) (by omega)
      rw [weight_succ] at hh
      simpa [d] using hh
    have ht : test R (n%3^R+d*3^R) = true := by
      have hh := hpass R (by omega)
      rw [residue_step n R] at hh
      simpa [d] using hh
    rw [tree]
    apply List.mem_flatMap.mpr
    refine ⟨⟨n%3^R,weight n R⟩, hi, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨d,hdmem,?_⟩
    have he := residue_step n R
    have hw := weight_succ n R
    simp [hdpos, hc, ht, ← he, ← hw, d]
    exact ⟨hcost (R+1) (by omega), hpass R (by omega)⟩

/-- An empty tree eliminates every possible infinite continuation. -/
theorem empty_tree_forbids (B R n : ℕ) (test : ℕ → ℕ → Bool)
    (hempty : (tree B test R).isEmpty = true) (hnunit : n%3 ≠ 0)
    (hcost : (Nat.digits 3 n).sum ≤ B)
    (hpass : ∀ k < R, test k (n%3^(k+1)) = true) : False := by
  have hm := mem_tree B R n test hnunit
    (fun k _ => (weight_le_digit_sum n k).trans hcost) hpass
  have he : tree B test R = [] := List.isEmpty_iff.mp hempty
  simp [he] at hm

/-- The new output trit, using verified modular exponentiation. -/
def lowTest (a v k n : ℕ) : Bool :=
  (GKPCarry.powMod 4 (a + 3^v*n) (3^(v+k+2)) / 3^(v+k+1)) % 3 ≤ 1

/-- A Cantor power passes every low test for every exponent prefix. -/
theorem low_test_pass (a v k n : ℕ)
    (hc : Cantor (4^(a+3^v*n))) :
    lowTest a v k (n%3^(k+1)) = true := by
  have hn : n ≡ n%3^(k+1) [MOD 3^(k+1)] := by
    change n%3^(k+1) = (n%3^(k+1))%3^(k+1)
    simp
  have hscaled := (hn.mul_left' (3^v)).add_left a
  have hcong : a+3^v*n ≡ a+3^v*(n%3^(k+1)) [MOD 3^(v+k+1)] := by
    simpa [pow_add, Nat.add_assoc] using hscaled
  have hp := four_pow_congr hcong
  have hp' : 4^(a+3^v*n)%3^(v+k+2) =
      4^(a+3^v*(n%3^(k+1)))%3^(v+k+2) := by
    simpa [Nat.ModEq, Nat.add_assoc] using hp
  have hgood := cantor_mod_pow (4^(a+3^v*n)) (v+k+2) hc
  rw [hp'] at hgood
  have hd := cantor_digit _ (v+k+1) hgood
  simpa [lowTest, GKPCarry.powMod_eq_pow_mod] using hd

/-- A checked low-valuation tree certifies all higher input digits at once. -/
theorem low_tree_forbids (a v B R n : ℕ)
    (hempty : (tree B (lowTest a v) R).isEmpty = true)
    (hnunit : n%3 ≠ 0) (hcost : (Nat.digits 3 n).sum ≤ B) :
    ¬ Cantor (4^(a+3^v*n)) := by
  intro hc
  apply empty_tree_forbids B R n (lowTest a v) hempty hnunit hcost
  intro k _
  exact low_test_pass a v k n hc

lemma digit_of_mod (x k R : ℕ) (h : k+1 ≤ R) :
    ((x%3^R)/3^k)%3 = (x/3^k)%3 := by
  have hdvd : 3^(k+1) ∣ 3^R := Nat.pow_dvd_pow 3 h
  have hm := Nat.mod_mod_of_dvd x hdvd
  have he : 3^(k+1) = 3^k*3 := by rw [pow_succ]
  have hdiv := congrArg (fun z : ℕ => z/3^k) hm
  rw [he, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at hdiv
  exact hdiv

/-- Stable 3-adic linear test. -/
def highTest (A k n : ℕ) : Bool := ((A*n / 3^k)%3 ≤ 1)

theorem high_test_pass (A R k n : ℕ) (hk : k < R)
    (hc : Cantor ((A*n)%3^R)) :
    highTest A k (n%3^(k+1)) = true := by
  have hprefix : (A*(n%3^(k+1)))%3^(k+1) = (A*n)%3^(k+1) := by
    simp [Nat.mul_mod]
  have hd := congrArg (fun x : ℕ => (x/3^k)%3) hprefix
  rw [digit_of_mod _ _ _ (by omega), digit_of_mod _ _ _ (by omega)] at hd
  have hg := cantor_digit _ k hc
  rw [digit_of_mod _ _ _ (by omega)] at hg
  simp only [highTest, decide_eq_true_eq]
  omega

/-- The stable tree is valid for every valuation above the depth threshold. -/
theorem high_tree_forbids (a B R C v n : ℕ)
    (hR : 0 < R) (hv : R-1 ≤ v) (ha : 4^a < 3^(v+1))
    (hQ : Q (R-1) % 3^R = C)
    (hempty : (tree B (highTest (4^a*C)) R).isEmpty = true)
    (hnunit : n%3 ≠ 0) (hcost : (Nat.digits 3 n).sum ≤ B) :
    ¬ Cantor (4^(a+3^v*n)) := by
  intro hc
  have he := normalized_quotient v n a R (by omega) ha
  have hstable := Q_stable R (R-1) v (by omega) hv
  have hconst : Q (R-1) ≡ C [MOD 3^R] := by
    change Q (R-1)%3^R = C%3^R
    rw [hQ]
    have hlt : C < 3^R := by rw [← hQ]; exact Nat.mod_lt _ (by positivity)
    exact (Nat.mod_eq_of_lt hlt).symm
  have hmul := ((hstable.trans hconst).mul_right n).mul_left (4^a)
  have htrunc : (4^(a+3^v*n) / 3^(v+1))%3^R = (4^a*C*n)%3^R := by
    calc
      _ = (4^a*(Q v*n))%3^R := he
      _ = (4^a*(C*n))%3^R := hmul
      _ = _ := by rw [mul_assoc]
  have hgood : Cantor ((4^a*C*n)%3^R) := by
    rw [← htrunc]
    exact cantor_mod_pow _ R (cantor_div_pow _ _ hc)
  apply empty_tree_forbids B R n (highTest (4^a*C)) hempty hnunit hcost
  intro k hk
  exact high_test_pass (4^a*C) R k n hk hgood

#print axioms mem_tree
#print axioms low_tree_forbids
#print axioms high_tree_forbids
end Erdos406SparsePrefixTree
