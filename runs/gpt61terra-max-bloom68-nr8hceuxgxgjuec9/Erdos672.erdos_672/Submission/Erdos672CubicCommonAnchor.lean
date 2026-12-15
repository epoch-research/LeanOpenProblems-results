import Submission.Erdos672CubicDescent

/-!
# Common-anchor obstruction modulo a multiple of three

This file uses only the independently proved cubic descent and Mathlib.  In
particular it does not import the Erdős specification.  Its row hypotheses
are explicit: it does not assert that arbitrary hypothetical witnesses have
one common center.
-/

open scoped BigOperators

namespace Erdos672CubicCommonAnchor

open Erdos672CubicDescent

/-- A natural number whose prime valuations all vanish modulo 3 is a cube. -/
theorem cube_of_prime_valuation_congruences {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p.Prime → (padicValNat p n : ZMod 3) = 0) : ∃ z : ℕ, n=z^3 := by
  let z := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 3)
  refine ⟨z, ?_⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 3))^3 := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hd : 3 ∣ n.factorization p := by
        rw [Nat.factorization_def _ hprime]
        exact (ZMod.natCast_eq_zero_iff _ 3).mp (h p hprime)
      rw [← pow_mul, Nat.mul_comm, Nat.mul_div_cancel' hd]
    _ = z^3 := by simp only [z, Finset.prod_pow]

/-- Prime valuations of a nonzero finite product add, modulo 3. -/
theorem valuation_product_mod_three {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) (hp : p.Prime) :
    (padicValNat p (∏ i ∈ s, f i) : ZMod 3) =
      ∑ i ∈ s, (padicValNat p (f i) : ZMod 3) := by
  have hv := Nat.factorization_prod_apply (p:=p) hf
  simp only [Nat.factorization_def _ hp] at hv
  simpa only [Nat.cast_sum] using congrArg (fun x : ℕ => (x : ZMod 3)) hv

/-- Every row is zero or has the indicated common center, away from the
center itself. The center valuation need not satisfy any additional equation. -/
def CommonAnchorRows (n d k j m : ℕ) : Prop :=
  ∀ p, p.Prime →
    (∀ i < k, (padicValNat p (n+i*d) : ZMod m) = 0) ∨
    (∀ i < k, i ≠ j → (padicValNat p (n+i*d) : ZMod m) =
      (padicValNat p (Nat.dist i j) : ZMod m))

/-- A selection of off-center terms has cube product if the product of its
index distances is a cube and all prime rows are zero or have this center. -/
theorem selected_product_cube_of_common_anchor {ι : Type*} (s : Finset ι)
    (idx : ι → ℕ) (n d k j r : ℕ) (hn : 0 < n)
    (hrows : CommonAnchorRows n d k j 3)
    (hoff : ∀ i ∈ s, idx i < k ∧ idx i ≠ j)
    (hdist : (∏ i ∈ s, Nat.dist (idx i) j) = r^3) :
    ∃ q : ℕ, (∏ i ∈ s, (n+idx i*d)) = q^3 := by
  have hF : ∀ i ∈ s, n+idx i*d ≠ 0 := by
    intro i hi
    omega
  have hD : ∀ i ∈ s, Nat.dist (idx i) j ≠ 0 := by
    intro i hi
    exact (Nat.dist_pos_of_ne (hoff i hi).2).ne'
  have hprod : (∏ i ∈ s, (n+idx i*d)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hF
  apply cube_of_prime_valuation_congruences hprod
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [valuation_product_mod_three s _ hF p hp]
  rcases hrows p hp with hzero | hcenter
  · apply Finset.sum_eq_zero
    intro i hi
    exact hzero (idx i) (hoff i hi).1
  · have hsum : (∑ i ∈ s, (padicValNat p (n+idx i*d) : ZMod 3)) =
        ∑ i ∈ s, (padicValNat p (Nat.dist (idx i) j) : ZMod 3) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hcenter (idx i) (hoff i hi).1 (hoff i hi).2
    rw [hsum, ← valuation_product_mod_three s _ hD p hp, hdist, padicValNat.pow]
    rw [Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]

/-- An interior common anchor is impossible. The six offsets are
`-4,1,-2,2,-1,4`, whose product of absolute distances is `4³`. -/
theorem no_common_anchor_interior (n d k j : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hjlo : 4 ≤ j) (hjhi : j+4 < k) :
    ¬ CommonAnchorRows n d k j 3 := by
  intro hrows
  let idx : Fin 6 → ℕ := ![j-4,j+1,j-2,j+2,j-1,j+4]
  have hoff : ∀ i ∈ (Finset.univ : Finset (Fin 6)), idx i < k ∧ idx i ≠ j := by
    intro i hi
    fin_cases i <;> simp [idx] <;> omega
  have hd4 : Nat.dist (j-4) j=4 := by
    rw [Nat.dist_eq_sub_of_le (by omega)]; omega
  have hd2 : Nat.dist (j-2) j=2 := by
    rw [Nat.dist_eq_sub_of_le (by omega)]; omega
  have hd1 : Nat.dist (j-1) j=1 := by
    rw [Nat.dist_eq_sub_of_le (by omega)]; omega
  have hd4' : Nat.dist (j+4) j=4 := by
    rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
  have hd2' : Nat.dist (j+2) j=2 := by
    rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
  have hd1' : Nat.dist (j+1) j=1 := by
    rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
  have hdist : (∏ i : Fin 6, Nat.dist (idx i) j)=4^3 := by
    simp [Fin.prod_univ_succ, idx, hd4,hd2,hd1,hd4',hd2',hd1']
  obtain ⟨q,hq⟩ := selected_product_cube_of_common_anchor
    Finset.univ idx n d k j 4 hn hrows hoff hdist
  have hqN : (n+(j-4)*d)*(n+(j+1)*d)*(n+(j-2)*d)*
      (n+(j+2)*d)*(n+(j-1)*d)*(n+(j+4)*d)=q^3 := by
    simpa [Fin.prod_univ_succ, idx, Nat.mul_assoc] using hq
  have hj4 : ((j-4:ℕ):ℚ) = (j:ℚ)-4 := by rw [Nat.cast_sub (by omega : 4 ≤ j)]; norm_num
  have hj2 : ((j-2:ℕ):ℚ) = (j:ℚ)-2 := by rw [Nat.cast_sub (by omega : 2 ≤ j)]; norm_num
  have hj1 : ((j-1:ℕ):ℚ) = (j:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ j)]; norm_num
  have hqQ : ((n:ℚ)+((j-4:ℕ):ℚ)*d)*((n:ℚ)+((j:ℚ)+1)*d)*
      ((n:ℚ)+((j-2:ℕ):ℚ)*d)*((n:ℚ)+((j:ℚ)+2)*d)*
      ((n:ℚ)+((j-1:ℕ):ℚ)*d)*((n:ℚ)+((j:ℚ)+4)*d)=(q:ℚ)^3 := by
    exact_mod_cast hqN
  rw [hj4,hj2,hj1] at hqQ
  let t : ℚ := (n:ℚ)+(j:ℚ)*(d:ℚ)
  have hdQ : (0:ℚ) < d := by exact_mod_cast hd
  have ht : 0 < t := by dsimp [t]; positivity
  have ht4 : 0 < t-4*(d:ℚ) := by
    have hpos : 0 < n+(j-4)*d := by omega
    have hcast : ((n+(j-4)*d:ℕ):ℚ)=t-4*(d:ℚ) := by
      simp only [Nat.cast_add, Nat.cast_mul, hj4]
      dsimp [t]
      ring
    rw [← hcast]
    exact_mod_cast hpos
  have ht2 : 0 < t-2*(d:ℚ) := by linarith
  have ht1 : 0 < t-(d:ℚ) := by linarith
  let A : ℚ := (t-4*d)*(t+d)
  let B : ℚ := (t-2*d)*(t+2*d)
  let C : ℚ := (t-d)*(t+4*d)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hap : A+C=2*B := by dsimp [A,B,C]; ring
  have hdiff : B-A=3*t*d := by dsimp [A,B]; ring
  have hdiffpos : 0 < 3*t*d := by positivity
  have hne : A ≠ B := by linarith
  apply positive_rational_AP_product_not_cube A B C (q:ℚ) hA hB hC hap hne
  dsimp [A,B,C,t]
  linear_combination hqQ

/-- A common anchor with at least 18 indices to its right is impossible.
The offsets are paired as `(9,10), (6,15), (5,18)`; their products are 90. -/
theorem no_common_anchor_rightward (n d k j : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hj : j+18 < k) :
    ¬ CommonAnchorRows n d k j 3 := by
  intro hrows
  let idx : Fin 6 → ℕ := ![j+9,j+10,j+6,j+15,j+5,j+18]
  have hoff : ∀ i ∈ (Finset.univ : Finset (Fin 6)), idx i < k ∧ idx i ≠ j := by
    intro i hi
    fin_cases i <;> simp [idx] <;> omega
  have hdist' (a : ℕ) : Nat.dist (j+a) j=a := by
    rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
  have hdist : (∏ i : Fin 6, Nat.dist (idx i) j)=90^3 := by
    simp [Fin.prod_univ_succ, idx, hdist']
  obtain ⟨q,hq⟩ := selected_product_cube_of_common_anchor
    Finset.univ idx n d k j 90 hn hrows hoff hdist
  have hqN : (n+(j+9)*d)*(n+(j+10)*d)*(n+(j+6)*d)*
      (n+(j+15)*d)*(n+(j+5)*d)*(n+(j+18)*d)=q^3 := by
    simpa [Fin.prod_univ_succ, idx, Nat.mul_assoc] using hq
  have hqQ : ((n:ℚ)+((j:ℚ)+9)*d)*((n:ℚ)+((j:ℚ)+10)*d)*
      ((n:ℚ)+((j:ℚ)+6)*d)*((n:ℚ)+((j:ℚ)+15)*d)*
      ((n:ℚ)+((j:ℚ)+5)*d)*((n:ℚ)+((j:ℚ)+18)*d)=(q:ℚ)^3 := by
    exact_mod_cast hqN
  let t : ℚ := (n:ℚ)+(j:ℚ)*(d:ℚ)
  have hdQ : (0:ℚ) < d := by exact_mod_cast hd
  have ht : 0 < t := by dsimp [t]; positivity
  let A : ℚ := (t+9*d)*(t+10*d)
  let B : ℚ := (t+6*d)*(t+15*d)
  let C : ℚ := (t+5*d)*(t+18*d)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hap : A+C=2*B := by dsimp [A,B,C]; ring
  have hdiff : B-A=2*t*d := by dsimp [A,B]; ring
  have hdiffpos : 0 < 2*t*d := by positivity
  have hne : A ≠ B := by linarith
  apply positive_rational_AP_product_not_cube A B C (q:ℚ) hA hB hC hap hne
  dsimp [A,B,C,t]
  linear_combination hqQ

/-- The reflected right-edge version of the six-offset obstruction. -/
theorem no_common_anchor_leftward (n d k j : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hjlo : 18 ≤ j) (hjhi : j < k) :
    ¬ CommonAnchorRows n d k j 3 := by
  intro hrows
  let idx : Fin 6 → ℕ := ![j-9,j-10,j-6,j-15,j-5,j-18]
  have hoff : ∀ i ∈ (Finset.univ : Finset (Fin 6)), idx i < k ∧ idx i ≠ j := by
    intro i hi
    fin_cases i <;> simp [idx] <;> omega
  have hdist' (a : ℕ) (ha : a ≤ j) : Nat.dist (j-a) j=a := by
    rw [Nat.dist_eq_sub_of_le (by omega)]; omega
  have hdist : (∏ i : Fin 6, Nat.dist (idx i) j)=90^3 := by
    simp [Fin.prod_univ_succ, idx,
      hdist' 9 (by omega), hdist' 10 (by omega), hdist' 6 (by omega),
      hdist' 15 (by omega), hdist' 5 (by omega), hdist' 18 (by omega)]
  obtain ⟨q,hq⟩ := selected_product_cube_of_common_anchor
    Finset.univ idx n d k j 90 hn hrows hoff hdist
  have hqN : (n+(j-9)*d)*(n+(j-10)*d)*(n+(j-6)*d)*
      (n+(j-15)*d)*(n+(j-5)*d)*(n+(j-18)*d)=q^3 := by
    simpa [Fin.prod_univ_succ, idx, Nat.mul_assoc] using hq
  have hjsub (a : ℕ) (ha : a ≤ j) : ((j-a:ℕ):ℚ)=(j:ℚ)-(a:ℚ) := Nat.cast_sub ha
  have hqQ : ((n:ℚ)+((j-9:ℕ):ℚ)*d)*((n:ℚ)+((j-10:ℕ):ℚ)*d)*
      ((n:ℚ)+((j-6:ℕ):ℚ)*d)*((n:ℚ)+((j-15:ℕ):ℚ)*d)*
      ((n:ℚ)+((j-5:ℕ):ℚ)*d)*((n:ℚ)+((j-18:ℕ):ℚ)*d)=(q:ℚ)^3 := by
    exact_mod_cast hqN
  simp only [hjsub 9 (by omega), hjsub 10 (by omega), hjsub 6 (by omega),
    hjsub 15 (by omega), hjsub 5 (by omega), hjsub 18 (by omega), Nat.cast_ofNat] at hqQ
  let t : ℚ := (n:ℚ)+(j:ℚ)*(d:ℚ)
  have hdQ : (0:ℚ) < d := by exact_mod_cast hd
  have ht : 0 < t := by dsimp [t]; positivity
  have ht18 : 0 < t-18*(d:ℚ) := by
    have hpos : 0 < n+(j-18)*d := by omega
    have hcast : ((n+(j-18)*d:ℕ):ℚ)=t-18*(d:ℚ) := by
      simp only [Nat.cast_add, Nat.cast_mul, hjsub 18 (by omega), Nat.cast_ofNat]
      dsimp [t]
      ring
    rw [← hcast]
    exact_mod_cast hpos
  have ht9 : 0 < t-9*(d:ℚ) := by linarith
  have ht10 : 0 < t-10*(d:ℚ) := by linarith
  have ht6 : 0 < t-6*(d:ℚ) := by linarith
  have ht15 : 0 < t-15*(d:ℚ) := by linarith
  have ht5 : 0 < t-5*(d:ℚ) := by linarith
  let A : ℚ := (t-9*d)*(t-10*d)
  let B : ℚ := (t-6*d)*(t-15*d)
  let C : ℚ := (t-5*d)*(t-18*d)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hap : A+C=2*B := by dsimp [A,B,C]; ring
  have hdiff : B-A= -(2*t*d) := by dsimp [A,B]; ring
  have hdiffpos : 0 < 2*t*d := by positivity
  have hne : A ≠ B := by linarith
  apply positive_rational_AP_product_not_cube A B C (q:ℚ) hA hB hC hap hne
  dsimp [A,B,C,t]
  linear_combination hqQ

/-- For a positive progression of length at least 22, no index is a common
center for all prime rows modulo 3 (even allowing zero rows). -/
theorem no_common_anchor_mod_three (n d k j : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hk : 22 ≤ k) (hj : j < k) :
    ¬ CommonAnchorRows n d k j 3 := by
  by_cases hleft : j < 4
  · exact no_common_anchor_rightward n d k j hn hd (by omega)
  · by_cases hmiddle : j+4 < k
    · exact no_common_anchor_interior n d k j hn hd (by omega) hmiddle
    · exact no_common_anchor_leftward n d k j hn hd (by omega) hj

/-- Reduction of a common-row hypothesis modulo any multiple of three to
one modulo three. -/
theorem common_anchor_reduce_mod_three (n d k j l : ℕ) (hl : 3 ∣ l)
    (hrows : CommonAnchorRows n d k j l) : CommonAnchorRows n d k j 3 := by
  intro p hp
  let f : ZMod l →+* ZMod 3 := ZMod.castHom hl (ZMod 3)
  rcases hrows p hp with hzero | hcenter
  · left
    intro i hi
    have h := congrArg f (hzero i hi)
    simpa only [map_natCast, map_zero] using h
  · right
    intro i hi hij
    have h := congrArg f (hcenter i hi hij)
    simpa only [map_natCast] using h

/-- The all-length common-anchor obstruction for every exponent divisible
by 3, including all odd multiples of 3. No perfect-product assumption or
coprimality assumption is required. -/
theorem no_common_anchor_multiple_three (n d k j l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hk : 22 ≤ k) (hj : j < k) (hl : 3 ∣ l) :
    ¬ CommonAnchorRows n d k j l := by
  intro hrows
  exact no_common_anchor_mod_three n d k j hn hd hk hj
    (common_anchor_reduce_mod_three n d k j l hl hrows)

/-- There is no common center at all for these rows. -/
theorem no_universal_anchor_multiple_three (n d k l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hk : 22 ≤ k) (hl : 3 ∣ l) :
    ¬ ∃ j < k, CommonAnchorRows n d k j l := by
  rintro ⟨j,hj,hrows⟩
  exact no_common_anchor_multiple_three n d k j l hn hd hk hj hl hrows

end Erdos672CubicCommonAnchor
