import Submission.SplitFanPolynomial

/-!
# Split fans: the general-order finite polynomial bound

For every positive fan order `s`, the following natural-number inequality is
proved for a weak-`F_s`-free bipartite graph whose shores have size at most
`n`.  Put `C = 1 + choose(2s-1,s)` and `F = s! C`.  If `e` is the edge count,
then

`(((e - (s-1)*n)^s - (s-1)*n^(2*s-1))^s) ≤ F*n^((2*s-1)*s)`.

Natural subtraction is clipped at zero.  At `s=3` this is exactly the bound in
`SplitFanPolynomial`.  The graph need not be biclique-free when the weak fan is
forbidden; in a `K_{s+1,s+1}`-free graph one may instead forbid the induced fan.
-/

open Finset

namespace Erdos714SplitFan

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The constant `1 + choose(2s-1,s)` in the general fan count. -/
def fanCountConstant (s : ℕ) : ℕ := 1 + (2*s-1).choose s

/-- The constant `s! * (1 + choose(2s-1,s))` in the power estimate. -/
def fanPowerConstant (s : ℕ) : ℕ := s.factorial * fanCountConstant s

/-- General finite power-mean inequality on a finite index set. -/
theorem sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (t : Finset ι)
    (f : ι → ℕ) (s : ℕ) (hs : 1 ≤ s) :
    (∑ i ∈ t, f i)^s ≤ t.card^(s-1) * ∑ i ∈ t, (f i)^s := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg t
    (f := fun i ↦ (f i : ℝ)) (p := (s : ℝ))
    (by exact_mod_cast hs) (by intros; positivity)
  have hs' : (s : ℝ) - 1 = ((s - 1 : ℕ) : ℝ) := by
    simpa using (Nat.cast_sub (R := ℝ) hs).symm
  rw [hs'] at h
  simp only [Real.rpow_natCast] at h
  exact_mod_cast h

/-- The general-order clipped-power bound by a falling factorial. -/
theorem clipped_pow_le_factorial_choose (d s : ℕ) (hs : 1 ≤ s) :
    (d - (s-1))^s ≤ s.factorial * d.choose s := by
  have he : d - (s-1) = d + 1 - s := by omega
  rw [he, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.pow_sub_le_descFactorial d s

/-- Sum the pointwise clipped-power bound. -/
theorem sum_clipped_pow_le_factorial_choose {ι : Type*} (t : Finset ι)
    (f : ι → ℕ) (s : ℕ) (hs : 1 ≤ s) :
    (∑ i ∈ t, (f i - (s-1))^s) ≤
      s.factorial * ∑ i ∈ t, (f i).choose s := by
  calc
    _ ≤ ∑ i ∈ t, s.factorial * (f i).choose s :=
      sum_le_sum fun i _ ↦ clipped_pow_le_factorial_choose (f i) s hs
    _ = _ := by rw [mul_sum]

/-- The general counting constant when each shore has at most `n` vertices. -/
theorem sum_choose_commonDegree_le_fanConstant (s n : ℕ) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hF : ¬ HasFan s E) :
    (∑ R ∈ (rowSets s : Finset (Finset A)), (commonDegree E R).choose s) ≤
      fanCountConstant s * n.choose s := by
  calc
    _ ≤ (Fintype.card A).choose s + (2*s-1).choose s * (Fintype.card B).choose s :=
      sum_choose_commonDegree_le_general s E hF
    _ ≤ n.choose s + (2*s-1).choose s * n.choose s :=
      Nat.add_le_add (Nat.choose_le_choose s hA)
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose s hB))
    _ = fanCountConstant s * n.choose s := by simp only [fanCountConstant]; ring

/-- General-order finite polynomial estimate, with the common-neighbour count
as its only combinatorial input. -/
theorem edge_polynomial_general_of_common_count (s n : ℕ) (hs : 1 ≤ s)
    (E : A → B → Prop) (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hcount : (∑ R ∈ (rowSets s : Finset (Finset A)),
      (commonDegree E R).choose s) ≤ fanCountConstant s * n.choose s) :
    (((edgeCount E - (s-1)*n)^s - (s-1)*n^(2*s-1))^s) ≤
      fanPowerConstant s * n^((2*s-1)*s) := by
  classical
  let N := n.choose s
  let C := fanCountConstant s
  let F := fanPowerConstant s
  let k := s-1
  let S : Finset (Finset A) := rowSets s
  let T := ∑ R ∈ S, (commonDegree E R - k)
  let D := ∑ R ∈ S, commonDegree E R
  have hk : k+1 = s := by dsimp [k]; omega
  have hF : F = s.factorial * C := rfl
  have hS : S.card ≤ N := by
    dsimp [S, N]
    simp only [card_rowSets]
    exact Nat.choose_le_choose s hA
  have hclipped : (∑ R ∈ S, (commonDegree E R - k)^s) ≤ s.factorial * (C*N) := by
    calc
      _ ≤ s.factorial * ∑ R ∈ S, (commonDegree E R).choose s :=
        sum_clipped_pow_le_factorial_choose S (commonDegree E) s hs
      _ ≤ s.factorial * (C*N) := Nat.mul_le_mul_left _ hcount
  have hT : T^s ≤ F * N^s := by
    calc
      T^s ≤ S.card^k * ∑ R ∈ S, (commonDegree E R - k)^s :=
        sum_pow_le_card_pow_mul_sum_pow S (fun R ↦ commonDegree E R - k) s hs
      _ ≤ N^k * (s.factorial * (C*N)) := Nat.mul_le_mul (Nat.pow_le_pow_left hS k) hclipped
      _ = (s.factorial*C) * (N^k*N) := by ring
      _ = F * N^s := by rw [← pow_succ, hk, hF]
  have hD : D ≤ T + k*N := by
    calc
      D ≤ ∑ R ∈ S, ((commonDegree E R - k) + k) := by
        apply sum_le_sum
        intro R hR
        omega
      _ = T + k*S.card := by simp [T, sum_add_distrib, Nat.mul_comm]
      _ ≤ T + k*N := Nat.add_le_add_left (Nat.mul_le_mul_left k hS) T
  have hstars : (∑ b : B, (columnDegree E b).choose s) = D := by
    exact (sum_commonDegree_eq_sum_choose_columnDegree s E).symm
  have heclip : edgeCount E - k*n ≤ ∑ b : B, (columnDegree E b - k) := by
    have he : edgeCount E ≤ (∑ b : B, (columnDegree E b - k)) + k*n := by
      calc
        edgeCount E = ∑ b : B, columnDegree E b := rfl
        _ ≤ ∑ b : B, ((columnDegree E b - k) + k) := by
          apply sum_le_sum
          intro b hb
          omega
        _ = (∑ b : B, (columnDegree E b - k)) + k*(Fintype.card B) := by
          simp [sum_add_distrib, Nat.mul_comm]
        _ ≤ (∑ b : B, (columnDegree E b - k)) + k*n :=
          Nat.add_le_add_left (Nat.mul_le_mul_left k hB) _
    omega
  have hepow : (edgeCount E - k*n)^s ≤ n^k * (s.factorial*D) := by
    calc
      _ ≤ (∑ b : B, (columnDegree E b - k))^s := Nat.pow_le_pow_left heclip s
      _ ≤ (Fintype.card B)^k * ∑ b : B, (columnDegree E b - k)^s := by
        simpa using sum_pow_le_card_pow_mul_sum_pow (univ : Finset B)
          (fun b ↦ columnDegree E b - k) s hs
      _ ≤ n^k * (s.factorial * ∑ b : B, (columnDegree E b).choose s) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_left hB k)
        simpa using sum_clipped_pow_le_factorial_choose (univ : Finset B) (columnDegree E) s hs
      _ = n^k * (s.factorial*D) := by rw [hstars]
  have hN : s.factorial*N ≤ n^s := by
    dsimp [N]
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n s
  have hExp : k+s = 2*s-1 := by dsimp [k]; omega
  have hepow' : (edgeCount E - k*n)^s ≤
      k*n^(2*s-1) + s.factorial*n^k*T := by
    calc
      _ ≤ n^k * (s.factorial*D) := hepow
      _ ≤ n^k * (s.factorial*(T+k*N)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD)
      _ = s.factorial*n^k*T + (k*n^k)*(s.factorial*N) := by ring
      _ ≤ s.factorial*n^k*T + (k*n^k)*n^s :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _
      _ = s.factorial*n^k*T + k*(n^k*n^s) := by ring
      _ = k*n^(2*s-1) + s.factorial*n^k*T := by
        rw [← pow_add, hExp]
        ring
  have heclipped : (edgeCount E - k*n)^s - k*n^(2*s-1) ≤ s.factorial*n^k*T := by omega
  have hExp' : k*s+s*s = (2*s-1)*s := by
    calc
      _ = (k+s)*s := by ring
      _ = (2*s-1)*s := by rw [hExp]
  calc
    _ ≤ (s.factorial*n^k*T)^s := Nat.pow_le_pow_left heclipped s
    _ = (n^(k*s)*(s.factorial)^s) * T^s := by
      rw [mul_pow, mul_pow, ← pow_mul]
      ring
    _ ≤ (n^(k*s)*(s.factorial)^s) * (F*N^s) := Nat.mul_le_mul_left _ hT
    _ = (F*n^(k*s))*(s.factorial*N)^s := by rw [mul_pow]; ring
    _ ≤ (F*n^(k*s))*(n^s)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN s)
    _ = F * (n^(k*s)*n^(s*s)) := by rw [← pow_mul]; ring
    _ = F*n^((2*s-1)*s) := by rw [← pow_add, hExp']

/-- General-order polynomial theorem, assuming no weak split fan. -/
theorem edge_polynomial_general (s n : ℕ) (hs : 1 ≤ s) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hF : ¬ HasFan s E) :
    (((edgeCount E - (s-1)*n)^s - (s-1)*n^(2*s-1))^s) ≤
      fanPowerConstant s * n^((2*s-1)*s) :=
  edge_polynomial_general_of_common_count s n hs E hA hB
    (sum_choose_commonDegree_le_fanConstant s n E hA hB hF)

/-- Induced-fan version, valid under the corresponding biclique hypothesis. -/
theorem edge_polynomial_general_induced (s n : ℕ) (hs : 1 ≤ s) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hK : NoBiclique (s+1) E) (hF : ¬ HasInducedFan s E) :
    (((edgeCount E - (s-1)*n)^s - (s-1)*n^(2*s-1))^s) ≤
      fanPowerConstant s * n^((2*s-1)*s) := by
  classical
  have hweak : ¬ HasFan s E := fun h ↦ hF ((fan_iff_induced hK).1 h)
  exact edge_polynomial_general s n hs E hA hB hweak

#print axioms sum_choose_commonDegree_le_fanConstant
#print axioms edge_polynomial_general_of_common_count
#print axioms edge_polynomial_general
#print axioms edge_polynomial_general_induced

end Erdos714SplitFan
