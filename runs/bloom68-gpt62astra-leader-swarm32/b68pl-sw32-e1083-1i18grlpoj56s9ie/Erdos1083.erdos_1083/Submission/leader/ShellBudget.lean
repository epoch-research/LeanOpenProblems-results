import Submission.ShellChart

/-! # Finite shell thresholds from lower-dimensional spherical bounds

Constants may depend on the fixed dimension and the target exponent. No asymptotic
hypothesis is needed on the radius or on the number of distances. -/

namespace Erdos1083.ShellBudget
open Finset SphereSlice ShellChart
open scoped Finset

/-- A constant at a single exponent for unit-sphere clouds, in the intrinsic dimension `j`. -/
def Upper (j : ℕ) (δ C : ℝ) : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin (j+1))), (∀ x ∈ P, ‖x‖ = 1) →
    (#P : ℝ) ≤ C * ((distinctDistances P : ℝ) + 1) ^ ((j : ℝ)/2+δ)

private lemma square_big {x : ℝ} (h : 1 < x) : x < x^2 := by
  simpa [sq] using mul_lt_mul_of_pos_left h (by linarith : 0<x)

private lemma cube_big {x : ℝ} (h : 1 < x) : x < x^3 := by
  have := mul_lt_mul_of_pos_right h (sq_pos_of_pos (by linarith : 0<x))
  nlinarith [square_big h]

/-- Uniform threshold with an explicit constant. The circle case is the elementary
`2*(s+1)` chord cap, and all the sphere inputs have intrinsic dimension strictly less than `d`. -/
theorem of_uniform {d : ℕ} (hd : 4 ≤ d) {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 1 ≤ C)
    (hlow : ∀ j, 2 ≤ j → j < d → Upper j δ C) (hcircle : ∀ s, SphereCap 2 s (2*(s+1)))
    {n s : ℕ} (hn : 64*C * ((s : ℝ)+1)^((d : ℝ)/2+δ) < n) : Budget d n s := by
  classical
  let x : ℝ := (s:ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hx0 : 0 < x := by linarith
  have hc : 0 < C := by linarith
  let p (j : ℕ) := x ^ ((j:ℝ)/2+δ)
  have hp1 (j : ℕ) : 1 ≤ p j := Real.one_le_rpow hx (by positivity)
  have hp0 (j : ℕ) : 0 < p j := by have := hp1 j; linarith
  let M (j : ℕ) : ℕ := ⌈C*p j⌉₊
  have htM (j : ℕ) : 1 ≤ M j := Nat.ceil_pos.mpr (mul_pos hc (hp0 _))
  have hM (j : ℕ) : (M j:ℝ) < 2 * (C * p j) :=
    Nat.ceil_lt_two_mul (by linarith [one_le_mul_of_one_le_of_one_le hC (hp1 j)])
  have hcap (j) (hj : 2 ≤ j) (hdj : j < d) : SphereCap (j+1) s (M j) := by
    intro Z hr hs
    have hh := hlow j hj hdj Z hr
    have hm : ((distinctDistances Z:ℝ)+1) ≤ x := by dsimp [x]; exact_mod_cast Nat.add_le_add_right hs 1
    have hle : (#Z:ℝ) ≤ (M j:ℝ) := calc
      _ ≤ C * ((distinctDistances Z:ℝ)+1)^((j:ℝ)/2+δ) := hh
      _ ≤ C*p j := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm (by positivity)) hc.le
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hle
  have main : 64*C*p d < n := hn
  have scale (e : ℝ) (he : e ≤ (d:ℝ)/2+δ) : x^e ≤ p d :=
    Real.rpow_le_rpow_of_exponent_le hx he
  have prod (a b : ℝ) : x^a*x^b=x^(a+b) := (Real.rpow_add hx0 a b).symm
  have dx : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hx₂ : x^2 ≤ p d := by rw [← Real.rpow_two]; exact scale _ (by linarith)
  have large (z : ℝ) (hz : z ≤ p d) : 4*z ≤ 64*C*p d := by
    calc
      _ ≤ 4*p d := by linarith
      _ ≤ 64*C*p d := mul_le_mul_of_nonneg_right (by linarith) (hp0 _).le
  constructor
  · have he : 4*x^2 < n := (large _ hx₂).trans_lt main
    exact_mod_cast (show ((s:ℝ)+1)*(2*((s:ℝ)+1)*2) < n by dsimp only [x] at he; nlinarith)
  · intro k hk hk' hn5
    by_cases hk2 : k=2
    · subst k
      have h6 : (6:ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
      have hx₃ : x^3 ≤ p d := by rw [← Real.rpow_natCast]; exact scale _ (by norm_num; linarith)
      have he := (large _ hx₃).trans_lt main
      refine ⟨2*(s+1),by omega,hcircle _,?_⟩
      exact_mod_cast (show ((s:ℝ)+1)*(2*((s:ℝ)+1)*(2*((s:ℝ)+1))) < n by dsimp only [x] at he; nlinarith)
    · let j := k-1
      have hj : 2≤j := by dsimp only [j]; omega
      have hjd : j+4≤d := by dsimp only [j]; omega
      have hkj : j+1=k := by dsimp only [j]; omega
      refine ⟨M j,htM j,hkj ▸ hcap j hj (by omega),?_⟩
      have hjd' : (j:ℝ)+4 ≤ d := by exact_mod_cast hjd
      have hfac : x^2*p j ≤ p d := by
        dsimp only [p]
        rw [← Real.rpow_two,prod]
        exact scale _ (by linarith)
      have hh : 2*x^2*(M j:ℝ) < 64*C*p d := calc
        _ < 2*x^2 * (2*(C*p j)) := mul_lt_mul_of_pos_left (hM _) (by positivity)
        _ = (4*C) * (x^2*p j) := by ring
        _ ≤ 4*C*p d := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hp0 _).le
      have he := hh.trans main
      exact_mod_cast (show ((s:ℝ)+1)*(2*((s:ℝ)+1)*(M j:ℝ)) < n by dsimp only [x] at he; nlinarith)
  · rintro rfl
    let a := x^((1:ℝ)/2+δ)
    have ha : 1 ≤ a := Real.one_le_rpow hx (by linarith)
    have ha0 : 0 < a := by linarith
    let T : ℕ := ⌈8*C*a⌉₊
    have ht : 8*C*a ≤ (T:ℝ) := Nat.le_ceil _
    have hu : (T:ℝ) < 2*(8*C*a) := Nat.ceil_lt_two_mul (by nlinarith [one_le_mul_of_one_le_of_one_le hC ha])
    have ht0 : (2:ℝ) ≤ T := by nlinarith [one_le_mul_of_one_le_of_one_le hC ha]
    have ht' : 4*C*a ≤ ((T-2:ℕ):ℝ) := by
      rw [Nat.cast_sub (by exact_mod_cast ht0)]
      push_cast
      nlinarith [one_le_mul_of_one_le_of_one_le hC ha]
    have hl : 4*C*a ≤ (T:ℝ) := by nlinarith [mul_pos hc ha0]
    have h₂ : p 2 ≤ a^2 := by
      dsimp only [p,a]
      rw [← Real.rpow_two (x^_), ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
    have h₃ : p 3 ≤ a^3 := by
      dsimp only [p,a]
      rw [← Real.rpow_natCast (x^_), ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
    have hm₂ : 2*(M 2:ℝ) < (T:ℝ)^2 := calc
      _ < 4*C*p 2 := by linarith [hM 2]
      _ ≤ 4*C*a^2 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ < (4*C*a)^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right (square_big (by linarith)) (by positivity)
      _ ≤ _ := by gcongr
    have hm₃ : 2*(M 3:ℝ) < (T:ℝ)^2*((T-2:ℕ):ℝ) := calc
      _ < 4*C*p 3 := by linarith [hM 3]
      _ ≤ 4*C*a^3 := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ < (4*C*a)^3 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right (cube_big (by linarith)) (by positivity)
      _ = (4*C*a)^2*(4*C*a) := by ring
      _ ≤ _ := by gcongr
    have hid : x^2*a = p 5 := by
      rw [← Real.rpow_two]
      dsimp only [a,p]
      rw [prod]
      norm_num
      congr 1
      ring
    have he : 4*x^2*(T:ℝ) < n := calc
      _ < 4*x^2*(2*(8*C*a)) := mul_lt_mul_of_pos_left hu (by positivity)
      _ = 64*C*(x^2*a) := by ring
      _ = 64*C*p 5 := by rw [hid]
      _ < n := main
    refine ⟨T,M 2,M 3,htM _,htM _,hcap 2 (by omega) (by omega), hcap 3 (by omega) (by omega),
      by exact_mod_cast hm₂,by exact_mod_cast hm₃,?_⟩
    exact_mod_cast (show ((s:ℝ)+1)*((T:ℝ)*(2*(2*((s:ℝ)+1)))) < n by dsimp only [x] at he; nlinarith)

/-- Simultaneous choice of one constant from the finitely many lower-dimensional inputs.
A counterexample to the bound with this `K` must satisfy every threshold in `Budget`. -/
theorem exists_budget {d : ℕ} (hd : 4 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlow : ∀ j, 2 ≤ j → j < d → ∃ C : ℝ, 1 ≤ C ∧ Upper j δ C)
    (hcircle : ∀ s, SphereCap 2 s (2*(s+1))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n s : ℕ, K*((s:ℝ)+1)^((d:ℝ)/2+δ) < n → Budget d n s := by
  classical
  let c (j : ℕ) : ℝ := if hj : 2≤j ∧ j<d then (hlow j hj.1 hj.2).choose else 1
  have hc (j : ℕ) : 1 ≤ c j := by
    dsimp only [c]
    split_ifs with h
    · exact (hlow j h.1 h.2).choose_spec.1
    · rfl
  let C := 1 + ∑ j ∈ range d, c j
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith [sum_nonneg (s := range d) (f := c) (fun j _ => (by linarith [hc j] : 0 ≤ c j))]
  refine ⟨64*C,by linarith,fun n s hn => of_uniform hd hδ hC (fun j hj hdj => ?_) hcircle hn⟩
  have h : Upper j δ (c j) := by
    dsimp only [c]
    rw [dif_pos ⟨hj,hdj⟩]
    exact (hlow j hj hdj).choose_spec.2
  have hle : c j ≤ C := by
    have hsum := single_le_sum (f := c) (fun i (_hi : i ∈ range d) => (by linarith [hc i] : 0≤c i)) (mem_range.mpr hdj)
    dsimp only [C]
    linarith
  intro Z hZ
  apply (h Z hZ).trans
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end Erdos1083.ShellBudget
