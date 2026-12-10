import FormalConjecturesUtil

/-! # Converting a polynomial cardinality bound into Erdős 126's asymptotic -/
namespace E126End
open Filter Asymptotics

/-- A polynomial upper bound on the input in terms of f forces f/log n to diverge. -/
theorem tendsto_of_poly {f : ℕ → ℕ} {C k : ℕ} (hC : 0<C)
    (hpoly : ∀ᶠ n in atTop, n ≤ C * (f n+1)^k) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  let K : ℝ := max R 1 + 1
  have hK : 0<K := by dsimp [K]; linarith [le_max_right R 1]
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hp : 0 < 2*(C:ℝ)*K^k := by positivity
  have hε : 0 < 1/(2*(C:ℝ)*K^k) := one_div_pos.mpr hp
  have ho := ((Real.isLittleO_pow_log_id_atTop (n:=k)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound hε
  have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)
  filter_upwards [hpoly, ho, hl, eventually_ge_atTop (1:ℕ)] with n hpn hon hln hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl' : 0 < Real.log n := by linarith
  have hon' : (Real.log n)^k ≤ (1/(2*(C:ℝ)*K^k)) * n := by
    simpa only [Function.comp_apply,id_eq, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl'.le k), abs_of_nonneg hn'.le] using hon
  change R ≤ (f n:ℝ) / Real.log n
  apply (le_div_iff₀ hl').mpr
  by_contra! hbad
  have hfn : (f n:ℝ)+1 ≤ K*Real.log n := by
    have := mul_le_mul_of_nonneg_right (le_max_left R 1) hl'.le
    dsimp [K]; nlinarith
  have hpn' : (n:ℝ) ≤ C*((f n:ℝ)+1)^k := by exact_mod_cast hpn
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfn k) hC'.le
  rw [mul_pow] at hm
  have ho'' : (Real.log n)^k * (2*(C:ℝ)*K^k) ≤ n := (le_div_iff₀ hp).mp (by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hon')
  nlinarith [hpn'.trans hm]

def pairProd (A : Finset ℕ) : ℕ := ∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)

theorem pairProd_ne (A : Finset ℕ) : pairProd A ≠ 0 := by
  rw [pairProd,Finset.prod_ne_zero_iff]
  rintro ⟨a,b⟩ hab
  have := (Finset.mem_offDiag.mp hab).2.2
  dsimp at *; omega

theorem pairProd_support {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a+b).primeFactors ⊆ (pairProd A).primeFactors := by
  refine Nat.primeFactors_mono ?_ (pairProd_ne A)
  exact Finset.dvd_prod_of_mem (a := (a,b)) (fun x : ℕ × ℕ => x.1+x.2) (Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩)

/-- Interface assuming a positive-set bound; f is the maximal uniform lower bound, as in the spec. -/
theorem endgame {C k : ℕ}
    (hpoly : ∀ (A S : Finset ℕ), 2 ≤ A.card → (∀ a ∈ A, 0<a) →
      (∀ p ∈ S, p.Prime) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) → A.card ≤ C*(S.card+1)^k)
    (f : ℕ → ℕ) (hmax : ∀ n, IsGreatest
       {m | ∀ A : Finset ℕ, A.card=n → m ≤ (pairProd A).primeFactors.card} (f n)) :
    Tendsto (fun n => (f n : ℝ)/Real.log n) atTop atTop := by
  classical
  apply tendsto_of_poly (C:=C+1) (k:=k) (by omega)
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  obtain ⟨A,hA,hP⟩ : ∃ A : Finset ℕ, A.card=n ∧ (pairProd A).primeFactors.card ≤ f n := by
    by_contra! h
    have hm : f n + 1 ≤ f n := (hmax n).2 (show (f n + 1) ∈ _ from
      fun A' hA' => Nat.succ_le_of_lt (h A' hA'))
    omega
  let S := (pairProd A).primeFactors
  let B := A.erase 0
  have hB : n ≤ B.card + 1 := by
    by_cases hz : 0 ∈ A
    · simp [B, Finset.card_erase_of_mem hz, hA]; omega
    · simp [B,Finset.erase_eq_of_notMem hz, hA]
  have hp := hpoly B S (by omega) (fun a ha => Nat.pos_of_ne_zero (Finset.ne_of_mem_erase ha))
      (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun a ha b hb hab =>
        pairProd_support (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
  have hSk : (S.card+1)^k ≤ (f n+1)^k := Nat.pow_le_pow_left (Nat.succ_le_succ hP) _
  have hQ : 0 < (f n+1)^k := by positivity
  calc
    n ≤ B.card+1 := hB
    _ ≤ C*(S.card+1)^k+1 := Nat.add_le_add_right hp 1
    _ ≤ C*(f n+1)^k+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hSk) _
    _ ≤ _ := by rw [Nat.add_mul, Nat.one_mul]; omega

end E126End
