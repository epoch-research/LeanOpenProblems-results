import FormalConjecturesUtil

/-! # Size choices for virtual field digits
For fixed positive digit dimensions and lift, gap, and multiplier constants one may
use an odd radix, rounded odd bucket width, and an auxiliary prime. The ratio of radix
to bucket width is uniformly bounded, while the auxiliary fine color has logarithmic
cost at most `3 / D` times the physical prime's logarithm.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Filter

namespace Erdos66.Work

/-- Finite parameter constraints for a lift interval of radius `U * t / 2`,
a lattice gap `t/G`, and maximum transformed scalar multiplier `A`.
Usually `A` is the physical basis size times an operator norm bound. -/
structure VDigitSize (D U G A C K t L₀ : ℕ) where
  M : ℕ
  L : ℕ
  l : ℕ
  M_odd : Odd M
  L_odd : Odd L
  aux_prime : l.Prime
  aux_odd : Odd l
  cutoff : L₀ < L
  L_le_M : L ≤ M
  M_lt_aux : M < l
  aux_le : l ≤ 2 * M
  /-- Virtual balanced base `M` digits have enough range for all chosen lifts. -/
  lift_lt : U * t < M ^ D
  /-- A bucket-coordinate perturbation cannot cause a carry within one base-`M` digit. -/
  small_coord : A * (L-1) < M
  /-- No nonzero short representative in the kernel lattice can hide in the buckets. -/
  small_gap : G * (A * (L-1) * ∑ h ∈ range D, M^h) < t
  /-- Each digit needs only constantly many coarse bucket values. -/
  palette : M / L + 1 ≤ C
  /-- Upper radix-size control for the fine color. -/
  aux_mass : l^D ≤ K*t

/-- Fixed constants suffice as the lift scale `t` goes to infinity. `L₀` can be any
prescribed lower bound, e.g. the largest of the degrees used in a polynomial hash. -/
theorem eventually_vdigit_size (D U G A : ℕ) (hD : 0 < D) :
    ∃ C K : ℕ, ∀ L₀ : ℕ, ∀ᶠ t : ℕ in atTop, Nonempty (VDigitSize D U G A C K t L₀) := by
  let H := 3^D * (U+1)
  let C' := G*A*D*H + A + 1
  have hC : 0 < C' := by dsimp [C']; omega
  refine ⟨2*C', 2^D*H, ?_⟩
  intro L₀
  filter_upwards [eventually_ge_atTop ((2*C'*(L₀+2))^D)] with t ht
  let s := Nat.nthRoot D ((U+1)*t)
  have hpow : s^D ≤ (U+1)*t := Nat.pow_nthRoot_le (.inl hD.ne')
  have hs : 2*C'*(L₀+2) ≤ s := (Nat.le_nthRoot_iff hD.ne').2 (ht.trans (by nlinarith))
  have hsone : 1 ≤ s := by nlinarith only [hs, hC, show 0 ≤ C'*L₀ by omega]
  let M := 2*s+1
  let b := M / (2*C')
  let L := 2*b+1
  have hM : 0 < M := by dsimp [M]; omega
  have h2C : 0 < 2*C' := by omega
  have hb : L₀+2 ≤ b := (Nat.le_div_iff_mul_le h2C).2 (by dsimp [M]; nlinarith only [hs])
  have hMb : (2*C') * b ≤ M := by simpa [b, Nat.mul_comm] using Nat.div_mul_le_self M (2*C')
  have hbl : M < (2*C')*(b+1) := Nat.lt_mul_div_succ _ h2C
  have hMpow : M^D ≤ H*t := by
    calc M^D ≤ (3*s)^D := by gcongr; dsimp [M]; omega
         _ = 3^D*s^D := mul_pow ..
         _ ≤ 3^D*((U+1)*t) := by gcongr
         _ = H*t := by simp [H, Nat.mul_assoc]
  have hlift : U*t < M^D := by
    calc U*t ≤ (U+1)*t := by gcongr; omega
         _ < (s+1)^D := Nat.lt_pow_nthRoot_add_one hD.ne' _
         _ ≤ M^D := by gcongr; dsimp [M]; omega
  have hsum : (∑ j ∈ range D, M^j) ≤ D * M^(D-1) := by
    calc _ ≤ ∑ _j ∈ range D, M^(D-1) := sum_le_sum fun j hj => Nat.pow_le_pow_right hM (by have := mem_range.mp hj; omega)
         _ = _ := by simp
  have hbL : L-1 = 2*b := by dsimp [L]
  have hCL : C'*(L-1) ≤ M := by rw [hbL]; nlinarith only [hMb]
  have hLpos : 0 < L := by dsimp [L]; omega
  have hLbig : 0 < L-1 := by omega
  have hcoord : A*(L-1) < M := calc
    _ < C'*(L-1) := Nat.mul_lt_mul_of_pos_right (by dsimp [C']; omega) hLbig
    _ ≤ _ := hCL
  have htpos : 0 < t := by
    have h := pow_pos (by positivity : 0 < 2*C'*(L₀+2)) D
    omega
  have hgap : G*(A*(L-1)*∑ h ∈ range D, M^h) < t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=C')
    calc C' * (G * (A * (L-1) * ∑ h ∈ range D, M^h))
         ≤ (G*A*D) * (C'*(L-1)) * M^(D-1) := by nlinarith only [Nat.mul_le_mul_left (C'*G*(A*(L-1))) hsum]
       _ ≤ (G*A*D) * M * M^(D-1) := by gcongr
       _ = (G*A*D) * M^D := by rw [Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel hD]
       _ ≤ (G*A*D)*(H*t) := Nat.mul_le_mul_left _ hMpow
       _ < C'*t := by rw [← Nat.mul_assoc]; apply Nat.mul_lt_mul_of_pos_right _ htpos; dsimp [C']; omega
  obtain ⟨l,hl,hMl,hlM⟩ := Nat.exists_prime_lt_and_le_two_mul M hM.ne'
  have hla : l^D ≤ (2^D*H)*t := calc
    _ ≤ (2*M)^D := by gcongr
    _ = 2^D*M^D := mul_pow ..
    _ ≤ 2^D*(H*t) := by gcongr
    _ = _ := by ac_rfl
  refine ⟨⟨M,L,l,⟨s,rfl⟩,⟨b,rfl⟩,hl,hl.odd_of_ne_two (by dsimp [M] at hMl; omega),
    (by dsimp [L]; omega), ?_, hMl,hlM,hlift,hcoord,hgap,?_,hla⟩⟩
  · have hC1 : 1 ≤ C' := hC
    have hb': b ≤ s := by
      by_contra hb'; have hbs : s+1 ≤ b := by omega
      have hx := (Nat.mul_le_mul_left (2*C') hbs).trans hMb
      dsimp [M] at hx
      nlinarith only [hx, Nat.mul_le_mul_right (s+1) hC1]
    dsimp [L,M]; omega
  · have hMul : M < (2*C') * L := by
      exact hbl.trans_le (Nat.mul_le_mul_left _ (by dsimp [L]; omega))
    have hdiv : M / L < 2*C' := (Nat.div_lt_iff_lt_mul hLpos).2 hMul
    omega


lemma tendsto_nthRoot_atTop (E : ℕ) (hE : 0 < E) : Tendsto (Nat.nthRoot E) atTop atTop := by
  exact tendsto_atTop_atTop.2 fun b => ⟨b^E, fun _ h => (Nat.le_nthRoot_iff hE.ne').2 h⟩

/-- All parameters used simultaneously in the lattice lift and the twins hash. -/
structure HashSizes (P E D C a g₀ H : ℕ) where
  u : ℕ
  U : ℕ
  M : ℕ
  L : ℕ
  l : ℕ
  u_eq : u = Nat.nthRoot E P
  cover : P < (u+1)^E
  digits : 2*E*(E*C*u) < M^D
  gap : (2*(E*C*U)+1)^E < P
  M_odd : Odd M
  M_large : 1 < M
  L_pos : 0 < L
  L_le_M : L ≤ M
  small_coord : E*a*(L-1) < M
  small_gap : (E*a*(L-1))*(∑ h ∈ range D, M^h) < U
  aux_prime : l.Prime
  aux_odd : Odd l
  aux_gt : g₀+M < l
  aux_range : 2*M < l ∧ l ≤ 4*M
  coarse : M / L ≤ H
  palette : Real.log (((2 * (2*(M/L)+3))^(E*D) * (l^2)^E : ℕ) : ℝ) ≤
    (3/(D:ℝ))*Real.log P

/-- A bounded multiple of any quantity whose `D`th power is at most `P³` has
entropy at most `3 log P / D`, once the multiplier has already been absorbed. -/
lemma entropy_of_pow_le {P N D : ℕ} (hD : 0 < D) (hN : 0 < N) (h : N^D ≤ P^3) :
    Real.log N ≤ (3/(D:ℝ))*Real.log P := by
  have hh := Real.log_le_log (by positivity : (0:ℝ)<(N:ℝ)^D) (show (N:ℝ)^D ≤ (P:ℝ)^3 by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at hh
  apply le_of_mul_le_mul_left (a:= (D:ℝ)) _ (by exact_mod_cast hD)
  calc (D:ℝ)*Real.log N ≤ 3*Real.log P := by norm_cast at hh ⊢
       _ = D*((3/(D:ℝ))*Real.log P) := by field_simp

/-- Parameter existence with the full coarse-plus-fine palette and strict lower
lift separation. No primality condition on the physical size `P` is required. -/
theorem eventually_hash_sizes (E D C a g₀ : ℕ) (hE : 0 < E) (hD : 0 < D) :
    ∃ H : ℕ, ∀ᶠ P : ℕ in atTop, Nonempty (HashSizes P E D C a g₀ H) := by
  let Q := 4*(E*C)+4
  have hQ : 0 < Q := by dsimp [Q]; omega
  obtain ⟨H,K,hsizes⟩ := eventually_vdigit_size D (2*E*(E*C)) (2*Q) (E*a) hD
  refine ⟨H, ?_⟩
  let T := (2*(2*H+3))^(E*D)
  let K' := 4^D*K
  filter_upwards [(tendsto_nthRoot_atTop E hE).eventually (hsizes (g₀+2)),
    (tendsto_nthRoot_atTop E hE).eventually (eventually_ge_atTop (2*Q)),
    eventually_ge_atTop (T^D * K'^(2*E))] with P hq hu hP
  obtain ⟨q⟩ := hq
  let u := Nat.nthRoot E P
  let U := u/Q
  have hU : 2 ≤ U := (Nat.le_div_iff_mul_le hQ).2 hu
  have huU : U*Q ≤ u := Nat.div_mul_le_self _ _
  have hupp : u^E ≤ P := Nat.pow_nthRoot_le (.inl hE.ne')
  have hgap : (2*(E*C*U)+1)^E < P := by
    refine (Nat.pow_lt_pow_left ?_ hE.ne').trans_le hupp
    dsimp [Q] at huU
    nlinarith only [hU, huU, show 0 ≤ E*C*U by omega]
  have hsmall : E*a*(q.L-1) * (∑ h ∈ range D, q.M ^ h) < U := by
    let z := E*a*(q.L-1) * (∑ h ∈ range D, q.M^h)
    change z < U
    by_contra! h
    have h1 : u < Q*(U+1) := Nat.lt_mul_div_succ _ hQ
    have h2 : U+1 ≤ 2*z := by omega
    have h3 := h1.trans_le (Nat.mul_le_mul_left Q h2)
    have h4 : 2*Q*z < u := q.small_gap
    nlinarith only [h3,h4]
  have hM : 1 < q.M := by have := q.cutoff; have := q.L_le_M; omega
  obtain ⟨l,hl,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*q.M) (by omega)
  have hhi' : l ≤ 4*q.M := by omega
  have hmass : l^D ≤ K'*u := by
    calc _ ≤ (4*q.l)^D := by gcongr; have := q.M_lt_aux; omega
         _ = 4^D*q.l^D := mul_pow ..
         _ ≤ 4^D*(K*u) := Nat.mul_le_mul_left _ q.aux_mass
         _ = _ := by simp [K', Nat.mul_assoc]
  have hcoarse : q.M / q.L ≤ H := by have := q.palette; omega
  let Z := (2*(2*(q.M/q.L)+3))^(E*D)
  have hZ : Z ≤ T := by dsimp [Z,T]; gcongr
  have hcard : (Z*(l^2)^E)^D ≤ P^3 := by
    calc _ = Z^D * (l^D)^(2*E) := by rw [mul_pow, ← pow_mul l 2 E, ← pow_mul l (2*E) D, ← pow_mul l D (2*E), Nat.mul_comm (2*E) D]
         _ ≤ T^D*(K'*u)^(2*E) := by gcongr
         _ = (T^D * K'^(2*E)) * (u^E)^2 := by rw [mul_pow, ← pow_mul u E 2, Nat.mul_comm E 2]; ac_rfl
         _ ≤ P*P^2 := by gcongr
         _ = _ := by ring
  refine ⟨⟨u,U,q.M,q.L,l,rfl,Nat.lt_pow_nthRoot_add_one hE.ne' _,?_,hgap,q.M_odd,hM,
    (by have := q.cutoff; omega),q.L_le_M,q.small_coord,hsmall,hl,hl.odd_of_ne_two (by omega),
    (by have := q.cutoff; have := q.L_le_M; omega),⟨hlo,hhi'⟩,hcoarse,?_⟩⟩
  · simpa [mul_assoc] using q.lift_lt
  · apply entropy_of_pow_le hD _ hcard
    have hlp := hl.pos
    exact mul_pos (by dsimp [Z]; positivity) (by positivity)

end Erdos66.Work
