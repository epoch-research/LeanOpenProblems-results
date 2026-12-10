import Submission.Proof.Recip28
import Submission.Proof.ReducePhase4
import Submission.Proof.ProductBox4

/-! Large-period prime-tag bound on dyadic product slabs with both finite and real phases. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.LargeBox4
open ProductBox4 ReducePhase4 Recip28
noncomputable section

private lemma norm_char {q : ℕ} [NeZero q] (v : ZMod q) :
    ‖ZMod.stdAddChar v‖=1 := Circle.norm_coe (ZMod.toCircle v)

private lemma tag_rect {Q M N : ℕ} [NeZero Q] (S T : Finset ℕ)
    (a b : ℕ → ℂ) (c : (ZMod Q)ˣ) (hq : 2*(2*M)^3 < Q)
    (hS : S⊆Ico M (2*M)) (hT : T⊆Ico N (2*N))
    (hp : ∀ m ∈ S, m.Prime ∧ m ≠ 2 ∧ m.Coprime Q) (hn : ∀ n ∈ T, n.Coprime Q)
    {U V G : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hG : 0 < G)
    (ha : ∀ m∈S, ‖a m‖ ≤ U) (hb : ∀ n∈T, ‖b n‖ ≤ V)
    (hcap : 2*(2*N+(Q:ℝ))*G^4 ≤ N*(M:ℝ)^2) :
    ‖∑ m ∈ S, ∑ n ∈ T, a m*b n*ZMod.stdAddChar
      ((c:ZMod Q)*(n:ZMod Q)⁻¹*(m:ZMod Q)⁻¹)‖ ≤ U*V*M*N/G := by
  have sm : (S.card:ℝ) ≤ M := by exact_mod_cast (card_le_card hS).trans (show (Ico M (2*M)).card ≤ M by simp; omega)
  have tn : (T.card:ℝ) ≤ N := by exact_mod_cast (card_le_card hT).trans (show (Ico N (2*N)).card ≤ N by simp; omega)
  have hq' : (0:ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have h := prime_bilinear S T (2*M) (2*N) hq
    (fun m hm ↦ ⟨(hp _ hm).1,(hp _ hm).2.1,(mem_Ico.mp (hS hm)).2.le⟩)
    (fun n hn' ↦ mem_range.mpr (mem_Ico.mp (hT hn')).2) c
    (fun n ↦ hn _ n.2) (fun p ↦ (hp _ p.2).2.2) (fun n ↦ b n.val) (fun p ↦ a p.val)
    U V (fun p ↦ ha _ p.2) (fun n ↦ hb _ n.2)
  change ‖∑ n : T, ∑ m : S, b n.val*a m.val*ZMod.stdAddChar
    ((c:ZMod Q)*(n.val:ZMod Q)⁻¹*(m.val:ZMod Q)⁻¹)‖^4 ≤ _ at h
  let K (n m : ℕ) := b n*a m*ZMod.stdAddChar ((c:ZMod Q)*(n:ZMod Q)⁻¹*(m:ZMod Q)⁻¹)
  change ‖∑ n : T, ∑ m : S, K n.val m.val‖^4 ≤ _ at h
  have inner (n : ℕ) : (∑ m : S, K n m.val) = ∑ m ∈ S, K n m := sum_coe_sort S _
  simp_rw [inner] at h
  rw [sum_coe_sort T (fun n ↦ ∑ m ∈ S, K n m)] at h
  dsimp [K] at h
  rw [sum_comm] at h
  rw [show (∑ m ∈ S, ∑ n ∈ T, a m*b n*ZMod.stdAddChar ((c:ZMod Q)*(n:ZMod Q)⁻¹*(m:ZMod Q)⁻¹)) =
      ∑ m ∈ S, ∑ n ∈ T, b n*a m*ZMod.stdAddChar ((c:ZMod Q)*(n:ZMod Q)⁻¹*(m:ZMod Q)⁻¹) by
    apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _; rw [mul_comm (a m)]]
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  have hdiv := @Nat.cast_div_le ℝ _ _ _ (2*N) Q
  push_cast at hdiv h
  refine h.trans ?_
  calc _ ≤ V^4*(N:ℝ)^3*(2*N/Q+1)*(2*Q*M^2*U^4) := by gcongr
       _ = (U*V)^4*(M:ℝ)^2*(N:ℝ)^3*(2*(2*N+Q)) := by field_simp
       _ ≤ _ := by
         rw [div_pow, le_div_iff₀ (pow_pos hG _)]
         calc _ = ((U*V)^4*(M:ℝ)^2*(N:ℝ)^3)*(2*(2*N+Q)*G^4) := by ring
              _ ≤ ((U*V)^4*(M:ℝ)^2*(N:ℝ)^3)*(N*(M:ℝ)^2) := by gcongr
              _ = _ := by ring

/-- Exact large-period budget on one frozen box. A single prime-tag variable in the first
dyad is enough; the other coefficients are completely arbitrary. The asserted numerical
conditions use the *original* denominator, not a hypothetical primitive kernel. -/
theorem large_saving {q M N J D s l r : ℕ} [NeZero q]
    (hd : 0 < D) (hJ : 0 < J) (hJM : J ≤ M) (hN : 2*D ≤ N)
    (c : (ZMod q)ˣ) (hs : s.Coprime q) (z : ℤ) (hz : z ≠ 0)
    (S T : Finset ℕ) (a b : ℕ → ℂ) {U V F t : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hF : 0 ≤ F) (ht : |t| ≤ F*M*N)
    (hgrid : 2*(F+4)*D ≤ J) (hsep : 2*(2*M)^3*z.natAbs < q)
    (hcap : 2*(2*N+(q:ℝ))*((D:ℝ)*(J+1))^4 ≤ N*(M:ℝ)^2)
    (hS : S⊆Ico M (2*M)) (hT : T⊆Ico N (2*N))
    (hp : ∀ m∈S, m.Prime ∧ m ≠ 2 ∧ m.Coprime q) (hn : ∀ n∈T, n.Coprime q)
    (ha : ∀ m∈S, ‖a m‖ ≤ U) (hb : ∀ n∈T, ‖b n‖ ≤ V) :
    ‖∑ m ∈ S, ∑ n ∈ T, if l ≤ m*n ∧ m*n < r then
      a m*b n*ZMod.stdAddChar ((z:ZMod q)*(c:ZMod q)*((s:ZMod q)*m*n)⁻¹)*phase t m n else 0‖ ≤
      U*V*M*N*(3/D) := by
  let Q := modulus q z
  have hQ := modulus_dvd q z
  obtain ⟨u,hu⟩ := unit_mode z c hs
  have hpQ (m) (hm : m∈S) : m.Prime ∧ m ≠ 2 ∧ m.Coprime Q :=
    ⟨(hp _ hm).1,(hp _ hm).2.1,Nat.Coprime.coprime_dvd_right hQ (hp _ hm).2.2⟩
  have hnQ (n) (hn' : n ∈ T) : n.Coprime Q := Nat.Coprime.coprime_dvd_right hQ (hn _ hn')
  have hq : 2*(2*M)^3 < Q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q.gcd z.natAbs)
    rw [show Q*q.gcd z.natAbs=q from Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Nat.gcd_dvd_right ..))).trans_lt hsep
  let G : ℝ := D*(J+1)
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have jp : (0:ℝ) < J := by exact_mod_cast hJ
  have gp : 0 < G := by dsimp [G]; positivity
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have cap : 2*(2*N+(Q:ℝ))*G^4 ≤ N*(M:ℝ)^2 := by
    apply le_trans _ hcap
    have hq' : (Q:ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q (q.gcd z.natAbs)
    gcongr
  let A (m n : ℕ) := a m*b n*ZMod.stdAddChar ((u:ZMod Q)*(n:ZMod Q)⁻¹*(m:ZMod Q)⁻¹)
  have hA (m) (hm : m ∈ S) (n) (hn' : n ∈ T) : ‖A m n‖ ≤ U*V := by
    simp only [A,norm_mul,norm_char,mul_one]; exact mul_le_mul (ha m hm) (hb n hn') (norm_nonneg _) hU
  have h := normalized_box (t:=t) (l:=l) (r:=r) hJ hJM (show 0 < N by omega) S T hS hT A
    (mul_nonneg hU hV) hF (eps:=1/G) (by positivity) hA ht (fun S' T' hS' hT' f hf ↦ ?_)
  · have eq : (∑ m ∈ S, ∑ n ∈ T, if l ≤ m*n ∧ m*n < r then
        a m*b n*ZMod.stdAddChar ((z:ZMod q)*(c:ZMod q)*((s:ZMod q)*m*n)⁻¹)*phase t m n else 0) =
        ∑ m ∈ S, ∑ n ∈ T, if l ≤ m*n ∧ m*n < r then A m n*phase t m n else 0 := by
      apply sum_congr rfl; intro m hm; apply sum_congr rfl; intro n hn'
      rw [hu m n (hp _ hm).2.2 (hn _ hn')]
    rw [eq]; apply h.trans; gcongr
    have h1 : ((J:ℝ)+1)*(1/G)=1/D := by dsimp [G]; field_simp
    have h2 : 2*(F+4)/J ≤ 1/D := (div_le_div_iff₀ jp dp).mpr (by linarith)
    have hnr : 2*(D:ℝ) ≤ N := by exact_mod_cast hN
    have h3 : (2:ℝ)/N ≤ 1/D := (div_le_div_iff₀ np dp).mpr (by linarith)
    linarith [show (3:ℝ)/D = 1/D+1/D+1/D by ring]
  · have h1 := tag_rect S' T' a (fun n ↦ b n*f n) u hq (hS'.trans hS) (hT'.trans hT)
      (fun m hm ↦ hpQ m (hS' hm)) (fun n hn' ↦ hnQ n (hT' hn')) hU hV gp
      (fun m hm ↦ ha m (hS' hm))
      (fun n h ↦ (norm_mul _ _).le.trans (by simpa using mul_le_mul (hb n (hT' h)) (hf n h) (norm_nonneg _) hV)) cap
    rw [← div_eq_mul_one_div]
    convert h1 using 1
    congr 1; apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _; dsimp [A]; ring

/-- Convenient power-scale specialization. Taking `X` a small positive power of the
ambient height pays for all fixed logarithmic factors uniformly across the Fourier modes. -/
theorem large_power {q M N X s l r : ℕ} [NeZero q] (hX : 8 ≤ X)
    (hM : X^20 ≤ M) (hN : 2*X ≤ N) (hsmall : q ≤ M*N*X) (hbig : 16*M^3*X < q)
    (c : (ZMod q)ˣ) (hs : s.Coprime q) (z : ℤ) (hz : z ≠ 0) (hzX : z.natAbs ≤ X)
    (S T : Finset ℕ) (a b : ℕ → ℂ) {U V t : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (ht : |t| ≤ X*(M:ℝ)*N)
    (hS : S⊆Ico M (2*M)) (hT : T⊆Ico N (2*N))
    (hp : ∀ m∈S, m.Prime ∧ m ≠ 2 ∧ m.Coprime q) (hn : ∀ n∈T, n.Coprime q)
    (ha : ∀ m∈S, ‖a m‖ ≤ U) (hb : ∀ n∈T, ‖b n‖ ≤ V) :
    ‖∑ m ∈ S, ∑ n ∈ T, if l ≤ m*n ∧ m*n < r then
      a m*b n*ZMod.stdAddChar ((z:ZMod q)*(c:ZMod q)*((s:ZMod q)*m*n)⁻¹)*phase t m n else 0‖ ≤
      U*V*M*N*(3/X) := by
  have hx : 0 < X := by omega
  have hx1 : 1 ≤ X := by omega
  have hjm : X^3 ≤ M := (Nat.pow_le_pow_right hx (show 3 ≤ 20 by decide)).trans hM
  refine large_saving (D:=X) (J:=X^3) hx (by positivity) hjm hN c hs z hz S T a b hU hV
    (F:=(X:ℝ)) (by positivity) ht ?_ ?_ ?_ hS hT hp hn ha hb
  · have h8 : (8:ℝ) ≤ X := by exact_mod_cast hX
    push_cast; nlinarith [mul_nonneg (show 0 ≤ (X:ℝ)^2 by positivity) (show 0 ≤ (X:ℝ)-8 by linarith)]
  · apply lt_of_le_of_lt _ hbig; calc 2*(2*M)^3*z.natAbs ≤ 2*(2*M)^3*X := by gcongr
                                        _ = _ := by ring
  · have hx8 : (8:ℝ) ≤ X := by exact_mod_cast hX
    have hx1' : (1:ℝ) ≤ X := by exact_mod_cast hx1
    have hh : (q:ℝ) ≤ M*N*X := by exact_mod_cast hsmall
    have hm : (X:ℝ)^20 ≤ M := by exact_mod_cast hM
    have M1 : (1:ℝ) ≤ M := (one_le_pow₀ hx1').trans hm
    have h2 : (2:ℝ) ≤ M*X := by calc (2:ℝ) ≤ 1*8 := by norm_num
                                       _ ≤ _ := by gcongr
    have h3 : 2*(N:ℝ) ≤ M*N*X := by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sub_nonneg.mpr h2)]
    have hG : (X:ℝ)*(X^3+1) ≤ 2*X^4 := by
      calc _ ≤ (X:ℝ)*(X^3+X^3) := by gcongr; exact one_le_pow₀ hx1'
           _ = _ := by ring
    have hK : (64:ℝ) ≤ (X:ℝ)^3 := by calc (64:ℝ) ≤ 8^3 := by norm_num
                                             _ ≤ _ := by gcongr
    have hsize : 64*(X:ℝ)^17 ≤ M := calc
      _ ≤ (X:ℝ)^3*X^17 := by gcongr
      _ = (X:ℝ)^20 := by ring
      _ ≤ _ := hm
    push_cast
    calc _ ≤ 2*(M*N*(X:ℝ)+(M:ℝ)*N*X)*(2*X^4)^4 := by gcongr
         _ = (N:ℝ)*M*(64*X^17) := by ring
         _ ≤ N*(M:ℝ)*M := by gcongr
         _ = _ := by ring

#print axioms large_power
end
end Erdos970.LargeBox4
