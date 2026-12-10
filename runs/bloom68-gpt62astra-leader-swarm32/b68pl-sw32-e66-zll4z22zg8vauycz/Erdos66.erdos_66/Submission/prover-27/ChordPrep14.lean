import Submission.ChordHue14
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.Bertrand

/-! # Eventual construction of the complete palette from integral lift data

All constants, including the size `Q` of the coarse tag and the rank of the coefficient
order, are fixed before the main prime `p` grows. Both coordinate height and the entire
color budget are handled in natural arithmetic. -/

namespace Erdos66.ChordHue
open Filter Finset Erdos66.BasisHue
noncomputable section

/-- A padded digit base, bin width and auxiliary prime simultaneously satisfying all
height and palette inequalities. The coarse whole-lift hue has `Q` colors. -/
theorem eventual_palette {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (C M Q cutoff : ℕ) :
    ∃ K, ∀ᶠ p : ℕ in atTop, ∃ B W ell : ℕ, 0 < B ∧ 0 < W ∧ ell.Prime ∧
      cutoff < ell ∧ B < ell ∧ 2*(C*Nat.nthRoot r p) < B^m ∧ B ≤ K*W ∧ M*W < B ∧
      (Q*(2*K)^(m*r)*(ell^2)^r)^m ≤ p^4 := by
  let K := M+1
  let V := K*(2*C+2)
  let A := Q*(2*K)^(m*r)
  let U := A^m * (4*V)^(2*r*m)
  refine ⟨K,eventually_atTop.2 ⟨max U (((cutoff+1)^m)^r),?_⟩⟩
  intro p hp
  let t := Nat.nthRoot r p
  let n := Nat.nthRoot m t
  have hU : U ≤ p := (le_max_left ..).trans hp
  have hCn : cutoff+1 ≤ n := (Nat.le_nthRoot_iff hm.ne').mpr ((Nat.le_nthRoot_iff hr.ne').mpr ((le_max_right ..).trans hp))
  have hn : 0 < n := by omega
  have hK : 0 < K := by dsimp [K]; omega
  have htp : t^r ≤ p := Nat.pow_nthRoot_le_iff.mpr (.inl hr.ne')
  have hnt : n^m ≤ t := Nat.pow_nthRoot_le_iff.mpr (.inl hm.ne')
  have hnt' : t < (n+1)^m := Nat.lt_pow_nthRoot_add_one hm.ne' t
  let W := (2*C+2)*(n+1)
  let B := K*W
  have hW : 0 < W := by dsimp [W]; positivity
  have hB : 0 < B := Nat.mul_pos hK hW
  have hC : cutoff < B := lt_of_lt_of_le (show cutoff < n+1 by omega) (by dsimp [B,W]; nlinarith [Nat.le_mul_of_pos_left (n+1) (show 0<2*C+2 by omega), Nat.le_mul_of_pos_left W hK])
  obtain ⟨ell, hprime, hBell, hell⟩ := Nat.exists_prime_lt_and_le_two_mul B hB.ne'
  refine ⟨B,W,ell,hB,hW,hprime,hC.trans hBell,hBell,?_,le_rfl,Nat.mul_lt_mul_of_pos_right (show M < K by dsimp [K]; omega) hW,?_⟩
  · have hpow : 2*C < (K*(2*C+2))^m := by
      apply lt_of_lt_of_le ?_ (Nat.le_self_pow hm.ne' _)
      nlinarith [Nat.le_mul_of_pos_left (2*C+2) hK]
    calc 2 * (C*t) = 2*C*t := by ring
         _ ≤ 2*C*(n+1)^m := Nat.mul_le_mul_left _ hnt'.le
         _ < (K*(2*C+2))^m * (n+1)^m := Nat.mul_lt_mul_of_pos_right hpow (by positivity)
         _ = B^m := by dsimp [B,W]; rw [←mul_pow, mul_assoc]
  · have hL : ell ≤ (4*V)*n := by
      apply hell.trans; dsimp [B,W,V]; nlinarith [Nat.mul_le_mul_left (2*K*(2*C+2)) (show n+1 ≤ 2*n by omega)]
    have hnp : n^(m*r) ≤ p := by rw [pow_mul]; exact (Nat.pow_le_pow_left hnt _).trans htp
    calc
      (A * (ell^2)^r)^m = A^m * ell^(2*r*m) := by rw [mul_pow, pow_mul, pow_mul]
      _ ≤ A^m * ((4*V)*n)^(2*r*m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
      _ = U * (n^(m*r))^2 := by dsimp only [U]; rw [mul_pow, ←pow_mul]; ring_nf
      _ ≤ p * p^2 := Nat.mul_le_mul hU (Nat.pow_le_pow_left hnp _)
      _ ≤ p^4 := by
        rw [show p*p^2=p^3 by ring]
        apply Nat.pow_le_pow_right _ (by omega)
        exact (Nat.pow_pos hn).trans_le hnp

/-- Uniform coefficient-row norm for any two operators in a finite family. -/
theorem exists_row_cap {I R A : Type*} [Fintype I] [Fintype A] [CommRing R]
    (b : Module.Basis I ℤ R) (a : A → R) :
    ∃ M : ℕ, ∀ t t' v, ((∑ i, |row b (a t) v i|) + ∑ i, |row b (a t') v i|) ≤ (M:ℤ) := by
  classical
  let H := fun t v ↦ ∑ i, |row b (a t) v i|
  let U := ∑ t, ∑ v, H t v
  have h_nonneg (t v) : 0 ≤ H t v := sum_nonneg fun i _ ↦ abs_nonneg _
  have h_le (t v) : H t v ≤ U :=
    (single_le_sum (fun v _ ↦ h_nonneg t v) (mem_univ v)).trans (single_le_sum (fun j _ ↦ sum_nonneg (fun v _ ↦ h_nonneg j v)) (mem_univ t))
  exact ⟨(U+U).natAbs, fun t t' v ↦ (add_le_add (h_le t v) (h_le t' v)).trans Int.le_natAbs⟩

/-- Data with all quantitative requirements met. It is parametrized by the actual basis,
operators, section, and coarse function, so their equalities do not need to be transported. -/
structure Ready {R Z A : Type*} [CommRing R] (ell : ℕ) [Fact ell.Prime] (p m : ℕ) {r Q : ℕ}
    (b : Module.Basis (Fin r) ℤ R) (a : A → R) (L : Z → R) (coarse : Z → Fin Q) where
  C : ℕ
  B : ℕ
  W : ℕ
  K : ℕ
  hW : 0 < W
  hB : 0 < B
  base_lt : B < ell
  hBW : B ≤ K*W
  width : 2*C < B^m
  bounded : ∀ z i, |b.repr (L z) i| ≤ C
  small : ∀ t t' v, ((∑ i, |row b (a t) v i|) + ∑ i, |row b (a t') v i|)*(W:ℤ) < B
  red : Fin r → (R →+* GaloisField ell 2)
  sep : ∀ x, (∀ i, red i x = 0) → ∀ j, (ell:ℤ) ∣ b.repr x j
  size_le : (Q*(2*K)^(m*r)*(ell^2)^r)^m ≤ p^4

variable {R Z A : Type*} [CommRing R] {ell : ℕ} [Fact ell.Prime] {p m r Q : ℕ}
    {b : Module.Basis (Fin r) ℤ R} {a : A → R} {L : Z → R} {coarse : Z → Fin Q}

def Ready.toData (P : Ready ell p m b a L coarse) : Data Z (Fin r) (Fin r) R (Fin Q) (GaloisField ell 2) :=
  ⟨b,L,coarse,P.red,P.C,P.B,P.W,P.K,m,P.hW,P.hB,P.hBW,P.width,P.bounded⟩

theorem Ready.palette_le (P : Ready ell p m b a L coarse) : P.toData.size^m ≤ p^4 := by
  simpa only [Ready.toData, Data.size, Fintype.card_fin, GaloisField.card _ 2 (by decide)] using P.size_le

/-- For fixed geometry/rank, operator family, and hue budget, every large main modulus is
ready as soon as its lift function and coarse whole-lift tag are given. `aux` is exactly the
joint-coordinate-detection property of the finite radical order at the auxiliary prime. -/
theorem exists_radix_data [Fintype A] {r m : ℕ} (hr : 0 < r) (hm : 0 < m) (Q C cutoff : ℕ)
    (b : Module.Basis (Fin r) ℤ R) (a : A → R)
    (aux : ∀ (ell : ℕ) [Fact ell.Prime], cutoff < ell → ∃ f : Fin r → (R →+* GaloisField ell 2),
      ∀ x : R, (∀ i, f i x = 0) → ∀ j, (ell:ℤ) ∣ b.repr x j) :
    ∀ᶠ p : ℕ in atTop, ∀ (Z : Type*) (L : Z → R) (coarse : Z → Fin Q),
      (∀ z i, (b.repr (L z) i).natAbs ≤ C*Nat.nthRoot r p) →
      ∃ (ell : ℕ) (hprime : Fact ell.Prime), max 2 cutoff < ell ∧ Nonempty (@Ready R Z A _ ell hprime p m r Q b a L coarse) := by
  obtain ⟨M,hM⟩ := exists_row_cap b a
  obtain ⟨K,hK⟩ := eventual_palette hm hr C M Q (max 2 cutoff)
  filter_upwards [hK] with p hp
  intro Z L coarse hb
  obtain ⟨B,W,ell,hB,hW,hprime,hc,hell,hwid,hBW,hMW,hs⟩ := hp
  let : Fact ell.Prime := ⟨hprime⟩
  obtain ⟨f,hf⟩ := aux ell ((le_max_right ..).trans_lt hc)
  refine ⟨ell,inferInstance,hc,⟨⟨_,B,W,K,hW,hB,hell,hBW,hwid,?_,?_,f,hf,hs⟩⟩⟩
  · intro z i
    simpa only [Int.natCast_natAbs] using (show ((b.repr (L z) i).natAbs:ℤ) ≤ ↑(C*Nat.nthRoot r p) by exact_mod_cast hb z i)
  · intro t t' v
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hM t t' v) (Int.natCast_nonneg _))
    exact_mod_cast hMW

end
end Erdos66.ChordHue
