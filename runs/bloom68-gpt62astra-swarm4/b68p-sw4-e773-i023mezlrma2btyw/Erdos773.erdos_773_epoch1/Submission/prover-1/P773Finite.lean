import Submission.P773NativeHeavy
import Submission.P773FreeMinor
import Submission.P773MarkData
import Submission.P773AtomicGram

/-! Finite atomic positivity of the native two-prime matrix on every rich shell. -/
namespace P773Finite
open P773Kernel P773PairSymbol P773MarkData P773AtomicGram
noncomputable section

private lemma native_large {P N : ℕ} {U : Finset G} {K : ℝ} (hK : 2 ≤ K)
    (hscale : K^120000000 ≤ (P:ℝ)) (hN : N=P^32) (shell : P773KernelBounds.Shell P U)
    (hrich : (P:ℝ) ≤ K * U.card) (p q : Param) (h : 1/K ≤ ‖native P N U false p q‖) :
    HasSplit (K^480000000) N p.t p.h p.u p.k ∧ HasSplit (K^480000000) N q.t q.h q.u q.k ∧
    HasPiece (K^480000000) ((N:ℝ)^2) (p.t-q.t) := by
  exact rigid_marks_pow hK (by decide : 1 ≤ 120000000) (by decide)
    (P773NativeHeavy.form_rigid hK hscale hN shell hrich p.t p.u q.t q.u p.h p.k q.h q.k h)

private lemma err_le {P N M : ℕ} {K : ℝ} (hK : 2 ≤ K) (hP : K^2 ≤ (P:ℝ)) (hN : N=P^32)
    (hM : (P:ℝ) ≤ K*M) :
    max (2*(1/K)) (1120/(P:ℝ)^29+25/M) + (18/25:ℝ)*max (2*(1/K)) (1120/(P:ℝ)^29)
      + 2880*((P:ℝ)/N) ≤ 4096/K := by
  have hk : 0 < K := by linarith
  have hk1 : 1 ≤ K := by linarith
  have hkp : K ≤ (P:ℝ) := (le_self_pow₀ hk1 (by decide : 2≠0)).trans hP
  have hp0 : 0 < (P:ℝ) := hk.trans_le hkp
  have hp1 : 2 ≤ (P:ℝ) := hK.trans hkp
  have hm : K ≤ (M:ℝ) := by rw [sq] at hP; exact le_of_mul_le_mul_left (hP.trans hM) hk
  have hp28 : (1120:ℝ) ≤ (P:ℝ)^28 := (by norm_num : (1120:ℝ) ≤ 2^28).trans
    (pow_le_pow_left₀ (by norm_num) hp1 28)
  have hmesh : (1120:ℝ)/(P:ℝ)^29 ≤ 1/K := by
    rw [div_le_div_iff₀ (pow_pos hp0 _) hk, one_mul, pow_succ]
    exact mul_le_mul hp28 hkp hk.le (pow_nonneg hp0.le _)
  have hmass : (25:ℝ)/M ≤ 25/K := div_le_div_of_nonneg_left (by norm_num) hk hm
  have htr : (P:ℝ)/N ≤ 1/K := by
    rw [hN,Nat.cast_pow,div_le_div_iff₀ (pow_pos hp0 _) hk,one_mul,pow_succ]
    rw [mul_comm (P:ℝ) K]
    exact mul_le_mul_of_nonneg_right (hkp.trans (le_self_pow₀ (by linarith) (by decide : 31≠0))) hp0.le
  have herr₁ : max (2*(1/K)) (1120/(P:ℝ)^29+25/M) ≤ 26/K := max_le (by rw [mul_one_div]; gcongr; norm_num)
    (by rw [show (26:ℝ)/K=1/K+25/K by ring]; exact add_le_add hmesh hmass)
  have herr₂ : max (2*(1/K)) (1120/(P:ℝ)^29) ≤ 2/K := max_le (by rw [mul_one_div])
    (hmesh.trans (by gcongr; norm_num))
  linarith only [herr₁,herr₂,htr, show (26:ℝ)/K+(18/25)*(2/K)+2880*(1/K)≤4096/K by
    rw [show (26:ℝ)/K+(18/25)*(2/K)+2880*(1/K)=(72686/25)/K by ring];gcongr; norm_num]

/-- The finite estimate for arbitrary complex signed mixtures of independent pair symbols.
There is no hypothesis on the size of the dictionary or on a common phase grid. -/
theorem matrix {P N : ℕ} {U : Finset GaussianInt} {K : ℝ} (hK : 2 ≤ K)
    (hscale : K^4423680009216 ≤ (P:ℝ)) (hN : N=P^32) (shell : P773KernelBounds.Shell P U)
    (hrich : (P:ℝ) ≤ K*U.card) {m : ℕ} (a : Fin m → ℂ) (p : Fin m → Param) :
    (1/25:ℝ)*‖weighted a (fun i => muPair N (p i))‖^2 - (4096/K)*(l1 a)^2 ≤
      (quad a (fun i j => native P N U true (p i) (p j))).re := by
  classical
  let A := K^480000000
  let B := K^480000001
  let C := B^512
  have hk0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have mon {i j : ℕ} (h : i ≤ j) : K^i ≤ K^j := pow_le_pow_right₀ hK1 h
  have hsmall : K^120000000 ≤ (P:ℝ) := (mon (by decide)).trans hscale
  have hKA : K ≤ A := le_self_pow₀ hK1 (by decide : 480000000 ≠ 0)
  have hA1 : 1 ≤ A := hK1.trans hKA
  have hAB : 1+A ≤ B := by
    dsimp only [B]; rw [pow_succ]; change 1+A ≤ A*K
    nlinarith only [hA1,mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ K-2 by linarith)]
  have hKB : K ≤ B := hKA.trans ((by linarith : A ≤ 1+A).trans hAB)
  have hb : 2 ≤ B := hK.trans hKB
  have hBC : B ≤ C := le_self_pow₀ (by linarith) (by decide : 512≠0)
  have hAC : A ≤ C := (show A ≤ B by linarith).trans hBC
  have hc : 2 ≤ C := hb.trans hBC
  have hCp : C^9 ≤ (P:ℝ) := by
    dsimp only [C,B]; rw [←pow_mul,←pow_mul]; exact (mon (by decide)).trans hscale
  obtain ⟨hperiod,hcost⟩ := panel_scale hc hCp
  have hp2 : 2 ≤ P := by
    exact_mod_cast hK.trans ((le_self_pow₀ hK1 (by decide : 120000000≠0)).trans hsmall)
  have hp0 : 0 < P := by omega
  have hpos : 0 < N := hN ▸ pow_pos hp0 _
  have hU : U.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! bz
    rw [Nat.le_zero.mp bz,Nat.cast_zero,mul_zero] at hrich
    exact (by exact_mod_cast hp0 : (0:ℝ)<P).not_ge hrich
  have hsh (π) (hπ : π ∈ U) : InShell P π := ⟨shell.prime π hπ,shell.lo π hπ,shell.hi π hπ⟩
  have hu0 (π) (hπ : π∈U) : π ≠ 0 := by
    intro e; subst π; exact Nat.not_prime_zero (by simpa [num] using (shell.prime _ hπ))
  let good (i : Fin m) := HasSplit A N (p i).t (p i).h (p i).u (p i).k
  let Good (i : Fin m) (s : Marker N (p i)) := 0<s.d ∧ (s.d:ℝ)≤A ∧ s.A = A
  have ex (i) (hi : good i) : ∃ s, Good i s := by
    obtain ⟨d,hd,hdA,⟨split⟩⟩ := hi
    exact ⟨⟨d,A,split⟩,hd,hdA,rfl⟩
  let S := Selection.choose good ex
  have specs (i : Fin m) (hi : S.marked i) : Good i (S.pick i hi) :=
    Selection.choose_spec good ex i hi
  have nh (i j : Fin m) (H : 1/K ≤ ‖native P N U false (p i) (p j)‖) :
      good i ∧ good j ∧ HasPiece A ((N:ℝ)^2) ((p i).t - (p j).t) :=
    native_large hK hsmall hN shell hrich _ _ H
  have mh (i : Fin m) (H : 1/K ≤ ‖muPair N (p i)‖) : good i ∧ HasPiece A ((N:ℝ)^2) (p i).t :=
    scalar_marks_of_ge hK (by decide : 129 ≤ 480000000) hpos H
  have mk (i : Fin m) (h : Signal (fun i j => native P N U false (p i) (p j)) (fun i => muPair N (p i)) (1/K) i) :
      S.marked i := by
    rcases h with h | ⟨j,h|h⟩
    · exact (mh i h).1
    · exact (nh i j h).1
    · exact (nh j i h).2.1
  have low : 1/B ≤ 1/K := one_div_le_one_div_of_le hk0 hKB
  have H := S.fits_shell (w:=1/K) hp2 hN hU hsh mk (by
    intro i j hi hj L R h
    obtain ⟨di,bd,ai⟩ := specs i hi
    obtain ⟨dj,be,aj⟩ := specs j hj
    apply panel_near_of_hasPiece (K:=C) _ di dj (bd.trans hAC) (be.trans hAC)
      (ai.le.trans hAC) (aj.le.trans hAC) hperiod hcost
    rcases h with n | g
    · exact ((nh i j n).2.2).mono hAC
    · exact P773FreeMinor.panelEntry_inverse (S.pick i hi).split (S.pick j hj).split hb hpos di dj
        (bd.trans (by linarith)) (be.trans (by linarith)) (ai ▸ hAB) (aj ▸ hAB) U hu0 (low.trans g)) (by
    intro i hi L h
    obtain ⟨di,bd,ai⟩ := specs i hi
    apply panel_near_of_hasPiece (K:=C) _ di (by decide) (bd.trans hAC) (by simpa using (show 1 ≤ C by linarith))
      (ai.le.trans hAC) (by linarith) hperiod hcost
    rcases h with n | g
    · exact ((mh i n).2).mono hAC
    · exact P773FreeMinor.panelMean_inverse (S.pick i hi).split hb hpos di (bd.trans (by linarith))
        (ai ▸ hAB) U hu0 (low.trans g))
  have out := H.weighted_true shell hp0 (hN ▸ Nat.le_self_pow (by decide : 32≠0) P) a
  have E := err_le hK ((mon (by decide : 2≤4423680009216)).trans hscale) hN hrich
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right E (sq_nonneg (l1 a))) _).trans out

end
end P773Finite
