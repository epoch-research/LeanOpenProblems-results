import Submission.UpperPrune
import Submission.UpperPack

namespace E571.UpperProof
open Finset

/-- The almost-regular conclusion in a minimum-degree form convenient for transfer. -/
theorem almost_degree (F : Frame) (k : ℕ) (b : ℝ) (hb : 0≤b) (hb' : b<1) (hR : F.Rigid) (hU : F.Upper b)
    (K : ℕ) (hK : 1≤K) : ∃ A : ℝ, 0<A ∧ ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
    (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → ¬F.Anchored k G →
    (d : ℝ) ≤ A*(Fintype.card W : ℝ)^(1/((k:ℝ)+2-b)) := by
  classical
  obtain ⟨C,hC,hU⟩ := hU
  let h := k+3
  let E := (k:ℝ)+2-b
  have hE : 0<E := by dsimp [E]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  let η := 1/E
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨M,L,d₀,hm⟩ := make_light F k h ((2*K)^h) (k+1) le_rfl (by dsimp [h];omega)
  let B := M*((k+4)^(k+4)*(L+k*(L*L)))
  let H : ℝ := (B:ℝ)*C*(2:ℝ)^(1+b)
  have hH : 0≤H := by dsimp [H];positivity
  let small : ℝ := (2*h+d₀+1:ℕ)
  refine ⟨small+H^η,by dsimp [small];positivity,?_⟩
  intro W _ _ G _ d hmin hmax hn
  let n := Fintype.card W
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr Fintype.card_pos
  have hnr : (1:ℝ) ≤ (n:ℝ)^η := Real.one_le_rpow (by exact_mod_cast (Fintype.card_pos (α:=W))) hη.le
  let D := K*d
  have hdD : d≤D := Nat.le_mul_of_pos_left _ (by omega)
  by_cases hdeg : 2*h≤d ∧ d₀ ≤ D
  · have hdpos : 0<D := by have := hdeg.1; dsimp [h] at this;omega
    have hs : n*D^h ≤ (2*K)^h*(paths G h).card := by
      have hkd : D ≤ (2*K)*(d-h) := by
        have hd : d≤2*(d-h) := by omega
        exact (Nat.mul_le_mul_left K hd).trans_eq (by ring)
      calc n*D^h ≤ n*((2*K)*(d-h))^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkd _)
           _ = (2*K)^h*(n*(d-h)^h) := by rw [mul_pow];ring
           _ ≤ _ := Nat.mul_le_mul_left _ (paths_lower hmin h)
    obtain ⟨S,hS,hmc,hl⟩ := hm G hdeg.2 hmax hn (paths G h) (fun _ hp => mem_paths.mp hp) hs
    obtain ⟨m,hp,hbnd⟩ := light_packing G hb hC hU hR hn hmax S (fun p hp => mem_paths.mp (hS hp)) hl
    have hc : D^h ≤ B*n*m := by
      apply Nat.le_of_mul_le_mul_left (c:=n) _ Fintype.card_pos
      exact hmc.trans ((Nat.mul_le_mul_left _ hp).trans_eq (by dsimp [B,n];ring))
    have hc' : (D:ℝ)^h ≤ (B:ℝ)*n*m := by exact_mod_cast hc
    have hDp : 0<(D:ℝ) := by exact_mod_cast hdpos
    have hbound : (D:ℝ)^E ≤ H*n := by
      apply le_of_mul_le_mul_right (a := (D:ℝ)^(1+b)) _ (Real.rpow_pos_of_pos hDp _)
      calc (D:ℝ)^E*(D:ℝ)^(1+b) = (D:ℝ)^h := by
             rw [←Real.rpow_add hDp,show E+(1+b)=(h:ℝ) by dsimp [E,h];push_cast;ring, Real.rpow_natCast]
           _ ≤ _ := hc'.trans (mul_le_mul_of_nonneg_left hbnd (by positivity))
           _ = _ := by dsimp [H];rw [Real.mul_rpow (by norm_num) hDp.le];ring
    calc (d:ℝ) ≤ D := by exact_mod_cast hdD
         _ = ((D:ℝ)^E)^η := by rw [←Real.rpow_mul hDp.le,show E*η=1 by dsimp [η];field_simp, Real.rpow_one]
         _ ≤ (H*n)^η := Real.rpow_le_rpow (by positivity) hbound hη.le
         _ = H^η*(n:ℝ)^η := Real.mul_rpow hH hn'.le
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by dsimp [small]; positivity)) (by positivity)
  · have hdsmall : d ≤ 2*h+d₀+1 := by omega
    calc (d:ℝ) ≤ small := by dsimp only [small]; exact_mod_cast hdsmall
         _ ≤ small*(n:ℝ)^η := le_mul_of_one_le_right (by dsimp [small]; positivity) hnr
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
end E571.UpperProof
