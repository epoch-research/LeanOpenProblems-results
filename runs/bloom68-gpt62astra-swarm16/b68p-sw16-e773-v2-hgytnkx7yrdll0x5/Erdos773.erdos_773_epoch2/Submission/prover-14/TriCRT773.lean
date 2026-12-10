import Submission.TriCRTGlue
import Submission.TriCRTMixed

/-! §4 bounded-word endpoint: from the original flat count and §3's tail input to
simultaneous ordinary peaks on mass ≥r⁻³, at threshold r⁻¹⁶⁰. This is not by itself
an Erdős 773 disproof. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section

/-- The f118 arithmetic scale only enters through the numerical budgets and the
explicit unconditional squared-tail premise. In particular the good rows and the
common t,j, as well as the signed radian parameter ω, are all conclusions. -/
theorem bounded_frame_f118 {I : Type*} (rows : Finset I) (F : I → PrimitiveFrame) (lag : I → ℤ)
    (p : I → ℝ) {W : ℕ} (N : ℕ) [NeZero N] (f g h : BoundedWord W) (D K A r ρ : ℝ)
    (hW : (W:ℝ) ≤ K*N) (hK : 1 ≤ K) (hD : 0 ≤ D) (hN : (K*D)^2 ≤ N)
    (hd : ∀ i ∈ rows, ∀ d ∈ ({(F i).row.a,(F i).row.b,(F i).row.c}:Finset ℕ), D ≤ K*d ∧ (d:ℝ) ≤ K*D)
    (hA : (27*K^4)^3 ≤ A) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 10*A ≤ r*ρ)
    (hp : ∀ i ∈ rows, 0 ≤ p i) (hsub : ∑ i ∈ rows,p i ≤ 1)
    (hcount : ρ ≤ ∑ i ∈ rows,p i*‖(F i).flatCount N D (lag i) f g h‖)
    (tails : let X := fun i => (F i).data N K (lag i) f g h
      let τ := 1/r^160; let E := A*(τ+1/r^140)
      ∀ t : (i : I) → ZMod (X i).B,
        (∑ i ∈ rows,p i*((X i).T₁ τ (t i))^2) ≤ E ∧ (∑ i ∈ rows,p i*((X i).T₂ τ (t i))^2) ≤ E ∧
        (∑ i ∈ rows,p i*((X i).T₃ τ (t i))^2) ≤ E) :
    ∃ t : (i : I) → ZMod ((F i).row.B₀ (K*N)), ∃ U ⊆ rows,
      1/r^3 ≤ (∑ i ∈ U,p i) ∧ ∀ i ∈ U, let u := F i
        ρ/2 ≤ ‖u.flatCount N D (lag i) f g h‖ ∧ ∃ j : ZMod u.row.Q,
          let ω := -2*Real.pi*u.row.freq (grid (t i)) j
          (N:ℝ)*(1/r^160) ≤ ‖Bias.derivSum W f.val (d₁ u.m u.n*lag i) (d₁ u.m u.n*ω)‖ ∧
          (N:ℝ)*(1/r^160) ≤ ‖Bias.derivSum W g.val (d₂ u.m u.n*lag i) (d₂ u.m u.n*ω)‖ ∧
          (N:ℝ)*(1/r^160) ≤ ‖Bias.derivSum W h.val (d₃ u.m u.n*lag i) (-d₃ u.m u.n*ω)‖ := by
  let L := 27*K^4
  let e := A*(1/r^160+1/r^140)
  have hL : 1 ≤ L := by dsimp [L]; linarith [one_le_pow₀ (n:=4) hK]
  have hLL : L ≤ L^3 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
  have ha : 1 ≤ A := hL.trans (hLL.trans hA)
  have hrp : 0 ≤ r := by by_contra! hn; linarith [mul_neg_of_neg_of_pos hn hρ]
  have har : 10*A ≤ r := hR.trans (mul_le_of_le_one_right hrp hρ')
  have hr : 2 ≤ r := by linarith
  have hh : L ≤ r^10 := (hLL.trans hA).trans (by
    apply le_trans (by linarith : A ≤ r); simpa using pow_le_pow_right₀ (by linarith : 1 ≤ r) (show 1 ≤ 10 by decide))
  have hρr : 1/r ≤ ρ/2 := by apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr; linarith
  obtain ⟨t,U,hU,hm,hs⟩ := bounded_frame_peaks rows F lag p N f g h D K r ρ (1/r^160) e e e
    hW hK hD hN hd hr hh hρ.le hρr hp hsub hcount tails
  have he : e+e+e ≤ 3*A*(1/r^160+1/r^140) := by dsimp [e]; linarith
  exact ⟨t,U,hU,(retained_mass hr ha (by dsimp [L]; positivity : 0<L) hA hρ' hR he).trans hm,hs⟩

end
end Erdos773.TriCRT
