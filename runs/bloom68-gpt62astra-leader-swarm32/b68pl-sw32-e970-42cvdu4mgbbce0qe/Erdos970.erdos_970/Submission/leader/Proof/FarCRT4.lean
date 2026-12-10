import Submission.Proof.BoxCRT4
import Submission.Proof.LargeF31

/-! Actual signed CRT floor-count discrepancy when the rational host is far
from the interval. The far hypothesis is imposed on a real range which includes
every smoothing frequency at both endpoints; it does not depend on the
reduced arithmetic modulus or on the coefficients on the box. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.BoxCRT4
noncomputable section

private lemma recover {M N q s L H : ℕ} [NeZero q] (I K : Finset ℕ)
    (f g : ℕ → ℂ) (u : (ZMod q)ˣ) (T F D U V : ℝ) (hD : 1 ≤ D)
    (hF : D^4 ≤ F) (ht : |T| = F*M*N) (hM : F ≤ M) (hN : (q:ℝ)*F^2 ≤ N)
    (hI : I ⊆ Ico M (2*M)) (hK : K ⊆ Ico N (2*N))
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hf : ∀ m∈I, ‖f m‖ ≤ U) (hg : ∀ n∈K, ‖g n‖ ≤ V) :
    ‖sumBox I K L H (fun m n ↦ f m*g n*kern u s T m n)‖ ≤ U*V*M*N*(11/D) := by
  classical
  let ch (m : ℕ) (z : ZMod q) := ZMod.stdAddChar ((u:ZMod q)*((s:ZMod q)*m*z)⁻¹)
  have hc (_m : ℕ) (_hm : _m ∈ I) (z : ZMod q) : ‖ch _m z‖ ≤ 1 :=
    (Circle.norm_coe (ZMod.toCircle _)).le
  have h := LargeF31.slab_quarter (a:=f) (b:=g) (phase:=ch) (l:=L) (r:=H)
    (Nat.pos_of_ne_zero (NeZero.ne q)) hD hF ht hM hN hI hK hc hU hV hf hg
  calc
    _ = ‖∑ m ∈ I, f m*∑ n ∈ K with L ≤ m*n ∧ m*n < H,
            g n*ch m n*RecipPhase19.E (T/((m:ℝ)*n))‖ := by
      congr 1
      simp only [sumBox,sum_filter,mul_sum]
      apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _
      split_ifs
      · unfold kern ProductBox4.phase RecipPhase19.E ch
        rw [mul_comm Complex.I]; ring
      · simp
    _ ≤ _ := h.trans_eq (by ring)

/-- Signed dyadic discrepancy, for any product slab and any unit axes when
the archimedean separation from the host is large. The hypothesis on the
raw period controls every exact conductor produced by the two CRT floors. -/
theorem far_floor {M N s v w L H t : ℕ} (I K : Finset ℕ) (a b : ℕ → ℝ)
    (A c x y : ℤ) (hxy : x≤y) (vp : 0<v) (wp : 0<w) (sp : 0<s) (tp : 0<t)
    (hM : 0<M) (hN : 0<N) (hs : s.Coprime (v*w))
    (hI : I ⊆ Ico M (2*M)) (hK : K ⊆ Ico N (2*N))
    (ui : ∀ m∈I, m.Coprime (v*w)) (uk : ∀ n∈K, n.Coprime (v*w))
    (red : IsCoprime A (v:ℤ)) (bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c)
    {U V D : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 1 ≤ D)
    (far : ∀ Z ∈ ({x,y} : Finset ℤ), ∀ α : ℝ, 1 ≤ α → α ≤ 2*Real.pi*(t:ℝ)^4 →
      let F := α * (|(Z:ℝ)-A/v|/((w:ℝ)*s*M*N))
      D^4 ≤ F ∧ F ≤ (M:ℝ) ∧ (v:ℝ)*w*F^2 ≤ (N:ℝ))
    (ha : ∀ m∈I, |a m| ≤ U) (hb : ∀ n∈K, |b n|≤V) :
    |sumBox I K L H (fun m n ↦ a m*b n*jointErr w s v c A x y m n)| ≤ U*V*M*N*(6/t+44*t^4/D) := by
  have D0 : 0 < D := by linarith
  apply (from_modes (L:=L) (H:=H) I K a b A c x y hxy vp wp sp tp hM hN hs hI hK ui uk
    red bad hU hV (eps:=11/D) (by positivity) ha hb ?_).trans_eq
  · ring
  · intro Z hZ l hl hlt d q _I _hdp _hd _hq dq u f g hf hg
    have abs_eq : |(l:ℝ)| = (l.natAbs:ℝ) := by rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    have hl1 : 1 ≤ |(l:ℝ)| := by rw [abs_eq]; exact_mod_cast hl
    have hl2 : |(l:ℝ)| ≤ (t:ℝ)^4 := by rw [abs_eq]; exact_mod_cast hlt.le
    let α := 2*Real.pi*|(l:ℝ)|
    let F := α * (|(Z:ℝ)-A/v|/((w:ℝ)*s*M*N))
    have ha1 : 1 ≤ α := one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hl1
    have ha2 : α ≤ 2*Real.pi*(t:ℝ)^4 := mul_le_mul_of_nonneg_left hl2 (by positivity)
    obtain ⟨hf1,hf2,hf3⟩ := far Z hZ α ha1 ha2
    have hqle : (q:ℝ) ≤ (v:ℝ)*w := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos vp wp) dq
    apply recover I K f g u _ F D U V hD hf1 _ hf2 ((mul_le_mul_of_nonneg_right hqle (sq_nonneg F)).trans hf3) hI hK hU hV hf hg
    rw [ang,abs_div,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2*Real.pi by positivity),
      abs_of_pos (show (0:ℝ)<w*(s:ℝ) by positivity)]
    dsimp [F,α]; field_simp

#print axioms far_floor
end
end Erdos970.BoxCRT4
