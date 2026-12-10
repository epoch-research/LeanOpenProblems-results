import Submission.Proof.ProductBox4
import Submission.Proof.ResidueMix4

/-! Uniform moderate-conductor bound for an actual dyadic product window with a rational
inverse twist and a real reciprocal-product twist. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.Moderate4
open ProductBox4 ResidueMix4
noncomputable section
variable {q M N J j l r : ℕ} [NeZero q]

private lemma mode_norm (s : ZMod q) : ‖ZMod.stdAddChar s‖ = 1 := Circle.norm_coe (ZMod.toCircle s)

/-- Product-window consequence with an explicit continuously variable angular height cost. -/
theorem moderate_box (hj : 0 < j) (hJ : 0 < J) (hJM : J ≤ M) (hqM : q ≤ M) (hqN : q ≤ N)
    (c : (ZMod q)ˣ) (S T : Finset ℕ) (a b : ℕ → ℂ) {U V F t : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hF : 0 ≤ F) (ht : |t| ≤ F*M*N)
    (hS : S ⊆ Ico M (2*M)) (hT : T ⊆ Ico N (2*N))
    (huS : ∀ m∈S, m.Coprime q) (huT : ∀ n∈T, n.Coprime q)
    (ha : ∀ m∈S, ‖a m‖ ≤ U) (hb : ∀ n∈T, ‖b n‖ ≤ V) :
    ‖∑ m ∈ S, ∑ n ∈ T, if l ≤ m*n ∧ m*n < r then
      a m*b n*ZMod.stdAddChar ((c:ZMod q)*(j:ZMod q)*(m:ZMod q)⁻¹*(n:ZMod q)⁻¹)*phase t m n
      else 0‖ ≤ U*V*M*N*((J+1)*(3*Real.sqrt ((j:ℝ)/q))+2*(F+4)/J+2/N) := by
  refine normalized_box hJ hJM ((NeZero.pos q).trans_le hqN) S T hS hT _ (mul_nonneg hU hV) hF
    (show (0:ℝ) ≤ 3*Real.sqrt ((j:ℝ)/q) by positivity) ?_ ht ?_
  · intro m hm n hn
    simp only [norm_mul, mode_norm, mul_one]
    exact mul_le_mul (ha m hm) (hb n hn) (norm_nonneg _) hU
  · intro S' T' hs' ht' f hf
    have h1 := moderate_rect hj hqM hqN c S' T' a (fun n ↦ b n*f n) hU hV
      (fun m hm ↦ ⟨(mem_Ico.mp (hS (hs' hm))).2,huS _ (hs' hm)⟩)
      (fun n hn ↦ ⟨(mem_Ico.mp (hT (ht' hn))).2,huT _ (ht' hn)⟩)
      ((card_le_card (hs'.trans hS)).trans (by simp; omega))
      ((card_le_card (ht'.trans hT)).trans (by simp; omega)) (fun m hm ↦ ha m (hs' hm))
      (fun n hn ↦ (norm_mul _ _).le.trans (by simpa using mul_le_mul (hb n (ht' hn)) (hf n hn) (norm_nonneg _) hV))
    
    convert h1 using 1
    · congr 1; apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _; ring
    · ring

omit [NeZero q] in
private lemma inv_prod (s m n : ℕ) (hs : s.Coprime q) (hm : m.Coprime q) (hn : n.Coprime q) :
    ((s:ZMod q)*m*n)⁻¹ = (s:ZMod q)⁻¹*(m:ZMod q)⁻¹*(n:ZMod q)⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  rw [show (s:ZMod q)*m*n*((s:ZMod q)⁻¹*(m:ZMod q)⁻¹*(n:ZMod q)⁻¹) =
    ((s:ZMod q)*(s:ZMod q)⁻¹)*((m:ZMod q)*(m:ZMod q)⁻¹)*((n:ZMod q)*(n:ZMod q)⁻¹) by ring,
    ZMod.coe_mul_inv_eq_one _ hs, ZMod.coe_mul_inv_eq_one _ hm, ZMod.coe_mul_inv_eq_one _ hn]
  simp

/-- For any requested integer saving `D`, any unit numerator `c`, arbitrary signed nonzero
frequency `z` and any fixed unit cofactor `s`, the displayed polynomial conditions on the
period and grid ensure a relative bound `3/D` even after a moving product cutoff. -/
theorem moderate_saving {s D : ℕ} (hd : 0 < D) (hJ : 0 < J) (hJM : J ≤ M)
    (hqM : q ≤ M) (hqN : q ≤ N) (hN : 2*D ≤ N) (c : (ZMod q)ˣ) (hs : s.Coprime q)
    (z : ℤ) (hz : z ≠ 0) (S T : Finset ℕ) (a b : ℕ → ℂ) {U V F t : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hF : 0 ≤ F) (ht : |t| ≤ F*M*N)
    (hgrid : 2*(F+4)*D ≤ J) (hperiod : (z.natAbs:ℝ)*(3*D*(J+1))^2 ≤ q)
    (hS : S ⊆ Ico M (2*M)) (hT : T ⊆ Ico N (2*N))
    (huS : ∀ m∈S, m.Coprime q) (huT : ∀ n∈T, n.Coprime q)
    (ha : ∀ m∈S, ‖a m‖ ≤ U) (hb : ∀ n∈T, ‖b n‖ ≤ V) :
    ‖∑ m ∈ S, ∑ n ∈ T, if l ≤ m*n ∧ m*n < r then
      a m*b n*ZMod.stdAddChar ((z:ZMod q)*(c:ZMod q)*((s:ZMod q)*m*n)⁻¹)*phase t m n else 0‖ ≤
      U*V*M*N*(3/D) := by
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have jp : (0:ℝ) < J := by exact_mod_cast hJ
  have qp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have np : (0:ℝ) < N := qp.trans_le (by exact_mod_cast hqN)
  have x : 0 < 3*(D:ℝ)*(J+1) := by positivity
  have zrate : Real.sqrt ((z.natAbs:ℝ)/q) ≤ 1/(3*D*(J+1)) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [div_pow, one_pow, div_le_div_iff₀ qp (sq_pos_of_pos x), one_mul]; exact hperiod
  have hsmall : (J+1)*(3*Real.sqrt ((z.natAbs:ℝ)/q))+2*(F+4)/J+2/N ≤ 3/D := by
    have h1 : ((J:ℝ)+1)*(3*Real.sqrt ((z.natAbs:ℝ)/q)) ≤ 1/D := calc
      _ ≤ ((J:ℝ)+1)*(3*(1/(3*D*(J+1)))) := by gcongr
      _ = _ := by field_simp
    have h2 : 2*(F+4)/J ≤ 1/D := (div_le_div_iff₀ jp dp).mpr (by linarith)
    have hnr : 2*(D:ℝ) ≤ N := by exact_mod_cast hN
    have h3 : (2:ℝ)/N ≤ 1/D := (div_le_div_iff₀ np dp).mpr (by linarith)
    linarith [show (3:ℝ)/D = 1/D+1/D+1/D by ring]
  let d := c*(ZMod.unitOfCoprime s hs)⁻¹
  have dval : (d:ZMod q) = c*(s:ZMod q)⁻¹ := rfl
  obtain ⟨c', hc'⟩ : ∃ c' : (ZMod q)ˣ, (c':ZMod q)*(z.natAbs:ZMod q) = (z:ZMod q)*(d:ZMod q) := by
    rcases le_or_gt 0 z with h|h
    · use d
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]; ring
    · use -d
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg h]; push_cast; ring
  have h := moderate_box (l:=l) (r:=r) (Int.natAbs_pos.mpr hz) hJ hJM hqM hqN c' S T a b
    hU hV hF ht hS hT huS huT ha hb
  refine (le_of_eq ?_).trans (h.trans (mul_le_mul_of_nonneg_left hsmall (by positivity)))
  congr 1; apply sum_congr rfl; intro m hm; apply sum_congr rfl; intro n hn
  split_ifs <;> try rfl
  rw [inv_prod s m n hs (huS m hm) (huT n hn), hc', dval]; ring_nf

#print axioms moderate_saving
end
end Erdos970.Moderate4
