import Submission.Period
import Submission.Trunc
/-! Product-distribution approximation for paths on an interval. -/
noncomputable section
namespace E821.Band
open Finset
variable (b : Band)

lemma q_fact (S : Finset b.Pr) (F : ∀ p : b.Pr, ZMod p.val → ℝ) :
    b.q.r (fun x => ∏ p ∈ S, F p (x p)) = ∏ p ∈ S, (b.unif p).r (F p) := by
  let G (p : b.Pr) (x : ZMod p.val) := if p ∈ S then F p x else 1
  calc
    _ = b.q.r (fun x => ∏ p, G p (x p)) := by simp only [G, prod_ite_mem, univ_inter]
    _ = ∏ p, (b.unif p).r (G p) := by
      simp only [q, Law.pi, Law.r, ← prod_mul_distrib, Fintype.prod_sum]
    _ = _ := by
      rw [← univ_inter S, ← prod_ite_mem]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : p ∈ S <;> simp [G, hp]

lemma gap_sum {α : Type} (A : ℤ) (H : ℕ) (s : Finset α) (F : α → b.Res → ℂ) :
    b.gap A H (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, b.gap A H (F i) := by
  simp only [gap, Law.c_sum, mul_sum, sum_sub_distrib]; rw [sum_comm]

lemma gap_real (A : ℤ) (H : ℕ) (f : b.Res → ℝ) :
    ‖b.gap A H (fun x => (f x : ℂ))‖ =
      |(∑ i ∈ range H, f ((A+i:ℤ) : b.Res)) - H * b.q.r f| := by
  rw [gap, Law.c, Law.r, ← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl

lemma gap_close (A : ℤ) (H : ℕ) (f g : b.Res → ℂ) (r : b.Res → ℝ)
    (h : ∀ x, ‖f x - g x‖ ≤ r x) :
    ‖b.gap A H f‖ ≤ ‖b.gap A H g‖ + ‖b.gap A H (fun x => (r x : ℂ))‖ + 2 * H * b.q.r r := by
  have hx := norm_le_norm_sub_add (b.gap A H f) (b.gap A H g)
  have he : b.gap A H f - b.gap A H g = b.gap A H (fun x => f x - g x) := by
    simp only [gap, Law.c_sub, sum_sub_distrib, mul_sub]; ring
  rw [he] at hx
  have hb : ‖b.gap A H (fun x => f x - g x)‖ ≤
      (∑ i ∈ range H, r ((A+i:ℤ) : b.Res)) + H * b.q.r r := by
    refine (norm_sub_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun _ _ => h _) ?_)
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((b.q.norm_c _).trans (b.q.mono h)) (by positivity)
  rw [gap_real]
  linarith [le_abs_self ((∑ i ∈ range H, r ((A+i:ℤ) : b.Res)) - H * b.q.r r)]

private lemma gap_piece (A : ℤ) (H Y j i : ℕ) (hY : 1 ≤ Y) (hm : ∀ p ∈ b.P, p ≤ Y)
    (hij : i ≤ j) (F : Finset b.Pr → b.Res → ℂ)
    (hl : ∀ S, b.localOn S (F S)) (hk : ∀ S x, ‖F S x‖ ≤ 2^S.card) :
    ‖b.gap A H (fun x => ∑ S ∈ (univ : Finset b.Pr).powersetCard i, F S x)‖ ≤
      (Y:ℝ)^j * (2 * (Y:ℝ)^j * 2^j) := by
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY
  rw [gap_sum]
  refine (norm_sum_le_of_le _ (n:=fun _ => 2 * (Y:ℝ)^j * 2^j) ?_).trans ?_
  · intro S hS
    have hsj := (mem_powersetCard.mp hS).2.le.trans hij
    refine (b.gap_local A H S _ (hl S) _ (by positivity) (hk S)).trans ?_
    have hpd : b.cardP S ≤ Y ^ j := (prod_le_pow_card S _ Y (fun i _ => hm _ i.property)).trans
      (Nat.pow_le_pow_right hY hsj)
    have hpd' : (b.cardP S : ℝ) ≤ (Y:ℝ)^j := by exact_mod_cast hpd
    gcongr; norm_num
  · rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_coe]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hp : b.P ⊆ Icc 1 Y := fun p h => mem_Icc.mpr ⟨(b.prime p h).pos, hm p h⟩
    have hy' : b.P.card ≤ Y := by simpa using card_le_card hp
    exact_mod_cast (Nat.choose_le_pow b.P.card i).trans
      ((Nat.pow_le_pow_left hy' i).trans (Nat.pow_le_pow_right hY hij))

lemma atom_bound (A : ℤ) (H Y j : ℕ) (hY : 1 ≤ Y) (hm : ∀ p ∈ b.P, p ≤ Y)
    (a : ℝ) (ha : 0 ≤ a) (f : b.Res → ℂ) (hf : b.atom a f) :
    ‖b.gap A H f‖ ≤ error b.L a Y H j := by
  obtain ⟨c, g, hc, hg, hcost, h⟩ := hf
  let V (p : b.Pr) (x : b.Res) := g p (x p) - c p
  let U (S : Finset b.Pr) (x : b.Res) := ∏ p ∈ S, V p x
  let G (S : Finset b.Pr) (x : b.Res) := (∏ p ∈ univ \ S, c p) * U S x
  let R (x : b.Res) := ∑ S ∈ univ.powersetCard j, ‖U S x‖
  have hlu (S) : b.localOn S (U S) := fun x y hx => Finset.prod_congr rfl fun p hp => by simp [V,hx p hp]
  have hku (S x) : ‖U S x‖ ≤ (2:ℝ)^S.card := by
    rw [show U S x = _ from rfl, norm_prod]
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun p _ =>
      (norm_sub_le _ _).trans (by linarith [hc p, hg p (x p)])
  have hR : b.q.r R ≤ (a*b.L)^j / j.factorial := by
    unfold R; rw [Law.r_sum]
    have hz := elem_le (univ : Finset b.Pr) (fun p => a * (b.unif p).w 0)
      (fun p _ => mul_nonneg ha ((b.unif p).pos _)) j
    rw [← mul_sum, b.sum_mass] at hz
    refine le_trans (sum_le_sum fun S _ => ?_) hz
    simp only [U, V, norm_prod]
    rw [b.q_fact S (fun p x => ‖g p x - c p‖)]
    exact prod_le_prod (fun p _ => Law.nonneg _ fun _ => norm_nonneg _) (fun p _ => hcost p)
  let P (i : ℕ) (x : b.Res) := ∑ S ∈ univ.powersetCard i, G S x
  let M := (Y:ℝ)^j * (2 * (Y:ℝ)^j * 2^j)
  have hb : ∀ i ≤ j, ‖b.gap A H (P i)‖ ≤ M := by
    intro i hi
    refine b.gap_piece A H Y j i hY hm hi G (fun S x y hx => by simp only [G, hlu S x y hx]) ?_
    intro S x
    unfold G; rw [norm_mul, norm_prod]
    exact (mul_le_of_le_one_left (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun p _ => hc p))).trans (hku S x)
  have hp : ‖b.gap A H (fun x => ∑ i ∈ range j, P i x)‖ ≤ (j:ℝ)*M := by
    rw [gap_sum]
    simpa using norm_sum_le_of_le (s := range j) (f := fun i => b.gap A H (P i))
      (n:=fun _ => M) (fun i h => hb i (mem_range.mp h).le)
  have hr : ‖b.gap A H (fun x => (R x : ℂ))‖ ≤ M := by
    simp only [R, Complex.ofReal_sum]
    refine b.gap_piece A H Y j j hY hm le_rfl (fun S x => ‖U S x‖) ?_ ?_
    · intro S x y hxy; dsimp; rw [hlu S x y hxy]
    · intro S x; simpa using hku S x
  refine (b.gap_close A H f (fun x => ∑ i ∈ range j, P i x) R ?_).trans ?_
  · intro x
    rw [h]
    simpa only [P,G,R,U,V,norm_prod] using prod_cut univ (fun p => g p (x p)) c
      (fun p _ => hg _ _) (fun p _ => hc p) j
  · refine (add_le_add (add_le_add hp hr) (mul_le_mul_of_nonneg_left hR (by positivity))).trans ?_
    rw [error, ← add_one_mul, ← mul_div_assoc]
    apply add_le_add_left
    let X := 2*(Y:ℝ)+2
    have hx : 2 ≤ X := by unfold X; linarith [(Nat.cast_nonneg (α:=ℝ) Y)]
    have hy : (Y:ℝ) ≤ X := by unfold X; linarith [(Nat.cast_nonneg (α:=ℝ) Y)]
    have hj : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j))
    calc
      _ ≤ X^j * (X^j * (X * X^j * X^j)) := by
        dsimp only [M]
        have := hj.trans (pow_le_pow_left₀ (by norm_num) hx j)
        gcongr
      _ = X^(j+(j+(1+j+j))) := by simp only [pow_add,pow_one]
      _ ≤ X^(4*(j+1)) := pow_le_pow_right₀ (by linarith) (by omega)
end E821.Band
