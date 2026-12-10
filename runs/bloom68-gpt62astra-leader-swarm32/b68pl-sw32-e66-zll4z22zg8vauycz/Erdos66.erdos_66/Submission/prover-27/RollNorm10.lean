import Submission.RollTape10

/-! # Density-normalized buffered transfer and loss estimates -/

namespace Erdos66.Roll
open Finset Erdos66.Buffered10.Tape
variable (M : Model)

lemma Model.wallGrid_card (u d : ℕ) : Fintype.card (WallGrid M u d) = M.U u * ∏ i ∈ range d, M.p (u+i) ^ 2 := by
  simp only [WallGrid, Fintype.card_prod, Fintype.card_pi, ZMod.card, sq]
  rw [Fin.prod_univ_eq_prod_range (fun i => M.p (u+i) * M.p (u+i))]

lemma Model.gridCard_mul_buffers (u d : ℕ) : Fintype.card (WallGrid M u d) * (∏ i ∈ range d, M.b (u+i)^2) = M.U (u+d) := by
  rw [M.wallGrid_card]
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [prod_range_succ, Nat.add_succ, Model.U, Model.rad]
    change _ = M.U (u+d) * (M.b (u+d)*M.p (u+d))^2
    rw [← ih]; ring

lemma Model.den_pos_n (t : ℕ) : 0 < M.den t := prod_pos fun c _ => (M.prime_p c).pos

noncomputable def Model.gridDensity (u d t s : ℕ) (B : ℕ → ℕ → Prop) (z : WallGrid M u d) : ℝ :=
  (∑ a, M.gridWeight u d t s B a (z-a) : ℤ) * (M.den t * M.den s : ℕ) / Fintype.card (WallGrid M u d)

noncomputable def Model.cycleDensity (T t s : ℕ) (B : ℕ → ℕ → Prop) (n : ℕ) : ℝ :=
  (cycPair T (M.rawWeight t s B) n : ℝ) * (M.den t * M.den s : ℕ) / T

/-- Direct real-valued bounds, with no additional losses from rounding. -/
lemma Model.gridRaw_real_bounds {u d t s : ℕ} {B : ℕ → ℕ → Prop}
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u) (lo hi : ℝ)
    (hl : ∀ z, lo ≤ (∑ a, M.gridWeight u d t s B a (z-a) : ℤ))
    (hh : ∀ z, (∑ a, M.gridWeight u d t s B a (z-a) : ℤ) ≤ hi) (n : ℕ) :
    (∏ i ∈ range d, ((M.b (u+i):ℝ)-1)^2)*lo ≤ (cycPair (M.U (u+d)) (M.rawWeight t s B) n : ℝ) ∧
      (cycPair (M.U (u+d)) (M.rawWeight t s B) n : ℝ) ≤ (∏ i ∈ range d, ((M.b (u+i):ℝ)+1)^2)*hi := by
  obtain ⟨h1,h2⟩ := M.gridRaw_to_cyclic hut htu hkt hus hsu hks ⌈lo⌉ ⌊hi⌋
    (fun z => Int.ceil_le.mpr (hl z)) (fun z => Int.le_floor.mpr (hh z)) n
  have r1 := (Int.cast_le (R:=ℝ)).mpr h1
  have r2 := (Int.cast_le (R:=ℝ)).mpr h2
  push_cast at r1 r2
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (Int.le_ceil lo) (prod_nonneg (fun i _ => sq_nonneg _))) r1,
    r2.trans (mul_le_mul_of_nonneg_left (Int.floor_le hi) (prod_nonneg (fun i _ => sq_nonneg _)))⟩

private lemma gain_factor (u d : ℕ) (x : ℝ) :
    (∏ i ∈ range d, ((M.b (u+i):ℝ)+x)^2) =
    (∏ i ∈ range d, (1+x*(M.b (u+i):ℝ)⁻¹)^2) * (∏ i ∈ range d, (M.b (u+i):ℝ)^2) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  have hb : (M.b (u+i):ℝ) ≠ 0 := by exact_mod_cast (M.b_pos _).ne'
  field_simp

/-- Actual cycle's normalized density lies between the two normalized product-grid
bounds times `∏(1±1/b_c)²`. Any extra pair-label restriction `B` is propagated. -/
lemma Model.gridDensity_bounds {u d t s : ℕ} {B : ℕ → ℕ → Prop}
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u) (lo hi : ℝ)
    (hl : ∀ z, lo ≤ M.gridDensity u d t s B z)
    (hh : ∀ z, M.gridDensity u d t s B z ≤ hi) (n : ℕ) :
    (∏ i ∈ range d, (1-(M.b (u+i):ℝ)⁻¹)^2)*lo ≤ M.cycleDensity (M.U (u+d)) t s B n ∧
      M.cycleDensity (M.U (u+d)) t s B n ≤ (∏ i ∈ range d, (1+(M.b (u+i):ℝ)⁻¹)^2)*hi := by
  let G : ℝ := Fintype.card (WallGrid M u d)
  let D : ℝ := (M.den t * M.den s : ℕ)
  let V : ℝ := M.U (u+d)
  have hG : 0<G := by dsimp [G]; exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card (WallGrid M u d))
  have hD : 0<D := by dsimp [D]; exact_mod_cast Nat.mul_pos (M.den_pos_n t) (M.den_pos_n s)
  have hV : 0<V := by dsimp [V]; exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne (M.U (u+d))))
  have hVol : G*(∏ i ∈ range d, (M.b (u+i):ℝ)^2)=V := by
    simpa only [G,V, Nat.cast_mul,Nat.cast_pow,Nat.cast_prod] using congrArg Nat.cast (M.gridCard_mul_buffers u d) (β:=ℝ)
  have h1 (z) : lo*G/D ≤ (∑ a, M.gridWeight u d t s B a (z-a) : ℤ) := by
    exact (div_le_iff₀ hD).mpr ((le_div_iff₀ hG).mp (hl z))
  have h2 (z) : ((∑ a, M.gridWeight u d t s B a (z-a) : ℤ):ℝ) ≤ hi*G/D := by
    exact (le_div_iff₀ hD).mpr ((div_le_iff₀ hG).mp (hh z))
  obtain ⟨hL,hH⟩ := M.gridRaw_real_bounds hut htu hkt hus hsu hks (lo*G/D) (hi*G/D) h1 h2 n
  have g1 := gain_factor M u d (-1)
  have g2 := gain_factor M u d 1
  simp only [neg_one_mul, ← sub_eq_add_neg] at g1
  simp only [one_mul] at g2
  rw [g1] at hL
  rw [g2] at hH
  change _ ≤ _*D/V ∧ _*D/V ≤ _
  constructor
  · apply (le_div_iff₀ hV).mpr; rw [← hVol]
    convert (mul_le_mul_of_nonneg_right hL hD.le) using 1; field_simp
  · apply (div_le_iff₀ hV).mpr; rw [← hVol]
    convert (mul_le_mul_of_nonneg_right hH hD.le) using 1; field_simp


lemma Model.bufferRecip_le_one (c : ℕ) : (M.b c:ℝ)⁻¹ ≤ 1 := by
  have h : 1 ≤ (M.b c:ℝ) := by exact_mod_cast (M.b_pos c)
  exact (inv_le_one₀ (by linarith)).mpr h

noncomputable def Model.bufferLoss (u d : ℕ) : ℝ := ∑ i ∈ range d, (M.b (u+i):ℝ)⁻¹

lemma Model.bufferLoss_nonneg (u d : ℕ) : 0 ≤ M.bufferLoss u d := sum_nonneg fun _ _ => by positivity

lemma Model.bufferLoss_le {u d : ℕ} {B : ℝ} (hB : 0 < B) (hb : ∀ i < d, B ≤ M.b (u+i)) :
    M.bufferLoss u d ≤ d / B := by
  unfold Model.bufferLoss
  calc _ ≤ ∑ _ ∈ range d, B⁻¹ := sum_le_sum fun i hi => inv_anti₀ hB (hb i (mem_range.mp hi))
       _ = _ := by simp [div_eq_mul_inv]

/-- Linearize the gains for all buffer lengths at once, assuming small total reciprocal sum. -/
lemma Model.buffer_gains_close (u d : ℕ) (h : M.bufferLoss u d ≤ 1/2) :
    1 - 2*M.bufferLoss u d ≤ ∏ i ∈ range d, (1-(M.b (u+i):ℝ)⁻¹)^2 ∧
    (∏ i ∈ range d, (1+(M.b (u+i):ℝ)⁻¹)^2) ≤ 1 + 6*M.bufferLoss u d := by
  have sn (j : ℕ) := M.bufferLoss_nonneg u j
  have L (j : ℕ) : 1 - M.bufferLoss u j ≤ ∏ i ∈ range j, (1-(M.b (u+i):ℝ)⁻¹) := by
    induction j with
    | zero => simp [Model.bufferLoss]
    | succ j ih =>
      have e : M.bufferLoss u (j+1) = M.bufferLoss u j + (M.b (u+j):ℝ)⁻¹ := sum_range_succ ..
      rw [e, prod_range_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (M.bufferRecip_le_one _)))
      nlinarith [mul_nonneg (sn j) (inv_nonneg.mpr (Nat.cast_nonneg (M.b (u+j)) : (0:ℝ) ≤ _))]
  have H (j : ℕ) : (1-M.bufferLoss u j) * (∏ i ∈ range j, (1+(M.b (u+i):ℝ)⁻¹)) ≤ 1 := by
    induction j with
    | zero => simp [Model.bufferLoss]
    | succ j ih =>
      have e : M.bufferLoss u (j+1) = M.bufferLoss u j + (M.b (u+j):ℝ)⁻¹ := sum_range_succ ..
      rw [e, prod_range_succ, mul_comm (∏ _ ∈ range j, _), ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg (fun _ _ => by positivity))) ih
      nlinarith [mul_nonneg (sn j) (inv_nonneg.mpr (Nat.cast_nonneg (M.b (u+j)) : (0:ℝ) ≤ _)), sq_nonneg ((M.b (u+j):ℝ)⁻¹)]
  have s0 := sn d
  have he : (∏ i ∈ range d, (1+(M.b (u+i):ℝ)⁻¹)) ≤ 1+2*M.bufferLoss u d := by
    apply le_of_mul_le_mul_left (a := (1-M.bufferLoss u d)) _ (by linarith)
    exact (H d).trans (by nlinarith [mul_nonneg s0 (sub_nonneg.mpr h)])
  rw [prod_pow, prod_pow]
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ (by linarith) (L d) 2)
    nlinarith [sq_nonneg (M.bufferLoss u d)]
  · refine le_trans (pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) he 2) ?_
    nlinarith [mul_nonneg s0 (sub_nonneg.mpr h)]

/-- Uniform relative error for the actual periodic density, in the sense needed by the
weighted-near expectation theorem. Unfiltered near slices use `B := fun _ _ => True`. -/
lemma Model.cycleDensity_close {u d t s : ℕ} {B : ℕ → ℕ → Prop}
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hS : M.bufferLoss u d ≤ 1/2)
    (hg : ∀ z, |M.gridDensity u d t s B z - 1| ≤ ρ) (n : ℕ) :
    |M.cycleDensity (M.U (u+d)) t s B n - 1| ≤ ρ + 12*M.bufferLoss u d := by
  obtain ⟨h1,h2⟩ := M.gridDensity_bounds hut htu hkt hus hsu hks (1-ρ) (1+ρ)
    (fun z => by linarith [(abs_le.mp (hg z)).1]) (fun z => by linarith [(abs_le.mp (hg z)).2]) n
  obtain ⟨l,u'⟩ := M.buffer_gains_close u d hS
  have s0 := M.bufferLoss_nonneg u d
  apply abs_le.mpr
  constructor
  · have := (mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hr')).trans h1
    nlinarith [mul_nonneg s0 hr]
  · have := h2.trans (mul_le_mul_of_nonneg_right u' (by linarith : 0 ≤ 1+ρ))
    nlinarith [mul_nonneg s0 (sub_nonneg.mpr hr')]

/-- Upper bound for a restricted, possibly rare, label-pair condition. -/
lemma Model.cycleDensity_le {u d t s : ℕ} {B : ℕ → ℕ → Prop}
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hS : M.bufferLoss u d ≤ 1/2)
    (hg : ∀ z, M.gridDensity u d t s B z ≤ ρ) (n : ℕ) :
    M.cycleDensity (M.U (u+d)) t s B n ≤ (1+6*M.bufferLoss u d)*ρ := by
  have h0 (z : WallGrid M u d) : 0 ≤ M.gridDensity u d t s B z := by
    unfold Model.gridDensity
    have a0 : 0 ≤ ∑ a, M.gridWeight u d t s B a (z-a) := by
      apply sum_nonneg; intro a _; unfold Model.gridWeight; split <;> decide
    exact div_nonneg (mul_nonneg (by exact_mod_cast a0) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact (M.gridDensity_bounds hut htu hkt hus hsu hks 0 ρ h0 hg n).2.trans (mul_le_mul_of_nonneg_right (M.buffer_gains_close u d hS).2 hr)

/-- The normalization in the form used for tracking the expected mass on a near slice.
For the full raw mean take `B := fun _ _ => True`. -/
lemma Model.cycleDensity_eq_card (P t s n : ℕ) (B : ℕ → ℕ → Prop) [DecidablePred (fun a => M.raw t a)]
    [DecidablePred (fun b => M.raw s b)] [DecidableRel B] :
    M.cycleDensity P t s B n =
    (#((range P).filter (fun i => M.raw t i ∧ M.raw s ((n%P+P-i%P)%P) ∧
      B (M.label t i) (M.label s ((n%P+P-i%P)%P)))) : ℝ) * M.den t * M.den s / P := by
  classical
  have heq i (hi : i ∈ range P) : (P-i+n%P)%P=(n%P+P-i%P)%P := by
    rw [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.add_sub_assoc (mem_range.mp hi).le, Nat.add_comm]
  have hCard : cycPair P (M.rawWeight t s B) n =
      (#((range P).filter (fun i => M.raw t i ∧ M.raw s ((n%P+P-i%P)%P) ∧ B (M.label t i) (M.label s ((n%P+P-i%P)%P)))) : ℤ) := by
    rw [cycPair, ← sum_boole]
    apply sum_congr rfl; intro i hi
    simp only [Model.rawWeight, heq i hi]
  rw [Model.cycleDensity, hCard]
  push_cast; ring

end Erdos66.Roll
#print axioms Erdos66.Roll.Model.cycleDensity_close
#print axioms Erdos66.Roll.Model.cycleDensity_le
#print axioms Erdos66.Roll.Model.cycleDensity_eq_card
