import Submission.Proof.Work.PolarPeelBill32

/-! # Strict-leaf price, uniform in the parent realization

The higher-order callbacks see actual query masks (rather than a promise that the
whole cross-product avoids parent-exempt cliques). Each batch is priced at one
fixed multiple of the parent scale, independently of the data and scale induction
coefficient. The residual alone sees the smaller-scale coefficient `K`.
-/
noncomputable section
namespace Erdos1083.PolarPeel32
open PolarClaims5 Finset

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {cx : ℕ → Space V → Prop} {cy : ℕ → Space W → Prop}
  {p q e f R r M : ℕ} {X Xc : Finset (Space V)} {Y Yc : Finset (Space W)}
  {ε : ℝ} {F : Space V → Space W → Prop}

/-- Standalone promotion cost at one fixed grade. -/
theorem moved_price {b k : ℕ} (C : PeelCert cx p e r Xc) (E : Finset (Space V × Space W))
    (gX : Good cx p e R X) (hXc : Xc ⊆ X) (ends : ∀ z ∈ E, z.2 ∈ Yc)
    (hR : 1 ≤ R) (hk : e+k < p) {H : ℝ} (hH : 0 ≤ H)
    (hq : ((queries C k F E Yc).card : ℝ) ≤ H * price (p-(e+k)) b (expansion p M * R) ε) :
    ((moved C k F E).card : ℝ) ≤ (H * price (p-e) b (expansion p M) ε) * price (p-e) b R ε := by
  have hp := mass_price (b := b) (ε := ε) hk (expansion_pos p M) hR
  calc
    _ ≤ (R:ℝ)^k * (queries C k F E Yc).card := by exact_mod_cast card_moved_le C gX hXc ends
    _ ≤ (R:ℝ)^k * (H * price (p-(e+k)) b (expansion p M * R) ε) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = H * ((R:ℝ)^k * price (p-(e+k)) b (expansion p M * R) ε) := by ring
    _ ≤ H * (price (p-e) b (expansion p M) ε * price (p-e) b R ε) := mul_le_mul_of_nonneg_left hp hH
    _ = _ := (mul_assoc ..).symm

/-- Sum the positive-order induction constants, each with the scale enlargement
appropriate to the promoted shore. Pure function of outer budgets, not of the input. -/
def promotionBill (p e b M : ℕ) (ε : ℝ) (H : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Ioo 0 (p-e), H k * price (p-e) b (expansion p M) ε

theorem promotionBill_nonneg (H : ℕ → ℝ) (h : ∀ k ∈ Ioo 0 (p-e), 0 ≤ H k) :
    0 ≤ promotionBill p e q M ε H := by
  apply sum_nonneg
  intro k hk
  exact mul_nonneg (h k hk) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem moved_sum_price {b : ℕ} (C : PeelCert cx p e r Xc) (E : Finset (Space V × Space W))
    (gX : Good cx p e R X) (hXc : Xc ⊆ X) (ends : ∀ z ∈ E, z.2 ∈ Yc)
    (hR : 1 ≤ R) {H : ℕ → ℝ} (hH : ∀ k ∈ Ioo 0 (p-e), 0 ≤ H k)
    (hq : ∀ k ∈ Ioo 0 (p-e), ((queries C k F E Yc).card : ℝ) ≤
      H k * price (p-(e+k)) b (expansion p M * R) ε) :
    (∑ k ∈ Ioo 0 (p-e), ((moved C k F E).card : ℝ)) ≤ promotionBill p e b M ε H * price (p-e) b R ε := by
  unfold promotionBill
  rw [sum_mul]
  exact sum_le_sum fun k hk => moved_price C E gX hXc ends hR
    (by have := (mem_Ioo.mp hk).2; omega) (hH k hk) (hq k hk)

/-- Both orientations of the callback are written in **source first** order, i.e., the
blue callback's queries and `price` put the blue shore on the left. -/
theorem leaf_price (C : PeelCert cx p e r Xc) (D : PeelCert cy q f r Yc)
    (ux : Unique cx) (uy : Unique cy) (E : Finset (Space V × Space W))
    (hE : E ⊆ flags F Xc Yc) {Lx Ly : ℕ} (cutx : CutLaw cx p e F Lx) (cuty : CutLaw cy q f (flip F) Ly)
    (hr : 1 ≤ r) (hrR : r ≤ R) (he : e < p) (hf : f < q) (hε : 0 ≤ ε)
    (hx : Xc.card ≤ r^(p-e)) (hy : Yc.card ≤ r^(q-f)) (gX : Good cx p e R X) (gY : Good cy q f R Y)
    (hXc : Xc ⊆ X) (hYc : Yc ⊆ Y)
    {K Cr : ℝ} (res : ((subslice E C.rest D.rest).card : ℝ) ≤
      Cr * price (p-e) (q-f) R ε + K * price (p-e) (q-f) r ε)
    {Hx Hy : ℕ → ℝ} (hHx : ∀ k ∈ Ioo 0 (p-e), 0 ≤ Hx k) (hHy : ∀ k ∈ Ioo 0 (q-f), 0 ≤ Hy k)
    (cbx : ∀ k ∈ Ioo 0 (p-e), ((queries C k F E Yc).card : ℝ) ≤
      Hx k * price (p-(e+k)) (q-f) (expansion p M * R) ε)
    (cby : ∀ k ∈ Ioo 0 (q-f), ((queries D k (flip F) (transpose E) Xc).card : ℝ) ≤
      Hy k * price (q-(f+k)) (p-e) (expansion q M * R) ε) :
    (E.card : ℝ) ≤
      (Cr + (Lx+Ly : ℕ) + promotionBill p e (q-f) M ε Hx + promotionBill q f (p-e) M ε Hy) *
        price (p-e) (q-f) R ε + K * price (p-e) (q-f) r ε := by
  have hnat := tally C D ux uy F E hE cutx cuty hr he hf hx hy
  let a := p-e
  let b := q-f
  have hev : ∀ z ∈ E, z.2 ∈ Yc := fun _ hz => (mem_flags.mp (hE hz)).2.1
  have hev' : ∀ z ∈ transpose E, z.2 ∈ Xc := by
    rintro ⟨y,x⟩ hz; exact (mem_flags.mp (hE (mem_transpose.mp hz))).1
  have hpX := moved_sum_price C E gX hXc hev (hr.trans hrR) hHx cbx
  have hpY := moved_sum_price D (transpose E) gY hYc hev' (hr.trans hrR) hHy cby
  rw [price_comm (p-e) (q-f) R ε] at hpY
  have hprop : (r:ℝ)^(a+b-1) ≤ price a b R ε := by
    refine (pow_le_pow_left₀ (by positivity) (show (r:ℝ) ≤ R by exact_mod_cast hrR) (a+b-1)).trans ?_
    rw [price, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr.trans hrR) (le_add_of_nonneg_right hε)
  have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at hreal
  have hprop' := mul_le_mul_of_nonneg_left hprop (show (0:ℝ) ≤ (Lx:ℝ)+Ly by positivity)
  dsimp only [a,b] at hprop'
  push_cast
  linarith only [hreal,hpX,hpY,res,hprop']

end Erdos1083.PolarPeel32
