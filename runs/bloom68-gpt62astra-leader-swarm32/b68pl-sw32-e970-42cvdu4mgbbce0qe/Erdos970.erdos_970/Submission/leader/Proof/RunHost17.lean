import Submission.Proof.RunClock17
/-! All numerical costs of occupied genuine anomaly keys, with a deterministic graph and
explicit expenses. Only a single physical row-length upper bound and the common finite
diagnostic family need be supplied by analytic detection. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RectRun17
open Filter Finset Box21 ShelfFiscal17 DivEnergy17 BookCost17 ActualHost17
open Brun18.DelMeso Brun18.DelMeso.Keys
noncomputable section

/-- Inputs in the exact order of the left hot→rectangle, middle detection→Scheme, and
right extraction steps: one arm exponent, independent of the final height tolerance. -/
theorem actual {κ : Type*} {g:ℕ} (hg:0<g) (j T L C:ℕ) {α:ℝ} (hα:0<α) (hα1:α≤1) {τ:ℝ} (ht:0<τ) :
    ∀ᶠH:ℕ in atTop, ∀(W:ℕ) (bad:Finset Pair) (a:ℤ) (t:Box21.Key), W≤(gridW g H)^2 →
    Dense bad H.sqrt (depth (gridW g H) T) (avoids W.primesLE) α t →
    (∀u∈edges bad t,length (-a) H (t.1*u.1*u.2)≤(gridW g H)^L) →
    ∀d:Scheme ℕ κ, Tests (run a H g j W bad t) d H g j C →
    let x:=run a H g j W bad t
    Instance H g j 4 (graphN t) (2^t.2.2) ((gridW g H)^L) (budget T L) α x d ∧
    (H:ℝ)^(2/5:ℝ) ≤ (x.A:ℝ) ∧ (H:ℝ)^(2/5:ℝ) ≤ ((2^t.2.2:ℕ):ℝ) ∧
    (graphN t:ℝ) ≤ (H:ℝ)^(1+τ) ∧
    Wins x α H (graphN t) (price j (budget T L) H) := by
  have ex:=extract (κ:=κ) hg (by decide : 0<4) j (budget_poly T L) hα hα1
  filter_upwards [feasible hg T ht,affordable hg T L C,ex,(grid_tends hg).eventually_gt_atTop 0]
    with H geo menuPay win pos W bad a t hW den length' d test
  obtain ⟨hA,hB,hN,mA,mB,n⟩:=geo W bad α t den
  have I:=pack hg pos hW den length' hA hB hN menuPay test
  exact ⟨I,mA,mB,n,win _ _ _ _ _ I⟩

/-- The shape output to the structured arm bridge is subpower in H, chosen BEFORE any
H, box key, or admissible family. -/
theorem real_expenses (j T L:ℕ) :
    LowPoly (price j (budget T L)) ∧ Small (fun H=>4*(price j (budget T L) H)^8) ∧
      ∀k:ℕ,∀ᶠH:ℕ in atTop,∀q∈Meso17.tags 10 (Meso17.scale H),(4*(price j (budget T L) H)^8)^k < q := by
  have p := price_poly (budget_poly T L) j
  have u:= (lp_const 4).mul (p.pow 8)
  exact ⟨p,u.small,u.below_high⟩

/-- Translate the per-edge signed-length cap from a parent bound on every original bad
pair using the exact lifted lcm on this very dense key. -/
lemma cap_of_all {bad:Finset Pair} {R J:ℕ} {P:ℕ→Prop} {α:ℝ} {t:Box21.Key} {a:ℤ} {H L:ℕ}
    (den:Dense bad R J P α t) (all:∀v∈bad,length (-a) H (v.1.lcm v.2) ≤ L) :
    ∀u∈edges bad t,length (-a) H (t.1*u.1*u.2) ≤ L :=
  fun u hu=>den.true_lcm u hu ▸ all _ (den.true_pair u hu)

end
end Erdos970.RectRun17
