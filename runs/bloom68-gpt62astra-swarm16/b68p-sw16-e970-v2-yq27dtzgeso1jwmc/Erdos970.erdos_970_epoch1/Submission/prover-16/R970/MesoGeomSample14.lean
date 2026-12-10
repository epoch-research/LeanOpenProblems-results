import Submission.R970.MesoGeomBridge14
import Submission.R970.RankAgreement4CRTClient

/-!
# A finite caller on p4's actual ranked CRT columns

This is the downstream interface at an *already controlled* draw. It consumes
`RankAgreement4CRTClient.true_crt_grid`; it does not prove the sampling theorem
again. We encode the draw with replacement and its twice-switched short-prime
digits as one `DescriptionWord`, and use only one `Fin` rank for the whole row
cell. The template image below is fixed before the terminal is chosen.
-/
namespace Erdos970.MesoGeom14.Sample
open Finset Grid4 DigitalCRT4 RadialFreeze4 RankAgreement4CRTClient
open scoped Classical BigOperators
noncomputable section

variable {s n : ℕ} (D : PrimeBox (Fin s))

local instance rowFact (r : D.R) : Fact r.val.Prime := ⟨D.row_prime _ r.property⟩
local instance rowNonempty : Nonempty ↥D.R := D.row_ne.to_subtype
local instance axisNonzero (a : Fin s) (p : D.S a) : NeZero p.val := ⟨(D.axis_prime a _ p.property).ne_zero⟩

abbrev Draw (n : ℕ) := (a : Fin s) → Fin n → ↥(D.S a)
abbrev Word (n : ℕ) := DescriptionWord n (fun a ↦ ↥(D.S a)) (fun _ p ↦ ZMod p.val)
abbrev capacity (δ : ℝ) := ⌊1 / ((δ / 8) ^ 2 - δ ^ 2 / 10000)⌋₊
abbrev Code (n : ℕ) (δ : ℝ) := DescriptionCode n (capacity δ) (fun a ↦ ↥(D.S a)) (fun _ p ↦ ZMod p.val)

def word {v : ℕ} (rv : ZMod v) (label : (q : ℕ) → ZMod q) (P : ℕ) (x : Draw D n) : Word D n :=
  fun a j ↦ ⟨x a j, switchedDigit v P rv.val (switchDigit v rv.val (label P)).val (label (x a j).val)⟩

private theorem disjoint_tuple (w : Word D n) (i : Fin s → Fin n) :
    Function.Injective fun a ↦ (w a (i a)).1.val := by
  intro a b he
  by_contra hab
  exact disjoint_iff_ne.mp (D.disjoint hab) _ (w a (i a)).1.property _ (w b (i b)).1.property he

/-- Exactly the f393 prime CRT kernel on all combinations of the encoded draws. -/
def columns (k : ℤ) (w : Word D n) :=
  sampledPrimeKernel D.R (fun a j ↦ (w a j).1.val) (fun a j ↦ D.axis_prime a _ (w a j).1.property)
    (disjoint_tuple D w) (fun a j r ↦ D.below a _ (w a j).1.property _ r.property) (fun a j ↦ (w a j).2) k

/-- Only the encoded primes, their digits and the common rank enter a template.
There is no parameter `P`, `rv`, `label` or true `r` digit in the decoder. -/
def decode (δ : ℝ) (k : ℤ) (c : Code D n δ) : ℕ → ℤ :=
  liftPrediction D.R (rankPrediction (columns D k c.1) (δ / 8) c.2.val)

def templates (n : ℕ) (δ : ℝ) (k : ℤ) : Finset (ℕ → ℤ) :=
  descriptionDictionary (decode D (n := n) δ k)

/-- Character tests and true signal at a chosen draw with replacement. -/
def GoodDraw {v : ℕ} (rv : ZMod v) (label : (q : ℕ) → ZMod q) (P : ℕ) (δ : ℝ) (k : ℤ)
    (x : Draw D n) : Prop :=
  (∀ (r : D.R) (d : ZMod r.val), d ≠ 0 →
    ‖𝔼 i : Fin s → Fin n, ZMod.stdAddChar (d / ∏ a, ((x a (i a)).val : ZMod r.val))‖ ≤ δ ^ 2 / 10000) ∧
  δ / 4 ≤ ‖𝔼 i : Fin s → Fin n, 𝔼 r : D.R, columns D k (word D rv label P x) r
    (switchedDigit v P rv.val (switchDigit v rv.val (label P)).val (label r.val)) i‖

/-- p4's actual rank/list conclusion, now a dense integer template in the
single description dictionary, not a dictionary with one extra factor per `P`. -/
theorem dense_of_draw [NeZero n] {v P : ℕ} (rv : ZMod v) (label : (q : ℕ) → ZMod q)
    (δ : ℝ) (k : ℤ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hk : ∀ r : D.R, (k : ZMod r.val) ≠ 0)
    (hPr : ∀ r ∈ D.R, P.Coprime r) (x : Draw D n) (hx : GoodDraw D rv label P δ k x) :
    ∃ θ ∈ templates D n δ k, (δ ^ 3 / 1000) * D.R.card ≤
      ((Det14.Matches D.R (pre rv label) θ ((P : ℤ), pre rv label P)).card : ℝ) := by
  let w := word D rv label P x
  obtain ⟨j,hj⟩ := true_crt_grid D.R (fun a t ↦ (w a t).1.val)
    (fun a t ↦ D.axis_prime a _ (w a t).1.property) (disjoint_tuple D w)
    (fun a t r ↦ D.below a _ (w a t).1.property _ r.property) (fun a t ↦ (w a t).2) k
    hδ hδ₁ hk hx.1 v P rv.val (switchDigit v rv.val (label P)).val (fun r ↦ label r.val) hx.2
  let c : Code D n δ := (w,j)
  refine ⟨decode D δ k c, mem_image_of_mem _ (mem_univ _), ?_⟩
  rw [decode, card_Matches_eq_rows _ _ _ _ (fun r hr ↦ (D.row_prime r hr).pos) hPr]
  exact hj

/-- Pay the image of *all* such predictions with p4's uniform budget. The
same upper bound on the entire prime alphabet works for both vertex and digit. -/
theorem cost {M : ℕ} {u pay δ : ℝ} (k : ℤ)
    (b : DescriptionBudget.{0,0} s n (capacity δ) M (Real.exp u) (Real.exp u) pay)
    (hS : ∀ a, ∀ p ∈ D.S a, (p : ℝ) ≤ Real.exp u) :
    (M : ℝ) * (templates D n δ k).card ≤ pay := by
  apply b.image (X := fun a ↦ ↥(D.S a)) (V := fun _ p ↦ ZMod p.val) _ _ (decode D δ k)
  · exact fun a ↦ primeCell_card_le_exp _ (fun p hp ↦ ⟨D.axis_prime a p hp,hS a p hp⟩)
  · intro a p; simpa only [ZMod.card] using hS a p.val p.property

/-- End-to-end at the controlled-grid boundary. Each biased `P` may choose a
*different* draw and hence different switched vertex digits and a different
rank. The conclusion is the exceptional count for the original physical row,
with the entire mode factor already on the left. -/
theorem paid_of_draws [NeZero n] {m v M : ℕ} [NeZero v] (I : Finset ℕ)
    (phase : ℕ → ℤ) (rv : ZMod v) (label : (q : ℕ) → ZMod q) (rm : ℤ)
    {C N H Z J u δ : ℝ} (k : ℤ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (b : GeomBudget14.Budget H C N)
    (pay : DescriptionBudget.{0,0} s n (capacity δ) M (Real.exp u) (Real.exp u) (H ^ (3/250000 : ℝ)))
    (hS : ∀ a, ∀ p ∈ D.S a, (p : ℝ) ≤ Real.exp u) (hk : ∀ r : D.R, (k : ZMod r.val) ≠ 0)
    (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hZhi : Z ≤ H ^ (9/20 : ℝ))
    (hrlo : (Real.log H) ^ (-C) ≤ δ ^ 3 / 1000) (hR : N ≤ (D.R.card : ℝ))
    (hpI : ∀ P ∈ I, P.Prime) (hbox : ∀ P ∈ I, Z ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * Z)
    (hm : 0 < m) (hmv : m ∣ v) (hcon : (rv.val : ℤ) ≡ rm [ZMOD (m : ℤ)])
    (hJ : (v : ℝ) * Z / H ≤ J) (hJhi : J ≤ (Real.log H)^C)
    (hv : ∀ q ∈ I ∪ D.R, v.Coprime q) (hPr : ∀ P ∈ I, ∀ r ∈ D.R, P.Coprime r)
    (hphase : ∀ q ∈ I ∪ D.R, (phase q : ZMod q) = label q)
    (hdraw : ∀ P ∈ I, ∃ x : Draw D n, GoodDraw D rv label P δ k x) :
    (M : ℝ) * (GeomBudget14.noSource H (δ ^ 3 / 1000) I D.R phase m rm).card ≤ Z * H ^ (-1/12500 : ℝ) := by
  refine paid_no_source_le (templates D n δ k) I D.R phase rv label hpI D.row_prime
    (fun P hP ↦ (hbox P hP).2) hm hmv hcon hv hphase ?_ b M hZlo hZhi hrlo ?_ hR
    (fun P hP ↦ (hbox P hP).1) hJ hJhi (cost D k pay hS)
  · intro P hP
    obtain ⟨x,hx⟩ := hdraw P hP
    exact dense_of_draw D rv label δ k hδ hδ₁ hk (hPr P hP) x hx
  · have h : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ₁; linarith

end
end Erdos970.MesoGeom14.Sample
