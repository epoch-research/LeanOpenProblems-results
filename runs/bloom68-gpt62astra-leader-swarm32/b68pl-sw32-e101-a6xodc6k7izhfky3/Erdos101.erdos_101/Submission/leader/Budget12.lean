import Submission.ScaleInput12
import Submission.RankSequence12

/-! Uniform original-window loss adjustable to any given witness intensity.
These estimates are stronger than mere exhaustion of each fixed row and
also allow the eventual sparse-stage selection to take a subsequence. -/
namespace Erdos101.Exhaust12
open Filter Finset
variable {E L : Type*} [DecidableEq L] [DecidableEq E] (A : E→Finset L)

/-- Needs only separate eventuality for each row. The `S` for that row
need not be measurable, nested, or disjoint from the candidate boundary.
Membership in the optimizing core is simultaneous for any finite query
list eventually and the same uniform density works for all queries. -/
theorem scale_loss (δ:ℝ) (hδ:0<δ) (O : ℝ→Finset E) (V : ℝ→Finset L) {a b C : ℝ} {m : ℕ}
    (ha : 0<a) (hb : 0<b) (hC : 0<C) (host : ∀ᶠ R in atTop, ((V R).card:ℝ)≤C*R)
    (escape : ∀δ>0,∀ᶠ R in atTop, (((O R) \ induced A (O R) (V R)).card:ℝ) ≤ δ*R^2)
    (cap : ∀ e, (A e).card ≤ m)
    (pair : ∀ ⦃e f l p⦄,p≠l → l∈A e → p∈A e → l∈A f → p∈A f → e=f)
    (support : ∀l:L,∀ᶠ R in atTop, l∈V R ∧ ∃ S:Finset E, S⊆O R ∧ b*R≤S.card ∧
      (∀e∈S,l∈A e) ∧ ∀e∈S,∀p∈A e, a*R≤degree A (O R) p) :
    ∃ W : DenseWindows A, (∀R, W.sites R⊆V R ∧ W.marks R=induced A (O R) (W.sites R)) ∧
      ∀ᶠ R in atTop, (((O R) \ W.marks R).card:ℝ)≤δ*R^2 := by
  classical
  let t₀ := (a*b/4)/(a+m*C)
  let t := min t₀ (δ/2/C)
  let d := (a*b/4)/(m+1:ℝ)
  have h1 : 0<a+(m:ℝ)*C := by positivity
  have h2 : (0:ℝ) < m+1 := by positivity
  have ht₀ : 0<t₀ := div_pos (by positivity) h1
  have ht : 0<t := lt_min ht₀ (by positivity)
  have hsmall : t*C≤δ/2 := (le_div_iff₀ hC).mp (min_le_right _ _)
  have hd : 0<d := div_pos (by positivity) h2
  have ht' : t*(a+m*C)≤a*b/4 := (mul_le_mul_of_nonneg_right (min_le_left _ _) h1.le).trans_eq (div_mul_cancel₀ _ h1.ne')
  have hd' : d*((m:ℝ)+1)=a*b/4 := div_mul_cancel₀ _ h2.ne'
  have room : a*t+m*(d+t*C)<a*b := by nlinarith only [ht',hd',hd,mul_pos ha hb]
  let k (R:ℝ) := ⌊t*R⌋₊
  let H (R:ℝ) : Core A (O R) (V R) (k R) := Classical.choice (exists_core _ _ _ _)
  have scaleR : ∀ᶠ R:ℝ in atTop, (0<R ∧ 2≤t*R) := by
    filter_upwards [eventually_gt_atTop (max 0 (2/t))] with R hR
    exact ⟨(le_max_left _ _).trans_lt hR,((div_lt_iff₀ ht).mp <| (le_max_right _ _).trans_lt hR).le.trans_eq (mul_comm _ _)⟩
  have grow : ∀ᶠ R in atTop, t/2*R≤k R := by
    filter_upwards [scaleR] with R hR
    have h := Nat.lt_floor_add_one (t*R)
    change t/2*R≤(⌊t*R⌋₊:ℝ)
    linarith [hR.2]
  have keep (l : L) : ∀ᶠ R in atTop,l∈(H R).sites := by
    filter_upwards [scaleR, host, escape d hd, support l] with R hR hV hloss hsup
    obtain ⟨lv,S,sO,sCard,ls,freq⟩ := hsup
    by_contra hn
    let z := ⌈a*R⌉₊
    have fr (e) (he : e∈S) (p) (hp : p∈A e) (_h : p≠l) : z≤degree A (O R) p := Nat.ceil_le.mpr (freq _ he _ hp)
    have small := (H R).high_links lv hn S sO z ls fr (fun {_ _} _ _ _ h => pair h)
    have exc := (H R).excluded_bound (fun e _=>cap e) z
    have es : (S.card:ℝ) ≤ k R + ((H R).excluded z).card := by exact_mod_cast small
    have ex : (z:ℝ)*((H R).excluded z).card ≤ (m:ℝ)*(((O R) \ induced A (O R) (V R)).card+k R*(V R).card) := by exact_mod_cast exc
    have hr := hR.1
    have az : a*R ≤ (z:ℝ) := Nat.le_ceil _
    have kup : (k R:ℝ) ≤ t*R := Nat.floor_le (mul_nonneg ht.le hr.le)
    have bad : (a*R) * (b*R) ≤ (a*t+m*(d+t*C))*R^2 := by
      calc
        _ ≤ (a*R) * (k R + ((H R).excluded z).card) := mul_le_mul_of_nonneg_left (sCard.trans es) (mul_nonneg ha.le hr.le)
        _ = (a*R)*(k R:ℝ) + (a*R)*((H R).excluded z).card := mul_add _ _ _
        _ ≤ (a*R)*(t*R) + (z:ℝ)*((H R).excluded z).card := add_le_add (mul_le_mul_of_nonneg_left kup (mul_nonneg ha.le hr.le)) (mul_le_mul_of_nonneg_right az (Nat.cast_nonneg _))
        _ ≤ (a*R)*(t*R) + m*(((O R) \ induced A (O R) (V R)).card+k R*(V R).card) := add_le_add_right ex _
        _ ≤ (a*R)*(t*R) + m*(d*R^2+(t*R)*(C*R)) := add_le_add_right (mul_le_mul_of_nonneg_left
          (add_le_add hloss (mul_le_mul kup hV (Nat.cast_nonneg _) (mul_nonneg ht.le hr.le))) (Nat.cast_nonneg _)) _
        _ = _ := by ring
    have strict := mul_lt_mul_of_pos_right room (sq_pos_of_pos hr)
    exact (not_lt_of_ge bad) (by convert strict using 1; ring)
  refine ⟨{
    sites := fun R=>(H R).sites, marks := fun R=>(H R).marks
    inside := fun _ _ h => (Finset.mem_filter.mp h).2
    beta := (t/2)/C, eta := t/2
    pos := by positivity
    eta_pos := by positivity
    exhaust := keep
    min_degree := ?_
    grows := ?_ },(fun R=>⟨(H R).sub,rfl⟩),?_⟩
  · filter_upwards [host,grow] with R hV hg
    intro l hl
    have hh : ((H R).sites.card:ℝ) ≤ (V R).card := by exact_mod_cast Finset.card_le_card (H R).sub
    have le0 : t/2/C*((H R).sites.card:ℝ) ≤ t/2*R := by
      calc _ ≤ t/2/C*(C*R) := mul_le_mul_of_nonneg_left (hh.trans hV) (by positivity)
           _ = _ := by field_simp
    exact (le0.trans hg).trans (by exact_mod_cast (H R).min_degree hl)
  · filter_upwards [grow] with R hg; intro l hl
    exact hg.trans (by exact_mod_cast (H R).min_degree hl)

  · filter_upwards [scaleR, host, escape (δ/2) (half_pos hδ)] with R hR hv he
    have h := (H R).lost
    have loss : (((O R) \ (H R).marks).card:ℝ) ≤ ((O R) \ induced A (O R) (V R)).card + (k R:ℝ)*(V R).card := by exact_mod_cast h
    have kup : (k R:ℝ) ≤ t*R := Nat.floor_le (mul_nonneg ht.le hR.1.le)
    exact loss.trans <| (add_le_add he (mul_le_mul kup hv (Nat.cast_nonneg _) (mul_nonneg ht.le hR.1.le))).trans <| by
      nlinarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg R)]

end Erdos101.Exhaust12
