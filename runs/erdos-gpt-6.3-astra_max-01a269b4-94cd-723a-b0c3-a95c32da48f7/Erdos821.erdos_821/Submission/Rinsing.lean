import Submission.RiskClear
import Submission.Clear
import Submission.BadEnds
import Submission.Flags

/-! Dropping the graph restrictions at the two ends of a dilation. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical BigOperators
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι] {P : ℝ} {l B h Z : ℕ}

lemma loss_flags (ok : b.RiskOK ι P l B h Z) (T I : Finset ι) (hi : Disjoint T I)
    (J : Finset ℕ) (hj : J ⊆ Ico Z (2*Z)) :
    b.loss B h T I J (b.flags l h) ≤ (Z:ℝ)/P^119 := by
  refine le_trans (b := (Z:ℝ)/P^120 + (Z:ℝ)/P^120 + (Z:ℝ)/P^120) ?_ ?_
  · simp only [loss,flags,mul_add,sum_add_distrib,Law.r_add]
    exact add_le_add (add_le_add (b.loss_src ok T I hi J hj) (b.loss_dst ok T I hi J hj))
      (b.loss_clear ok T I hi J hj (fun s => b.clear_count ok T I s J hj))
  · rw [show (Z:ℝ)/P^120+Z/P^120+Z/P^120 = 3*(Z/P^120) by ring]
    have : 0 < P := by linarith [ok.big]
    have hz : 0 < Z := ok.hZ
    grow [show 3 ≤ P by linarith [ok.big]]

lemma strand_est (ok : b.RiskOK ι P l B h Z) (T I : Finset ι) (hi : Disjoint T I)
    (J : Finset ℕ) (hj : J ⊆ Ico Z (2*Z)) (F G : ℕ → ℂ)
    (hf : ∀ n, ‖F n‖ ≤ P^4) (hg : ∀ n, ‖G n‖ ≤ P^4) :
    ‖(∑ u ∈ J, b.strand B h F G (b.pigment l h) T I u) -
      ∑ u ∈ J, b.strand B h F G (b.pureMark h) T I u‖ ≤ (Z:ℝ)/P^110 := by
  have hp : 0 < P := by linarith [ok.big]
  have hz : 0 < Z := ok.hZ
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (b.loss_flags ok T I hi J hj)
    (by positivity : 0 ≤ P^4*P^4)).trans (by grow [show 2 ≤ P by linarith [ok.big]]))
  simp only [strand, loss, ← sum_sub_distrib, ← Law.c_sub, ← mul_sub, ← sub_mul,
    ← Complex.ofReal_sub, Law.r_mul',← Law.r_mul',← Law.c_sum]
  refine (Law.norm_c ..).trans (Law.mono _ fun s => ?_)
  refine (Law.norm_c ..).trans (Law.mono _ fun z => ?_)
  by_cases hs : b.same (T∪I) s z
  · simp only [← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (b.link_nn _ _ _), mul_assoc (b.link _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (b.link_nn ..)
    rw [sum_comm, sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun w hw => ?_)
    rw [← mul_sum, norm_mul, mul_assoc, sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun u hu => ?_)) (norm_nonneg _)
    rw [norm_mul, norm_mul, Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (b.flags_bound l h T I hi s z hs w u)
      (mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)) (by positivity)
        ((abs_nonneg _).trans (b.flags_bound l h T I hi s z hs w u))
  · simp [link,hs]

lemma stamp_put (A : Finset ι) (s z : b.Labels ι) (n : ℕ) :
    b.stamp A (Law.put A s z) n = b.stamp A z n := by
  simp only [stamp,b.ticket_put A A _ _ _ (Subset.refl _)]

lemma stamp_c (A : Finset ι) (n : ℕ) :
    (b.labels ι).c (fun s => (b.stamp A s n:ℂ)) = (b.mark A.card n:ℂ) := by
  rw [← b.stamp_mean A n]; simp [Law.c,Law.r]

/-- Field evaluated in the main and in the short-average terms. -/
def field (i : ℕ) (F : ℕ → ℂ) (n : ℕ) := (b.mark i n:ℂ) * F n

def reading (B h l : ℕ) (G : ℕ → ℂ) (I : Finset ι) (u : ℕ) :=
  (b.labels ι).c fun s => ∑ w ∈ b.shifts B I s,
    b.coeff B I s w * b.field (l+I.card) G (b.dest h I s w u)

lemma pure_reading (B h : ℕ) (F G : ℕ → ℂ) (T I : Finset ι) (hi : Disjoint T I) (u : ℕ) :
    b.strand B h F G (b.pureMark h) T I u = b.field T.card F u * b.reading B h T.card G I u := by
  unfold strand pureMark
  refine (Law.c_put (fun _ : ι => b.law) T _).symm.trans ?_
  simp only [Links.c_link, Law.P, stamp_put, shifts, coeff, dest, b.prod_put hi.symm,
    Complex.ofReal_mul]
  simp only [Law.c_sum, Law.c_mul,Law.c_mul',b.stamp_c]
  unfold reading field
  rw [← Law.c_mul]
  apply congrArg ((b.labels ι).c)
  funext s
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [card_union_of_disjoint hi]
  unfold coeff dest
  have hc := b.stamp_c T u
  unfold labels Law.iid at hc
  rw [hc]
  ac_rfl

lemma reading_empty (B h l : ℕ) (G : ℕ → ℂ) (u : ℕ) :
    b.reading B h l G (∅ : Finset ι) u = b.field l G (u+h) := by
  simp [reading, shifts, coeff, dest, prod]
end E821.Band
