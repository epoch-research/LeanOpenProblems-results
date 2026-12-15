import Submission.Bank

/-!
# Finding differences using the affinity of an auxiliary noise

If a sumset is small, there is a single finitely supported unit vector such that
its large autocorrelations meet the nonzero differences of every large subset,
even when the two inputs must have the same colour.
-/
open Finset Real
open scoped Pointwise
noncomputable section
namespace Erdos52

def affinity (T : Finset ℤ) (w : ℤ → ℝ) (d : ℤ) := ∑ i ∈ T, w i * w (i+d)

structure Weight (T : Finset ℤ) (w : ℤ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  supp : ∀ i, i ∉ T → w i = 0
  norm : ∑ i ∈ T, w i ^ 2 = 1

namespace Fiber
variable {α β γ : Type*}

def amp (R : Finset β) (r : β → ℤ) (i : ℤ) := √(prob R r i)

lemma weight {R : Finset β} (hr : R.Nonempty) (r : β → ℤ) : Weight (R.image r) (amp R r) := by
  refine ⟨fun _ ↦ sqrt_nonneg _, ?_, ?_⟩
  · intro i hi
    have he : (R.filter fun x ↦ r x = i) = ∅ := by
      ext x; simp; exact fun hx h ↦ hi (mem_image.mpr ⟨x,hx,h⟩)
    simp [amp,prob,he]
  · simp_rw [amp,sq_sqrt (prob_nonneg ..)]
    exact sum_prob _ hr

lemma weighted_sum {A : Finset α} (f : α → ℤ) (u : ℤ → ℝ) :
    ∑ x ∈ A, u (f x) = A.card * ∑ i ∈ A.image f, prob A f i * u i := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp
  rw [← sum_fiberwise_of_maps_to (t := A.image f)
    (fun x hx ↦ mem_image_of_mem f hx) (fun x ↦ u (f x)), mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_congr rfl (g := fun _ ↦ u i) (fun x hx ↦ congrArg u (mem_filter.mp hx).2),
    sum_const, nsmul_eq_mul, ← mul_assoc, prob, mul_div_cancel₀]
  exact_mod_cast ha.card_pos.ne'

/-- A pointwise bound on the information cost of a measurement. -/
lemma cost {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    t + 2 - (log p - log q) ≤ 2 * exp (t/2) * √q / √p := by
  have hh := log_le_sub_one_of_pos (show 0 < exp (t/2) * √q / √p by positivity)
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp,log_sqrt hq.le,log_sqrt hp.le] at hh
  rw [mul_assoc 2, mul_div_assoc]
  linarith

lemma max_affinity {T J : Finset ℤ} {w : ℤ → ℝ} (hw : Weight T w)
    (a b : ℤ) (hj : ∀ i ∈ T, a+i ∈ J) :
    ∑ j ∈ J, w (j-a) * w (j-b) = affinity T w (a-b) := by
  have he : T.image (a+·) ⊆ J := by
    intro j h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact hj _ hi
  rw [← sum_subset he (fun j _ h ↦ by
    rw [hw.supp (j-a) (fun h' ↦ h (mem_image.mpr ⟨j-a,h',by omega⟩)),zero_mul]),
    sum_image (add_right_injective a).injOn]
  unfold affinity
  exact sum_congr rfl fun i _ ↦ by rw [add_sub_cancel_left,add_sub_right_comm,add_comm (a-b)]

lemma aff_sq {T J : Finset ℤ} {w : ℤ → ℝ} (hw : Weight T w) (D : Finset α) (x : α → ℤ)
    (hj : ∀ z ∈ D, ∀ i ∈ T, x z + i ∈ J) {t : ℝ}
    (hd : 2 * exp t ≤ D.card)
    (h : ∀ z ∈ D, ∀ y ∈ D, z ≠ y → affinity T w (x z - x y) ≤ exp (-t) / 2) :
    ∑ j ∈ J, (∑ z ∈ D, w (j - x z))^2 ≤ (D.card:ℝ)^2 * exp (-t) := by
  classical
  have h₁ : 1 ≤ D.card * (exp (-t) / 2) := by
    rw [exp_neg, ← mul_div_assoc, ← div_eq_mul_inv]
    rwa [le_div_iff₀ (by norm_num), le_div_iff₀ (exp_pos _),one_mul]
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ D, (1 + D.card * (exp (-t) / 2)) := by
      refine sum_le_sum fun z hz ↦ ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ y ∈ D, ((if z = y then (1:ℝ) else 0) + exp (-t) / 2) := by
          refine sum_le_sum fun y hy ↦ ?_
          rw [max_affinity hw _ _ (hj _ hz)]
          split_ifs with e
          · subst y; simp only [sub_self, affinity, add_zero, ← sq, hw.norm]; linarith [exp_pos (-t)]
          · simpa using h z hz y hy e
        _ = _ := by simp [sum_add_distrib,hz]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith

section
variable {D : Finset α} {R : Finset β}

def obs (x : α → ℤ) (r : β → ℤ) (z : α × β) := x z.1 + r z.2

lemma shift_cost (hr : R.Nonempty) (x : α → ℤ) (r : β → ℤ) {z : α} (hz : z ∈ D)
    (v : ℤ → ℝ) :
    (∑ y ∈ R, v (x z + r y) / amp R r (r y)) =
      R.card * ∑ j ∈ (D ×ˢ R).image (obs x r), v j * amp R r (j - x z) := by
  rw [weighted_sum r (fun i ↦ v (x z + i) / amp R r i)]
  congr 1
  have he : (R.image r).image (x z + ·) ⊆ (D ×ˢ R).image (obs x r) := by
    intro j h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨(z,y),mem_product.mpr ⟨hz,hy⟩,rfl⟩
  rw [← sum_subset he (fun j _ h ↦ by
    rw [(weight hr r).supp (j-x z) (fun h' ↦ h (mem_image.mpr ⟨j-x z,h',by omega⟩)),mul_zero]),
    sum_image (add_right_injective _).injOn]
  refine sum_congr rfl fun i hi ↦ ?_
  have hp : 0 < amp R r i := sqrt_pos.mpr (prob_pos hi)
  rw [add_sub_cancel_left, ← mul_div_assoc, div_eq_iff hp.ne']
  have hq : amp R r i ^ 2 = prob R r i := sq_sqrt (prob_nonneg ..)
  rw [← hq]; ring

lemma info_obs (hr : R.Nonempty) (x : α → ℤ) (r : β → ℤ) {t : ℝ}
    (hd : 2 * exp t ≤ D.card)
    (h : ∀ z ∈ D, ∀ y ∈ D, z ≠ y → affinity (R.image r) (amp R r) (x z - x y) ≤ exp (-t) / 2) :
    D.card * info R r + t * (D ×ˢ R).card ≤ info (D ×ˢ R) (obs x r) := by
  let M := D ×ˢ R
  let f := obs x r
  let v := amp M f
  let J := M.image f
  have hM : M.Nonempty := (card_pos.mp (show 0 < D.card from by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2 * exp t) hd)).product hr
  have hs : (∑ j ∈ J, v j * ∑ z ∈ D, amp R r (j - x z)) * exp (t/2) ≤ D.card := by
    have he : (∑ j ∈ J, v j * ∑ z ∈ D, amp R r (j - x z))^2 ≤ D.card ^ 2 * exp (-t) := by
      refine (sum_mul_sq_le_sq_mul_sq J v _).trans ?_
      rw [(weight hM f).norm, one_mul]
      refine aff_sq (weight hr r) D x ?_ hd h
      intro z hz i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨(z,y),mem_product.mpr ⟨hz,hy⟩,rfl⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq (exp _), ← exp_add, add_halves]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← exp_add, neg_add_cancel,exp_zero,mul_one]
  have hh : ∑ z ∈ M, v (f z) / amp R r (r z.2) =
      R.card * ∑ j ∈ J, v j * ∑ z ∈ D, amp R r (j - x z) := by
    simp only [M, f, sum_product, obs]
    rw [sum_congr rfl (fun z hz ↦ shift_cost hr x r hz v), ← mul_sum, sum_comm]
    simp only [mul_sum, J, f, M]
  have hc : ∑ z ∈ M, (t + 2 - (tick M f z - tick R r z.2)) ≤
      2 * exp (t/2) * ∑ z ∈ M, v (f z) / amp R r (r z.2) := by
    rw [mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [tick,tick,neg_sub_neg, ← mul_div_assoc]
    exact cost (prob_pos (mem_image_of_mem r (mem_product.mp hz).2))
      (prob_pos (mem_image_of_mem f hz)) t
  have ht : ∑ z ∈ M, tick R r z.2 = D.card * info R r := by
    simp only [M,sum_product, sum_const, sum_tick, nsmul_eq_mul]
  rw [sum_sub_distrib,sum_sub_distrib,ht,sum_tick,sum_const,nsmul_eq_mul,hh] at hc
  have he : 2 * exp (t/2) * (R.card * ∑ j ∈ J, v j * ∑ z ∈ D, amp R r (j - x z)) ≤
      2 * M.card := by
    rw [card_product, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)*R.card by positivity)]
  change _ + t * M.card ≤ info M f
  linarith

end

section
variable {D : Finset α} {R : Finset β}

lemma info_obs_base (D : Finset α) (hr : R.Nonempty) (x : α → ℤ) (r : β → ℤ) :
    D.card * info R r ≤ info (D ×ˢ R) (obs x r) := by
  rcases D.eq_empty_or_nonempty with rfl|hd
  · simp [info]
  have hc := G_condition (D ×ˢ R) (f := fun _ ↦ ()) (g := fun z ↦ ((),x z.1))
    (by simp) (obs x r)
  rw [G_const, show G (D ×ˢ R) (fun z ↦ ((),x z.1)) (obs x r) = H R r from
      G_strip hd hr (fun _ ↦ ()) x r, H,H,card_product,Nat.cast_mul,
      ← div_div] at hc
  have h₁ : 0 < (R.card:ℝ) := by exact_mod_cast hr.card_pos
  have h₂ : 0 < (D.card:ℝ) := by exact_mod_cast hd.card_pos
  exact (le_div_iff₀' h₂).mp ((div_le_div_iff_of_pos_right h₁).mp hc)

variable [DecidableEq γ]

lemma leak_bound (hd : D.Nonempty) (hr : R.Nonempty) (x : α → ℤ) (r : β → ℤ)
    (F : α → γ) (J : Finset γ) {t : ℝ} (ht : 0 < t)
    (h : ∀ z ∈ D, ∀ y ∈ D, F z ∈ J → F z = F y → z ≠ y →
      affinity (R.image r) (amp R r) (x z - x y) ≤ exp (-t) / 2) :
    t * ((D.filter fun z ↦ F z ∈ J).card - J.card * (2 * exp t)) ≤
      D.card * leak D F x R r := by
  classical
  let M := D ×ˢ R
  let I := D.image F
  let U (i : γ) := D.filter fun z ↦ F z = i
  have hg : gain M (fun z ↦ F z.1) (obs x r) = ∑ i ∈ I, info (U i ×ˢ R) (obs x r) := by
    rw [← sum_info_fiberwise]
    have hi : M.image (fun z ↦ F z.1) = I := by
      obtain ⟨w,hw⟩ := hr
      ext i; simp [M,I]; exact ⟨fun ⟨z,⟨hz,_⟩,e⟩ ↦ ⟨z,hz,e⟩,
        fun ⟨z,hz,e⟩ ↦ ⟨z,⟨hz,w,hw⟩,e⟩⟩
    rw [hi]
    refine sum_congr rfl fun i _ ↦ ?_
    have he : M.filter (fun z ↦ F z.1 = i) = U i ×ˢ R := by
      ext; simp [M,U]; tauto
    rw [he]
  have hu : (∑ i ∈ I, ((U i).card:ℝ)) = D.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := D) (t := I) (f := F)
      (fun z hz ↦ mem_image_of_mem _ hz)).symm
  have hv : (∑ i ∈ I, if i ∈ J then ((U i).card:ℝ) else 0) =
      ((D.filter fun z ↦ F z ∈ J).card:ℝ) := by
    have h₁ := sum_fiberwise_of_maps_to (t := I) (g := F) (s := D)
      (fun _ hz ↦ mem_image_of_mem _ hz) (fun z ↦ if F z ∈ J then (1:ℝ) else 0)
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one] at h₁
    rw [← h₁]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_congr rfl (g := fun _ ↦ if i ∈ J then (1:ℝ) else 0)
      (fun z hz ↦ by rw [(mem_filter.mp hz).2]),sum_const,nsmul_eq_mul]
    simp [U]
  have hj : (∑ i ∈ I, if i ∈ J then (1:ℝ) else 0) ≤ J.card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (show (I.filter fun i ↦ i ∈ J) ⊆ J from
      fun _ hz ↦ (mem_filter.mp hz).2)
  have hh : ∑ i ∈ I, ((U i).card * info R r + t *
      ((if i ∈ J then ((U i).card:ℝ) else 0) -
        (if i ∈ J then (1:ℝ) else 0) * (2 * exp t)) * R.card) ≤
      ∑ i ∈ I, info (U i ×ˢ R) (obs x r) := by
    refine sum_le_sum fun i _ ↦ ?_
    split_ifs with hi
    · rw [one_mul]
      by_cases hb : 2 * exp t ≤ (U i).card
      · have hl := info_obs hr x r hb (by
          intro z hz y hy hn
          obtain ⟨hz,hzi⟩ := mem_filter.mp hz
          obtain ⟨hy,hyi⟩ := mem_filter.mp hy
          exact h z hz y hy (hzi.symm ▸ hi) (hzi.trans hyi.symm) hn)
        rw [card_product,Nat.cast_mul] at hl
        apply le_trans _ hl
        linarith [show 0 ≤ t * exp t * R.card by positivity]
      · exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (not_le.mp hb).le))
          (by positivity))) (info_obs_base _ hr x r)
    · simpa using info_obs_base (U i) hr x r
  rw [sum_add_distrib,← sum_mul,hu,← sum_mul,← mul_sum,sum_sub_distrib,
    ← sum_mul, hv,← hg] at hh
  have hd' : 0 < (D.card:ℝ) := by exact_mod_cast hd.card_pos
  have hr' : 0 < (R.card:ℝ) := by exact_mod_cast hr.card_pos
  change _ ≤ D.card * (gain M _ (obs x r) / M.card - info R r / R.card)
  rw [card_product, Nat.cast_mul]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hj
    (show 0 ≤ t * exp t * R.card from by positivity)]

end
end Fiber

open Erdos52.Fiber

/-- A polynomial size noise detects differences simultaneously for all colourings. -/
theorem detector {δ : ℝ} (hd : 0 < δ) : ∃ L : ℕ, ∀ (A : Finset ℤ), 1 < A.card →
    ∃ (T : Finset ℤ) (w : ℤ → ℝ), Weight T w ∧ T.card ≤ A.card^L ∧
      ∀ {γ : Type} [DecidableEq γ] (B : Finset ℤ) (c : ℤ → γ), B ⊆ A →
      (A.card:ℝ)^2 / 4 + (A+A).card * (B.image c).card * (2 * exp (δ * log A.card)) <
        B.card * (A.card:ℝ) →
      ∃ x ∈ B, ∃ y ∈ B, c x = c y ∧ x ≠ y ∧
        exp (-(δ * log A.card)) / 2 < affinity T w (x-y) := by
  obtain ⟨L,h⟩ := bank (show 0 < δ/4 by positivity)
  refine ⟨L,fun A ha ↦ ?_⟩
  have hn : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨σ,R,hr,hc,r,hl⟩ := h A hn
  refine ⟨_,_,weight hr r,card_image_le.trans hc,?_⟩
  intro γ inst B c hb hcard
  by_contra! h'
  let J := (A+A) ×ˢ (B.image c) ×ˢ ({true} : Finset Bool)
  let F (z : ℤ × ℤ) := (z.1 + z.2,c z.1,decide (z.1 ∈ B))
  have ht : 0 < δ * log A.card := mul_pos hd (log_pos (by exact_mod_cast ha))
  have h₁ := leak_bound (hn.product hn) hr Prod.fst r F J ht (by
    intro z hz y _ hj he hne
    simp [F,J] at hj he
    have hb' : y.1 ∈ B := by tauto
    have hv : z.1 ≠ y.1 := by rintro e; apply hne; ext <;> omega
    exact h' z.1 (by tauto) y.1 hb' he.2.1 hv)
  have h₂ : leak (A ×ˢ A) F Prod.fst R r ≤ audit A id R r := by
    unfold audit leak
    apply sub_le_sub _ le_rfl
    apply G_condition
    intro z y e; exact (Prod.mk.inj e).1
  have hs : B ×ˢ A ⊆ (A ×ˢ A).filter (fun z ↦ F z ∈ J) := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    simp [F,J,hx,hy,hb hx,mem_add.mpr ⟨x,hb hx,y,hy,rfl⟩]
    exact ⟨x,hx,rfl⟩
  have hs' : ((B ×ˢ A).card:ℝ) ≤ ((A ×ˢ A).filter (fun z ↦ F z ∈ J)).card := by
    exact_mod_cast card_le_card hs
  have hh := h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans hl) (by positivity))
  have he : J.card = (A+A).card * (B.image c).card := by simp [J]
  rw [he, card_product, Nat.cast_mul,Nat.cast_mul] at hh
  rw [card_product,Nat.cast_mul] at hs'
  have hv := mul_lt_mul_of_pos_left hcard ht
  linarith [mul_le_mul_of_nonneg_left hs' ht.le]

end Erdos52
