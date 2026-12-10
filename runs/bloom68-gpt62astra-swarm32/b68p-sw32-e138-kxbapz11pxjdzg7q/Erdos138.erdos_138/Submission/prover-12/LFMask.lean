import FormalConjecturesUtil

/-! Finite product selection of a sparse Boolean table with upper and lower hit constraints. -/
namespace Erdos138.LF

open Finset

private noncomputable def lfWt (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
private noncomputable def lfMass {α : Type*} [Fintype α] (p : ℝ) (χ : α → Bool) : ℝ :=
  ∏ a, lfWt p (χ a)

private theorem lfMass_nonneg {α : Type*} [Fintype α] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (χ : α → Bool) : 0 ≤ lfMass p χ := by
  exact prod_nonneg fun a _ => by dsimp [lfWt]; split <;> linarith

private theorem lf_moment {α : Type*} [Fintype α] [DecidableEq α] (p v : ℝ)
    (s : Finset α) (b : Bool) :
    ∑ χ : α → Bool, lfMass p χ * v ^ (s.filter (fun a => χ a = b)).card =
      (1 + (v-1) * lfWt p b)^s.card := by
  classical
  have key (χ : α → Bool) :
      (∏ a, if a ∈ s ∧ χ a = b then v else 1) = v ^ (s.filter (fun a => χ a = b)).card := by
    have he : (univ.filter (fun a => a ∈ s ∧ χ a = b)) = s.filter (fun a => χ a = b) := by ext; simp
    rw [← prod_filter, prod_const, he]
  simp_rw [← key, lfMass, ← prod_mul_distrib]
  let f : α → Bool → ℝ := fun a z => lfWt p z * (if a ∈ s ∧ z = b then v else 1)
  change (∑ χ : α → Bool, ∏ a, f a (χ a)) = _
  rw [← Fintype.prod_sum f]
  dsimp only [f]
  have ind (a : α) :
      (∑ z : Bool, lfWt p z * (if a ∈ s ∧ z = b then v else 1)) =
      if a ∈ s then 1+(v-1)*lfWt p b else 1 := by
    by_cases ha : a ∈ s <;> cases b <;> simp [ha, lfWt] <;> ring
  simp_rw [ind]
  rw [← prod_filter]
  simp

private theorem lf_total {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ χ : α → Bool, lfMass p χ = 1 := by
  simpa using lf_moment p 1 (∅ : Finset α) true


private theorem lf_exp_moment {α : Type*} [Fintype α] [DecidableEq α] (p u t : ℝ)
    (s : Finset α) (b : Bool) :
    ∑ χ : α → Bool, lfMass p χ * Real.exp (u + ((s.filter (fun a => χ a = b)).card:ℝ)*t) =
      Real.exp u * (1+(Real.exp t - 1)*lfWt p b)^s.card := by
  simp_rw [Real.exp_add, Real.exp_nat_mul, mul_left_comm (lfMass p _)]
  rw [← mul_sum, lf_moment]

private theorem lf_hi_moment {α : Type*} [Fintype α] [DecidableEq α] {p U : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (s : Finset α) (K : ℕ) (hK : s.card ≤ K) :
    ∑ χ : α → Bool, lfMass p χ *
      Real.exp (-U*Real.log (1/p) + ((s.filter (fun a => χ a = true)).card:ℝ)*Real.log (1/p))
        ≤ Real.exp ((K:ℝ)-U*Real.log (1/p)) := by
  rw [lf_exp_moment, Real.exp_log (by positivity : 0 < 1 / p)]
  have H : 1+(1/p-1)*lfWt p true = 2-p := by
    simp [lfWt]; field_simp; ring
  rw [H]
  have H2 : (2-p)^s.card ≤ (Real.exp 1)^s.card :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.exp_one_gt_two]) _
  rw [← Real.exp_nat_mul, mul_one] at H2
  calc
    _ ≤ Real.exp (-U*Real.log (1/p)) * Real.exp s.card := mul_le_mul_of_nonneg_left H2 (by positivity)
    _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; exact_mod_cast (by linarith [show (s.card:ℝ) ≤ K from by exact_mod_cast hK] : -U*Real.log (1/p)+(s.card:ℝ) ≤ (K:ℝ) - U*Real.log (1/p))

private theorem lf_lo_moment {α : Type*} [Fintype α] [DecidableEq α] {p L : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (s : Finset α) (b : Bool) (hL : L ≤ (s.card:ℝ)) :
    ∑ χ : α → Bool, lfMass p χ *
      Real.exp (p*(s.card:ℝ)/4 + ((s.filter (fun a => χ a = b)).card:ℝ)*(-1))
        ≤ Real.exp (-(p*L/4)) := by
  rw [lf_exp_moment]
  have hbp : p ≤ lfWt p b := by cases b <;> simp [lfWt] <;> linarith
  have hb1 : lfWt p b ≤ 1 := by cases b <;> simp [lfWt] <;> linarith
  have hex : Real.exp (-1) ≤ (1:ℝ)/2 := by
    rw [Real.exp_neg]; exact (inv_le_comm₀ (by positivity) (by positivity)).2 (by linarith [Real.exp_one_gt_two])
  have base : 0 ≤ 1+(Real.exp (-1)-1)*lfWt p b := by
    nlinarith [mul_nonneg (Real.exp_nonneg (-1)) (hp.le.trans hbp)]
  have h1 : 1+(Real.exp (-1)-1)*lfWt p b ≤ Real.exp (-(p/2)) := by
    apply le_trans _ (Real.one_sub_le_exp_neg _)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hex) (hp.le.trans hbp)]
  have := pow_le_pow_left₀ base h1 s.card
  calc
    _ ≤ Real.exp (p*s.card/4) * (Real.exp (-(p/2)))^s.card := mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left hL hp.le]

private theorem lf_sparse_finite {α : Type*} [Fintype α] [DecidableEq α]
    (lo hi : Finset (Finset α)) (δ U L : ℝ) (K : ℕ) (hp : 0 < δ) (hp' : δ ≤ 1/2)
    (hK : ∀ s ∈ hi, s.card ≤ K) (hL : ∀ s ∈ lo, L ≤ (s.card:ℝ))
    (hbudget : (hi.card:ℝ)*Real.exp ((K:ℝ)-U*Real.log (1/δ)) +
      2*(lo.card:ℝ)*Real.exp (-(δ*L/4)) < 1) :
    ∃ c : α → Bool, (∀ s ∈ hi, ((s.filter (fun a => c a = true)).card:ℝ) ≤ U) ∧
      ∀ s ∈ lo, ∀ b : Bool, δ*(s.card:ℝ)/4 ≤ ((s.filter (fun a => c a = b)).card:ℝ) := by
  classical
  let m : (α → Bool) → ℝ := lfMass δ
  let up (s : Finset α) (c : α → Bool) :=
    Real.exp (-U*Real.log (1/δ) + ((s.filter (fun a => c a = true)).card:ℝ)*Real.log (1/δ))
  let dn (s : Finset α) (b : Bool) (c : α → Bool) :=
    Real.exp (δ*(s.card:ℝ)/4 + ((s.filter (fun a => c a = b)).card:ℝ)*(-1))
  let cost (c : α → Bool) := (∑ s ∈ hi, up s c) + ∑ s ∈ lo, ∑ b, dn s b c
  have sumUp : ∑ c, m c * (∑ s ∈ hi, up s c) ≤
      (hi.card:ℝ)*Real.exp ((K:ℝ)-U*Real.log (1/δ)) := by
    simp_rw [mul_sum, sum_comm (s := univ) (t := hi)]
    exact (sum_le_sum (g := fun _ => _) fun s hs => lf_hi_moment hp hp' s K (hK s hs)).trans_eq (by simp)
  have sumDn : ∑ c, m c * (∑ s ∈ lo, ∑ b, dn s b c) ≤
      2*(lo.card:ℝ)*Real.exp (-(δ*L/4)) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ s ∈ lo, ∑ b, ∑ c, m c * dn s b c := by
        refine sum_congr rfl fun s _ => ?_; exact sum_comm
      _ ≤ ∑ s ∈ lo, ∑ _b : Bool, Real.exp (-(δ*L/4)) :=
        sum_le_sum fun s hs => sum_le_sum fun b _ => lf_lo_moment hp hp' s b (hL s hs)
      _ = _ := by simp; ring
  have sumC : ∑ c, m c * cost c < ∑ c, m c := by
    have hsum : ∑ c, m c = 1 := lf_total δ
    simp only [hsum, cost, mul_add, sum_add_distrib]
    exact lt_of_le_of_lt (add_le_add sumUp sumDn) hbudget
  obtain ⟨c, _, hc⟩ := exists_lt_of_sum_lt sumC
  have hc' : cost c < 1 := by
    by_contra! hh
    have hm : 0 ≤ m c := lfMass_nonneg hp.le (show δ ≤ 1 by linarith) c
    have := mul_le_mul_of_nonneg_left hh hm
    linarith
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    have hterm : up s c ≤ cost c :=
      (single_le_sum (f := fun y => up y c) (fun y _ => Real.exp_nonneg _) hs).trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.exp_nonneg _))
    have he := Real.exp_lt_one_iff.mp (lt_of_le_of_lt hterm hc')
    have lp : 0 < Real.log (1/δ) := Real.log_pos ((lt_div_iff₀ hp).2 (by linarith))
    by_contra! hu
    nlinarith [mul_pos (sub_pos.mpr hu) lp]
  · intro s hs b
    have hterm : dn s b c ≤ cost c :=
      (single_le_sum (f := fun j => dn s j c) (fun _ _ => Real.exp_nonneg _) (mem_univ b)).trans <|
      (single_le_sum (f := fun y => ∑ i, dn y i c)
        (fun _ _ => sum_nonneg fun _ _ => Real.exp_nonneg _) hs).trans <|
      le_add_of_nonneg_left (sum_nonneg fun _ _ => Real.exp_nonneg _)
    have he := Real.exp_lt_one_iff.mp (lt_of_le_of_lt hterm hc')
    linarith
/-- Choose one Boolean table with few true entries on each upper test and linearly many of
both entries on each lower test. The addresses need not belong to a fixed finite type. -/
theorem exists_sparse_mask {α : Type*}
    (lo hi : Finset (Finset α)) (δ U L : ℝ) (K : ℕ) (hp : 0 < δ) (hp' : δ ≤ 1/2)
    (hK : ∀ s ∈ hi, s.card ≤ K) (hL : ∀ s ∈ lo, L ≤ (s.card:ℝ))
    (hbudget : (hi.card:ℝ)*Real.exp ((K:ℝ)-U*Real.log (1/δ)) +
      2*(lo.card:ℝ)*Real.exp (-(δ*L/4)) < 1) :
    ∃ c : α → Bool, (∀ s ∈ hi, ((s.filter (fun a => c a = true)).card:ℝ) ≤ U) ∧
      ∀ s ∈ lo, ∀ b : Bool, δ*(s.card:ℝ)/4 ≤ ((s.filter (fun a => c a = b)).card:ℝ) := by
  classical
  let u : Finset α := (lo ∪ hi).biUnion id
  let lift (s : Finset α) := s.subtype (· ∈ u)
  have low {s : Finset α} (hs : s ∈ lo) : s ⊆ u := subset_biUnion_of_mem id (mem_union_left _ hs)
  have high {s : Finset α} (hs : s ∈ hi) : s ⊆ u := subset_biUnion_of_mem id (mem_union_right _ hs)
  have hc {s : Finset α} (hs : s ⊆ u) : (lift s).card = s.card := by
    dsimp [lift]; rw [card_subtype, filter_true_of_mem (fun _ h => hs h)]
  obtain ⟨c',hhi,hlo⟩ := lf_sparse_finite (lo.image lift) (hi.image lift) δ U L K hp hp'
    (fun _ hs => by obtain ⟨s,hs0,rfl⟩ := mem_image.mp hs; rw [hc (high hs0)]; exact hK s hs0)
    (fun _ hs => by obtain ⟨s,hs0,rfl⟩ := mem_image.mp hs; rw [hc (low hs0)]; exact hL s hs0)
    (by
      refine lt_of_le_of_lt ?_ hbudget
      gcongr <;> exact card_image_le)
  let c (a : α) := if ha : a ∈ u then c' ⟨a,ha⟩ else false
  have hcount {s : Finset α} (hs : s ⊆ u) (b : Bool) :
      (s.filter (fun x => c x = b)).card = ((lift s).filter (fun x => c' x = b)).card := by
    have hmap : (lift s).map (Function.Embedding.subtype (· ∈ u)) = s :=
      subtype_map_of_mem (fun _ h => hs h)
    rw [← hmap, filter_map, card_map, hmap]
    apply congrArg Finset.card
    apply filter_congr
    intro x hx
    simp [c, x.property]
  refine ⟨c, fun s hs => ?_, fun s hs b => ?_⟩
  · rw [hcount (high hs)]
    exact hhi _ (mem_image_of_mem lift hs)
  · rw [hcount (low hs)]
    simpa only [hc (low hs)] using hlo _ (mem_image_of_mem lift hs) b

end Erdos138.LF
