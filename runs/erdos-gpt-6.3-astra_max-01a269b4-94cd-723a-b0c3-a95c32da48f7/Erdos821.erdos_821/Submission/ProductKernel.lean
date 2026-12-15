import Submission.Band
import Submission.Proj

/-!
# The filtered bilinear kernel on products of prime labels

Collapse the labels by their product on the selected coordinates. Unique factorization
bounds the mass of each fiber, including tuples with repeated primes. This converts
`minor_bilinear` on dyadic intervals into a mean-square estimate for the product law.
-/

noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate

private lemma large_scale {B p : ℕ} (hB : 1000 ≤ B) (hp : B^201 ≤ p) :
    B^200 ≤ 2^p.log2 := by
  have h₁ : 2 * B^200 ≤ p := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : 2 ≤ B)).trans ((pow_succ B 200).symm.le.trans hp)
  have h₂ : p < 2 * 2^p.log2 := by
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_log2_self
  omega

private lemma scale_div {B P : ℕ} (hB : 1000 ≤ B) (hP : B^200 ≤ P) :
    P ≤ 2 * (P / B^60) * B^60 := by
  have hb : 0 < B := by omega
  have h : B^60 ≤ P := (Nat.pow_le_pow_right hb (by decide : 60 ≤ 200)).trans hP
  have hq := Nat.div_pos h (by positivity)
  calc
    _ ≤ B^60 * (P / B^60 + 1) := (Nat.lt_mul_div_succ P (by positivity)).le
    _ ≤ B^60 * (2 * (P / B^60)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := Nat.mul_comm _ _

/-- Pointwise control of the multiplier at the radius determined by the product. -/
theorem filtFT_rad {B p : ℕ} (hB : 1000 ≤ B) (hp : B^201 ≤ p) (z : ℝ) :
    ‖filtFT (B^20) (rad B p) z‖ ≤ 2 := by
  have h := large_scale hB hp
  exact filtFT_dyadic_bound hB h (scale_div hB h) z

private def scales (B n d : ℕ) : Finset ℕ :=
  (range ((n+1) * (d+1))).filter fun i => B^200 ≤ 2^i

private def block (i : ℕ) := Ico (2^i) (2 * 2^i : ℕ)

private lemma mem_block_iff {a i : ℕ} (ha : 0 < a) : a ∈ block i ↔ a.log2 = i := by
  rw [block, mem_Ico, Nat.log2_eq_iff ha.ne', pow_succ, mul_comm (2^i)]

private lemma log_scale {B n d i : ℕ} (hm : (n+1) * (d+1) ≤ B) (hi : i ∈ scales B n d) :
    Real.log ((2^i : ℕ) : ℝ) ≤ B := by
  have hi' := (mem_range.mp (mem_filter.mp hi).1).le.trans hm
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_).trans (Nat.cast_le.mpr hi')
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

section Products
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma prod_scale {B n d : ℕ} (hok : b.RangeOK B n d) (S : Finset ι)
    (hs : S.Nonempty) (hd : S.card ≤ d) (x : ι → b.Pr) :
    (b.prod S x).log2 ∈ scales B n d := by
  obtain ⟨i, hi⟩ := hs
  have hl : B^201 ≤ b.prod S x :=
    (hok.hmin _ (x i).property).trans (Nat.le_of_dvd (b.prod_pos S x)
      (dvd_prod_of_mem (fun j => (x j : ℕ)) hi))
  refine mem_filter.mpr ⟨mem_range.mpr ?_, large_scale hok.big hl⟩
  rw [Nat.log2_lt (b.prod_pos S x).ne']
  calc
    _ ≤ ∏ _j ∈ S, 2^n :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => (hok.hmax _ (x j).property).le
    _ = 2^(n * S.card) := by rw [prod_const, ← pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith)

/-- On a fixed assignment, the unconstrained factors of the product law sum to one. -/
private lemma assignment_mass (S : Finset ι) (z : ι → b.Pr) (s : Finset (ι → b.Pr))
    (hs : ∀ x ∈ s, ∀ i ∈ S, x i = z i) :
    (∑ x ∈ s, (b.law.iid ι).w x) ≤ (b.prod S z : ℝ)⁻¹ := by
  let F (i : ι) (u : b.Pr) := if i ∈ S then (if u = z i then b.law.w u else 0) else b.law.w u
  have hF (i : ι) : (∑ u, F i u) = if i ∈ S then b.law.w (z i) else 1 := by
    by_cases hi : i ∈ S
    · simp [F, hi]
    · simpa only [F, if_neg hi] using b.law.one
  calc
    _ = ∑ x ∈ s, ∏ i, F i (x i) := by
      refine sum_congr rfl fun x hx => prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [F, hi, hs x hx i hi]
      · simp [F, hi]
    _ ≤ ∑ x : ι → b.Pr, ∏ i, F i (x i) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => prod_nonneg fun i _ => ?_
      unfold F
      split_ifs <;> first | exact le_rfl | exact b.law.pos _
    _ = ∏ i ∈ S, b.law.w (z i) := by
      rw [← Fintype.prod_sum F]
      simp only [hF, ← prod_filter, filter_mem_eq_inter, univ_inter]
    _ ≤ ∏ i ∈ S, ((z i : ℕ) : ℝ)⁻¹ := by
      refine prod_le_prod (fun _ _ => b.law.pos _) fun i _ => ?_
      exact div_le_self (by positivity) b.mass
    _ = _ := by rw [prod_inv_distrib, prod, Nat.cast_prod]

/-- At most `S.card!` ordered lists of labels have a given product. Passing to a
finset of permutations only decreases the count when there are repetitions. -/
private lemma prod_mass (S : Finset ι) {d : ℕ} (hd : S.card ≤ d) (a : ℕ) :
    (∑ x : ι → b.Pr with b.prod S x = a, (b.law.iid ι).w x) ≤ (d.factorial : ℝ) / a := by
  let s := univ.filter fun x : ι → b.Pr => b.prod S x = a
  let g (x : ι → b.Pr) := S.toList.map fun i => (x i : ℕ)
  change (∑ x ∈ s, (b.law.iid ι).w x) ≤ _
  rcases s.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h, sum_empty]; positivity
  have hperm (x : ι → b.Pr) (hx : x ∈ s) : (g x).Perm a.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · rw [show (g x).prod = b.prod S x from prod_map_toList _ _]
      exact (mem_filter.mp hx).2
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact b.pr _
  have hcard : (s.image g).card ≤ d.factorial := by
    have hsub : s.image g ⊆ (g x₀).permutations.toFinset := by
      intro l hl
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr
        ((hperm x hx).trans (hperm x₀ hx₀).symm))
    refine (card_le_card hsub).trans ((List.toFinset_card_le _).trans ?_)
    simpa only [List.length_permutations, g, List.length_map, length_toList] using Nat.factorial_le hd
  rw [← sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem g hx)]
  calc
    _ ≤ ∑ _l ∈ s.image g, (a : ℝ)⁻¹ := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hl
      refine (b.assignment_mass S z _ ?_).trans_eq (by rw [(mem_filter.mp hz).2])
      intro x hx i hi
      exact Subtype.ext (List.map_inj_left.mp (mem_filter.mp hx).2 i (mem_toList.mpr hi))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

end Products

private def blockSum (K : ℕ → ℕ → ℂ) (u v : ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ a ∈ block i, ∑ t ∈ block j, u a * v t * K a t

section Collapse
variable {α : Type} [Fintype α] (p : Law α) (F : α → ℕ)

/-- The coefficient of `a` after collecting all terms with `F x = a`. -/
private def collapse (u : α → ℂ) (a : ℕ) : ℂ :=
  ∑ x with F x = a, (p.w x : ℂ) * u x

private lemma collapse_sq (u : α → ℂ) (a : ℕ) :
    ‖collapse p F u a‖^2 ≤ (∑ x with F x = a, p.w x) *
      ∑ x with F x = a, p.w x * ‖u x‖^2 := by
  unfold collapse
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq (univ.filter fun x => F x = a)
    (fun x => Real.sqrt (p.w x)) (fun x => Real.sqrt (p.w x) * ‖u x‖)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (p.pos _), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.pos _)] using h

/-- The squared norm of the collapsed vector costs at most the largest atom. -/
private lemma collapse_ms (u : α → ℂ) (s : Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ s, (∑ x with F x = a, p.w x) ≤ C) :
    ∑ a ∈ s, ‖collapse p F u a‖^2 ≤ C * p.ms u := by
  calc
    _ ≤ ∑ a ∈ s, C * ∑ x with F x = a, p.w x * ‖u x‖^2 := by
      refine sum_le_sum fun a ha => (collapse_sq p F u a).trans ?_
      exact mul_le_mul_of_nonneg_right (h a ha)
        (sum_nonneg fun x _ => mul_nonneg (p.pos x) (sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, sum_fiberwise_eq_sum_filter]
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (p.pos x) (sq_nonneg _)

private lemma dyadic_expand {s : Finset ℕ} (hp : ∀ x, 0 < F x)
    (hs : ∀ x, (F x).log2 ∈ s) (u : α → ℂ) (W : ℕ → ℂ) :
    p.c (fun x => u x * W (F x)) =
      ∑ i ∈ s, ∑ a ∈ block i, collapse p F u a * W a := by
  rw [Law.c, ← sum_fiberwise_of_maps_to (fun x _ => hs x)]
  refine sum_congr rfl fun i _ => ?_
  have he : (univ.filter fun x => (F x).log2 = i) = (univ.filter fun x => F x ∈ block i) := by
    ext x
    simp only [mem_filter, mem_block_iff (hp x)]
  rw [he, ← sum_fiberwise_eq_sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [collapse, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2, mul_assoc]

private lemma bilinear_expand (G : α → ℕ) {s : Finset ℕ} (hF : ∀ x, 0 < F x)
    (hG : ∀ y, 0 < G y) (hsF : ∀ x, (F x).log2 ∈ s) (hsG : ∀ y, (G y).log2 ∈ s)
    (K : ℕ → ℕ → ℂ) (u v : α → ℂ) :
    p.c (fun x => u x * p.c (fun y => K (F x) (G y) * v y)) =
      ∑ i ∈ s, ∑ j ∈ s, blockSum K (collapse p F u) (collapse p G v) i j := by
  rw [dyadic_expand p F hF hsF u (fun a => p.c (fun y => K a (G y) * v y))]
  refine sum_congr rfl fun i _ => ?_
  unfold blockSum
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun a _ => ?_
  rw [show (fun y => K a (G y) * v y) = (fun y => v y * K a (G y)) from
    funext fun _ => mul_comm _ _, dyadic_expand p G hG hsG v (K a)]
  simp only [mul_sum, mul_assoc]

end Collapse

private lemma cs_blocks (s : Finset ℕ) (A : ℕ → ℕ → ℂ) {C : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, ‖A i j‖^2 ≤ C) :
    ‖∑ i ∈ s, ∑ j ∈ s, A i j‖^2 ≤ (s.card : ℝ)^4 * C := by
  rw [← sum_product']
  refine (cs_card _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ C ?_) (by positivity)).trans_eq ?_
  · rintro ⟨i, j⟩ hij
    exact h i (mem_product.mp hij).1 j (mem_product.mp hij).2
  · rw [nsmul_eq_mul, card_product, Nat.cast_mul]
    ring

/-- On a pair of dyadic blocks the first block determines the radius. -/
private lemma block_minor {B n d h i j : ℕ} (hB : 1000 ≤ B) (hm : (n+1) * (d+1) ≤ B)
    (hh : 0 < h) (hhB : h ≤ B) (hi : i ∈ scales B n d) (hj : j ∈ scales B n d)
    (ζ : ℝ) (u v : ℕ → ℂ) :
    ‖blockSum (ker B h ζ) u v i j‖^2 ≤
      ((2^i : ℕ) : ℝ) * (2^j : ℕ) / B * (∑ a ∈ block i, ‖u a‖^2) *
        (∑ t ∈ block j, ‖v t‖^2) := by
  have hP : B^200 ≤ 2^i := (mem_filter.mp hi).2
  have hX : B^200 ≤ 2^j := (mem_filter.mp hj).2
  refine le_trans ?_ (minor_bilinear B (2^i) (2^j) (2^i / B^60) h hB hh hhB hP hX
    (log_scale hm hi) (log_scale hm hj) (scale_div hB hP) (Nat.div_mul_le_self _ _) ζ u v)
  refine le_of_eq (congrArg (fun z : ℂ => ‖z‖^2) ?_)
  refine sum_congr rfl fun a ha => sum_congr rfl fun t _ => ?_
  have ha' : 0 < a := lt_of_lt_of_le (by positivity : 0 < (2 : ℕ)^i) (mem_Ico.mp ha).1
  rw [ker, rad, (mem_block_iff ha').mp ha, mul_assoc (u a * v t)]

/-- Each of the two products costs a factorial, and summing the block pairs costs
at most the fourth power of the number of scales. Enlarge these to uniform exponents. -/
private lemma scale_loss {k m d : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    (k : ℝ)^4 * (d.factorial : ℝ)^2 ≤ (m : ℝ)^8 * (d.factorial : ℝ)^4 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  refine mul_le_mul ?_ (pow_le_pow_right₀ hd (by decide)) (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) 4).trans
    (pow_le_pow_right₀ hm' (by decide))

section Kernel
variable (b : Band) {B n d h : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma prod_block_ms (S : Finset ι) (hd : S.card ≤ d) (u : (ι → b.Pr) → ℂ) (i : ℕ) :
    let p := b.law.iid ι
    ∑ a ∈ block i, ‖collapse p (b.prod S) u a‖^2 ≤
      (d.factorial : ℝ) / (2^i : ℕ) * p.ms u := by
  intro p
  refine collapse_ms p (b.prod S) u _ (by positivity) fun a ha => ?_
  exact (b.prod_mass S hd a).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Nat.cast_le.mpr (mem_Ico.mp ha).1))

/-- The two factors coming from the atom estimates cancel both dyadic lengths. -/
private lemma ker_block (hok : b.RangeOK B n d) (hh : 0 < h) (hhB : h ≤ B)
    (I T : Finset ι) (hid : I.card ≤ d) (htd : T.card ≤ d) {i j : ℕ}
    (his : i ∈ scales B n d) (hjs : j ∈ scales B n d) (ζ : ℝ) (u v : (ι → b.Pr) → ℂ) :
    let p := b.law.iid ι
    ‖blockSum (ker B h ζ) (collapse p (b.prod I) u) (collapse p (b.prod T) v) i j‖^2 ≤
      (d.factorial : ℝ)^2 / B * p.ms u * p.ms v := by
  intro p
  have hu := p.ms_nonneg u
  refine (block_minor hok.big hok.hlog hh hhB his hjs ζ _ _).trans ?_
  calc
    _ ≤ ((2^i : ℕ) : ℝ) * (2^j : ℕ) / B * ((d.factorial : ℝ) / (2^i : ℕ) * p.ms u) *
        ((d.factorial : ℝ) / (2^j : ℕ) * p.ms v) := by
      gcongr
      · exact b.prod_block_ms I hid u i
      · exact b.prod_block_ms T htd v j
    _ = _ := by
      have hb : 0 < B := hh.trans_le hhB
      field_simp

private lemma ker_bilinear (hok : b.RangeOK B n d) (hh : 0 < h) (hhB : h ≤ B)
    (I T : Finset ι) (hi : I.Nonempty) (ht : T.Nonempty) (hid : I.card ≤ d) (htd : T.card ≤ d)
    (ζ : ℝ) (u v : (ι → b.Pr) → ℂ) :
    let p := b.law.iid ι
    ‖p.c (fun x => u x * p.c (fun y => ker B h ζ (b.prod I x) (b.prod T y) * v y))‖^2 ≤
      (((n+1) * (d+1) : ℕ) : ℝ)^8 * (d.factorial : ℝ)^4 / B * p.ms u * p.ms v := by
  intro p
  let s := scales B n d
  have hs : s.card ≤ (n+1) * (d+1) := (card_filter_le _ _).trans_eq (card_range _)
  rw [bilinear_expand p (b.prod I) (b.prod T) (b.prod_pos I) (b.prod_pos T)
    (b.prod_scale hok I hi hid) (b.prod_scale hok T ht htd)]
  refine (cs_blocks s _ fun _ his _ hjs =>
    b.ker_block hok hh hhB I T hid htd his hjs ζ u v).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (scale_loss (by positivity) hs) (by positivity))
    (p.ms_nonneg u)) (p.ms_nonneg v)

end Kernel

/-- Mean-square bound for the filtered kernel between two nonempty sets of slots.
The two samples are averaged independently; the sets of slots need not be disjoint. -/
theorem ker_ms (b : Band) {B n d h : ℕ} (hok : b.RangeOK B n d) (hh : 0 < h) (hhB : h ≤ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (I T : Finset ι) (hi : I.Nonempty) (ht : T.Nonempty)
    (hid : I.card ≤ d) (htd : T.card ≤ d) (ζ : ℝ) (f : (ι → b.Pr) → ℂ) :
    let p := b.law.iid ι
    p.ms (fun x => p.c (fun y => ker B h ζ (b.prod I x) (b.prod T y) * f y)) ≤
      (((n+1) * (d+1) : ℕ) : ℝ)^8 * (d.factorial : ℝ)^4 / B * p.ms f := by
  intro p
  let U (x : ι → b.Pr) := p.c (fun y => ker B h ζ (b.prod I x) (b.prod T y) * f y)
  have H := b.ker_bilinear hok hh hhB I T hi ht hid htd ζ (fun x => conj (U x)) f
  change ‖p.dot U U‖^2 ≤ _ at H
  have hU : p.ms (fun x => conj (U x)) = p.ms U := by simp only [Law.ms, Complex.norm_conj]
  rw [p.dot_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.ms_nonneg U), hU] at H
  change p.ms U ≤ _
  rcases (p.ms_nonneg U).eq_or_lt with hz | hpos
  · rw [← hz]
    have hf := p.ms_nonneg f
    positivity
  · apply (mul_le_mul_iff_left₀ hpos).mp
    rw [← sq, mul_right_comm _ (p.ms f)]
    exact H

end E821.Band
