import Submission.AvParts

/-! # An upper bound for the unconditioned second moment of the marked weights -/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {k l w X R p : ℕ} {W : ℕ → ℕ} {P : Finset ℕ} {x : Chart k}

/-- The modulus records the support, and one CRT residue records all its labels. -/
lemma cut_card (hp : ∀ p ∈ P, p.Prime ∧ k < p) : (cut P k R).card ≤ R^2 := by
  classical
  have hU (a : Pick k) : Primes (used P a) := fun p h => (hp p (mem_filter.mp h).1).1
  let code (a : Pick k) := Nat.chineseRemainderOfFinset (fun p => (a p).elim 0 Fin.val)
    id (used P a) (fun p h => (hU a p h).ne_zero)
    (fun p h q h' => (Nat.coprime_primes (hU a p h) (hU a q h')).mpr)
  have hcode (a : Pick k) : (code a).val < md (used P a) :=
    Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  have outside (a : Pick k) (ha : a ∈ cut P k R) (p : ℕ) (h : p ∉ used P a) :
      a p = none := by
    by_cases hP : p ∈ P
    · by_contra hn
      exact h (mem_filter.mpr ⟨hP, hn⟩)
    · obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      simp [extend, hP]
  have hcard : (cut P k R).card ≤ ((Icc 1 R) ×ˢ range R).card := by
    refine card_le_card_of_injOn (fun a => (md (used P a), (code a).val)) ?_ ?_
    · intro a ha
      have h := (mem_filter.mp ha).2
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨(hU a).pos, h⟩, mem_range.mpr ((hcode a).trans_le h)⟩
    · intro a ha b hb he
      obtain ⟨hm, hc⟩ := Prod.mk.inj he
      have hu := (hU a).inject (hU b) hm
      funext p
      by_cases h : p ∈ used P a
      · have h' : p ∈ used P b := hu ▸ h
        have hmod := (code a).property p h
        rw [hc] at hmod
        have e := hmod.symm.trans ((code b).property p h')
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp h).2
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp h').2
        rw [hi, hj] at e ⊢
        have hk := (hp p (mem_filter.mp h).1).2
        exact congrArg some (Fin.ext (e.eq_of_lt_of_lt (i.isLt.trans hk) (j.isLt.trans hk)))
      · rw [outside a ha p h, outside b hb p (by rwa [← hu])]
  simpa [sq] using hcard

/-- A local test of absolute value at most one, with mean between zero and `m`. -/
structure LocalBound (p : ℕ) (f : ℕ → ℝ) (m : ℝ) : Prop where
  per : ∀ u v : ℕ, u ≡ v [MOD p] → f u = f v
  bound : ∀ n, |f n| ≤ 1
  mean : 0 ≤ ∑ n ∈ range p, f n ∧ (∑ n ∈ range p, f n) ≤ p * m

private lemma small_local (hp : p.Prime) :
    LocalBound p (fun n => if p ∣ n then 0 else 1) (1 - 1/(p:ℝ)) := by
  refine ⟨fun u v h => by simp only [h.dvd_iff (dvd_refl p)], fun n => by split <;> simp, ?_⟩
  have hm : 0 ∈ range p := mem_range.mpr hp.pos
  have hs : (∑ n ∈ range p, if p ∣ n then (0:ℝ) else 1) = (p:ℝ) - 1 := by
    rw [← add_sum_erase _ _ hm, if_pos (dvd_zero p), zero_add]
    calc
      _ = ∑ _n ∈ (range p).erase 0, (1:ℝ) := by
        refine sum_congr rfl fun n hn => if_neg ?_
        obtain ⟨hne, hr⟩ := mem_erase.mp hn
        exact fun h => hne (Nat.eq_zero_of_dvd_of_lt h (mem_range.mp hr))
      _ = _ := by rw [sum_erase_eq_sub hm]; simp
  rw [hs, mul_sub, mul_one, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  exact ⟨sub_nonneg.mpr (Nat.one_le_cast.mpr hp.pos), le_rfl⟩

lemma abs_place (hx : Marks p k W (x p)) (z t : ℕ) (r : Levels k l)
    (a : Label k) (n : ℕ) : |place x z r p a n t| ≤ 1 := by
  by_cases ht : p ∣ t
  · simp only [place, if_pos ht]; split <;> simp
  rw [place, if_neg ht]
  cases a with
  | none => simp [atMark]
  | some i =>
    rw [atMark, inc]
    split
    · rw [one_mul]; exact hx.bound i _
    · simp

/-- At a used prime dividing `t` the pair vanishes. Otherwise multiplication
by `t` undoes the division in both factors and preserves the local sum. -/
lemma place_local (hp : p.Prime) (hx : Marks p k W (x p))
    (z t : ℕ) (r s : Levels k l) (a b : Label k) (hab : ¬ (a = none ∧ b = none)) :
    LocalBound p (fun n => place x z r p a n t * place x z s p b n t)
      (rho x z r s p a b) := by
  let f (n) := place x z r p a n t * place x z s p b n t
  have per (u v : ℕ) (h : u ≡ v [MOD p]) : f u = f v := by
    simp only [f, place, ratio, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) ((rho_bounds hp hx z r s).1 a b)
  refine ⟨per, fun n => ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_one₀ (abs_place hx z t r a n) (abs_nonneg _) (abs_place hx z t s b n)
  · by_cases ht : p ∣ t
    · have hz (n) : f n = 0 := by
        by_cases ha : a = none
        · have hb : b ≠ none := fun h => hab ⟨ha, h⟩
          simp [f, place, ht, hb]
        · simp [f, place, ht, ha]
      rw [show (∑ n ∈ range p, f n) = 0 from sum_eq_zero fun n _ => hz n]
      exact ⟨le_rfl, hn⟩
    · have hc := hp.coprime_iff_not_dvd.mpr ht
      have hs : (∑ n ∈ range p, f n) = p * rho x z r s p a b := by
        rw [← Sift.affine_sum hp.pos hc 0 f per, rho,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
        refine sum_congr rfl fun i hi => ?_
        let : NeZero p := ⟨hp.ne_zero⟩
        have hi' : ratio p t (t*i) = i :=
          (Nat.ModEq.cancel_left_of_coprime hc (ratio_spec hp ht (t*i))).eq_of_lt_of_lt
            (ZMod.val_lt _) (mem_range.mp hi)
        simp only [f, zero_add, place, if_neg ht, hi']
      rw [hs]
      exact ⟨hn, le_rfl⟩

/-- Complete periods can start at any offset. Only the last, incomplete
period has to be estimated using the pointwise bound. -/
lemma period_bound {q : ℕ} {m : ℝ} (hq : 0 < q) (f : ℕ → ℝ)
    (hper : ∀ u v : ℕ, u ≡ v [MOD q] → f u = f v) (hb : ∀ n, f n ≤ 1)
    (hm : 0 ≤ m) (hs : ∑ i ∈ range q, f i ≤ q * m) (X : ℕ) :
    ∑ n ∈ Icc 1 X, f n ≤ X * m + q := by
  have block (a : ℕ) : ∑ i ∈ range q, f (a+i) ≤ q * m := by
    simpa only [one_mul] using
      (Sift.affine_sum hq (Nat.coprime_one_right q) a f hper).trans_le hs
  have full (d : ℕ) : ∑ i ∈ range (q*d), f (1+i) ≤ (↑(q*d) : ℝ) * m := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ, sum_range_add, Nat.cast_add, add_mul]
      refine add_le_add ih ?_
      simpa only [Nat.add_assoc] using block (1+q*d)
  rw [show Icc 1 X = Ico 1 (X+1) by ext n; simp,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  nth_rw 1 [← Nat.div_add_mod X q]
  rw [sum_range_add]
  refine add_le_add ((full _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mul_div_le X q)) hm)) ?_
  refine (sum_le_card_nsmul _ _ 1 (fun i _ => hb _)).trans ?_
  simpa using Nat.cast_le (α := ℝ) |>.mpr (Nat.mod_lt X hq).le

private lemma crt_bound {F : Finset ℕ} (hF : Primes F) (f : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    (h : ∀ p ∈ F, LocalBound p (f p) (m p)) (X : ℕ) :
    (∑ n ∈ Icc 1 X, ∏ p ∈ F, f p n) ≤ X * (∏ p ∈ F, m p) + md F := by
  refine period_bound hF.pos _ ?_ ?_ ?_ ?_ X
  · intro u v huv
    exact prod_congr rfl fun p hp => (h p hp).per u v (huv.of_dvd (dvd_prod_of_mem _ hp))
  · intro n
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => (h p hp).bound n)
  · refine prod_nonneg fun p hp => ?_
    obtain ⟨hl, hu⟩ := (h p hp).mean
    exact nonneg_of_mul_nonneg_right (hl.trans hu) (Nat.cast_pos.mpr (hF p hp).pos)
  · rw [md, Sift.crt_sum hF f (fun p hp => (h p hp).per), Nat.cast_prod, ← prod_mul_distrib]
    exact prod_le_prod (fun p hp => (h p hp).mean.1) (fun p hp => (h p hp).mean.2)

/-- Include the small-prime coprimality condition in the CRT product. -/
private lemma worth_prod {U : Finset ℕ} (hp : ∀ p ∈ U, p.Prime ∧ w < p)
    (f : ℕ → ℕ → ℝ) (m : ℕ → ℝ) (h : ∀ p ∈ U, LocalBound p (f p) (m p)) :
    worth w X (fun n => ∏ p ∈ U, f p n) ≤
      X * Sift.den w * (∏ p ∈ U, m p) + (primorial w:ℝ) * md U := by
  have hd : Disjoint (Sift.small w) U := disjoint_left.mpr fun p hs hu =>
    (hp p hu).2.not_ge (Sift.mem_small.mp hs).2
  have hF : Primes (Sift.small w ∪ U) := by
    intro p hp'
    rcases mem_union.mp hp' with hs | hu
    · exact (Sift.mem_small.mp hs).1
    · exact (hp p hu).1
  let g (p n : ℕ) : ℝ := if p ∈ Sift.small w then (if p ∣ n then 0 else 1) else f p n
  let M (p : ℕ) := if p ∈ Sift.small w then 1 - 1/(p:ℝ) else m p
  have hlocal (p) (hp' : p ∈ Sift.small w ∪ U) : LocalBound p (g p) (M p) := by
    rcases mem_union.mp hp' with hs | hu
    · simpa only [g, M, if_pos hs] using small_local (Sift.mem_small.mp hs).1
    · simpa only [g, M, if_neg (disjoint_left.mp hd.symm hu)] using h p hu
  have hsmall (n) : (∏ p ∈ Sift.small w, g p n) =
      if (primorial w).Coprime n then 1 else 0 := by
    change _ = if (∏ p ∈ Sift.small w, p).Coprime n then 1 else 0
    split_ifs with hc
    · refine prod_eq_one fun p hs => ?_
      have hn := (Sift.mem_small.mp hs).1.coprime_iff_not_dvd.mp
        (Nat.coprime_prod_left_iff.mp hc p hs)
      simp only [g, if_pos hs, if_neg hn]
    · rw [Nat.coprime_prod_left_iff] at hc
      push Not at hc
      obtain ⟨p, hs, hn⟩ := hc
      have hdvd := not_not.mp (mt (Sift.mem_small.mp hs).1.coprime_iff_not_dvd.mpr hn)
      exact prod_eq_zero hs (by simp only [g, if_pos hs, if_pos hdvd])
  have he : worth w X (fun n => ∏ p ∈ U, f p n) =
      ∑ n ∈ Icc 1 X, ∏ p ∈ Sift.small w ∪ U, g p n := by
    rw [worth, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    have hg : (∏ p ∈ U, g p n) = ∏ p ∈ U, f p n := prod_congr rfl fun p hu =>
      if_neg (disjoint_left.mp hd.symm hu)
    rw [prod_union hd, hsmall, hg]
    split <;> simp
  have hM : (∏ p ∈ Sift.small w ∪ U, M p) = Sift.den w * ∏ p ∈ U, m p := by
    rw [prod_union hd, Sift.den]
    exact congrArg₂ (· * ·) (prod_congr rfl fun p hs => if_pos hs)
      (prod_congr rfl fun p hu => if_neg (disjoint_left.mp hd.symm hu))
  have hmd : md (Sift.small w ∪ U) = primorial w * md U := prod_union hd
  rw [he]
  refine (crt_bound hF g M hlocal X).trans_eq ?_
  rw [hM, hmd, Nat.cast_mul, mul_assoc]

private lemma worth_pair (hp : ∀ p ∈ P, p.Prime ∧ w < p)
    (hx : ∀ p ∈ P, Marks p k W (x p)) (z t : ℕ) (r s : Levels k l)
    {a b : Pick k} (ha : a ∈ cut P k R) (hb : b ∈ cut P k R) :
    worth w X (fun n => ∏ p ∈ P, (place x z r p (a p) n t * place x z s p (b p) n t)) ≤
      X * Sift.den w * (∏ p ∈ P, rho x z r s p (a p) (b p)) +
        (primorial w:ℝ) * (R:ℝ)^2 := by
  let f (p n : ℕ) := place x z r p (a p) n t * place x z s p (b p) n t
  let m (p : ℕ) := rho x z r s p (a p) (b p)
  have off (p) (h : p ∈ P) (hn : p ∉ both P a b) : a p = none ∧ b p = none := by
    by_contra he
    exact hn (mem_both.mpr ⟨h, he⟩)
  have hf (n) : (∏ p ∈ P, f p n) = ∏ p ∈ both P a b, f p n := by
    refine (prod_subset (sub_both P a b) fun p h hn => ?_).symm
    obtain ⟨h₁, h₂⟩ := off p h hn
    simp [f, h₁, h₂, place, atMark]
  have hm : (∏ p ∈ both P a b, m p) = ∏ p ∈ P, m p := by
    refine prod_subset (sub_both P a b) fun p h hn => ?_
    obtain ⟨h₁, h₂⟩ := off p h hn
    simp only [m, h₁, h₂]
    exact (rho_bounds (hp p h).1 (hx p h) z r s).2.1
  have hl (p) (h : p ∈ both P a b) : LocalBound p (f p) (m p) := by
    obtain ⟨hp', hab⟩ := mem_both.mp h
    exact place_local (hp p hp').1 (hx p hp') z t r s _ _ hab
  have hu := worth_prod (X := X) (fun p h => hp p (sub_both P a b h)) f m hl
  rw [hm] at hu
  change worth w X (fun n => ∏ p ∈ P, f p n) ≤ _
  simp_rw [hf]
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  exact_mod_cast md_both (fun p h => (hp p h).1) ha hb

/-- All local moments are nonnegative, so the unrestricted box gives an upper bound. -/
private lemma rho_sum (hp : Primes P) (hx : ∀ p ∈ P, Marks p k W (x p))
    (z R : ℕ) (r s : Levels k l) :
    (∑ a ∈ cut P k R, ∑ b ∈ cut P k R, ∏ p ∈ P, rho x z r s p (a p) (b p)) ≤
      ∏ p ∈ P, (1 + active z r s p * (1 + 4*k/(p:ℝ)) / p) := by
  have hsub : cut P k R ⊆ box P k := filter_subset _ _
  have hn (p) (h : p ∈ P) := (rho_bounds (hp p h) (hx p h) z r s).1
  have hnn (a b : Pick k) : 0 ≤ ∏ p ∈ P, rho x z r s p (a p) (b p) :=
    prod_nonneg fun p h => hn p h _ _
  calc
    _ ≤ ∑ a ∈ box P k, ∑ b ∈ box P k, ∏ p ∈ P, rho x z r s p (a p) (b p) := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
      · exact fun a _ _ => sum_nonneg fun b _ => hnn a b
      · exact sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hnn a b
    _ ≤ _ := by
      rw [box_pair P (rho x z r s)]
      exact prod_le_prod (fun p h => sum_nonneg fun i _ => sum_nonneg fun j _ => hn p h i j)
        (fun p h => (rho_bounds (hp p h) (hx p h) z r s).2.2)

theorem denom {k l w X R : ℕ} {P : Finset ℕ} {x : Chart k}
    (hp : ∀ p ∈ P, p.Prime ∧ w < p ∧ k < p) (hx : ∀ p ∈ P, Marks p k W (x p))
    (hr : 2 ≤ R) (z t : ℕ) (r s : Levels k l) :
    worth w X (fun n => scale x P z R r n t * scale x P z R s n t) ≤
      X * Sift.den w * (∏ p ∈ P, (1 + active z r s p * (1 + 4*k/(p:ℝ)) / p)) +
        (primorial w:ℝ) * (R:ℝ)^10 := by
  let c := X * Sift.den w
  let e := (primorial w:ℝ) * (R:ℝ)^2
  let M (a b : Pick k) := ∏ p ∈ P, rho x z r s p (a p) (b p)
  calc
    _ = ∑ a ∈ cut P k R, ∑ b ∈ cut P k R, worth w X (fun n =>
        ∏ p ∈ P, (place x z r p (a p) n t * place x z s p (b p) n t)) := by
      simp only [worth, scale, sum_mul_sum, ← prod_mul_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ ≤ ∑ a ∈ cut P k R, ∑ b ∈ cut P k R, (c * M a b + e) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      exact worth_pair (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩) hx z t r s ha hb
    _ = c * (∑ a ∈ cut P k R, ∑ b ∈ cut P k R, M a b) +
        (cut P k R).card * ((cut P k R).card * e) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine add_le_add (mul_le_mul_of_nonneg_left
        (rho_sum (fun p h => (hp p h).1) hx z R r s)
        (mul_nonneg (Nat.cast_nonneg X) (Sift.den_pos w).le)) ?_
      have hc : ((cut P k R).card:ℝ) ≤ (R:ℝ)^4 := by
        have h2 : (cut P k R).card ≤ R^2 := cut_card fun p h => ⟨(hp p h).1, (hp p h).2.2⟩
        exact_mod_cast h2.trans (pow_le_pow_right₀ (by omega : 1 ≤ R) (by decide : 2 ≤ 4))
      calc
        _ ≤ (R:ℝ)^4 * ((R:ℝ)^4 * e) := by unfold e; gcongr
        _ = _ := by unfold e; ring

end Erdos5.Av
