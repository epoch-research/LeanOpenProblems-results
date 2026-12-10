import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Divisor incidence for finite sets of frames

If the norm is injective on a positive triangular box of frames, the proportion of the
box with `q ∣ D a * U a * V a` is controlled by the number of divisors of `q`. There
are no primality assumptions on `q` or the norms. All counts and inequalities are in `ℕ`.
-/

namespace E773.FrameDivCount

/-- The norm of a frame with natural coordinates. -/
def D (a : ℕ × ℕ) : ℕ := a.1 ^ 2 + a.2 ^ 2

/-- The difference-of-squares coordinate of a frame. -/
def U (a : ℕ × ℕ) : ℕ := a.1 ^ 2 - a.2 ^ 2

/-- The double-product coordinate of a frame. -/
def V (a : ℕ × ℕ) : ℕ := 2 * a.1 * a.2

/-- Split a divisor through a product, allowing a bounded coefficient `c` outside the list.
If all the pieces assigned to list entries were at most `Y`, their product with the piece
assigned to `c` would be at most `c * Y ^ l.length`. -/
private theorem large_piece (l : List ℕ) {c q Y : ℕ} (hc : 0 < c)
    (hlarge : c * Y ^ l.length < q) (hdvd : q ∣ l.prod * c) :
    ∃ t, t ∣ q ∧ Y < t ∧ ∃ n ∈ l, t ∣ n := by
  induction l generalizing q with
  | nil =>
    simp only [List.length_nil, pow_zero, mul_one] at hlarge
    exact (hlarge.not_ge (Nat.le_of_dvd hc (by simpa using hdvd))).elim
  | cons a l ih =>
    rw [List.prod_cons, Nat.mul_assoc] at hdvd
    obtain ⟨r, s, hra, hs, rfl⟩ := Nat.dvd_mul.mp hdvd
    by_cases hr : Y < r
    · exact ⟨r, Nat.dvd_mul_right r s, hr, a, List.mem_cons_self, hra⟩
    · have htail : c * Y ^ l.length < s := by
        by_contra! hsmall
        apply hlarge.not_ge
        calc
          r * s ≤ Y * (c * Y ^ l.length) := Nat.mul_le_mul (Nat.le_of_not_gt hr) hsmall
          _ = c * Y ^ (a :: l).length := by rw [List.length_cons, pow_succ]; ac_rfl
      obtain ⟨t, hts, ht, n, hn, htn⟩ := ih htail hs
      exact ⟨t, hts.trans (Nat.dvd_mul_left s r), ht, n, List.mem_cons_of_mem _ hn, htn⟩

/-- A frame counted at `q > 2Y⁵` has a divisor of `q` exceeding `Y` in one of the five
factors. This holds even with repeated or non-coprime factors. -/
theorem exists_large_dvd {a : ℕ × ℕ} {q Y : ℕ} (hq : 2 * Y ^ 5 < q)
    (ha : q ∣ D a * U a * V a) :
    ∃ t ∈ q.divisors, Y < t ∧
      (t ∣ D a ∨ t ∣ a.1 ∨ t ∣ a.2 ∨ t ∣ a.1 - a.2 ∨ t ∣ a.1 + a.2) := by
  let l := [D a, a.1, a.2, a.1 - a.2, a.1 + a.2]
  have hdvd : q ∣ l.prod * 2 := by
    simpa [l, U, V, Nat.sq_sub_sq, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using ha
  obtain ⟨t, htq, ht, n, hn, htn⟩ := large_piece l (by decide : 0 < 2) hq hdvd
  refine ⟨t, Nat.mem_divisors.mpr ⟨htq, (Nat.zero_le _ |>.trans_lt hq).ne'⟩, ht, ?_⟩
  simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Count a divisibility condition on one coordinate of an injective encoding `(f, g)`.
There are exactly `L / t` positive multiples in `(0,L]` and at most `W` choices for `g`. -/
private theorem mul_card_filter_dvd_le {α : Type*} (S : Finset α) (f g : α → ℕ)
    (L W t : ℕ) (hf : ∀ a ∈ S, 0 < f a ∧ f a ≤ L) (hg : ∀ a ∈ S, 0 < g a ∧ g a ≤ W)
    (hinj : Set.InjOn (fun a => (f a, g a)) (S : Set α)) :
    t * (S.filter (fun a => t ∣ f a)).card ≤ L * W := by
  let I := (Finset.Ioc 0 L).filter fun n => t ∣ n
  have h : (S.filter (fun a => t ∣ f a)).card ≤ (I ×ˢ Finset.Ioc 0 W).card := by
    apply Finset.card_le_card_of_injOn (fun a => (f a, g a))
    · intro a ha
      obtain ⟨ha, ht⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (hf a ha), ht⟩, Finset.mem_Ioc.mpr (hg a ha)⟩
    · exact hinj.mono fun _ ha => (Finset.mem_filter.mp ha).1
  simp only [Finset.card_product, I, Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at h
  calc
    t * _ ≤ t * (L / t * W) := Nat.mul_le_mul_left _ h
    _ = (t * (L / t)) * W := (Nat.mul_assoc ..).symm
    _ ≤ L * W := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

private theorem mul_card_filter_or_le {α : Type*} (S : Finset α) (t : ℕ)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] {b c : ℕ}
    (hP : t * (S.filter P).card ≤ b) (hQ : t * (S.filter Q).card ≤ c) :
    t * (S.filter (fun a => P a ∨ Q a)).card ≤ b + c := by
  classical
  rw [Finset.filter_or]
  exact (Nat.mul_le_mul_left t (Finset.card_union_le _ _)).trans (by
    rw [Nat.mul_add]; exact Nat.add_le_add hP hQ)

/-- The cost for a single divisor is `2+1+1+1+2 = 7` copies of the box area.
For the norm we use injectivity; for a linear factor we remember one frame coordinate. -/
private theorem count_one (S : Finset (ℕ × ℕ)) (M t : ℕ)
    (hbox : ∀ a ∈ S, 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ M)
    (hinj : Set.InjOn D (S : Set (ℕ × ℕ))) :
    t * (S.filter (fun a => t ∣ D a ∨ t ∣ a.1 ∨ t ∣ a.2 ∨
      t ∣ a.1 - a.2 ∨ t ∣ a.1 + a.2)).card ≤ 7 * M ^ 2 := by
  have hd (a) (ha : a ∈ S) : 0 < a.1 ∧ a.1 ≤ M := by obtain ⟨_, _, _⟩ := hbox a ha; omega
  have he (a) (ha : a ∈ S) : 0 < a.2 ∧ a.2 ≤ M := by obtain ⟨_, _, _⟩ := hbox a ha; omega
  have hD (a) (ha : a ∈ S) : 0 < D a ∧ D a ≤ 2 * M ^ 2 := by
    have hd0 := (hd a ha).1
    unfold D
    refine ⟨Nat.add_pos_left (Nat.pow_pos hd0) _, ?_⟩
    rw [two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left (hd a ha).2 _) (Nat.pow_le_pow_left (he a ha).2 _)
  have hnorm := mul_card_filter_dvd_le S D (fun _ => 1) (2 * M ^ 2) 1 t hD
    (fun _ _ => ⟨by decide, le_rfl⟩) (fun _ ha _ hb h => hinj ha hb (Prod.mk.inj h).1)
  have hfst := mul_card_filter_dvd_le S Prod.fst Prod.snd M M t hd he (fun _ _ _ _ h => h)
  have hsnd := mul_card_filter_dvd_le S Prod.snd Prod.fst M M t he hd
    (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hsub := mul_card_filter_dvd_le S (fun a => a.1 - a.2) Prod.snd M M t (by
    intro a ha; obtain ⟨_, _, _⟩ := hbox a ha; omega) he (by
    intro a ha b hb h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have ha' := (hbox a ha).2.1
    have hb' := (hbox b hb).2.1
    exact Prod.ext (by omega) h₂)
  have hadd := mul_card_filter_dvd_le S (fun a => a.1 + a.2) Prod.snd (2*M) M t (by
    intro a ha; obtain ⟨_, _, _⟩ := hbox a ha; omega) he (by
    intro a _ b _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (by omega) h₂)
  exact (mul_card_filter_or_le S t hnorm (mul_card_filter_or_le S t hfst
    (mul_card_filter_or_le S t hsnd (mul_card_filter_or_le S t hsub hadd)))).trans_eq (by ring)

/-- **Divisor incidence bound.** Each bad frame has one of the five large-divisor witnesses;
sum their costs over divisors of `q`. The norm range `D a ≤ 2*M²` follows from `hbox`.
There is no lower bound on `Y` or upper bound on `q`. -/
theorem card_filter_dvd_le (S : Finset (ℕ × ℕ)) (M Y q : ℕ)
    (hbox : ∀ a ∈ S, 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ M)
    (hinj : Set.InjOn D (S : Set (ℕ × ℕ))) (hq : 2 * Y ^ 5 < q) :
    Y * (S.filter (fun a => q ∣ D a * U a * V a)).card ≤ 7 * M ^ 2 * q.divisors.card := by
  let T := q.divisors.filter fun t => Y < t
  let A (t : ℕ) := S.filter fun a =>
    t ∣ D a ∨ t ∣ a.1 ∨ t ∣ a.2 ∨ t ∣ a.1 - a.2 ∨ t ∣ a.1 + a.2
  have hcover : S.filter (fun a => q ∣ D a * U a * V a) ⊆ T.biUnion A := by
    intro a ha
    obtain ⟨ha, h⟩ := Finset.mem_filter.mp ha
    obtain ⟨t, htq, ht, hf⟩ := exists_large_dvd hq h
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨htq, ht⟩, Finset.mem_filter.mpr ⟨ha, hf⟩⟩
  calc
    Y * _ ≤ Y * ∑ t ∈ T, (A t).card := Nat.mul_le_mul_left _
      ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ t ∈ T, Y * (A t).card := Finset.mul_sum ..
    _ ≤ ∑ _t ∈ T, 7 * M ^ 2 := Finset.sum_le_sum fun t ht =>
      (Nat.mul_le_mul_right _ (Finset.mem_filter.mp ht).2.le).trans (count_one S M t hbox hinj)
    _ = 7 * M ^ 2 * T.card := by simp [mul_comm]
    _ ≤ 7 * M ^ 2 * q.divisors.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)

end E773.FrameDivCount
