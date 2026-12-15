import Submission.AvShape

/-! # Local first and second moments of the marked weights -/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {p k l : ℕ} {W : ℕ → ℕ} {x : Chart k}

private lemma inc_nn (z : ℕ) (r : Levels k l) (i : Fin k) (p : ℕ) : 0 ≤ inc z r i p := by
  unfold inc; split <;> norm_num

private lemma inc_le (z : ℕ) (r : Levels k l) (i : Fin k) (p : ℕ) : inc z r i p ≤ 1 := by
  unfold inc; split <;> norm_num

/-- Off the two axes, disjointness leaves only the diagonal. -/
private lemma pair_sum (f : Label k → Label k → ℝ)
    (h : ∀ i d : Fin k, i ≠ d → f (some i) (some d) = 0) :
    (∑ a, ∑ b, f a b) = f none none + (∑ i, f (some i) none) +
      (∑ i, f none (some i)) + ∑ i, f (some i) (some i) := by
  have hd (i : Fin k) : (∑ d, f (some i) (some d)) = f (some i) (some i) :=
    sum_eq_single_of_mem i (mem_univ _) fun d _ hdi => h i d hdi.symm
  simp_rw [Fintype.sum_option, hd, sum_add_distrib]
  ring

private lemma mark_cross (hx : Marks p k W (x p)) (z : ℕ) (r s : Levels k l)
    (i d : Fin k) (hid : i ≠ d) (n : ℕ) :
    atMark x z r p (some i) n * atMark x z s p (some d) n = 0 := by
  rw [atMark, atMark, mul_mul_mul_comm, hx.cross i d hid, mul_zero]

private lemma mark_diag (x : Chart k) (z : ℕ) (r s : Levels k l) (i : Fin k) (p : ℕ) :
    (∑ n ∈ range p, atMark x z r p (some i) n * atMark x z s p (some i) n) =
      inc z r i p * inc z s i p * ∑ n ∈ range p, (x p i n)^2 := by
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [atMark, atMark, mul_mul_mul_comm, sq]

theorem rho_bounds (hp : p.Prime) (hx : Marks p k W (x p)) (z : ℕ) (r s : Levels k l) :
  (∀ a b, 0 ≤ rho x z r s p a b) ∧ rho x z r s p none none = 1 ∧
  (∑ a, ∑ b, rho x z r s p a b) ≤ 1 + active z r s p * (1 + 4*k/(p:ℝ)) / p := by
  have h0 : rho x z r s p none none = 1 := by simp [rho, atMark, hp.ne_zero]
  have hr (i : Fin k) : rho x z r s p (some i) none = 0 := by
    simp [rho, atMark, ← mul_sum, hx.mean]
  have hs (i : Fin k) : rho x z r s p none (some i) = 0 := by
    simp [rho, atMark, ← mul_sum, hx.mean]
  have hc (i d : Fin k) (hid : i ≠ d) : rho x z r s p (some i) (some d) = 0 := by
    simp [rho, mark_cross hx z r s i d hid]
  refine ⟨?_, h0, ?_⟩
  · rintro (_ | i) (_ | d)
    · rw [h0]; norm_num
    · rw [hs]
    · rw [hr]
    · by_cases hid : i = d
      · subst d
        rw [rho, mark_diag]
        exact div_nonneg (mul_nonneg (mul_nonneg (inc_nn ..) (inc_nn ..))
          (sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      · rw [hc i d hid]
  · rw [pair_sum _ hc, active, sum_mul, sum_div]
    simp only [h0, hr, hs, sum_const_zero, add_zero]
    refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
    rw [rho, mark_diag]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hx.square i).2
      (mul_nonneg (inc_nn ..) (inc_nn ..))) (Nat.cast_nonneg _)

private lemma mark_per (hx : Marks p k W (x p)) (z : ℕ) (r : Levels k l) (a : Label k)
    (u v : ℕ) (h : u ≡ v [MOD p]) : atMark x z r p a u = atMark x z r p a v := by
  cases a with
  | none => rfl
  | some i => simp only [atMark, hx.per i u v h]

private lemma sum_back (hp : p.Prime) (t : ℕ) (g : ℕ → ℝ)
    (hg : ∀ u v : ℕ, u ≡ v [MOD p] → g u = g v) :
    ∑ u ∈ range p, g (back p t u) = ∑ u ∈ range p, g u := by
  simpa only [back, one_mul, Nat.add_comm] using
    Sift.affine_sum hp.pos (Nat.coprime_one_right p) (p - t % p) g hg

private lemma sum_except_zero (hp : p.Prime) (g : ℕ → ℝ) :
    (∑ u ∈ range p, if p ∣ u then 0 else g u) = (∑ u ∈ range p, g u) - g 0 := by
  have hm : 0 ∈ range p := mem_range.mpr hp.pos
  rw [← sum_erase_eq_sub hm, ← add_sum_erase _ _ hm, if_pos (dvd_zero p), zero_add]
  refine sum_congr rfl fun u hu => if_neg ?_
  exact fun h => (mem_erase.mp hu).1 (Nat.eq_zero_of_dvd_of_lt h (mem_range.mp (mem_erase.mp hu).2))

/-- Shifting permutes all residues; the omitted term lands at the target of `j`. -/
private lemma cond_eval (hp : p.Prime) (hx : Marks p k W (x p)) (z : ℕ) (r s : Levels k l)
    (j : Fin k) (a b : Label k) :
    condM x z W r s j p a b =
      ((∑ n ∈ range p, atMark x z r p a n * atMark x z s p b n) -
        atMark x z r p a (p - W j.val % p) * atMark x z s p b (p - W j.val % p)) / ((p:ℝ)-1) := by
  simp only [condM, Y]
  rw [sum_except_zero hp, sum_back hp (W j.val) (fun n => atMark x z r p a n * atMark x z s p b n)
    (fun u v h => congrArg₂ (· * ·) (mark_per hx z r a u v h) (mark_per hx z s b u v h)),
    back, zero_add]

private lemma low_sum (z : ℕ) (r s : Levels k l) (j : Fin k) (p : ℕ) :
    (∑ a, ∑ b, lowM z r s j p a b) = 1 + gain z r s j p / p := by
  have hc (i d : Fin k) (hid : i ≠ d) : lowM z r s j p (some i) (some d) = 0 := by
    simp [lowM, hid]
  have hd : (∑ i, lowM z r s j p (some i) (some i)) =
      (∑ i ∈ univ.erase j, inc z r i p * inc z s i p) / p := by
    rw [← add_sum_erase _ _ (mem_univ j), show lowM z r s j p (some j) (some j) = 0 by simp [lowM],
      zero_add, sum_div]
    exact sum_congr rfl fun i hi => by simp [lowM, (mem_erase.mp hi).1]
  rw [pair_sum _ hc, hd]
  simp only [lowM, Fintype.sum_ite_eq', gain, add_div]
  ring

private lemma cond_arith (hp : p.Prime) (k : ℕ) :
    1 + 1 / ((p:ℝ)-1) + 1 / ((p:ℝ)-1) + (k * (1 + 4*k/(p:ℝ)) - 1) / ((p:ℝ)-1) ≤
      1 + ((k:ℝ)+1)/p + 20*(k+1:ℝ)^2/(p:ℝ)^2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hp2) hk,
    mul_nonneg (sub_nonneg.mpr hp2) (sq_nonneg (k:ℝ))]

theorem cond_bounds (hp : p.Prime) (hx : Marks p k W (x p)) (z : ℕ) (r s : Levels k l) (j : Fin k) :
  condM x z W r s j p none none = 1 ∧
  (∀ a b, 0 ≤ lowM z r s j p a b ∧ lowM z r s j p a b ≤ condM x z W r s j p a b) ∧
  (∑ a, ∑ b, lowM z r s j p a b) = 1 + gain z r s j p / p ∧
  (∑ a, ∑ b, condM x z W r s j p a b) ≤ 1 + ((k:ℝ)+1)/p + 20*(k+1:ℝ)^2/(p:ℝ)^2 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have ht : p ∣ (p - W j.val % p) + W j.val := by
    rw [← ((Nat.mod_modEq (W j.val) p).add_left (p - W j.val % p)).dvd_iff (dvd_refl p),
      Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le]
  have h0 : condM x z W r s j p none none = 1 := by
    rw [cond_eval hp hx]
    simp [atMark, hp1.ne']
  have hr (i : Fin k) : condM x z W r s j p (some i) none =
      if i = j then inc z r j p / ((p:ℝ)-1) else 0 := by
    rw [cond_eval hp hx]
    simp only [atMark, mul_one, ← mul_sum, hx.mean, hx.target i j _ ht]
    by_cases hij : i = j <;> simp [hij]
  have hs (i : Fin k) : condM x z W r s j p none (some i) =
      if i = j then inc z s j p / ((p:ℝ)-1) else 0 := by
    rw [cond_eval hp hx]
    simp only [atMark, one_mul, ← mul_sum, hx.mean, hx.target i j _ ht]
    by_cases hij : i = j <;> simp [hij]
  have hc (i d : Fin k) (hid : i ≠ d) : condM x z W r s j p (some i) (some d) = 0 := by
    simp [cond_eval hp hx, mark_cross hx z r s i d hid]
  have hd (i : Fin k) : condM x z W r s j p (some i) (some i) =
      inc z r i p * inc z s i p * ((∑ n ∈ range p, (x p i n)^2) - if i = j then 1 else 0) /
        ((p:ℝ)-1) := by
    rw [cond_eval hp hx, mark_diag]
    simp only [atMark, hx.target i j _ ht]
    split <;> ring
  have hq (i : Fin k) : 0 ≤ (∑ n ∈ range p, (x p i n)^2) - if i = j then 1 else 0 := by
    refine sub_nonneg.mpr (le_trans ?_ (hx.square i).1)
    have : 0 ≤ 1/(p:ℝ) := by positivity
    split <;> linarith
  refine ⟨h0, ?_, low_sum z r s j p, ?_⟩
  · have single (t : Levels k l) (i : Fin k) :
        0 ≤ (if i = j then inc z t j p / p else 0) ∧
        (if i = j then inc z t j p / p else 0) ≤
          (if i = j then inc z t j p / ((p:ℝ)-1) else 0) := by
      split
      · exact ⟨div_nonneg (inc_nn ..) hp0.le,
          div_le_div_of_nonneg_left (inc_nn ..) hp1 (sub_le_self _ zero_le_one)⟩
      · exact ⟨le_rfl, le_rfl⟩
    rintro (_ | i) (_ | d)
    · rw [lowM, h0]; exact ⟨zero_le_one, le_rfl⟩
    · rw [lowM, hs]; exact single s d
    · rw [lowM, hr]; exact single r i
    · by_cases hid : i = d
      · subst d
        rw [hd, lowM]
        have hi := mul_nonneg (inc_nn z r i p) (inc_nn z s i p)
        by_cases hij : i = j
        · rw [if_neg (show ¬(i = i ∧ i ≠ j) from fun h => h.2 hij)]
          exact ⟨le_rfl, div_nonneg (mul_nonneg hi (hq i)) hp1.le⟩
        · rw [if_pos (show i = i ∧ i ≠ j from ⟨rfl,hij⟩), if_neg hij, sub_zero]
          have h1 : 1 ≤ ∑ n ∈ range p, (x p i n)^2 :=
            (le_add_of_nonneg_right (by positivity)).trans (hx.square i).1
          exact ⟨div_nonneg hi hp0.le,
            (div_le_div_of_nonneg_left hi hp1 (sub_le_self _ zero_le_one)).trans
              (div_le_div_of_nonneg_right (le_mul_of_one_le_right hi h1) hp1.le)⟩
      · simp [hc i d hid, lowM, hid]
  · rw [pair_sum _ hc, h0]
    simp_rw [hr, hs, Fintype.sum_ite_eq']
    refine le_trans ?_ (cond_arith hp k)
    refine add_le_add (add_le_add (add_le_add le_rfl
      (div_le_div_of_nonneg_right (inc_le ..) hp1.le))
      (div_le_div_of_nonneg_right (inc_le ..) hp1.le)) ?_
    calc
      _ ≤ ∑ i : Fin k, (1 + 4*k/(p:ℝ) - if i = j then 1 else 0) / ((p:ℝ)-1) := by
        refine sum_le_sum fun i _ => ?_
        rw [hd]
        refine div_le_div_of_nonneg_right ?_ hp1.le
        have hi : inc z r i p * inc z s i p ≤ 1 :=
          mul_le_one₀ (inc_le ..) (inc_nn ..) (inc_le ..)
        exact (mul_le_of_le_one_left (hq i) hi).trans (sub_le_sub (hx.square i).2 le_rfl)
      _ = _ := by rw [← sum_div, sum_sub_distrib]; simp [nsmul_eq_mul, mul_add]

private lemma Y_mass (hp : p.Prime) (hx : Marks p k W (x p)) (z : ℕ) (r s : Levels k l)
    (j : Fin k) (a b : Label k) (hab : ¬(a = none ∧ b = none)) :
    ∑ u ∈ range p, |Y x z W r s j p a b u| ≤ 2 := by
  have hs (t : Levels k l) (i : Fin k) (n : ℕ) :
      |atMark x z t p (some i) n| ≤ |x p i n| := by
    rw [atMark, abs_mul, abs_of_nonneg (inc_nn ..)]
    exact mul_le_of_le_one_left (abs_nonneg _) (inc_le ..)
  have bound (c : Label k) (n : ℕ) : |atMark x z s p c n| ≤ 1 := by
    cases c with
    | none => simp [atMark]
    | some i => exact (hs s i n).trans (hx.bound i n)
  have mass (t : Levels k l) (i : Fin k) : ∑ n ∈ range p, |atMark x z t p (some i) n| ≤ 2 :=
    (sum_le_sum fun n _ => hs t i n).trans (hx.mass i)
  let g (n) := atMark x z r p a n * atMark x z s p b n
  calc
    _ ≤ ∑ u ∈ range p, |g (back p (W j.val) u)| := by
      refine sum_le_sum fun u _ => ?_
      unfold Y
      split
      · rw [abs_zero]; exact abs_nonneg _
      · exact le_rfl
    _ = ∑ u ∈ range p, |g u| := sum_back hp (W j.val) (fun n => |g n|) (by
      intro u v h
      simp only [g, mark_per hx z r a u v h, mark_per hx z s b u v h])
    _ ≤ 2 := by
      dsimp only [g]
      cases a with
      | none =>
        cases b with
        | none => exact (hab ⟨rfl, rfl⟩).elim
        | some i => simpa only [atMark, one_mul] using mass s i
      | some i =>
        refine le_trans (sum_le_sum fun n _ => ?_) (mass r i)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (bound b n)

/-- Centering on the nonzero classes costs at most twice the original mass. -/
private lemma centered (hp : p.Prime) (g : ℕ → ℝ) (hz : g 0 = 0)
    (hm : ∑ u ∈ range p, |g u| ≤ 2) :
    let c := (∑ u ∈ range p, g u) / ((p:ℝ)-1)
    (∑ u ∈ range p, if p ∣ u then 0 else g u - c) = 0 ∧
    (∑ u ∈ range p, |if p ∣ u then 0 else g u - c|) ≤ 4 := by
  intro c
  have hp1 : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hc : (∑ u ∈ range p, g u) = ((p:ℝ)-1) * c := (mul_div_cancel₀ _ hp1.ne').symm
  constructor
  · rw [sum_except_zero hp, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hz, hc]
    ring
  · simp only [abs_ite, abs_zero]
    rw [sum_except_zero hp, hz, zero_sub, abs_neg]
    have ht := sum_le_sum (s := range p) (fun u _ => abs_sub (g u) c)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at ht
    have hb := abs_sum_le_sum_abs g (range p)
    rw [hc, abs_mul, abs_of_pos hp1, sub_mul, one_mul] at hb
    linarith only [hb, ht, hm]

theorem dif_bounds (hp : p.Prime) (hx : Marks p k W (x p)) (z : ℕ) (r s : Levels k l) (j : Fin k)
    (a b : Label k) (hab : ¬(a = none ∧ b = none)) :
    let f := difM x z W r s j p a b
    (∀ u v : ℕ, u ≡ v [MOD p] → f u = f v) ∧
    (∀ u, p ∣ u → f u = 0) ∧ (∑ u ∈ range p, f u = 0) ∧
    (∑ u ∈ range p, |f u| ≤ 4) := by
  dsimp only
  refine ⟨?_, ?_, centered hp (Y x z W r s j p a b) (by simp [Y])
    (Y_mass hp hx z r s j a b hab)⟩
  · intro u v h
    have hb : back p (W j.val) u ≡ back p (W j.val) v [MOD p] := h.add_right _
    simp only [difM, Y, h.dvd_iff (dvd_refl p), mark_per hx z r a _ _ hb, mark_per hx z s b _ _ hb]
  · intro u hu
    simp [difM, hu]

end Erdos5.Av
