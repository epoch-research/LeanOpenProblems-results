import Submission.AvParts

/-! # Pointwise decomposition of a pair of shifted weights -/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {k l : ℕ} {W : ℕ → ℕ} {R m p t : ℕ} {P : Finset ℕ} {x : Chart k}

private lemma ratio_back {h : ℕ} (hp : p.Prime) (ht : ¬p ∣ t) (hle : h*t ≤ m) :
    ratio p t (m-h*t) ≡ back p h (ratio p t m) [MOD p] := by
  have hb : back p h (ratio p t m) + h ≡ ratio p t m [MOD p] := by
    rw [back, Nat.add_assoc, Nat.add_modEq_left_iff,
      ← ((Nat.mod_modEq h p).add_left (p - h % p)).dvd_iff (dvd_refl p),
      Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le]
  apply Nat.ModEq.add_right_cancel' h
  refine Nat.ModEq.trans ?_ hb.symm
  apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr ht)
  rw [Nat.mul_add, Nat.mul_comm t h]
  refine ((ratio_spec hp ht _).add_right _).trans ?_
  rw [Nat.sub_add_cancel hle]
  exact (ratio_spec hp ht m).symm

private lemma place_pair (hp : p.Prime) (hx : Marks p k W (x p)) (hm : ¬p ∣ m)
    (ht : ¬p ∣ t) (z : ℕ) (r s : Levels k l) (j : Fin k) (hj : W j.val*t ≤ m)
    (a b : Label k) :
    place x z r p a (m-W j.val*t) t * place x z s p b (m-W j.val*t) t =
      difM x z W r s j p a b (ratio p t m) + condM x z W r s j p a b := by
  have hn : ¬p ∣ ratio p t m := fun h =>
    hm (((ratio_spec hp ht m).dvd_iff (dvd_refl p)).mp (Nat.dvd_mul_left_of_dvd h t))
  have he (v : Levels k l) (c : Label k) :
      atMark x z v p c (ratio p t (m-W j.val*t)) =
        atMark x z v p c (back p (W j.val) (ratio p t m)) := by
    cases c with
    | none => rfl
    | some i => simp only [atMark, hx.per i _ _ (ratio_back hp ht hj)]
  simp only [place, if_neg ht, difM, Y, if_neg hn, sub_add_cancel, he]

private lemma off_both {a b : Pick k} (h : p ∈ P) (hn : p ∉ both P a b) :
    a p = none ∧ b p = none := by
  by_contra he
  exact hn (mem_both.mpr ⟨h, he⟩)

private lemma pair_prod (hp : Primes P) (hx : ∀ p ∈ P, Marks p k W (x p))
    (hm : ∀ p ∈ P, ¬p ∣ m) (z : ℕ) (r s : Levels k l) (j : Fin k) (hj : W j.val*t ≤ m)
    (a b : Pick k) :
    (∏ p ∈ P, (place x z r p (a p) (m-W j.val*t) t * place x z s p (b p) (m-W j.val*t) t)) =
      if (md (both P a b)).Coprime t then
        ∏ p ∈ both P a b, (difM x z W r s j p (a p) (b p) (ratio p t m) +
          condM x z W r s j p (a p) (b p)) else 0 := by
  split
  next hc =>
    refine Eq.trans (prod_subset (sub_both P a b) ?_).symm (prod_congr rfl ?_)
    · intro p h hn
      obtain ⟨ha,hb⟩ := off_both h hn
      simp [ha, hb, place, atMark]
    · intro p h
      have hP := sub_both P a b h
      have ht := (hp p hP).coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp hc p h)
      exact place_pair (hp p hP) (hx p hP) (hm p hP) ht z r s j hj _ _
  next hc =>
    rw [md, Nat.coprime_prod_left_iff] at hc
    push Not at hc
    obtain ⟨p,h,hn⟩ := hc
    obtain ⟨hP,hab⟩ := mem_both.mp h
    have hd := not_not.mp (mt (hp p hP).coprime_iff_not_dvd.mpr hn)
    refine prod_eq_zero hP ?_
    by_cases ha : a p = none
    · have hb : b p ≠ none := fun hb => hab ⟨ha,hb⟩
      simp [place, hd, hb]
    · simp [place, hd, ha]

/-- Choose the primes carrying a centered factor, then average the resulting test. -/
private lemma timed_expand (U : Finset ℕ) (M : ℕ → ℝ) (Z : ℕ → ℕ → ℝ) (T m : ℕ) :
    (∑ t ∈ Icc 1 T, if (md U).Coprime t then
      ∏ p ∈ U, (Z p (ratio p t m) + M p) else 0) / T =
      ∑ D ∈ U.powerset, (∏ p ∈ U \ D, M p) * timed U D T Z m := by
  simp only [timed, ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm (s := U.powerset)]
  refine congrArg (· / (T:ℝ)) (sum_congr rfl fun t _ => ?_)
  by_cases hc : (md U).Coprime t
  · simp only [if_pos hc, prod_add]
    exact sum_congr rfl fun D _ => mul_comm _ _
  · simp [hc]

/-- The empty subset gives the kernel. On all other subsets the drift is supported
on the moduli admitted by the two cutoffs. -/
private lemma kernel_drift (hp : Primes P) (M : ℕ → Label k → Label k → ℝ)
    (Z : ℕ → Label k → Label k → ℕ → ℝ) (hM : ∀ p ∈ P, M p none none = 1)
    {a b : Pick k} (ha : a ∈ cut P k R) (hb : b ∈ cut P k R) (T m : ℕ) :
    (∑ t ∈ Icc 1 T, if (md (both P a b)).Coprime t then
      ∏ p ∈ both P a b, (Z p (a p) (b p) (ratio p t m) + M p (a p) (b p)) else 0) / T =
      kernel M P T a b + ∑ D ∈ mods P (R^2), drift M Z P T a b D m := by
  let U := both P a b
  have hU : Primes U := fun p h => hp p (sub_both P a b h)
  have hmods : U.powerset.erase ∅ ⊆ mods P (R^2) := by
    intro D h
    obtain ⟨hne,hd⟩ := mem_erase.mp h
    have hs := mem_powerset.mp hd
    have hmd : md D ≤ md U := Nat.le_of_dvd hU.pos (prod_dvd_prod_of_subset D U id hs)
    exact mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (sub_both P a b)),
      nonempty_iff_ne_empty.mpr hne, hmd.trans (md_both hp ha hb)⟩
  have he : (∏ p ∈ U, M p (a p) (b p)) = ∏ p ∈ P, M p (a p) (b p) := by
    refine prod_subset (sub_both P a b) fun p h hn => ?_
    obtain ⟨h₁,h₂⟩ := off_both h hn
    rw [h₁, h₂, hM p h]
  rw [timed_expand U (fun p => M p (a p) (b p)) (fun p => Z p (a p) (b p)) T m,
    ← add_sum_erase _ _ (empty_mem_powerset U)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sdiff_empty, he, timed, kernel, mul_comm]
    simp only [prod_empty, sum_boole, U]
  · refine Eq.trans (sum_congr rfl ?_) (sum_subset hmods ?_)
    · intro D hD
      exact (if_pos (mem_powerset.mp (mem_erase.mp hD).2)).symm
    · intro D hD hn
      exact if_neg fun hs =>
        hn (mem_erase.mpr ⟨(mem_filter.mp hD).2.1.ne_empty, mem_powerset.mpr hs⟩)

theorem point {k l z : ℕ} {W : ℕ → ℕ} {R T m : ℕ} {P : Finset ℕ} {x : Chart k}
    (hp : Primes P) (hx : ∀ p ∈ P, Marks p k W (x p)) (hm : ∀ p ∈ P, ¬p ∣ m)
    (r s : Levels k l) (j : Fin k) (hj : W j.val*T ≤ m) :
    (∑ t ∈ Icc 1 T, scale x P z R r (m-W j.val*t) t * scale x P z R s (m-W j.val*t) t) / T =
      mass x P z W R T r s j + ∑ D ∈ mods P (R^2), delta x P z W R T r s j D m := by
  let M := condM x z W r s j
  let Z := difM x z W r s j
  let F (a b : Pick k) (t : ℕ) := ∏ p ∈ P,
    (place x z r p (a p) (m-W j.val*t) t * place x z s p (b p) (m-W j.val*t) t)
  calc
    _ = ∑ a ∈ cut P k R, ∑ b ∈ cut P k R, (∑ t ∈ Icc 1 T, F a b t) / T := by
      simp only [scale, sum_mul_sum, ← prod_mul_distrib, sum_div, F]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ cut P k R, ∑ b ∈ cut P k R,
        (kernel M P T a b + ∑ D ∈ mods P (R^2), drift M Z P T a b D m) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      refine Eq.trans ?_ (kernel_drift hp M Z (fun p h => (cond_bounds (hp p h) (hx p h) z r s j).1)
        ha hb T m)
      refine congrArg (· / (T:ℝ)) (sum_congr rfl fun t ht => ?_)
      exact pair_prod hp hx hm z r s j ((Nat.mul_le_mul_left _ (mem_Icc.mp ht).2).trans hj) a b
    _ = _ := by
      simp only [sum_add_distrib, mass, delta, M, Z]
      refine congrArg (_ + ·) ?_
      rw [sum_comm (s := mods P (R^2))]
      exact sum_congr rfl fun a _ => sum_comm

end Erdos5.Av
