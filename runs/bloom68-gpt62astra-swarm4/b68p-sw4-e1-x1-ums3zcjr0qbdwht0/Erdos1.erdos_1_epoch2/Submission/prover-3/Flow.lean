import Submission.Interface

/-! # Signed integral flow on an `E1.Graph` -/

namespace E1
open Finset

variable {H n : ℕ}

/-- Total flow sent by one family of edges to a given destination. -/
private def routed (dst : ℕ → ℕ) (x : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin n, if dst i = j then x i else 0

private def rejected (G : Graph H) (p a : Fin G.n → ℤ) : ℤ :=
  routed (· + 1) p G.n + routed G.alt a G.n

private def Balanced (G : Graph H) (t : ℤ) (p a : Fin G.n → ℤ) : Prop :=
  ∀ j : Fin G.n, p j + a j = (if j.val = 0 then t else 0) +
    routed (· + 1) p j + routed G.alt a j

private theorem routed_neg (dst : ℕ → ℕ) (x : Fin n → ℤ) (j : ℕ) :
    routed dst (-x) j = -routed dst x j := by
  simp [routed, ← sum_neg_distrib, apply_ite Neg.neg]

private theorem balanced_neg {G : Graph H} {t : ℤ} {p a : Fin G.n → ℤ}
    (hb : Balanced G t p a) : Balanced G (-t) (-p) (-a) := by
  intro j
  have h := congrArg Neg.neg (hb j)
  simpa only [Pi.neg_apply, routed_neg, neg_add_rev, apply_ite Neg.neg, neg_zero,
    add_comm, add_left_comm, add_assoc] using h

private theorem routed_nonneg (dst : ℕ → ℕ) (x : Fin n → ℤ) (j : ℕ)
    (hx : ∀ i : Fin n, dst i = j → 0 ≤ x i) : 0 ≤ routed dst x j := by
  apply sum_nonneg
  intro i _
  split_ifs with hi
  · exact hx i hi
  · rfl

/-- Nonnegativity propagates in topological order: integer outputs differing by at
most one cannot have a negative entry if their sum is nonnegative. -/
private theorem balanced_nonneg {G : Graph H} {t : ℤ} {p a : Fin G.n → ℤ}
    (hb : Balanced G t p a) (ht : 0 ≤ t) (hpa : ∀ i, |p i - a i| ≤ 1) :
    ∀ i, 0 ≤ p i ∧ 0 ≤ a i := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hp := routed_nonneg (· + 1) p j fun i hij => (ih i (by change i.val < j.val; omega)).1
    have ha := routed_nonneg G.alt a j fun i hij => (ih i (by
      change i.val < j.val
      have := (G.h_alt i i.isLt).1
      omega)).2
    have hs : 0 ≤ p j + a j := by
      rw [hb j]
      exact add_nonneg (add_nonneg (ite_nonneg ht le_rfl) hp) ha
    have := abs_le.mp (hpa j)
    omega

private theorem balanced_zero {G : Graph H} {p a : Fin G.n → ℤ}
    (hb : Balanced G 0 p a) (hpa : ∀ i, |p i - a i| ≤ 1) : ∀ i, p i = 0 ∧ a i = 0 := by
  have hneg : ∀ i, |(-p) i - (-a) i| ≤ 1 := fun i => by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (a i) (p i)] using hpa i
  have h₁ := balanced_nonneg hb le_rfl hpa
  have h₂ := balanced_nonneg (balanced_neg hb) (by decide) hneg
  intro i
  have := h₁ i
  have := h₂ i
  simp only [Pi.neg_apply] at *
  omega

private theorem fin_index_test (k : ℕ) (c : ℤ) (w : ℕ → ℤ) :
    (∑ j : Fin n, (if k = j.val then c else 0) * w j) =
      if k < n then c * w k else 0 := by
  by_cases hk : k < n
  · let u : Fin n := ⟨k, hk⟩
    rw [if_pos hk, sum_eq_single u]
    · simp [u]
    · intro j _ hju
      have hj : k ≠ j.val := fun h => hju (Fin.ext h.symm)
      simp [hj]
    · simp
  · rw [if_neg hk]
    apply sum_eq_zero
    intro j _
    have hj : k ≠ j.val := fun h => hk (h ▸ j.isLt)
    simp [hj]

private theorem routed_test (dst : ℕ → ℕ) (x : Fin n → ℤ) (w : ℕ → ℤ) :
    (∑ j : Fin n, routed dst x j * w j) =
      ∑ i : Fin n, if dst i < n then x i * w (dst i) else 0 := by
  simp only [routed, sum_mul]
  rw [sum_comm]
  simp_rw [fin_index_test]

private def accepted (G : Graph H) (a : Fin G.n → ℤ) (i : Fin G.n) : ℤ :=
  if G.alt i = G.n + 1 then a i else 0

private theorem zero_of_routed_zero {dst : ℕ → ℕ} {x : Fin n → ℤ} {k : ℕ}
    (hx : ∀ i, 0 ≤ x i) (hz : routed dst x k = 0) (i : Fin n) (hi : dst i = k) : x i = 0 := by
  have h : ∀ j : Fin n, j ∈ univ → (if dst j = k then x j else 0) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun j _ => ite_nonneg (hx j) le_rfl)).mp hz
  simpa only [if_pos hi] using h i (mem_univ i)

/-- Test the balance law against a vertex weight `w`.  The edge weights `r` and `s`
agree with `w` at internal destinations. With zero rejection, the only flows to
exclude from the internal incoming sum are those of accepted alternative edges. -/
private theorem balance_test {G : Graph H} {t : ℤ} {p a : Fin G.n → ℤ}
    (hb : Balanced G t p a)
    (hp : ∀ i : Fin G.n, i.val + 1 = G.n → p i = 0)
    (ha : ∀ i : Fin G.n, G.alt i = G.n → a i = 0)
    (w : ℕ → ℤ) (r s : Fin G.n → ℤ)
    (hr : ∀ i : Fin G.n, i.val + 1 < G.n → w (i.val + 1) = r i)
    (hs : ∀ i : Fin G.n, G.alt i < G.n → w (G.alt i) = s i) :
    ∑ i : Fin G.n, ((p i + a i) * w i - p i * r i - (a i - accepted G a i) * s i) =
      t * w 0 := by
  have root := fin_index_test (n := G.n) 0 t w
  simp only [if_pos G.hn, eq_comm (a := 0)] at root
  have pr (i : Fin G.n) : (if i.val + 1 < G.n then p i * w (i.val + 1) else 0) = p i * r i := by
    split_ifs with hi
    · rw [hr i hi]
    · rw [hp i (by omega), zero_mul]
  have al (i : Fin G.n) : (if G.alt i < G.n then a i * w (G.alt i) else 0) =
      (a i - accepted G a i) * s i := by
    have := (G.h_alt i i.isLt).2
    by_cases hi : G.alt i < G.n
    · simp [hi, hs i hi, accepted, show G.alt i ≠ G.n + 1 by omega]
    · by_cases hj : G.alt i = G.n
      · simp [hi, accepted, ha i hj]
      · simp [accepted, show G.alt i = G.n + 1 by omega]
  have eqn := sum_congr (s₁ := (univ : Finset (Fin G.n))) rfl
    (fun j _ => congrArg (· * w j) (hb j))
  simp only [add_mul, sum_add_distrib, root, routed_test, pr, al] at eqn
  simp only [sum_sub_distrib, add_mul, sum_add_distrib]
  omega

private theorem unit_sum {x : Fin n → ℤ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    ∃ k, x k = 1 ∧ ∀ i, i ≠ k → x i = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! h
    simp [h] at hs
  have hk₁ := single_le_sum (fun i _ => hx i) (mem_univ k)
  have hk' : x k = 1 := by have := hx k; omega
  refine ⟨k, hk', fun i hi => ?_⟩
  have he := sum_erase_add univ x (mem_univ k)
  have hz : ∑ j ∈ univ.erase k, x j = 0 := by omega
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).mp hz i (mem_erase.mpr ⟨hi, mem_univ i⟩)

private theorem unit_flow_large {G : Graph H} {p a : Fin G.n → ℤ}
    (hb : Balanced G 1 p a) (han : ∀ i, 0 ≤ a i)
    (hp : ∀ i : Fin G.n, i.val + 1 = G.n → p i = 0)
    (ha : ∀ i : Fin G.n, G.alt i = G.n → a i = 0) :
    (H : ℤ) ≤ |∑ i, (p i - a i) * G.h i| := by
  -- Testing with weight one counts the accepted mass.
  have mass : ∑ i, accepted G a i = 1 := by
    simpa using balance_test hb hp ha (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨k, hk, hrest⟩ := unit_sum (x := accepted G a) (fun i => ite_nonneg (han i) le_rfl) mass
  have hacc : G.alt k = G.n + 1 := by
    by_contra h
    simp [accepted, h] at hk
  -- Testing with the level function telescopes the level changes along internal edges.
  have hl := balance_test hb hp ha G.lvl (fun i => G.lvl i + G.h i) (fun i => G.lvl i - G.h i)
    (fun i hi => G.pri i hi) (fun i hi => G.side i i.isLt hi)
  have term (i : Fin G.n) : (p i + a i) * G.lvl i - p i * (G.lvl i + G.h i) -
      (a i - accepted G a i) * (G.lvl i - G.h i) =
      accepted G a i * (G.lvl i - G.h i) - (p i - a i) * G.h i := by ring
  simp only [term, sum_sub_distrib, G.start, mul_zero] at hl
  have hsum : (∑ i : Fin G.n, accepted G a i * (G.lvl i - G.h i)) = G.lvl k - G.h k := by
    rw [sum_eq_single k, hk, one_mul]
    · intro j _ hj
      rw [hrest j hj, zero_mul]
    · simp
  rw [show ∑ i, (p i - a i) * G.h i = G.lvl k - G.h k by omega]
  exact G.good k k.isLt hacc

private theorem normalized {G : Graph H} {t e : ℤ} {p a : Fin G.n → ℤ}
    (hb : Balanced G t p a) (ht : 0 ≤ t) (hsrc : t + rejected G p a = e)
    (he : |e| ≤ 1) (hpa : ∀ i, |p i - a i| ≤ 1) :
    (e = 0 ∧ ∀ i, p i - a i = 0) ∨ (H : ℤ) ≤ |∑ i, (p i - a i) * G.h i| := by
  by_cases h0 : t = 0
  · subst t
    have hz := balanced_zero hb hpa
    have hp i := (hz i).1
    have ha i := (hz i).2
    left
    exact ⟨by simpa [rejected, routed, hp, ha] using hsrc.symm, fun i => by simp [hp, ha]⟩
  · have hn := balanced_nonneg hb ht hpa
    have rp := routed_nonneg (· + 1) p G.n fun i _ => (hn i).1
    have ra := routed_nonneg G.alt a G.n fun i _ => (hn i).2
    have := (abs_le.mp he).2
    unfold rejected at hsrc
    have ht₁ : t = 1 := by omega
    have hp : routed (· + 1) p G.n = 0 := by omega
    have ha : routed G.alt a G.n = 0 := by omega
    subst t
    exact Or.inr (unit_flow_large hb (fun i => (hn i).2)
      (zero_of_routed_zero (fun i => (hn i).1) hp) (zero_of_routed_zero (fun i => (hn i).2) ha))

/-- A nonzero feasible signed flow has drift of absolute value at least `H`. -/
theorem flow_large {H : ℕ} (G : Graph H) (e : ℤ) (he : |e| ≤ 1)
    (d p a : Fin G.n → ℤ) (hd : ∀ i, |d i| ≤ 1) (hdiv : ∀ i, p i - a i = d i)
    (bal : ∀ j : Fin G.n,
      p j + a j =
        (if j.val = 0 then e - ((∑ i : Fin G.n, if i.val + 1 = G.n then p i else 0) +
            ∑ i : Fin G.n, if G.alt i.val = G.n then a i else 0) else 0) +
        (∑ i : Fin G.n, if i.val + 1 = j.val then p i else 0) +
        ∑ i : Fin G.n, if G.alt i.val = j.val then a i else 0) :
    (e = 0 ∧ ∀ i, d i = 0) ∨ (H : ℤ) ≤ |∑ i, d i * G.h i| := by
  let t := e - rejected G p a
  have hsrc : t + rejected G p a = e := sub_add_cancel _ _
  have hb : Balanced G t p a := bal
  by_cases ht : 0 ≤ t
  · have hpa i : |p i - a i| ≤ 1 := by rw [hdiv]; exact hd i
    simpa only [hdiv] using normalized hb ht hsrc he hpa
  · have hsrc' : -t + rejected G (-p) (-a) = -e := by
      simp only [rejected, routed_neg] at hsrc ⊢
      omega
    have hgap (i : Fin G.n) : (-p) i - (-a) i = -d i := by
      rw [← hdiv i]; change -p i - -a i = -(p i - a i); abel
    have hpa i : |(-p) i - (-a) i| ≤ 1 := by rw [hgap, abs_neg]; exact hd i
    have aux := normalized (balanced_neg hb) (by omega) hsrc' (by simpa only [abs_neg] using he) hpa
    simpa only [hgap, neg_eq_zero, neg_mul, sum_neg_distrib, abs_neg] using aux

end E1
