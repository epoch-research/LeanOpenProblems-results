import Submission.Wire

/-!
# The carry identity for adjacent averaging wires

We work with integer wire values translated by the target value, so the weighted
sum that must reach wire zero has target zero.  The parity of the leading
coefficient lets us run each forward averaging step entirely over the integers.
-/

namespace ErdosWire

open Finset

/-- In a valid extension, the new pair meets exactly one odd mass of the tail
(the unit mass at the origin when the tail is empty). -/
private theorem head_mod_two {j : ℕ} {L : List ℕ} (hp : Path (j :: L)) :
    (mass L j + mass L (j + 1)) % 2 = 1 := by
  induction L generalizing j with
  | nil =>
    change j = 0 at hp
    subst j
    decide
  | cons b L ih =>
    obtain ⟨hab, hb⟩ := hp
    have h := ih hb
    rcases hab with hab | hab
    · subst b
      simp [mass, show j ≠ j + 1 + 1 by omega]
      omega
    · subst j
      simp [mass, show b + 1 + 1 ≠ b by omega]
      omega

/-- Replace the two entries at `j,j+1` by `t`. -/
private def putPair (j : ℕ) (t : ℤ) (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = j ∨ i = j + 1 then t else x i

private def outside (D j : ℕ) : Finset ℕ :=
  (range D).filter fun i => ¬ (i = j ∨ i = j + 1)

private theorem sum_pair_ite {j D : ℕ} (hj : j + 1 < D) (f g : ℕ → ℤ) :
    (∑ i ∈ range D, if i = j ∨ i = j + 1 then f i else g i) =
      f j + f (j + 1) + ∑ i ∈ outside D j, g i := by
  have h : (range D).filter (fun i => i = j ∨ i = j + 1) = {j, j + 1} := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    omega
  rw [sum_ite, h]
  simp [outside]

private theorem sum_putPair {j D : ℕ} (hj : j + 1 < D) (x : ℕ → ℤ) (t : ℤ) :
    (∑ i ∈ range D, putPair j t x i) =
      (∑ i ∈ range D, x i) + (2 * t - (x j + x (j + 1))) := by
  have h := sum_pair_ite hj x x
  simp only [ite_self] at h
  calc
    _ = t + t + ∑ i ∈ outside D j, x i := sum_pair_ite hj (fun _ => t) x
    _ = _ := by rw [h]; ring

/-- An integral average perturbed by a ternary digit stays between its inputs. -/
private theorem average_between {u v a t : ℤ} (huv : u ≤ v) (ha : |a| ≤ 1)
    (ht : 2 * t = u + v + a) : u ≤ t ∧ t ≤ v := by
  obtain ⟨_, _⟩ := abs_le.mp ha
  omega

private theorem monotone_putPair {j : ℕ} {x : ℕ → ℤ} (hx : Monotone x) {t : ℤ}
    (hlo : x j ≤ t) (hhi : t ≤ x (j + 1)) : Monotone (putPair j t x) := by
  intro a b hab
  by_cases ha : a = j ∨ a = j + 1 <;> by_cases hb : b = j ∨ b = j + 1
  · simp [putPair, ha, hb]
  · simpa [putPair, ha, hb] using hhi.trans (hx (show j + 1 ≤ b by omega))
  · simpa [putPair, ha, hb] using (hx (show a ≤ j by omega)).trans hlo
  · simpa [putPair, ha, hb] using hx hab

private def massDot (L : List ℕ) (D : ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range D, mass L i * x i

private def coefDot (L : List ℕ) (e : Fin L.length → ℤ) : ℤ :=
  ∑ i, coef L i * e i

private theorem coefDot_cons (j : ℕ) (L : List ℕ) (e : Fin (j :: L).length → ℤ) :
    coefDot (j :: L) e = (mass L j + mass L (j + 1)) * e 0 +
      2 * coefDot L (fun i => e i.succ) := by
  calc
    _ = coef (j :: L) 0 * e 0 + ∑ i : Fin L.length, coef (j :: L) i.succ * e i.succ :=
      Fin.sum_univ_succ (n := L.length) (fun i => coef (j :: L) i * e i)
    _ = _ := by simp only [coef_zero, coef_succ, coefDot, mul_sum, mul_assoc]

/-- With zero weighted target, the two inputs and the first ternary coefficient
sum to twice an integer. Putting that integer on both wires leaves the tail
with zero weighted target again. -/
private theorem forward_step {j D : ℕ} {L : List ℕ} (hp : Path (j :: L))
    (hj : j + 1 < D) (x : ℕ → ℤ) (e : Fin (j :: L).length → ℤ)
    (h : massDot (j :: L) D x + coefDot (j :: L) e = 0) :
    ∃ t : ℤ, 2 * t = x j + x (j + 1) + e 0 ∧
      massDot L D (putPair j t x) + coefDot L (fun i => e i.succ) = 0 := by
  let s := mass L j + mass L (j + 1)
  let z := x j + x (j + 1) + e 0
  let r := ∑ i ∈ outside D j, mass L i * x i
  have hbefore : massDot (j :: L) D x = s * (x j + x (j + 1)) + 2 * r := by
    simp only [massDot, mass, ite_mul, mul_assoc, sum_pair_ite hj, s, r, mul_add, mul_sum]
  have heq : s * z + 2 * (r + coefDot L (fun i => e i.succ)) = 0 := by
    rw [hbefore, coefDot_cons] at h
    dsimp only [z]
    linear_combination h
  have hm : (s * z) % 2 = 0 := by omega
  have hs : s % 2 = 1 := head_mod_two hp
  rw [Int.mul_emod, hs, one_mul, Int.emod_emod] at hm
  have ht : 2 * (z / 2) = z := by omega
  refine ⟨z / 2, ht, ?_⟩
  have hafter : massDot L D (putPair j (z / 2) x) = s * (z / 2) + r := by
    simp only [massDot, putPair, mul_ite, sum_pair_ite hj, s, r, add_mul]
  rw [← ht] at heq
  rw [hafter]
  linarith only [heq]

/-- Run the forward recurrence from nondecreasing, nonpositive wires. At the
empty list the target says `x 0 = 0`, forcing every wire to be zero. Thus the
initial total plus all the digits is zero. Starting identically at zero also
forces every digit to vanish. -/
private theorem forward_zero {L : List ℕ} {D : ℕ} (hD : 0 < D) (hp : Path L)
    (hf : Fits L D) (x : ℕ → ℤ) (hx : Monotone x) (hub : ∀ i, x i ≤ 0)
    (e : Fin L.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (h : massDot L D x + coefDot L e = 0) :
    ((∑ i ∈ range D, x i) + ∑ i, e i = 0) ∧ ((∀ i, x i = 0) → ∀ i, e i = 0) := by
  induction L generalizing x with
  | nil =>
    have h0 : x 0 = 0 := by simpa [massDot, mass, ite_mul, coefDot, hD] using h
    have hall (i : ℕ) : x i = 0 :=
      le_antisymm (hub i) (by simpa only [h0] using hx (Nat.zero_le i))
    exact ⟨by simp [hall], fun _ i => Fin.elim0 i⟩
  | cons j L ih =>
    have hpt : Path L := by
      cases L with
      | nil => trivial
      | cons b L => exact hp.2
    have hft : Fits L D := fun i hi => hf i (List.mem_cons_of_mem j hi)
    have hj := hf j List.mem_cons_self
    obtain ⟨t, ht, hnext⟩ := forward_step hp hj x e h
    obtain ⟨hlo, hhi⟩ := average_between (hx (Nat.le_succ j)) (he 0) ht
    have hy : ∀ i, putPair j t x i ≤ 0 := by
      intro i
      unfold putPair
      split
      · exact hhi.trans (hub _)
      · exact hub _
    obtain ⟨hsum, hzero⟩ := ih hpt hft (putPair j t x) (monotone_putPair hx hlo hhi) hy
      (fun i => e i.succ) (fun i => he i.succ) hnext
    constructor
    · have hsplit : (∑ i, e i) = e 0 + ∑ i : Fin L.length, e i.succ :=
        Fin.sum_univ_succ (n := L.length) e
      rw [sum_putPair hj] at hsum
      rw [hsplit]
      omega
    · intro hall
      have ht0 : t = 0 := by rw [hall] at hlo hhi; omega
      have he0 : e 0 = 0 := by simpa [hall, ht0] using ht.symm
      exact Fin.cases he0 (hzero (fun i => by simp [putPair, ht0, hall]))

private theorem carry_nonneg {L : List ℕ} {D l : ℕ} (hD : 0 < D) (hl : l ≤ D)
    (hp : Path L) (hf : Fits L D) (e : Fin L.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (k : ℤ) (hkn : 0 ≤ k) (hk : ∑ i, coef L i * e i = charge L l * k) :
    ((∑ i, e i) = (l : ℤ) * k) ∧ (k = 0 → ∀ i, e i = 0) := by
  let x : ℕ → ℤ := fun i => if i < l then -k else 0
  have hx : Monotone x := by
    intro i j hij
    dsimp only [x]
    split <;> split <;> omega
  have hub (i : ℕ) : x i ≤ 0 := by dsimp only [x]; split <;> omega
  have hr : (range D).filter (fun i => i < l) = range l := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hmx : massDot L D x = -(charge L l * k) := by
    simp only [massDot, x, mul_ite, mul_zero, ← sum_filter, hr, charge, sum_mul,
      mul_neg, sum_neg_distrib]
  have hsx : (∑ i ∈ range D, x i) = -((l : ℤ) * k) := by
    simp [x, ← sum_filter, hr]
  obtain ⟨hs, hz⟩ := forward_zero hD hp hf x hx hub e he (by rw [hmx, coefDot, hk]; ring)
  rw [hsx] at hs
  exact ⟨by omega, fun hk0 => hz (fun i => by simp [x, hk0])⟩

/-- Every ternary alias has rank equal to the left width times its carry; a
zero carry forces all digits to vanish. No positivity of the charge is needed. -/
theorem carry_identity {L : List ℕ} {D l : ℕ} (hD : 0 < D) (hl : l ≤ D)
    (hp : Path L) (hf : Fits L D) (e : Fin L.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (k : ℤ) (hk : ∑ i, coef L i * e i = charge L l * k) :
    ((∑ i, e i) = (l : ℤ) * k) ∧ (k = 0 → ∀ i, e i = 0) := by
  by_cases hn : 0 ≤ k
  · exact carry_nonneg hD hl hp hf e he k hn hk
  · have hneg : (∑ i, coef L i * -e i) = charge L l * -k := by
      simp only [mul_neg, sum_neg_distrib, hk]
    obtain ⟨hs, _⟩ := carry_nonneg hD hl hp hf (fun i => -e i) (fun i => by simpa using he i)
      (-k) (by omega) hneg
    exact ⟨by simpa only [sum_neg_distrib, mul_neg, neg_inj] using hs, fun hk0 => by omega⟩

end ErdosWire
