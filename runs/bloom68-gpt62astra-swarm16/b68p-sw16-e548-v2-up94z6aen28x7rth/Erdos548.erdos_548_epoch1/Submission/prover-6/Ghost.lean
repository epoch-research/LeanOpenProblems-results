import FormalConjecturesUtil

/-!
# The unique-ghost local coupling

We use unnormalized layers: the layer indexed by `s` has a unit atom on
`s` and one more unit atom at the ghost. Taking products of layer masses
lets us do the mixture argument without dividing by a layer's mass.
-/

namespace ES15

open Finset

variable {V : Type*} [Fintype V]

/-- The two marginal bounds without a singled-out entry follow by taking the
singled-out entry to be the diagonal, which is zero. -/
private def Feasible (m : ℚ) (a b : V → ℚ) : Prop :=
  ∃ c : V → V → ℚ,
    (∀ x y, 0 ≤ c x y) ∧ (∀ x, c x x = 0) ∧
    (∀ x y, c x y + (∑ z, c x z) ≤ a x) ∧
    (∀ x y, c x y + (∑ z, c z y) ≤ b y) ∧
    (∑ x, a x) + (∑ y, b y) ≤ m + ∑ x, ∑ y, c x y

/-- Homogeneous formulation, linear separately in `(p,a)` and `(q,b)`. -/
private def Pairable (p : ℚ) (a : V → ℚ) (q : ℚ) (b : V → ℚ) : Prop :=
  Feasible (p * q) (fun x => q * a x) (fun y => p * b y)

section Layers

variable [DecidableEq V]

private def mark (s : Finset V) (x : V) : ℚ := if x ∈ s then 1 else 0

omit [Fintype V] in
private lemma mark_nonneg (s : Finset V) (x : V) : 0 ≤ mark s x := by
  unfold mark
  split <;> norm_num

omit [Fintype V] in
private lemma mark_le_one (s : Finset V) (x : V) : mark s x ≤ 1 := by
  unfold mark
  split <;> norm_num

private lemma sum_mark (s : Finset V) : (∑ x, mark s x) = (s.card : ℚ) := by
  simp [mark]

/-- Superlevel-layer induction. Peel the minimum of the remaining coordinates
from every coordinate still present, including the ghost. The minimizing
coordinate can then be erased. The last, possibly empty, layer is ghost only. -/
private lemma superlevels (P : ℚ → (V → ℚ) → Prop)
    (layer : ∀ s : Finset V, P ((s.card : ℚ) + 1) (mark s))
    (add : ∀ {r t : ℚ} {f g : V → ℚ}, P r f → P t g → P (r + t) (fun x => f x + g x))
    (scale : ∀ {r : ℚ} {f : V → ℚ} (k : ℚ), 0 ≤ k → P r f → P (k * r) (fun x => k * f x))
    {m : ℚ} {a : V → ℚ} (ha : ∀ x, 0 ≤ a x) (ham : ∑ x, a x ≤ m)
    (hA : ∀ x, a x + ∑ y, a y ≤ m) : P m a := by
  have go (s : Finset V) : ∀ (p : ℚ) (f : V → ℚ),
      0 ≤ p → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ p) → (∀ x ∉ s, f x = 0) →
      P (p + ∑ x, f x) f := by
    induction s using Finset.strongInductionOn with | _ s ih =>
    intro p f hp hf hcap hout
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := s.exists_min_image f hs
      let g (x : V) := f x - f i * mark s x
      have hg0 (x : V) : 0 ≤ g x := by
        by_cases hx : x ∈ s
        · simpa [g, mark, hx] using sub_nonneg.mpr (hmin x hx)
        · simp [g, mark, hx, hf]
      have hgp (x : V) : g x ≤ p - f i := by
        by_cases hx : x ∈ s
        · simpa [g, mark, hx] using sub_le_sub_right (hcap x) (f i)
        · simp [g, mark, hx, hout x hx, sub_nonneg.mpr (hcap i)]
      have hout' (x : V) (hx : x ∉ s.erase i) : g x = 0 := by
        by_cases he : x = i
        · subst x; simp [g, mark, hi]
        · have hx' : x ∉ s := fun h => hx (mem_erase.mpr ⟨he, h⟩)
          simp [g, mark, hx', hout x hx']
      have hsmall := ih (s.erase i) (erase_ssubset hi) (p - f i) g
        (sub_nonneg.mpr (hcap i)) hg0 hgp hout'
      have h := add hsmall (scale (f i) (hf i) (layer s))
      have heq : p - f i + (∑ x, g x) + f i * ((s.card : ℚ) + 1) = p + ∑ x, f x := by
        simp only [g, sum_sub_distrib, ← mul_sum, sum_mark]
        ring
      rw [heq] at h
      simpa only [g, sub_add_cancel] using h
    · have hf' : f = fun _ => 0 := funext fun x => hout x fun hx => hs ⟨x, hx⟩
      subst f
      simpa [mark] using scale p hp (layer ∅)
  have h := go univ (m - ∑ x, a x) a (sub_nonneg.mpr ham) ha
    (fun x => by linarith only [hA x]) (by simp)
  simpa only [sub_add_cancel] using h

/-- The rectangle kernel for two unnormalized layers. With `I = A ∩ B`, erase
its diagonal and add `1 / #I` to each remaining entry in `I × I`. For disjoint
real sets the uncorrected rectangle already suffices (the mass constraint is a
lower bound). -/
private lemma pairable_layers (A B : Finset V) :
    Pairable ((A.card : ℚ) + 1) (mark A) ((B.card : ℚ) + 1) (mark B) := by
  let I := A ∩ B
  let u := (I.card : ℚ)⁻¹
  let c (x y : V) := mark A x * mark B y + u * mark I x * mark I y -
    (if x = y then (1 + u) * mark I x else 0)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hdiag (x : V) : c x x = 0 := by
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [c, I, mark, hx, hy]
  have hcancel (x : V) : u * mark I x * (I.card : ℚ) = mark I x := by
    by_cases hx : x ∈ I
    · have hn : (I.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x, hx⟩)
      simp [u, mark, hx, hn]
    · simp [mark, hx]
  have hrow (x : V) : (∑ y, c x y) = mark A x * B.card - u * mark I x := by
    simp only [c, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_mark,
      sum_ite_eq, mem_univ, if_true]
    linear_combination hcancel x
  have hcol (y : V) : (∑ x, c x y) = A.card * mark B y - u * mark I y := by
    simp only [c, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_mark,
      sum_ite_eq', mem_univ, if_true]
    linear_combination hcancel y
  have hdom (x y : V) : c x y ≤ mark A x * mark B y + u * mark I x * mark I y := by
    apply sub_le_self
    split
    · exact mul_nonneg (by linarith) (mark_nonneg _ _)
    · exact le_rfl
  refine ⟨c, ?_, hdiag, ?_, ?_, ?_⟩
  · intro x y
    by_cases he : x = y
    · subst y; rw [hdiag]
    · simp only [c, if_neg he, sub_zero]
      exact add_nonneg (mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _))
        (mul_nonneg (mul_nonneg hu (mark_nonneg _ _)) (mark_nonneg _ _))
  · intro x y
    rw [hrow]
    have h := (hdom x y).trans (add_le_add
      (mul_le_mul_of_nonneg_left (mark_le_one B y) (mark_nonneg A x))
      (mul_le_mul_of_nonneg_left (mark_le_one I y) (mul_nonneg hu (mark_nonneg I x))))
    linarith only [h]
  · intro x y
    rw [hcol]
    have h := (hdom x y).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mark_le_one A x) (mark_nonneg B y))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mark_le_one I x) hu)
        (mark_nonneg I y)))
    linarith only [h]
  · have h : u * (I.card : ℚ) ≤ 1 := by
      by_cases hn : (I.card : ℚ) = 0 <;> simp [u, hn]
    simp only [hrow, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_mark]
    linarith only [h]

end Layers

private lemma feasible_add {r t : ℚ} {a b a' b' : V → ℚ}
    (h : Feasible r a b) (h' : Feasible t a' b') :
    Feasible (r + t) (fun x => a x + a' x) (fun y => b y + b' y) := by
  obtain ⟨c, hc, hd, hrow, hcol, hmass⟩ := h
  obtain ⟨c', hc', hd', hrow', hcol', hmass'⟩ := h'
  refine ⟨fun x y => c x y + c' x y, fun x y => add_nonneg (hc x y) (hc' x y),
    fun x => by simp only [hd, hd', add_zero], ?_, ?_, ?_⟩
  · intro x y
    rw [sum_add_distrib]
    linarith only [hrow x y, hrow' x y]
  · intro x y
    rw [sum_add_distrib]
    linarith only [hcol x y, hcol' x y]
  · simp only [sum_add_distrib]
    linarith only [hmass, hmass']

private lemma feasible_scale {r : ℚ} {a b : V → ℚ} (k : ℚ) (hk : 0 ≤ k)
    (h : Feasible r a b) : Feasible (k * r) (fun x => k * a x) (fun y => k * b y) := by
  obtain ⟨c, hc, hd, hrow, hcol, hmass⟩ := h
  refine ⟨fun x y => k * c x y, fun x y => mul_nonneg hk (hc x y),
    fun x => by simp only [hd, mul_zero], ?_, ?_, ?_⟩
  · intro x y
    simpa only [← mul_sum, ← mul_add] using mul_le_mul_of_nonneg_left (hrow x y) hk
  · intro x y
    simpa only [← mul_sum, ← mul_add] using mul_le_mul_of_nonneg_left (hcol x y) hk
  · simpa only [← mul_sum, ← mul_add] using mul_le_mul_of_nonneg_left hmass hk

/-- Mix the layer kernels separately in each of the two arguments. -/
private lemma pairable_of_broad {m n : ℚ} {a b : V → ℚ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (ham : ∑ x, a x ≤ m) (hbn : ∑ x, b x ≤ n)
    (hA : ∀ x, a x + ∑ y, a y ≤ m) (hB : ∀ x, b x + ∑ y, b y ≤ n) :
    Pairable m a n b := by
  classical
  apply superlevels (fun p f => Pairable p f n b) ?_ ?_ ?_ ha ham hA
  · intro A
    apply superlevels (fun q g => Pairable ((A.card : ℚ) + 1) (mark A) q g)
      (pairable_layers A) ?_ ?_ hb hbn hB
    · intro r t f g h h'
      simpa only [Pairable, mul_add, add_mul] using feasible_add h h'
    · intro r f k hk h
      simpa only [Pairable, mul_assoc, mul_left_comm] using feasible_scale k hk h
  · intro r t f g h h'
    simpa only [Pairable, mul_add, add_mul] using feasible_add h h'
  · intro r f k hk h
    simpa only [Pairable, mul_assoc, mul_left_comm] using feasible_scale k hk h

/-- The real-by-real part of a local unique-ghost coupling. -/
theorem ghost {m : ℚ} {a b : V → ℚ} (hm : 0 ≤ m) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (ham : ∑ x, a x ≤ m) (hbm : ∑ x, b x ≤ m)
    (hA : ∀ x, a x + ∑ y, a y ≤ m) (hB : ∀ x, b x + ∑ y, b y ≤ m) :
    ∃ c : V → V → ℚ, (∀ x y, 0 ≤ c x y) ∧ (∀ x, c x x = 0) ∧
      (∀ x, (∑ y, c x y) ≤ a x) ∧ (∀ y, (∑ x, c x y) ≤ b y) ∧
      (∀ x y, c x y + (∑ z, c x z) ≤ a x) ∧ (∀ x y, c x y + (∑ z, c z y) ≤ b y) ∧
      ((∑ x, a x) + (∑ y, b y) ≤ m + ∑ x, ∑ y, c x y) := by
  have h : Feasible m a b := by
    rcases hm.eq_or_lt with hm0 | hmpos
    · subst m
      exact ⟨fun _ _ => 0, by simp, by simp, fun x _ => by simpa using ha x,
        fun _ y => by simpa using hb y, by simpa using add_le_add ham hbm⟩
    · have hp := pairable_of_broad ha hb ham hbm hA hB
      simpa only [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul] using
        feasible_scale m⁻¹ (inv_nonneg.mpr hm) hp
  obtain ⟨c, hc, hd, hr, hs, ht⟩ := h
  exact ⟨c, hc, hd, fun x => by simpa only [hd, zero_add] using hr x x,
    fun y => by simpa only [hd, zero_add] using hs y y, hr, hs, ht⟩

end ES15
