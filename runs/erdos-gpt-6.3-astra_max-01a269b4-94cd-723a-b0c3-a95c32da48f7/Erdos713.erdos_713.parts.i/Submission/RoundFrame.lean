import Mathlib

/-!
# From almost commuting permutations to an approximate translation system

The permutations `s a` are good choices of maps taking the base point to `a` for
all `a` in a large set `P`. We test permutations on the random point `H i o`;
the mixing hypothesis lets us transfer the tests back to Hamming distance.
-/

open Finset
open scoped Classical BigOperators
namespace EP713
noncomputable section

variable {X I : Type} [Fintype X] [Fintype I]

/-- Real normalized Hamming distance. -/
def hd (f g : Equiv.Perm X) : ℝ :=
  𝔼 x, (if f x = g x then (0 : ℝ) else 1)

namespace Round

/-- Indicator of failure of a condition. -/
def err (p : Prop) : ℝ := if p then 0 else 1

lemma err_nonneg (p : Prop) : 0 ≤ err p := by
  unfold err
  split <;> norm_num

lemma err_mono {p q : Prop} (h : p → q) : err q ≤ err p := by
  by_cases hp : p
  · simp [err, hp, h hp]
  · unfold err
    rw [if_neg hp]
    split <;> norm_num

lemma err_and (p q : Prop) : err (p ∧ q) ≤ err p + err q := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [err, hp, hq]

lemma err_not (p : Prop) : err (¬p) = 1 - err p := by
  by_cases hp : p <;> simp [err, hp]

omit [Fintype X] in
lemma err_symm (a b : X) : err (a = b) = err (b = a) := by rw [eq_comm (a := a)]

omit [Fintype X] in
lemma err_triangle (a b c : X) : err (a = c) ≤ err (a = b) + err (b = c) :=
  (err_mono (fun h : a = b ∧ b = c => h.1.trans h.2)).trans (err_and ..)

/-- The uniform failure probability of `p` is at most `e`. -/
def Likely (e : ℝ) (p : X → Prop) : Prop := (𝔼 a, err (p a)) ≤ e

namespace Likely
variable {p q : X → Prop} {e d : ℝ}

lemma mono (h : Likely e p) (hp : ∀ a, p a → q a) : Likely e q :=
  (expect_le_expect (fun a _ => err_mono (hp a))).trans h

lemma weaken (h : Likely e p) (he : e ≤ d) : Likely d p := le_trans h he

lemma and (h : Likely e p) (k : Likely d q) : Likely (e + d) (fun a => p a ∧ q a) := by
  unfold Likely
  refine (expect_le_expect (fun a _ => err_and (p a) (q a))).trans ?_
  rw [expect_add_distrib]
  exact add_le_add h k

lemma comp (h : Likely e p) (w : Equiv.Perm X) : Likely e (fun a => p (w a)) := by
  unfold Likely
  exact le_trans (Fintype.expect_equiv w _ (fun a => err (p a)) (fun _ => rfl)).le h

lemma markov {f : X → ℝ} {t : ℝ} (hf : ∀ x, 0 ≤ f x) (ht : 0 < t)
    (h : (𝔼 x, f x) ≤ t * e) : Likely e (fun x => f x ≤ t) := by
  unfold Likely
  apply le_of_mul_le_mul_left _ ht
  rw [mul_expect]
  refine le_trans (expect_le_expect ?_) h
  intro x _
  by_cases hx : f x ≤ t
  · simpa [err, hx] using hf x
  · simpa [err, hx] using (le_of_not_ge hx)

variable [Nonempty X]

lemma witness (h : Likely e p) (he : e < 1) : ∃ a, p a := by
  obtain ⟨a, _, ha⟩ := exists_lt_of_expect_lt univ_nonempty (lt_of_le_of_lt h he)
  exact ⟨a, of_not_not fun hn => by simp [err, hn] at ha⟩

lemma iff_card : Likely e p ↔
    (1 - e) * (Fintype.card X : ℝ) ≤ (#{a | p a} : ℝ) := by
  have h : (𝔼 a, err (p a)) = 1 - (𝔼 a, if p a then (1 : ℝ) else 0) := by
    rw [← Fintype.expect_const (ι := X) (1 : ℝ), ← expect_sub_distrib]
    refine expect_congr rfl (fun a _ => ?_)
    by_cases ha : p a <;> simp [err, ha]
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold Likely
  rw [h, Fintype.expect_eq_sum_div_card, sum_boole, ← le_div_iff₀ hX]
  constructor <;> intro <;> linarith

end Likely

lemma hd_nonneg (u v : Equiv.Perm X) : 0 ≤ hd u v :=
  expect_nonneg (fun a _ => err_nonneg (u a = v a))

/-- A bound on the normalized Hamming distance. -/
def Close (e : ℝ) (u v : Equiv.Perm X) : Prop := hd u v ≤ e

namespace Close
variable {u v w : Equiv.Perm X} {e d : ℝ}

lemma lt (h : Close e u v) (he : e < d) : hd u v < d := lt_of_le_of_lt h he

lemma weaken (h : Close e u v) (he : e ≤ d) : Close d u v := le_trans h he

lemma self (u : Equiv.Perm X) (he : 0 ≤ e) : Close e u u := by
  simpa [Close, hd] using he

lemma symm (h : Close e u v) : Close e v u := by
  have hh : hd v u = hd u v := expect_congr rfl fun a _ => err_symm (v a) (u a)
  exact le_trans hh.le h

lemma trans (h : Close e u v) (k : Close d v w) : Close (e + d) u w := by
  unfold Close hd
  refine (expect_le_expect (fun a _ => err_triangle (u a) (v a) (w a))).trans ?_
  rw [expect_add_distrib]
  exact add_le_add h k

lemma left (h : Close e u v) (w : Equiv.Perm X) : Close e (w * u) (w * v) := by
  unfold Close hd at *
  simpa only [Equiv.Perm.mul_apply, Equiv.apply_eq_iff_eq] using h

lemma right (h : Close e u v) (w : Equiv.Perm X) : Close e (u * w) (v * w) := by
  unfold Close hd
  exact le_trans (Fintype.expect_equiv w _ (fun a => err (u a = v a)) (fun _ => rfl)).le h

lemma mul {x y : Equiv.Perm X} (h : Close e u v) (k : Close d x y) :
    Close (e + d) (u * x) (v * y) := (h.right x).trans (k.left v)

end Close

/-- `w` tracks left translation of the representatives with error `e`:
for most points `a`, the representative of `w a` is close to `w * s a`. -/
def Tracks (P : X → Prop) (s : X → Equiv.Perm X) (e : ℝ) (w : Equiv.Perm X) : Prop :=
  Likely e fun a => P a ∧ P (w a) ∧ Close e (w * s a) (s (w a))

/-- Input to the rounding construction. -/
structure Frame (X : Type) [Fintype X] where
  P : X → Prop
  s : X → Equiv.Perm X
  dense : Likely (1/1000) P
  far : ∀ a b, P a → P b → a ≠ b → 9/10 ≤ hd (s a) (s b)
  square : ∀ a, Close (1/1000) (s a * s a) 1
  step : ∀ a, Tracks P s (1/1000) (s a)

section Testing
variable (H : I → Equiv.Perm X) (o : X)

/-- The mixing bound transfers an exceptional event under the sample to
an exceptional event under the uniform measure. -/
def Mix : Prop := ∀ s : Finset X, (s.card : ℝ) / Fintype.card X ≤
    (𝔼 i, if H i o ∈ s then (1:ℝ) else 0) + 1/10^24

variable {H o}

lemma Mix.test (hm : Mix H o) (p : X → Prop) :
    (𝔼 a, err (p a)) ≤ (𝔼 i, err (p (H i o))) + 1/10^24 := by
  have he : ∀ a, err (p a) = if ¬p a then 1 else 0 := by
    intro a
    by_cases ha : p a <;> simp [err, ha]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  simpa only [mem_filter, mem_univ, true_and] using hm {a | ¬p a}

/-- Average failure to commute when tested at a given point. -/
def baseErr (H : I → Equiv.Perm X) (w : Equiv.Perm X) (a : X) : ℝ :=
  𝔼 i, err (w (H i a) = H i (w a))

omit [Fintype X] in
lemma baseErr_nonneg (w : Equiv.Perm X) (a : X) : 0 ≤ baseErr H w a :=
  expect_nonneg fun _ _ => err_nonneg _

/-- A good map almost commutes both at the base point and globally, and
is approximately its own inverse. -/
def Good (H : I → Equiv.Perm X) (o : X) (w : Equiv.Perm X) : Prop :=
  baseErr H w o ≤ 1/10^12 ∧
  (𝔼 i, hd (w * H i) (H i * w)) ≤ 1/10^12 ∧ Close (1/10^12) (w * w) 1

lemma good_one : Good H o 1 := by
  norm_num [Good, baseErr, Close, hd, err]

/-- The three Markov bounds select good maps with high probability. -/
lemma good_samples (hbase : (𝔼 i, baseErr H (H i) o) ≤ 1/10^24)
    (hcomm : (𝔼 i, 𝔼 j, hd (H i * H j) (H j * H i)) ≤ 1/10^24)
    (hinv : (𝔼 i, hd (H i * H i) 1) ≤ 1/10^24) :
    Likely (3/10^6) (fun i => Good H o (H i)) := by
  have h : (1:ℝ)/10^24 ≤ 1/10^12 * (1/10^6) := by norm_num
  have hb := Likely.markov (fun i => baseErr_nonneg (H := H) (H i) o)
    (by norm_num : (0:ℝ) < 1/10^12) (hbase.trans h)
  have hc := Likely.markov
    (fun i => expect_nonneg (s := univ) fun j _ => hd_nonneg (H i * H j) (H j * H i))
    (by norm_num : (0:ℝ) < 1/10^12) (hcomm.trans h)
  have hi := Likely.markov (fun i => hd_nonneg (H i * H i) 1)
    (by norm_num : (0:ℝ) < 1/10^12) (hinv.trans h)
  exact (hb.and (hc.and hi)).weaken (by norm_num)


/-- Two good permutations with different base-point images must be far apart. -/
lemma good_far [Nonempty I] [Nonempty X] (hm : Mix H o) {u v : Equiv.Perm X} (hu : Good H o u) (hv : Good H o v)
    (hne : u o ≠ v o) : 9/10 ≤ hd u v := by
  have h := hm.test (fun a => ¬u a = v a)
  simp_rw [err_not] at h
  rw [expect_sub_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at h
  have h' : (9:ℝ)/10 ≤ (𝔼 i, err (u (H i o) = v (H i o))) - 1/10^24 := by
    have ht : 1 ≤ (𝔼 i, err (u (H i o) = v (H i o))) + baseErr H u o + baseErr H v o := by
      unfold baseErr
      rw [← expect_add_distrib, ← expect_add_distrib]
      refine le_expect univ_nonempty (fun i _ => ?_)
      have k := err_triangle (H i (u o)) (u (H i o)) (v (H i o))
      have l := err_triangle (H i (u o)) (v (H i o)) (H i (v o))
      rw [err_symm (H i (u o)) (u (H i o))] at k
      have he : err (H i (u o) = H i (v o)) = 1 := if_neg (fun e => hne ((H i).injective e))
      linarith only [k, l, he]
    linarith only [ht, hu.1, hv.1]
  change (9:ℝ)/10 ≤ (𝔼 a, err (u a = v a))
  linarith only [h, h']

/-- Transfer a product tested at the base point. The extra error is just
failure of `w` to commute at the intermediate point. -/
lemma product_close (hm : Mix H o) {u w v : Equiv.Perm X} (hu : Good H o u)
    (hv : Good H o v) (he : w (u o) = v o) (hw : baseErr H w (u o) ≤ 1/10^6) :
    Close (1/1000) (w * u) v := by
  have ht : (𝔼 i, err (w (u (H i o)) = v (H i o))) ≤
      baseErr H u o + baseErr H w (u o) + baseErr H v o := by
    unfold baseErr
    rw [← expect_add_distrib, ← expect_add_distrib]
    refine expect_le_expect (fun i _ => ?_)
    have h₁ := err_triangle (w (u (H i o))) (w (H i (u o))) (H i (w (u o)))
    have h₂ := err_triangle (w (u (H i o))) (H i (w (u o))) (v (H i o))
    rw [Equiv.apply_eq_iff_eq] at h₁
    rw [err_symm (H i (w (u o))) (v (H i o))] at h₂
    rw [← he]
    exact h₂.trans (add_le_add_left h₁ _)
  refine le_trans (hm.test (fun a => w (u a) = v a)) ?_
  linarith only [ht, hu.1, hv.1, hw]

/-- For each fixed good map, only a small proportion of intermediate
points have appreciable failure to commute. -/
lemma good_step (hm : Mix H o) {s : X → Equiv.Perm X} (hs : ∀ a, Good H o (s a))
    {P : X → Prop} (hdense : Likely (1/10^5) P) (hP : ∀ a, P a → s a o = a)
    {w : Equiv.Perm X} (hw : Good H o w) : Tracks P s (1/1000) w := by
  have he : (𝔼 a, baseErr H w a) ≤ 1/10^12 := by
    unfold baseErr
    rw [expect_comm]
    exact hw.2.1
  have hb : Likely (1/10^6) (fun a => baseErr H w a ≤ 1/10^6) :=
    Likely.markov (baseErr_nonneg w) (by norm_num) (he.trans (by norm_num))
  unfold Tracks
  refine ((hdense.and ((hdense.comp w).and hb)).weaken (by norm_num)).mono ?_
  rintro a ⟨ha, hc, hb'⟩
  refine ⟨ha, hc, product_close hm (hs a) (hs (w a)) ?_ ?_⟩
  · rw [hP a ha, hP (w a) hc]
  · rwa [hP a ha]

/-- Choose the representatives and collect the estimates. -/
lemma makeFrame [Nonempty I] [Nonempty X] (hm : Mix H o) (hg : Likely (3/10^6) (fun i => Good H o (H i))) :
    Nonempty (Frame X) := by
  let P := fun a => ∃ w, Good H o w ∧ w o = a
  have hp : Likely (1/10^5) P := by
    have hh : Likely (3/10^6) (fun i => P (H i o)) :=
      hg.mono fun i hi => ⟨H i, hi, rfl⟩
    exact le_trans (hm.test P) ((add_le_add_left hh _).trans (by norm_num))
  have hex : ∀ a, ∃ w, Good H o w ∧ (P a → w o = a) := by
    intro a
    by_cases ha : P a
    · obtain ⟨w, hw, ha⟩ := ha
      exact ⟨w, hw, fun _ => ha⟩
    · exact ⟨1, good_one, fun h => (ha h).elim⟩
  choose s hs ha using hex
  refine ⟨⟨P, s, hp.weaken (by norm_num), ?_, ?_, ?_⟩⟩
  · intro a b hpa hpb hn
    apply good_far hm (hs a) (hs b)
    rwa [ha a hpa, ha b hpb]
  · exact fun a => (hs a).2.2.weaken (by norm_num)
  · exact fun a => good_step hm hs hp ha (hs a)

end Testing
end Round
end
end EP713
