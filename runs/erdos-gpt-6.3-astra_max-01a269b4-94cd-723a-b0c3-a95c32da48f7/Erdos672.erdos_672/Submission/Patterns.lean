import Submission.Square
import Submission.Triples

/-! Square-class obstructions at selected positions in a progression. -/

namespace Erdos672.Patterns

open Triples

variable {k n d e q x y z t : ℕ} {f : ℕ → ℕ}

private def sqCheck (n : ℕ) : Bool := n == n.sqrt * n.sqrt

private theorem sqCheck_ok (h : sqCheck n) : Sq n := by
  exact ⟨n.sqrt, by rw [sq]; exact beq_iff_eq.mp h⟩

private theorem scaleSq {a : ℕ} (h : Sq a) (b : ℕ) : Sq (a * b ^ 2) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c * b, (mul_pow ..).symm⟩

private theorem directed (hx : 0 < x) (hd : 0 < d)
    (hy : y = x + d) (hz : z = x + 2 * d) (ht : t = x + 3 * d)
    (h : Sq (x * y * z * t)) : False := by
  obtain ⟨q, hq⟩ := h
  apply apProd_four_ne_sq hx hd q
  rw [apProd_four, ← hy, ← hz, ← ht, hq]

/-- Either orientation; `e` and `d` keep all equations over naturals. -/
private structure Data (k n d e : ℕ) (f g : ℕ → ℕ) : Prop where
  start : 0 < n
  diff : d ≠ e
  pos : ∀ i < k, 0 < g i
  term : ∀ i < k, f i * (g i) ^ 2 + i * e = n + i * d
  nonzero : ∀ i < k, 0 < f i * (g i) ^ 2

variable {g : ℕ → ℕ}

private theorem regular (hk : 4 ≤ k) (h : Data k n d e f g)
    (ht : sqCheck (f 0 * f 1 * f 2 * f 3)) : False := by
  let a (i : ℕ) := f i * g i ^ 2
  have hp (i : ℕ) (hi : i < k) : 0 < a i := h.nonzero i hi
  have h4 : Sq (a 0 * a 1 * a 2 * a 3) := by
    convert scaleSq (sqCheck_ok ht) (g 0 * g 1 * g 2 * g 3) using 1
    unfold a; ring
  have ht (i : ℕ) (hi : i < k) : a i + i * e = n + i * d := h.term i hi
  have h0 := ht 0 (by omega)
  have h1 := ht 1 (by omega)
  have h2 := ht 2 (by omega)
  have h3 := ht 3 (by omega)
  rcases lt_or_gt_of_ne h.diff with hl | hl
  · have hr : Sq (a 3 * a 2 * a 1 * a 0) := by convert h4 using 1; ring
    exact directed (hp 3 (by omega)) (Nat.sub_pos_of_lt hl) (by omega) (by omega) (by omega) hr
  · exact directed (hp 0 (by omega)) (Nat.sub_pos_of_lt hl) (by omega) (by omega) (by omega) h4

/-- The terms in positions `12r, 6r, 4r, 3r` with multipliers `1,2,3,4`
form a four-term progression of common difference the initial term. -/
private theorem harmonic {r : ℕ} (hk : 12 * r < k) (h : Data k n d e f g)
    (ht : sqCheck (24 * f (3*r) * f (4*r) * f (6*r) * f (12*r))) : False := by
  let a (i : ℕ) := f i * g i ^ 2
  have h4 : Sq (a (12*r) * (2 * a (6*r)) * (3 * a (4*r)) * (4 * a (3*r))) := by
    convert scaleSq (sqCheck_ok ht) (g (12*r) * g (6*r) * g (4*r) * g (3*r)) using 1
    unfold a; ring
  have ht (i : ℕ) (hi : i < k) : a i + i * e = n + i * d := h.term i hi
  have h1 := ht (12*r) hk
  have h2 := ht (6*r) (by omega)
  have h3 := ht (4*r) (by omega)
  have h4' := ht (3*r) (by omega)
  have hx : 0 < a (12*r) := h.nonzero _ hk
  exact directed hx h.start (by linarith) (by linarith) (by linarith) h4

private theorem pat30 (hk : 5 < k) (h : Data k n d e f g)
    (ht : f 0 == 30 && f 1 == 1 && f 3 == 3 && f 5 == 5) : False := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩ := ht
  have h0 := h.term 0 (by omega)
  rw [t0] at h0
  have hi := h.term 1 (by omega)
  rw [ti] at hi
  have hj := h.term 3 (by omega)
  rw [tj] at hj
  have hl := h.term 5 (by omega)
  rw [tl] at hl
  exact no_1_6 (a := 1 * g 5) (b := 1 * g 3) (c := 1 * g 1) (w := 2 * g 0)
    ⟨Nat.mul_pos (by decide) (h.pos _ hk), Nat.mul_pos (by decide) (h.pos _ (by omega)),
      by linarith only [h0, hj, hl], by linarith only [h0, hi, hl]⟩

private theorem pat5 (hk : 5 < k) (h : Data k n d e f g)
    (ht : f 0 == 5 && f 2 == 2 && f 4 == 1 && f 5 == 5) : False := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩ := ht
  have h0 := h.term 0 (by omega)
  rw [t0] at h0
  have hi := h.term 2 (by omega)
  rw [ti] at hi
  have hj := h.term 4 (by omega)
  rw [tj] at hj
  have hl := h.term 5 (by omega)
  rw [tl] at hl
  exact no_1_6 (a := 2 * g 5) (b := 1 * g 4) (c := 2 * g 2) (w := 1 * g 0)
    ⟨Nat.mul_pos (by decide) (h.pos _ hk), Nat.mul_pos (by decide) (h.pos _ (by omega)),
      by linarith only [h0, hj, hl], by linarith only [h0, hi, hl]⟩

private theorem pat35 (hk : 7 < k) (h : Data k n d e f g)
    (ht : f 0 == 35 && f 2 == 2 && f 5 == 5 && f 7 == 7) : False := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩ := ht
  have h0 := h.term 0 (by omega)
  rw [t0] at h0
  have hi := h.term 2 (by omega)
  rw [ti] at hi
  have hj := h.term 5 (by omega)
  rw [tj] at hj
  have hl := h.term 7 (by omega)
  rw [tl] at hl
  exact no_8_50 (a := 2 * g 7) (b := 2 * g 5) (c := 2 * g 2) (w := 1 * g 0)
    ⟨Nat.mul_pos (by decide) (h.pos _ hk), Nat.mul_pos (by decide) (h.pos _ (by omega)),
      by linarith only [h0, hj, hl], by linarith only [h0, hi, hl]⟩

private theorem pat70 (hk : 7 < k) (h : Data k n d e f g)
    (ht : f 0 == 70 && f 1 == 1 && f 5 == 5 && f 7 == 7) : False := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩ := ht
  have h0 := h.term 0 (by omega)
  rw [t0] at h0
  have hi := h.term 1 (by omega)
  rw [ti] at hi
  have hj := h.term 5 (by omega)
  rw [tj] at hj
  have hl := h.term 7 (by omega)
  rw [tl] at hl
  exact no_1_15 (a := 1 * g 7) (b := 1 * g 5) (c := 1 * g 1) (w := 2 * g 0)
    ⟨Nat.mul_pos (by decide) (h.pos _ hk), Nat.mul_pos (by decide) (h.pos _ (by omega)),
      by linarith only [h0, hj, hl], by linarith only [h0, hi, hl]⟩

private theorem pat7 (hk : 7 < k) (h : Data k n d e f g)
    (ht : f 0 == 7 && f 2 == 2 && f 4 == 1 && f 7 == 7) : False := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩ := ht
  have h0 := h.term 0 (by omega)
  rw [t0] at h0
  have hi := h.term 2 (by omega)
  rw [ti] at hi
  have hj := h.term 4 (by omega)
  rw [tj] at hj
  have hl := h.term 7 (by omega)
  rw [tl] at hl
  exact no_3_10 (a := 2 * g 7) (b := 1 * g 4) (c := 2 * g 2) (w := 1 * g 0)
    ⟨Nat.mul_pos (by decide) (h.pos _ hk), Nat.mul_pos (by decide) (h.pos _ (by omega)),
      by linarith only [h0, hj, hl], by linarith only [h0, hi, hl]⟩

private theorem pat77 (hk : 11 < k) (h : Data k n d e f g)
    (ht : f 0 == 77 && f 3 == 3 && f 7 == 7 && f 11 == 11) : False := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩ := ht
  have h0 := h.term 0 (by omega)
  rw [t0] at h0
  have hi := h.term 3 (by omega)
  rw [ti] at hi
  have hj := h.term 7 (by omega)
  rw [tj] at hj
  have hl := h.term 11 (by omega)
  rw [tl] at hl
  exact no_9_42 (a := 3 * g 11) (b := 3 * g 7) (c := 3 * g 3) (w := 2 * g 0)
    ⟨Nat.mul_pos (by decide) (h.pos _ hk), Nat.mul_pos (by decide) (h.pos _ (by omega)),
      by linarith only [h0, hj, hl], by linarith only [h0, hi, hl]⟩

private def block (k : ℕ) (f : ℕ → ℕ) : Bool :=
  sqCheck (f 0 * f 1 * f 2 * f 3) ||
  (12 < k && sqCheck (24 * f 3 * f 4 * f 6 * f 12)) ||
  (5 < k && f 0 == 30 && f 1 == 1 && f 3 == 3 && f 5 == 5) ||
  (5 < k && f 0 == 5 && f 2 == 2 && f 4 == 1 && f 5 == 5) ||
  (7 < k && f 0 == 35 && f 2 == 2 && f 5 == 5 && f 7 == 7) ||
  (7 < k && f 0 == 70 && f 1 == 1 && f 5 == 5 && f 7 == 7) ||
  (7 < k && f 0 == 7 && f 2 == 2 && f 4 == 1 && f 7 == 7) ||
  (11 < k && f 0 == 77 && f 3 == 3 && f 7 == 7 && f 11 == 11)

private theorem block_ok (hk : 4 ≤ k) (h : Data k n d e f g) (ht : block k f) : False := by
  unfold block at ht
  simp only [Bool.or_eq_true] at ht
  rcases ht with ((((((ht | ht) | ht) | ht) | ht) | ht) | ht) | ht
  · exact regular hk h ht
  · obtain ⟨h12, ht⟩ := Bool.and_eq_true_iff.mp ht
    exact harmonic (r := 1) (of_decide_eq_true h12) h ht
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hl, t0⟩, ti⟩, tj⟩, tl⟩ := ht
    exact pat30 hl h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hl, t0⟩, ti⟩, tj⟩, tl⟩ := ht
    exact pat5 hl h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hl, t0⟩, ti⟩, tj⟩, tl⟩ := ht
    exact pat35 hl h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hl, t0⟩, ti⟩, tj⟩, tl⟩ := ht
    exact pat70 hl h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hl, t0⟩, ti⟩, tj⟩, tl⟩ := ht
    exact pat7 hl h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hl, t0⟩, ti⟩, tj⟩, tl⟩ := ht
    exact pat77 hl h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨t0, ti⟩, tj⟩, tl⟩)

/-- Check both ends for a contradictory square pattern. -/
def banned (k : ℕ) (f : ℕ → ℕ) : Bool :=
  block k f || block k fun i => f (k - 1 - i)

theorem banned_ok (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hf : ∀ i < k, f i = label 2 (n + i * d)) (ht : banned k f) : False := by
  have ex (i : ℕ) := label_spec 2 (Nat.add_pos_left hn (i * d))
  choose g hg using ex
  have term (i : ℕ) (hi : i < k) : f i * g i ^ 2 = n + i * d := by rw [hf i hi, ← hg]
  have pos (i : ℕ) : 0 < g i := by
    by_contra! h
    have hg' := hg i
    rw [Nat.eq_zero_of_le_zero h] at hg'
    simp at hg'
    omega
  rcases Bool.or_eq_true_iff.mp ht with ht | ht
  · apply block_ok hk (n := n) (d := d) (e := 0) (g := g) _ ht
    exact ⟨hn, hd.ne', fun i _ => pos i, by intros i hi; simpa using term i hi,
      by intros i hi; rw [term i hi]; omega⟩
  · apply block_ok hk (n := n + (k-1)*d) (d := 0) (e := d) (g := fun i => g (k-1-i)) _ ht
    refine ⟨by omega, hd.ne, fun i _ => pos _, ?_, ?_⟩
    · intro i hi
      rw [term _ (by omega), add_assoc, ← add_mul, Nat.sub_add_cancel (by omega), mul_zero, add_zero]
    · intro i hi
      rw [term _ (by omega)]; omega

/-- An obstruction of arbitrary spacing, applicable beyond the small-length test. -/
theorem no_harmonic_square {r : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ¬Sq (24 * (n + 3*r*d) * (n + 4*r*d) * (n + 6*r*d) * (n + 12*r*d)) := by
  intro h
  have he : Data (12*r + 1) n d 0 (fun i => n + i*d) (fun _ => 1) :=
    ⟨hn, hd.ne', fun _ _ => Nat.one_pos, by simp, by simp [Nat.add_pos_left hn]⟩
  apply harmonic (r := r) (by omega) he
  obtain ⟨q, hq⟩ := h
  unfold sqCheck
  rw [hq, Nat.sqrt_eq', sq, beq_self_eq_true]

/-- Include ordinary four-term blocks at arbitrary offsets. -/
def scan (k : ℕ) (f : ℕ → ℕ) : Bool := banned k f ||
  (List.range (k-3)).any fun i => sqCheck (f i * f (i+1) * f (i+2) * f (i+3))

theorem scan_ok (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hf : ∀ i < k, f i = label 2 (n + i * d)) (ht : scan k f) : False := by
  rcases Bool.or_eq_true_iff.mp ht with hb | hb
  · exact banned_ok hk hn hd hf hb
  obtain ⟨i, hi, hi'⟩ := List.any_eq_true.mp hb
  have hi := List.mem_range.mp hi
  apply banned_ok (k := 4) (n := n + i*d) (f := fun j => f (i+j)) (by decide)
    (Nat.add_pos_left hn _) hd
  · intro j hj
    rw [hf _ (by omega), add_mul, ← add_assoc]
  · apply Bool.or_eq_true_iff.mpr
    exact .inl (by simpa [block] using hi')

end Erdos672.Patterns
