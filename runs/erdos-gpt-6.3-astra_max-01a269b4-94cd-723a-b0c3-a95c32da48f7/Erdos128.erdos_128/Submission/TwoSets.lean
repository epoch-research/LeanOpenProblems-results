import Submission.Extension

/-! Tests using two independent sets. The union test and the opposite-sides test
give a short route to the sparse-density threshold `(33 - √161)/116`. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos128
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w x y : V → ℝ}

/-- Use `x` from one independent set, `y` from a disjoint one, and split
all remaining mass in a constant proportion to complete complementary halves. -/
lemma Bad.opposite (b : Bad G w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ w)
    (ex : E G x x = 0) (ey : E G y y = 0)
    (mx : mass x < 5) (my : mass y < 5) :
    16 + 2 * E G x y < E G w w := by
  let z := w - (x + y)
  have hz : 0 ≤ z := sub_nonneg.mpr hxy
  have hm : mass z = 10 - (mass x + mass y) := by simp [z, b.total]
  have hp : 0 < mass z := by linarith
  let p := (5 - mass x) / mass z
  have h₁ : 0 < p := div_pos (sub_pos.mpr mx) hp
  have h₂ : p * mass z = 5 - mass x := div_mul_cancel₀ _ hp.ne'
  have h₃ : p < 1 := (div_lt_one hp).mpr (by linarith)
  have hp' : 0 < 1 - p := by linarith
  have hsum : x + p • z + (y + (1 - p) • z) = w := by
    funext i
    simp [z]; ring
  have hx' := add_nonneg hx (scale_pos h₁.le hz)
  have hy' := add_nonneg hy (scale_pos hp'.le hz)
  have h₄ := b.dense _ hx' ((le_add_of_nonneg_right hy').trans_eq hsum)
    (by rw [mass_add, mass_smul]; linarith)
  have h₅ := b.dense _ hy' ((le_add_of_nonneg_left hx').trans_eq hsum)
    (by rw [mass_add, mass_smul]; linarith)
  rw [E_sum, ex, E_smul_left, E_smul_left, E_smul_right] at h₄
  rw [E_sum, ey, E_smul_left, E_smul_left, E_smul_right] at h₅
  have he : E G w w = 2 * E G x y + 2 * E G z x + 2 * E G z y + E G z z := by
    have h : w = (x + y) + z := by unfold z; rw [add_comm, sub_add_cancel]
    calc
      E G w w = E G ((x + y) + z) ((x + y) + z) := by rw [← h]
      _ = _ := by rw [E_sum, E_sum, E_add_right, E_comm G y x, ex, ey]; ring
  have h₆ : 4 < (p * (1 - p)) * (E G w w - 2 * E G x y) := by
    rw [he]
    linarith only [mul_lt_mul_of_pos_left h₄ hp', mul_lt_mul_of_pos_left h₅ h₁]
  have h₇ : 0 < E G w w - 2 * E G x y := by
    exact pos_of_mul_pos_right (by linarith : 0 < (p * (1 - p)) * (E G w w - 2 * E G x y))
      (mul_pos h₁ hp').le
  linarith only [h₆, mul_nonneg (sq_nonneg (2 * p - 1)) h₇.le]

/-- A lower profile for the number of edges in any selection up to half mass. -/
lemma Bad.profile (b : Bad G w) (hx : 0 ≤ x) (hx' : x ≤ w) (h : mass x ≤ 5) :
    16 * (10 - mass x)^2 < 100 * E G x x + 10 * (10 - 2 * mass x) * E G w w := by
  let z := w - x
  have hz : 0 ≤ z := sub_nonneg.mpr hx'
  have hm : mass z = 10 - mass x := by simp [z, b.total]
  have hp : 0 < mass z := by linarith
  let p := (5 - mass x) / mass z
  have h₁ : 0 ≤ p := div_nonneg (sub_nonneg.mpr h) hp.le
  have h₂ : p * mass z = 5 - mass x := div_mul_cancel₀ _ hp.ne'
  have h₃ : (1 - p) * mass z = 5 := by linarith
  have h₄ : 0 < 1 - p := pos_of_mul_pos_left (by linarith : 0 < (1-p) * mass z) hp.le
  have hsum : x + p • z + (1 - p) • z = w := by funext i; simp [z]; ring
  have hx₁ := add_nonneg hx (scale_pos h₁ hz)
  have hz₁ := scale_pos h₄.le hz
  have h₅ := b.dense _ hx₁ ((le_add_of_nonneg_right hz₁).trans_eq hsum)
    (by rw [mass_add, mass_smul]; linarith)
  have h₆ := b.dense _ hz₁ ((le_add_of_nonneg_left hx₁).trans_eq hsum)
    (by rw [mass_smul]; linarith)
  rw [E_sum, E_smul_left, E_smul_left, E_smul_right] at h₅
  rw [E_smul_left, E_smul_right] at h₆
  have he : E G w w = E G x x + 2 * E G z x + E G z z := by
    have hw : x + z = w := by unfold z; rw [add_comm, sub_add_cancel]
    exact hw ▸ (E_sum G x z)
  have h₇ : 4 < p * (1 - p) * E G w w + (1 - p)^2 * E G x x := by
    rw [he]
    linarith only [mul_lt_mul_of_pos_left h₅ h₄, mul_le_mul_of_nonneg_left h₆.le h₁]
  have h₈ := mul_lt_mul_of_pos_right h₇ (sq_pos_of_pos hp)
  rw [show (p * (1 - p) * E G w w + (1 - p) ^ 2 * E G x x) * mass z ^ 2 =
      p * mass z * ((1 - p) * mass z) * E G w w + ((1 - p) * mass z)^2 * E G x x by ring,
    h₂, h₃, hm] at h₈
  linarith only [h₈]

/-- Two disjoint independent selections must pay both the profile cost
on their union and the opposite-sides cost. -/
lemma Bad.union_bound (b : Bad G w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ w)
    (ex : E G x x = 0) (ey : E G y y = 0)
    (mx : mass x < 5) (my : mass y < 5) :
    let t := min 5 (mass x + mass y)
    16 * (100 + (10 - t)^2) < 20 * (10 - t) * E G w w := by
  intro t
  have h₁ := b.opposite hx hy hxy ex ey mx my
  have h₂ : t ≤ mass (x + y) := by rw [mass_add]; exact min_le_right _ _
  have h₃ : 0 ≤ t := le_min (by norm_num) (add_nonneg (mass_nonneg hx) (mass_nonneg hy))
  obtain ⟨u, hu, hu', hmu⟩ := trim (add_nonneg hx hy) h₃ h₂
  have h₄ := b.profile hu (hu'.trans hxy) (hmu.trans_le (min_le_left 5 _))
  rw [hmu] at h₄
  have h₅ := E_le G hu hu hu' hu'
  rw [E_sum, E_comm G y x, ex, ey] at h₅
  linarith only [h₄, h₅, h₁]

lemma Bad.gt_sixteen (b : Bad G w) : 16 < E G w w := by
  have h := b.dense ((1/2 : ℝ) • w) (scale_pos (by norm_num) b.pos)
    (scale_le b.pos (by norm_num)) (by rw [mass_smul, b.total]; norm_num)
  rw [E_smul_left, E_smul_right] at h
  linarith

lemma Bad.upper (b : Bad G w) : E G w w < 40 := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (nb G w)
    (by have := nonempty_of_mass (show 0 < mass w by rw [b.total]; norm_num); exact univ_nonempty)
  have h := E_upper (G := G) (y := w) b.pos (a := nb G w i)
    fun j _ => hi j (mem_univ _)
  rw [b.total] at h; linarith [b.degree i]

/-- In particular, every edge gives the preceding union bound. -/
lemma Bad.edge_bound (b : Bad G w) {i j : V} (h : G.Adj i j) :
    let t := min 5 (nb G w i + nb G w j)
    16 * (100 + (10 - t)^2) < 20 * (10 - t) * E G w w := by
  have hs : near G w i + near G w j ≤ w := by
    intro k; simp only [Pi.add_apply, near]
    by_cases hi : G.Adj i k
    · simp [hi, not_triangle b.cf h hi]
    · by_cases hj : G.Adj j k
      · simp [hi, hj]
      · simpa [hi, hj] using (show 0 ≤ w k from b.pos k)
  exact b.union_bound (x := near G w i) (y := near G w j) (near_pos G b.pos _) (near_pos G b.pos _) hs (E_near b.cf _ _)
    (E_near b.cf _ _) (by rw [mass_near]; linarith [b.degree i])
    (by rw [mass_near]; linarith [b.degree j])

/-- One edge has endpoint degree sum at least twice the weighted average. -/
lemma Bad.large_edge (b : Bad G w) :
    ∃ i j, G.Adj i j ∧ E G w w / 5 ≤ nb G w i + nb G w j := by
  let r := E G w w
  have hr : 16 < r := b.gt_sixteen
  let p := fun i => w i * nb G w i
  have h₁ : r^2 / 10 ≤ E G p w := by
    have h : 0 ≤ ∑ i, w i * (nb G w i - r / 10)^2 :=
      sum_nonneg fun i _ => mul_nonneg (b.pos i) (sq_nonneg _)
    simp_rw [show ∀ i, w i * (nb G w i - r / 10)^2 =
        p i * nb G w i - (r/5) * (w i * nb G w i) + (r^2/100) * w i by
      intro i; dsimp [p]; ring] at h
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h
    change 0 ≤ E G p w - r/5 * r + r^2/100 * mass w at h
    rw [b.total] at h; linarith
  have h₂ : mass w * (r^2/100) ≤ ∑ i, w i * nb G p i := by
    change _ ≤ E G w p
    rw [E_comm, b.total]; linarith
  obtain ⟨i, hi⟩ := max_ge_mean (nb G p) b.pos (by rw [b.total]; norm_num) h₂
  let s := univ.filter (G.Adj i)
  have hs : s.Nonempty := by
    by_contra h
    have hz : nb G p i = 0 := by
      apply sum_eq_zero; intro j _; rw [if_neg (fun hj => h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)]
    nlinarith
  obtain ⟨j, hj, hj'⟩ := exists_max_image s (nb G w) hs
  have h₃ : nb G p i ≤ nb G w i * nb G w j := by
    rw [nb, nb, sum_mul]
    apply sum_le_sum; intro k _; split
    · rename_i hk; exact mul_le_mul_of_nonneg_left
        (hj' k (mem_filter.mpr ⟨mem_univ _, hk⟩)) (b.pos k)
    · simp
  refine ⟨i, j, (mem_filter.mp hj).2, ?_⟩
  change r/5 ≤ _
  have hi' := nb_pos G b.pos i
  have hj'' := nb_pos G b.pos j
  nlinarith [sq_nonneg (nb G w i - nb G w j)]

lemma Bad.lower_polynomial (b : Bad G w) (hr : E G w w ≤ 20) :
    29 * E G w w ^ 2 - 1650 * E G w w + 20000 < 0 := by
  obtain ⟨i, j, hij, ht⟩ := b.large_edge
  have hu := b.edge_bound hij
  let t := min 5 (nb G w i + nb G w j)
  let r := E G w w
  have h : r / 5 ≤ t := le_min (by change r ≤ 20 at hr; linarith) ht
  have hr₀ : 16 < r := b.gt_sixteen
  change 16 * (100 + (10 - t)^2) < 20 * (10 - t) * r at hu
  change 29 * r ^ 2 - 1650 * r + 20000 < 0
  linarith only [hu, mul_nonneg (sub_nonneg.mpr h)
    (show (0:ℝ) ≤ 29*r + 20*t - 400 by linarith)]

lemma Bad.lower (b : Bad G w) : 35/2 < E G w w := by
  by_contra! h
  have hp := b.lower_polynomial (by linarith)
  nlinarith [sq_nonneg (E G w w - 35/2)]

end Erdos128
