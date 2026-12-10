import FormalConjecturesUtil

/-! Dyadic blocks for pooling the two aligned prime markers. All index maps and supports
in these lemmas are independent of the signed discrepancy being estimated. -/

namespace MarkerBox32
open Finset Real Filter

abbrev Tag := ℕ × ℕ

def tag (p q : ℕ) : Tag := (Nat.log 2 p, Nat.log 2 q)

def edge (i : ℕ) : ℕ := 2^i

def tags (I J : Finset ℕ) : Finset Tag := (I.image (Nat.log 2)) ×ˢ (J.image (Nat.log 2))

def fiber (I : Finset ℕ) (i : ℕ) := I.filter (fun p ↦ Nat.log 2 p = i)

def clean (J : Finset ℕ) (j d : ℕ) := (fiber J j).filter (fun q ↦ ¬ q ∣ d)

@[simp] theorem edge_pos (i : ℕ) : 0 < edge i := by simp [edge]

@[simp] theorem mem_fiber {I : Finset ℕ} {p i : ℕ} : p ∈ fiber I i ↔ p ∈ I ∧ Nat.log 2 p = i := by
  simp [fiber]

@[simp] theorem mem_clean {J : Finset ℕ} {q j d : ℕ} :
    q ∈ clean J j d ↔ (q ∈ J ∧ Nat.log 2 q = j) ∧ ¬ q ∣ d := by simp [clean]

@[simp] theorem mem_tags {I J : Finset ℕ} {b : Tag} : b ∈ tags I J ↔
    (∃ p ∈ I, Nat.log 2 p = b.1) ∧ ∃ q ∈ J, Nat.log 2 q = b.2 := by
  simp [tags]

theorem tag_mem {p q : ℕ} {I J : Finset ℕ} (hp : p ∈ I) (hq : q ∈ J) : tag p q ∈ tags I J :=
  mem_tags.mpr ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩

/-- No mass moved from neighboring marker bands; the fiber is exactly its input intersected
with a half-open integral dyad. -/
theorem fiber_eq_Ico {I : Finset ℕ} (hI : ∀ p ∈ I, p ≠ 0) (i : ℕ) :
    fiber I i = I ∩ Ico (edge i) (2*edge i) := by
  ext p
  simp only [mem_fiber, mem_inter, mem_Ico]
  constructor
  · rintro ⟨hp, rfl⟩
    refine ⟨hp, Nat.pow_log_le_self _ (hI p hp), ?_⟩
    simpa [edge, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (b := 2) (by decide) p
  · rintro ⟨hp, lo, hi⟩
    refine ⟨hp, le_antisymm ?_ (Nat.le_log_of_pow_le (by decide) lo)⟩
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (hI p hp)
    simpa only [edge, Nat.pow_succ, Nat.mul_comm _ 2] using hi

theorem fiber_subset_Ico {I : Finset ℕ} (hI : ∀ p ∈ I, p ≠ 0) (i : ℕ) :
    fiber I i ⊆ Ico (edge i) (2 * edge i) := by rw [fiber_eq_Ico hI]; exact inter_subset_right

theorem card_fiber_le {I : Finset ℕ} (hI : ∀ p ∈ I, p ≠ 0) (i : ℕ) :
    (fiber I i).card ≤ edge i := by
  have h := card_le_card (fiber_subset_Ico hI i)
  rw [Nat.card_Ico] at h
  omega

theorem card_clean_le {J : Finset ℕ} (hJ : ∀ p ∈ J, p ≠ 0) (j d : ℕ) :
    (clean J j d).card ≤ edge j := (card_filter_le ..).trans (card_fiber_le hJ j)

/-- Sum over *actual* block supports; holds on every input, including an empty axis, and
for every signed summand, without first taking its norm. -/
theorem ungroup {R : Type*} [AddCommMonoid R] (I J : Finset ℕ) (f : Tag → ℕ → ℕ → R) :
    ∑ b ∈ tags I J, ∑ p ∈ fiber I b.1, ∑ q ∈ fiber J b.2, f b p q =
      ∑ p ∈ I, ∑ q ∈ J, f (tag p q) p q := by
  classical
  rw [tags, sum_product]
  let V (p : ℕ) := ∑ q ∈ J, f (tag p q) p q
  calc
    _ = ∑ i ∈ I.image (Nat.log 2), ∑ p ∈ fiber I i, V p := by
      apply sum_congr rfl; intro i _
      dsimp only []
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl; intro p hp
      have hi := (mem_fiber.mp hp).2
      calc
        _ = ∑ j ∈ J.image (Nat.log 2), ∑ q ∈ fiber J j, f (tag p q) p q := by
          apply sum_congr rfl; intro j _
          apply sum_congr rfl; intro q hq
          rw [show tag p q = (i, j) from Prod.ext hi (mem_fiber.mp hq).2]
        _ = V p := sum_fiberwise_of_maps_to (fun q hq ↦ mem_image_of_mem _ hq) _
    _ = _ := sum_fiberwise_of_maps_to (fun p hp ↦ mem_image_of_mem _ hp) _

/-- Fubini for the enlarged minorants. `ds b` and its signed weight can depend on the
whole box. The only marker-specific deletion needed is `q ∤ d`; at fixed d it is a
separate mask on the Q axis. -/
theorem ungroup_clean {R : Type*} [AddCommMonoid R] (I J : Finset ℕ) (ds : Tag → Finset ℕ)
    (f : Tag → ℕ → ℕ → ℕ → R) :
    ∑ b ∈ tags I J, ∑ d ∈ ds b, ∑ p ∈ fiber I b.1, ∑ q ∈ clean J b.2 d, f b d p q =
      ∑ p ∈ I, ∑ q ∈ J, ∑ d ∈ ds (tag p q) with ¬q ∣ d, f (tag p q) d p q := by
  classical
  simp only [clean, sum_filter]
  convert ungroup I J (fun b p q ↦ ∑ d ∈ ds b, if ¬q ∣ d then f b d p q else 0) using 1
  apply sum_congr rfl; intro b _
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]

/-- Raw (not normalized) harmonic mass of aligned marker pairs. Arbitrary marker
weights may be zero, e.g. a cast of an alignment indicator. -/
theorem harmonic_factor (I J : Finset ℕ) (a c : ℕ → ℝ) :
    ∑ b ∈ tags I J, ∑ p ∈ fiber I b.1, ∑ q ∈ fiber J b.2, a p*c q =
      (∑ p ∈ I, a p)*(∑ q ∈ J, c q) := by
  rw [ungroup, sum_mul]
  simp only [mul_sum]

/-- Aggregate a pointwise gain per ordered pair, without losing its common coefficient or
requiring its sign for small heights. -/
theorem lower_pairs (I J : Finset ℕ) (G : Tag → ℕ → ℕ → ℝ) (γ : ℝ)
    (hG : ∀ p ∈ I, ∀ q ∈ J, γ * (1/(p : ℝ)) * (1/(q : ℝ)) ≤ G (tag p q) p q) :
    γ * (∑ p ∈ I, 1/(p : ℝ)) * (∑ q ∈ J, 1/(q : ℝ)) ≤
      ∑ b ∈ tags I J, ∑ p ∈ fiber I b.1, ∑ q ∈ fiber J b.2, G b p q := by
  rw [ungroup, Finset.mul_sum I, sum_mul]
  simp_rw [mul_sum]
  exact sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ hG p hp q hq

/-- The common level and endpoint used for a whole marker box. -/
noncomputable def level (X H : ℝ) (b : Tag) : ℝ :=
  X * H^(1/100 : ℝ) / (4*(edge b.1:ℝ)*(edge b.2:ℝ))

def cutoff (b : Tag) : ℕ := 2 * edge b.2

end MarkerBox32
