import Submission.Finite

/-! Dyadic blocks and uniform sampling of pairs within blocks. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {l u v t x : ℕ}

theorem mem_blk : x ∈ blk u t ↔ x / 2^u = t / 2^u := by
  have hp : 0 < (2:ℕ)^u := by positivity
  rw [blk, mem_Ico, Nat.div_eq_iff hp]
  omega

theorem self_blk (u t : ℕ) : t ∈ blk u t := mem_blk.mpr rfl

theorem blk_ne (u t : ℕ) : (blk u t).Nonempty := ⟨t, self_blk u t⟩

@[simp] theorem blk_card (u t : ℕ) : (blk u t).card = 2^u := by simp [blk]

@[simp] theorem blk_zero (t : ℕ) : blk 0 t = {t} := by
  ext x
  simp [mem_blk]

theorem blk_eq (hx : x ∈ blk u t) : blk u x = blk u t := by
  unfold blk
  rw [mem_blk.mp hx]

theorem blk_sub (hu : u ≤ v) (hx : x ∈ blk v t) : blk u x ⊆ blk v t := by
  intro y hy
  refine mem_blk.mpr (Eq.trans ?_ (mem_blk.mp hx))
  obtain ⟨k, hk⟩ := pow_dvd_pow (2:ℕ) hu
  rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, mem_blk.mp hy]

theorem blk_all (ht : t ∈ times l) : blk l t = times l := by
  ext x
  rw [mem_blk, Nat.div_eq_of_lt (times_mem.mp ht), Nat.div_eq_zero_iff_lt (by positivity), times_mem]

theorem blk_times (hu : u ≤ l) (ht : t ∈ times l) : blk u t ⊆ times l := by
  simpa only [blk_all ht] using blk_sub hu (self_blk l t)

private theorem blk_cell_of_subset {S : Finset ℕ} (hs : blk u t ⊆ S) :
    blk u t = cell S (fun s ↦ s / 2^u) t := by
  ext x
  simp only [cell, mem_filter, ← mem_blk]
  exact ⟨fun hx ↦ ⟨hs hx, hx⟩, And.right⟩

theorem blk_cell (hu : u ≤ l) (ht : t ∈ times l) :
    blk u t = cell (times l) (fun s ↦ s / 2^u) t := blk_cell_of_subset (blk_times hu ht)

theorem blk_dist (hx : x ∈ blk u t) : x.dist t < 2^u := by
  have ht := self_blk u t
  simp only [blk, mem_Ico] at hx ht
  unfold Nat.dist
  omega

theorem avg_blk (hu : u ≤ l) (f : ℕ → ℝ) :
    (𝔼 t ∈ times l, 𝔼 s ∈ blk u t, f s) = (𝔼 s ∈ times l, f s) := by
  refine Eq.trans ?_ (avg_cell (times l) (fun s ↦ s / 2^u) f)
  exact expect_congr rfl fun t ht ↦ by rw [blk_cell hu ht]

theorem avg_blk_nested (hu : u ≤ v) (t : ℕ) (f : ℕ → ℝ) :
    (𝔼 s ∈ blk v t, 𝔼 a ∈ blk u s, f a) = (𝔼 a ∈ blk v t, f a) := by
  refine Eq.trans ?_ (avg_cell (blk v t) (fun s ↦ s / 2^u) f)
  exact expect_congr rfl fun s hs ↦ by rw [blk_cell_of_subset (blk_sub hu hs)]

theorem avg_blk_comm (hu : u ≤ l) (f : ℕ → ℕ → ℝ) :
    (𝔼 t ∈ times l, 𝔼 s ∈ blk u t, f t s) = (𝔼 t ∈ times l, 𝔼 s ∈ blk u t, f s t) := by
  refine Eq.trans ?_ ((cell_pair_comm (times l) (fun s ↦ s / 2^u) f).trans ?_) <;>
    exact expect_congr rfl fun t ht ↦ by rw [blk_cell hu ht]

def start (u t : ℕ) := t / 2^u * 2^u

private theorem mem_blk_offset : x ∈ blk u t ↔ ∃ a ∈ times u, start u t + a = x := by
  simp only [blk, mem_Ico, times_mem, start]
  constructor
  · intro hx
    exact ⟨x - t / 2^u * 2^u, by omega, by omega⟩
  · rintro ⟨a, ha, rfl⟩
    omega

theorem avg_blk_shift (u t : ℕ) (f : ℕ → ℝ) :
    (𝔼 s ∈ blk u t, f s) = (𝔼 a ∈ times u, f (start u t + a)) := by
  symm
  exact expect_nbij (start u t + ·) (fun a ha ↦ mem_blk_offset.mpr ⟨a, ha, rfl⟩)
    (fun _ _ ↦ rfl) (fun _ _ _ _ h ↦ Nat.add_left_cancel h) (fun _ hs ↦ mem_blk_offset.mp hs)

theorem start_le (hu : u ≤ l) (ht : t ∈ times l) : start u t + 2^u ≤ 2^l := by
  have hp : 0 < (2:ℕ)^u := by positivity
  have ha : 2^u - 1 ∈ times u := times_mem.mpr (by omega)
  have hx : start u t + (2^u - 1) ∈ blk u t := mem_blk_offset.mpr ⟨_, ha, rfl⟩
  have := times_mem.mp (blk_times hu ht hx)
  omega

theorem in_blk_shift (hx : x ∈ times u) (t : ℕ) : start u t+x ∈ blk u t :=
  mem_blk_offset.mpr ⟨x, hx, rfl⟩

private theorem dvd_start (hv : v ≤ u) (t : ℕ) : 2^v ∣ start u t :=
  dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) _

theorem start_lower (hv : v ≤ u) (t x : ℕ) :
    start v (start u t + x) = start u t + start v x := by
  change (start u t + x) / 2^v * 2^v = start u t + x / 2^v * 2^v
  rw [Nat.add_div_of_dvd_right (dvd_start hv t), Nat.add_mul, Nat.div_mul_cancel (dvd_start hv t)]

theorem avg_blk_shift_lower (hv : v ≤ u) (t x : ℕ) (f : ℕ → ℝ) :
    (𝔼 s ∈ blk v (start u t + x), f s) = (𝔼 a ∈ blk v x, f (start u t+a)) := by
  rw [avg_blk_shift, avg_blk_shift, start_lower hv]
  simp only [add_assoc]

theorem mem_blk_shift (hv : v ≤ u) (t x s : ℕ) :
    start u t+s ∈ blk v (start u t+x) ↔ s ∈ blk v x := by
  simp only [mem_blk, Nat.add_div_of_dvd_right (dvd_start hv t), Nat.add_left_cancel_iff]

/-- Pair sample for transport. -/
def pairs (l u : ℕ) := ((times l) ×ˢ (times l)).filter (fun a ↦ a.2 ∈ blk u a.1)

theorem pairs_mem (hu : u ≤ l) {t s : ℕ} : (t,s) ∈ pairs l u ↔ t ∈ times l ∧ s ∈ blk u t := by
  simp only [pairs, mem_filter, mem_product]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨ht, hs⟩ ↦ ⟨⟨ht, blk_times hu ht hs⟩, hs⟩⟩

theorem pairs_ne (hu : u ≤ l) : (pairs l u).Nonempty := by
  obtain ⟨t, ht⟩ := times_ne l
  exact ⟨(t,t), (pairs_mem hu).mpr ⟨ht, self_blk u t⟩⟩

theorem avg_pairs (hu : u ≤ l) (f : ℕ × ℕ → ℝ) :
    (𝔼 a ∈ pairs l u, f a) = (𝔼 t ∈ times l, 𝔼 s ∈ blk u t, f (t,s)) := by
  symm
  simp_rw [avg_blk_shift]
  rw [← expect_product']
  refine expect_nbij (fun p ↦ (p.1, start u p.1 + p.2)) ?_ (fun _ _ ↦ rfl) ?_ ?_
  · rintro ⟨t,x⟩ h
    obtain ⟨ht, hx⟩ := mem_product.mp h
    exact (pairs_mem hu).mpr ⟨ht, in_blk_shift hx t⟩
  · rintro ⟨t,x⟩ _ ⟨t',x'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [Nat.add_left_cancel h]
  · rintro ⟨t,s⟩ h
    obtain ⟨ht, hs⟩ := (pairs_mem hu).mp h
    obtain ⟨x, hx, rfl⟩ := mem_blk_offset.mp hs
    exact ⟨(t,x), mem_product.mpr ⟨ht, hx⟩, rfl⟩

/-- Express conditioning by two unconditional probabilities. This also works for empty cells. -/
private theorem law_cell_ratio {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset ι} (hs : S.Nonempty) (X : ι → α) (Y : ι → β) (a : ι) (b : β) :
    law (cell S X a) Y b =
      (𝔼 t ∈ S, if X t = X a ∧ Y t = b then (1:ℝ) else 0) /
      (𝔼 t ∈ S, if X t = X a then (1:ℝ) else 0) := by
  have h : (S.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hs)).ne'
  rw [avg_ind, avg_ind, div_div_div_cancel_right₀ h, law, cell, filter_filter]

private theorem proj_cell_law (hu : u ≤ l) (p : ℕ × ℕ → ℕ)
    (hp : ∀ f : ℕ → ℝ, (𝔼 w ∈ pairs l u, f (p w)) = (𝔼 t ∈ times l, f t))
    {α β : Type*} [DecidableEq α] [DecidableEq β] (X : ℕ → α) (Y : ℕ → β) (a : ℕ × ℕ) :
    law (cell (pairs l u) (fun w ↦ X (p w)) a) (fun w ↦ Y (p w)) = law (cell (times l) X (p a)) Y := by
  funext b
  rw [law_cell_ratio (pairs_ne hu), law_cell_ratio (times_ne l)]
  exact congrArg₂ (· / ·) (hp fun t ↦ if X t = X (p a) ∧ Y t = b then 1 else 0)
    (hp fun t ↦ if X t = X (p a) then 1 else 0)

theorem fst_cell_law (hu : u ≤ l) {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : ℕ → α) (Y : ℕ → β) (a : ℕ × ℕ) :
    law (cell (pairs l u) (fun w ↦ X w.1) a) (fun w ↦ Y w.1) = law (cell (times l) X a.1) Y := by
  refine proj_cell_law hu Prod.fst ?_ X Y a
  intro f
  rw [avg_pairs hu]
  exact expect_congr rfl fun t _ ↦ expect_const (blk_ne u t) (f t)

theorem snd_cell_law (hu : u ≤ l) {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : ℕ → α) (Y : ℕ → β) (a : ℕ × ℕ) :
    law (cell (pairs l u) (fun w ↦ X w.2) a) (fun w ↦ Y w.2) = law (cell (times l) X a.2) Y := by
  refine proj_cell_law hu Prod.snd ?_ X Y a
  intro f
  rw [avg_pairs hu]
  exact avg_blk hu f

end Moat
