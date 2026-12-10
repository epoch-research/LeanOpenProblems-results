import FormalConjecturesUtil

/-! # Contiguous AP parametrizations of simultaneous digit fibers -/

namespace Erdos138.FiberShape
open Finset

/-- Membership in a finite arithmetic progression, between two of its points, is given
by divisibility by its stride. -/
private theorem between {a s l x y t : ℕ} (hs : 0 < s)
    (hx : ∃ j < l, x = a+j*s) (hy : ∃ j < l, y = a+j*s) (hxt : x ≤ t) (hty : t ≤ y) :
    (∃ j < l, t = a+j*s) ↔ s ∣ t-x := by
  obtain ⟨j,hj,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [Nat.add_sub_add_left]
    exact Nat.dvd_sub (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
  · rintro ⟨u,hu⟩
    have ht : t = a + (j+u)*s := by rw [add_mul, Nat.mul_comm u s, ← Nat.add_assoc, ← hu]; omega
    rw [ht] at hty
    have hju : j+u ≤ g := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hty) hs
    exact ⟨j+u, hju.trans_lt hg, ht⟩

/-- Simultaneously intersect arbitrary one-dimensional arithmetic progressions and the
sampling interval. The resulting finite set (even if empty) has an affine parametrization
whose length is exactly its cardinality. -/
theorem intersection {ι : Type*} [Fintype ι] (T : Finset ℕ) (k : ℕ) (a s l : ι → ℕ)
    (hs : ∀ i, 0 < s i)
    (hT : ∀ t, t ∈ T ↔ t < k ∧ ∀ i, ∃ j < l i, t = a i+j*s i) :
    ∃ x h : ℕ, 0 < h ∧ ∀ t, t ∈ T ↔ ∃ j < T.card, t = x+j*h := by
  classical
  by_cases hne : T.Nonempty
  · let x := T.min' hne
    let y := T.max' hne
    have hx : x ∈ T := T.min'_mem _
    have hy : y ∈ T := T.max'_mem _
    have hxle {t} (ht : t ∈ T) : x ≤ t := T.min'_le t ht
    have hley {t} (ht : t ∈ T) : t ≤ y := T.le_max' t ht
    have hxA := (hT x).1 hx
    have hyA := (hT y).1 hy
    let H := univ.lcm s
    have hH : 0 < H := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ ↦ (hs i).ne'))
    have to_bounds (t : ℕ) : t ∈ T ↔ x ≤ t ∧ t ≤ y ∧ H ∣ t-x := by
      constructor
      · intro ht
        have hl := hxle ht
        have hr := hley ht
        refine ⟨hl,hr,Finset.lcm_dvd_iff.mpr (fun i _ ↦ ?_)⟩
        exact (between (hs i) (hxA.2 i) (hyA.2 i) hl hr).mp (((hT t).mp ht).2 i)
      · rintro ⟨hl,hr,hdv⟩
        apply (hT t).mpr
        refine ⟨hr.trans_lt hyA.1, fun i ↦ (between (hs i) (hxA.2 i) (hyA.2 i) hl hr).mpr ?_⟩
        exact (Finset.dvd_lcm (f:=s) (mem_univ i)).trans hdv
    let run := (y-x)/H+1
    have hrun (t : ℕ) : t ∈ T ↔ ∃ j < run, t = x+j*H := by
      rw [to_bounds]; constructor
      · rintro ⟨hl,hr,z,hz⟩
        refine ⟨z, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hH).mpr ?_), ?_⟩
        · rw [Nat.mul_comm, ← hz]; omega
        · rw [Nat.mul_comm, ← hz]; omega
      · rintro ⟨j,hj,rfl⟩
        have hmul : j*H ≤ y-x := (Nat.le_div_iff_mul_le hH).mp (Nat.le_of_lt_succ hj)
        refine ⟨Nat.le_add_right .., ?_, ?_⟩
        · have := hxle hy; omega
        · simp
    have himage : T = (range run).image (fun j ↦ x+j*H) := by
      ext t
      simp only [mem_image, mem_range, hrun, eq_comm]
    have hh : T.card = run := by
      rw [himage, card_image_of_injective, card_range]
      intro u v huv
      exact Nat.eq_of_mul_eq_mul_right hH (Nat.add_left_cancel huv)
    exact ⟨x,H,hH,fun t ↦ hh ▸ hrun t⟩
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact ⟨0,1,by decide, by simp⟩

/-- A Fin-indexed fiber form, useful when words are sampled at `Fin k`. -/
theorem intersection_fin {ι : Type*} [Fintype ι] {k : ℕ} (T : Finset (Fin k)) (a s l : ι → ℕ)
    (hs : ∀ i, 0 < s i)
    (hT : ∀ t : Fin k, t ∈ T ↔ ∀ i, ∃ j < l i, t.val = a i+j*s i) :
    ∃ x h : ℕ, 0 < h ∧
      (∀ t : Fin k, t ∈ T ↔ ∃ j < T.card, t.val = x+j*h) ∧
      ∀ j < T.card, x+j*h < k := by
  classical
  let S := T.image Fin.val
  have hcard : S.card = T.card := Finset.card_image_of_injective _ Fin.val_injective
  have hS (t : ℕ) : t ∈ S ↔ t < k ∧ ∀ i, ∃ j < l i, t = a i+j*s i := by
    constructor
    · rintro ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact ⟨u.isLt,(hT u).mp hu⟩
    · rintro ⟨ht,ha⟩
      exact mem_image.mpr ⟨⟨t,ht⟩, (hT _).mpr ha, rfl⟩
  obtain ⟨x,h,hpos,hrep⟩ := intersection S k a s l hs hS
  simp_rw [hcard] at hrep
  refine ⟨x,h,hpos,fun t ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← hrep, hS, hT, and_iff_right t.isLt]
  · exact ((hS _).mp ((hrep _).mpr ⟨j,hj,rfl⟩)).1

/-- A simultaneous cell of quantized digit readings.  The single-digit input is exactly
the first two output clauses of `DigitGeometry.digit_hit_shape` (with `p = S`). -/
theorem digits {ι : Type*} [Fintype ι] {S k : ℕ} (hkS : k ≤ S)
    (offset step : ℕ) (den target : ι → ℕ)
    (hsingle : ∀ i, ∃ x s l : ℕ, 0 < s ∧ ∀ t,
      (t < S ∧ (offset + t * step) / den i % S = target i) ↔ ∃ j < l, t = x+j*s) :
    let T : Finset (Fin k) := univ.filter (fun t => ∀ i, (offset+t.val*step)/den i%S=target i)
    ∃ x h : ℕ, 0 < h ∧
      (∀ t : Fin k, t ∈ T ↔ ∃ j < T.card, t.val=x+j*h) ∧
      ∀ j < T.card, x+j*h < k := by
  classical
  choose x s l hs ht using hsingle
  dsimp only
  apply intersection_fin _ x s l hs
  intro t
  simp only [mem_filter, mem_univ, true_and]
  apply forall_congr' (fun i ↦ ?_)
  exact (and_iff_right (t.isLt.trans_le hkS)).symm.trans (ht i _)

end Erdos138.FiberShape

#print axioms Erdos138.FiberShape.digits
