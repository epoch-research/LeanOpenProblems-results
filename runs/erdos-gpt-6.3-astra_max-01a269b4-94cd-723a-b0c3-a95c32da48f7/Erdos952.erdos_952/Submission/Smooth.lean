import Submission.StartData
/-! Enlarge a single residue to the reductions of a small box, to detect near hits. -/
noncomputable section
namespace Moat.Start
open Finset
open scoped BigOperators

/-- Within the band the translated image of the box is small enough to give
all its residues the full test height. Outside the band use the empty set. -/
private theorem box_tests {j b n : ℕ} {I : Finset SP} (hI : Band j I)
    (hb : b + 2*n + 4 ≤ j) (c : (i : SP) → F i) :
    ∃ f : Tests b, ∀ i ∈ I, ∀ x : GaussianInt, Box x (2^n) → f i (red i x - c i) = E b := by
  let r : ℕ := 2^n
  let B := Icc (-(r:ℤ)) r
  have hB : B.card ≤ 2^(n+2) := by
    have hr : 0 < r := by unfold r; positivity
    rw [pow_add]
    change B.card ≤ r * 4
    unfold B
    rw [Int.card_Icc]
    omega
  let A (i : SP) : Finset (F i) := if i ∈ I then
    (B ×ˢ B).image (fun a ↦ red i ⟨a.1, a.2⟩ - c i) else ∅
  have hm (i : SP) : ((A i).card:ℝ) * E b ≤ i.p := by
    by_cases hi : i ∈ I
    · have hc : (A i).card ≤ 2^(n+2) * 2^(n+2) := by
        unfold A
        rw [if_pos hi]
        refine card_image_le.trans ?_
        rw [card_product]
        exact Nat.mul_le_mul hB hB
      rw [← pow_add] at hc
      refine (mul_le_mul_of_nonneg_right (nat_E hc) (E_nonneg _)).trans (le_trans ?_ (hI.lo hi))
      rw [E_mul, E_le]; omega
    · simp [A, hi]
  let f : Tests b := fun i ↦
    { val := fun a ↦ if a ∈ A i then E b else 0
      lo := by intro a; split <;> simp
      hi := by intro a; split <;> simp
      mass := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        exact hm i }
  refine ⟨f, fun i hi x hx ↦ ?_⟩
  have ha : red i x - c i ∈ A i := by
    unfold A
    rw [if_pos hi]
    refine mem_image.mpr ⟨(x.re, x.im), ?_, rfl⟩
    simp only [mem_product, B, mem_Icc, r]
    unfold Box at hx
    omega
  exact if_pos ha

theorem smooth {K j h l u q b : ℕ} {I : Finset SP} {z : Path}
    (sc : Scale K j h) (hI : Band j I) (w : Walk K (2^l) z)
    (hul : u ≤ l) (hq : q ≤ u) (hb : b+2*q+2*h+10 ≤ j)
    {t : ℕ} (ht : t ∈ times l) :
    ∃ f : Tests b, ∀ i ∈ I,
      E ((b:ℤ)+q-j-1) * peak u z (dot j) i t ≤ 𝔼 s ∈ blk u t, f i (pos z i s) := by
  choose c hc using fun i : SP ↦ peak_choice u z (dot j) i t
  obtain ⟨f, hf⟩ := box_tests (n := q+h) (b := b) hI (by omega) c
  refine ⟨f, fun i hi ↦ ?_⟩
  rw [← hc i, ← avg_blk_nested hq t, mul_expect]
  refine expect_le_expect fun s hs ↦ ?_
  have hs' := blk_times hul ht hs
  by_cases hit : ∃ v ∈ blk q s, c i + pos z i v = 0
  · obtain ⟨v, hv, he⟩ := hit
    have hv' := blk_times (hq.trans hul) hs' hv
    have hbox : Box (z s - z v) (2^(q+h)) := by
      refine (w.lip s v (times_mem.mp hs') (times_mem.mp hv')).mono ?_
      rw [pow_add, mul_comm K, Nat.dist_comm]
      exact Nat.mul_le_mul (blk_dist hv).le sc.Kle
    have hpos : red i (z s - z v) - c i = pos z i s := by
      rw [map_sub]
      change pos z i s - pos z i v - c i = pos z i s
      rw [sub_sub, add_comm, he, sub_zero]
    have hval := hf i hi _ hbox
    rw [hpos] at hval
    rw [hval]
    have hd := dot_small sc w (hI i hi).1 (hq.trans hul) (by omega) hs' (c i)
    refine (mul_le_mul_of_nonneg_left hd (E_nonneg _)).trans ?_
    rw [E_mul, E_le]; omega
  · have hz : (𝔼 v ∈ blk q s, dot j i (c i + pos z i v)) = 0 := by
      refine expect_eq_zero fun v hv ↦ ?_
      have hn : c i + pos z i v ≠ 0 := fun he ↦ hit ⟨v, hv, he⟩
      simp [dot, hn]
    rw [hz, mul_zero]
    exact (f i).lo _
end Moat.Start
