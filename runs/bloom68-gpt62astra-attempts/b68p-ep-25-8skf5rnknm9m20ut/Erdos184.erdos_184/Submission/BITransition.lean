import Submission.BIBlocks
import Submission.BIMatching

/-! The permutation pairing each incoming edge to an outgoing edge at its head. -/
namespace EG184.BI
open Finset

/-- The color orients each edge, and its head determines which local shift to use. -/
theorem transition {D I J : Type*} [Fintype D] [Fintype I] [Fintype J]
    (x : D → I) (y : D → J) (u : I → ℕ) (v : J → ℕ)
    (rows : Blocks x (v ∘ y)) (cols : Blocks y (u ∘ x)) :
    ∃ (p : Equiv.Perm D) (src : D → ℕ), (∀ e, p e ≠ e) ∧
      (∀ e, s(src e,src (p e)) = s(u (x e),v (y e))) ∧
      (univ.filter fun e => src (p (p e)) < src e).card ≤ Fintype.card I + Fintype.card J := by
  classical
  obtain ⟨col, hl, hr⟩ := pairColor rows.edge cols.edge
  obtain ⟨L, hL⟩ := rows.recolor col hl
  obtain ⟨R, hR⟩ := cols.recolor col hr
  let step (e : D) := if col e then R.shift e else L.shift e
  have hflip (e : D) : col (step e) = !(col e) := by
    cases h : col e <;> simp [step, h, L.shift_color hL, R.shift_color hR]
  have hinj : Function.Injective step := by
    intro a b he
    have hc : col a = col b := Bool.not_injective ((hflip a).symm.trans ((congrArg col he).trans (hflip b)))
    cases h : col b with
    | false => exact L.shift.injective (by simpa [step, hc, h] using he)
    | true => exact R.shift.injective (by simpa [step, hc, h] using he)
  let p := Equiv.ofBijective step (Finite.injective_iff_bijective.mp hinj)
  let src (e : D) := if col e then u (x e) else v (y e)
  let dst (e : D) := if col e then v (y e) else u (x e)
  have hsrc (e : D) : src (step e) = dst e := by
    cases h : col e <;> simp [src, dst, h, step, L.shift_color hL, R.shift_color hR, L.shift_site, R.shift_site]
  refine ⟨p, src, ?_, ?_, ?_⟩
  · intro e he
    have hh : col e = !(col e) := (congrArg col he).symm.trans (hflip e)
    cases h : col e <;> simp [h] at hh
  · intro e
    change s(src e, src (step e)) = _
    rw [hsrc]; cases h : col e <;> simp [src, dst, h, Sym2.eq_swap]
  · let mid (e : D) : I ⊕ J := if col e then Sum.inr (y e) else Sum.inl (x e)
    let bad := univ.filter fun e => src (step (step e)) < src e
    change bad.card ≤ _
    rw [← Fintype.card_sum, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn mid (fun _ _ => mem_univ _)
    intro a ha b hb hm
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    change src (step (step a)) < src a at ha'
    change src (step (step b)) < src b at hb'
    rw [hsrc] at ha' hb'
    cases ca : col a <;> cases cb : col b <;> simp [mid, ca, cb] at hm
    · apply L.eq_of_descents hL hm (ca.trans cb.symm)
      · simpa [dst, src, L.shift_color hL, ca, step] using ha'
      · simpa [dst, src, L.shift_color hL, cb, step] using hb'
    · apply R.eq_of_descents hR hm (ca.trans cb.symm)
      · simpa [dst, src, R.shift_color hR, ca, step] using ha'
      · simpa [dst, src, R.shift_color hR, cb, step] using hb'

end EG184.BI
