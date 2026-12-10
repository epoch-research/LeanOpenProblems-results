import Submission.FrameCongruence

/-!
# Lifting the primitive frame congruences to a finite signed box

All estimates apply to arbitrary row subfamilies and require only an upper size for the
box and an upper atom. `key_bad_card` handles fixed external moduli even if the prime
factors are much larger than the radius.
-/

noncomputable section
namespace Erdos773.FrameBox
open Finset Erdos773.FrameCongruence
open scoped BigOperators

abbrev Row := ℤ × ℤ

/-- Sup radius box for unwrapped short parameters. -/
def box (H : ℕ) : Finset ℤ := Icc (-(H:ℤ)) H
@[simp] theorem card_box (H : ℕ) : (box H).card = 2*H+1 := by
  rw [box, Int.card_Icc]; omega

/-- Signed frame-product modulus. -/
def key (u : Row) : ℕ := (F u.1 u.2).natAbs

/-- Primitive input as tested in the finite CRT mask. -/
def Good (u : Row) : Prop := IsCoprime u.1 u.2 ∧ u.1 % 2 ≠ u.2 % 2

def modRows (U : Finset Row) (r : ℕ) := U.filter (fun u ↦ r ∣ key u)

/-- A single residue column. -/
def col (H r : ℕ) (b : ZMod r) : Finset ℤ := (box H).filter (fun x ↦ (x:ZMod r) = b)

private theorem cast_eq_of_shift {x y : ℤ} {r H : ℕ} (hx : x ∈ box H) (hy : y ∈ box H)
    (h : (x:ZMod r) = y) : (((x+H).toNat : ℕ):ZMod r) = (y+H).toNat := by
  rw [box, mem_Icc] at hx hy
  have hx' : ((x+H).toNat : ℤ) = x+H := by omega
  have hy' : ((y+H).toNat : ℤ) = y+H := by omega
  have he := congrArg (fun t : ZMod r ↦ t + (H:ZMod r)) h
  rw [← Int.cast_natCast (R := ZMod r) (x+H).toNat, ← Int.cast_natCast (R := ZMod r) (y+H).toNat, hx', hy', Int.cast_add, Int.cast_add]
  simpa only [Int.cast_natCast] using he

/-- Number of hits of ANY fixed residue in the signed interval. -/
theorem card_col (H r : ℕ) (b : ZMod r) : (col H r b).card ≤ 2*H/r+1 := by
  classical
  rw [← card_range (2*H/r+1)]
  refine card_le_card_of_injOn (fun x : ℤ ↦ (x+H).toNat / r) ?_ ?_
  · intro x hx
    obtain ⟨hx', _⟩ := mem_filter.mp hx
    rw [box, mem_Icc] at hx'
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : (x+H).toNat ≤ 2*H))
  · intro x hx y hy he
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := mem_filter.mp hy
    have hm : (x+H).toNat % r = (y+H).toNat % r :=
      (ZMod.natCast_eq_natCast_iff _ _ r).mp (cast_eq_of_shift hx' hy' (hx''.trans hy''.symm))
    change (x+H).toNat / r = (y+H).toNat / r at he
    have h₁ := Nat.mod_add_div (x+H).toNat r
    rw [hm, he, Nat.mod_add_div] at h₁
    rw [box, mem_Icc] at hx' hy'
    omega

/-- Lift any good residue-pair list, counting both integer quotients independently. -/
theorem card_residue_rows (U : Finset Row) (H r : ℕ) (T : Finset (ZMod r × ZMod r))
    (hbox : U ⊆ box H ×ˢ box H) (hres : ∀ u ∈ U, ((u.1:ZMod r),(u.2:ZMod r)) ∈ T) :
    U.card ≤ (2*H/r+1)^2 * T.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hres
  intro t _
  have hsub : (U.filter (fun u ↦ ((u.1:ZMod r),(u.2:ZMod r)) = t)) ⊆ col H r t.1 ×ˢ col H r t.2 := by
    intro u hu
    obtain ⟨hs,he⟩ := mem_filter.mp hu
    obtain ⟨hx, hy⟩ := mem_product.mp (hbox hs)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx, congrArg Prod.fst he⟩,
      mem_filter.mpr ⟨hy, congrArg Prod.snd he⟩⟩
  exact (card_le_card hsub).trans (by rw [card_product, sq]; exact Nat.mul_le_mul (card_col ..) (card_col ..))

theorem modRows_card_le (U : Finset Row) {H r : ℕ} (hr : 0 < r) (hb : U ⊆ box H ×ˢ box H)
    (hg : ∀ u ∈ U, Good u) : (modRows U r).card ≤ (2*H/r+1)^2 * (r.divisors.card^3*r) := by
  have : NeZero r := ⟨hr.ne'⟩
  apply (card_residue_rows (modRows U r) H r (goodResid r) (subset_trans (filter_subset ..) hb) ?_).trans
    (Nat.mul_le_mul_left _ (card_goodResid_le_divisors r))
  intro u hu
  obtain ⟨hU,hD⟩ := mem_filter.mp hu
  obtain ⟨hc, hp⟩ := hg u hU
  exact mem_goodResid_of_dvd hc hp (Int.natCast_dvd.mpr hD)

/-- Convenient for the overlap estimate: explicit local density without division by `r`. -/
theorem mul_modRows_card_le (U : Finset Row) {H r : ℕ} (hr : 0 < r) (hb : U ⊆ box H ×ˢ box H)
    (hg : ∀ u ∈ U, Good u) : r * (modRows U r).card ≤ (2*H+r)^2 * r.divisors.card^3 := by
  have hm : (2*H/r+1)*r ≤ 2*H+r := by nlinarith only [Nat.div_mul_le_self (2*H) r]
  calc
    _ ≤ r*((2*H/r+1)^2*(r.divisors.card^3*r)) := Nat.mul_le_mul_left _ (modRows_card_le U hr hb hg)
    _ = ((2*H/r+1)*r)^2 * r.divisors.card^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)

private theorem card_graph (S : Finset Row) (H p : ℕ) (s : ZMod p) (hb : S ⊆ box H ×ˢ box H)
    (hs : ∀ z ∈ S, (z.1 : ZMod p) = s*z.2) : S.card ≤ (2*H/p+1)*(2*H+1) := by
  rw [← card_box H]
  apply card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun z hz ↦ (mem_product.mp (hb hz)).2)
  intro y _
  apply (card_le_card_of_injOn (t := col H p (s*y)) Prod.fst ?_ ?_).trans (card_col ..)
  · intro z hz
    obtain ⟨hU, hy⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp (hb hU)).1, hy ▸ hs z hU⟩
  · intro z hz w hw he
    exact Prod.ext he ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)

/-- Prime singletons of *arbitrary* height: only one coordinate quotient is paid. -/
theorem prime_modRows_card_le (U : Finset Row) {H p : ℕ} (hp : p.Prime) (hb : U ⊆ box H ×ˢ box H) :
    (modRows U p).card ≤ 6*(2*H/p+1)*(2*H+1) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let L (s : ZMod p) := U.filter fun z ↦ (z.1 : ZMod p) = s*z.2
  let A := U.filter fun z ↦ (z.1 : ZMod p) = 0
  let B := U.filter fun z ↦ (z.2 : ZMod p) = 0
  obtain ⟨hcard, ht⟩ := prime_lines hp
  have hcov : modRows U p ⊆ (A ∪ B) ∪ (slopes p).biUnion L := by
    intro u hu
    obtain ⟨hU, hd⟩ := mem_filter.mp hu
    rcases ht u.1 u.2 (Int.natCast_dvd.mpr hd) with hx | hy | ⟨s,hs,he⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hU,hx⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hU,hy⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hU,he⟩⟩)
  let Z := (2*H/p+1)*(2*H+1)
  have hA : A.card ≤ Z := card_graph A H p 0 (subset_trans (filter_subset ..) hb)
    (fun z hz ↦ by simpa using (mem_filter.mp hz).2)
  have hB : B ⊆ box H ×ˢ col H p 0 := by
    intro u hu
    obtain ⟨hU, he⟩ := mem_filter.mp hu
    exact mem_product.mpr ⟨(mem_product.mp (hb hU)).1, mem_filter.mpr ⟨(mem_product.mp (hb hU)).2, he⟩⟩
  have hB' : B.card ≤ Z := (card_le_card hB).trans (by rw [card_product,card_box, show Z=(2*H+1)*(2*H/p+1) by dsimp [Z]; ring]; exact Nat.mul_le_mul_left _ (card_col ..))
  have hL : ((slopes p).biUnion L).card ≤ 4*Z := (card_biUnion_le_card_mul _ _ _ (fun s _ ↦
    card_graph (L s) H p s (subset_trans (filter_subset ..) hb) (fun _ hz ↦ (mem_filter.mp hz).2))).trans
    (Nat.mul_le_mul_right _ hcard)
  have H₁ := card_union_le (A∪B) ((slopes p).biUnion L)
  have H₂ := card_union_le A B
  have H₃ := card_le_card hcov
  change (modRows U p).card ≤ 6*(2*H/p+1)*(2*H+1)
  dsimp only [Z] at hA hB' hL
  rw [mul_assoc]
  omega

end Erdos773.FrameBox
end
