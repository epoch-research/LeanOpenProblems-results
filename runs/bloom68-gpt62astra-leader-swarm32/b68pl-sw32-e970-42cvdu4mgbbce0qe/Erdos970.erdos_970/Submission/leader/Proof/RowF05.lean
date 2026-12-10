import Submission.Proof.PhysicalRow18
import Submission.Proof.LargeF0Five

/-!
# Identifying the signed F0 observer with the pivot child

`Row15.slotHit` tests the *quotient* of a physical multiple. `Keys.row` is
relative to the signed left endpoint. Neither is the absolute coordinate.
We identify the slot sets themselves, at the actual digit and at every
candidate of the same parent key. This module makes no rarity estimate.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RowF05
open Finset Brun18.DelMeso
open scoped Classical
noncomputable section

/-- Exact candidate coordinate at one supported label, for any key. `v` and
`b` are fixed before `q` is chosen; no inverses of a candidate `q` occur. -/
theorem key_hit_iff (v : Keys.Key) {M p : ℕ} (hpM : p ∣ M) (b : ℤ) (q k t : ℕ) :
    (Keys.row M q v k t : ZMod p) = (b : ZMod p) ↔
      (v.v : ℤ) + (v.u : ℤ) * ((k : ℤ) + q*t) ≡ b [ZMOD p] := by
  rw [Keys.affine v hpM, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [mul_add, ← mul_assoc, add_assoc]

/-- The catalog's candidate slot set, not just its size, is the `child` in
f570 at that start. No positivity, unit, or true-digit premise here. -/
theorem core_eq_key_child (P : Finset ℕ) (r : ℕ → ℤ) {M : ℕ} (hM : ∀ p ∈ P, p ∣ M)
    (v : Keys.Key) (q k n : ℕ) :
    Keys.core P r n (Keys.row M q v k) = LargeF0Five.child P r v.v v.u q k n := by
  apply filter_congr; intro t _
  exact forall_congr' fun p ↦ forall_congr' fun hp ↦ not_congr (key_hit_iff v (hM p hp) (r p) q k t)

/-- The physical `t`-th multiple of `d*q` is obtained from the first parent
point at index `Keys.digit (-a) d q`, then taking every `q`-th parent point. -/
theorem chart_pivot (a : ℤ) {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (t : ℕ) :
    Keys.chart a 0 (d*q) t =
      (a + Keys.base (-a) d) + (d : ℤ) * ((Keys.digit (-a) d q : ℤ) + q*t) := by
  rw [Keys.chart, zero_sub, Keys.pivot_slot (-a) hd hq]
  push_cast
  abel

/-- Number of these points in the original *half-open signed interval*.
This is the `count` used at the true digit, including when there are no sites. -/
theorem size_eq_count (a : ℤ) (Y : ℕ) {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    Row15.size a Y (d*q) = Keys.count (Keys.length (-a) Y d) (Keys.digit (-a) d q) q :=
  (Physical18.size_eq_length a Y (Nat.mul_pos hd hq)).trans (Keys.pivot_length (-a) Y hd hq)

/-- The required roughness is essential: testing the unmultiplied quotient
agrees with testing the absolute multiple only at primes not dividing `d*q`. -/
theorem signed_hit_iff (a : ℤ) {d q p : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hp : p.Prime) (hnd : ¬p ∣ d*q) (t : ℕ) :
    Row15.slotHit a (d*q) t p ↔
      (a + Keys.base (-a) d) + (d : ℤ)*((Keys.digit (-a) d q : ℤ) + q*t) ≡ 0 [ZMOD p] := by
  rw [Row15.slot_phase a (d*q) t p hp hnd, ← chart_pivot a hd hq, Int.modEq_zero_iff_dvd]
  simp only [Keys.chart, zero_sub, Nat.cast_add, Nat.cast_mul, Keys.cast_base _ (Nat.mul_pos hd hq),
    Keys.rep, add_assoc]

/-- At any dense or sparse bank `P` of allowed primes, the true f380
survivor finset is the absolute-coordinate f570 child. -/
theorem signed_child (a : ℤ) (Y : ℕ) {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬p ∣ d*q) :
    Row15.avoid (Row15.slotHit a (d*q)) P (Row15.size a Y (d*q)) =
      LargeF0Five.child P (fun _ ↦ 0) (a + Keys.base (-a) d) d q (Keys.digit (-a) d q)
        (Keys.count (Keys.length (-a) Y d) (Keys.digit (-a) d q) q) := by
  rw [size_eq_count a Y hd hq]
  apply filter_congr; intro t _
  exact forall_congr' fun p ↦ forall_congr' fun hp ↦
    not_congr (signed_hit_iff a hd hq (hP p hp).1 (hP p hp).2 t)

/-- Divide the affine chart by the *parent* unit. The forbidden residue in
parent-index coordinates is `-ceil(a/d)`; it depends on neither `q` nor `k`. -/
theorem parent_label (a : ℤ) {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hnd : ¬p ∣ d) (x : ℤ) :
    (a + Keys.base (-a) d) + (d : ℤ)*x ≡ 0 [ZMOD p] ↔ x ≡ -Row15.first a d [ZMOD p] := by
  have he : (a + Keys.base (-a) d) + (d : ℤ)*x = (d : ℤ)*(Row15.first a d + x) := by
    rw [Physical18.base_first a hd]; ring
  rw [he, Int.modEq_zero_iff_dvd, (Nat.prime_iff_prime_int.mp hp).dvd_mul,
    or_iff_right (fun h ↦ hnd (Int.natCast_dvd_natCast.mp h)), Int.modEq_iff_dvd,
    show -Row15.first a d - x = -(Row15.first a d + x) by ring, dvd_neg]

/-- This q-independent relabeling works simultaneously for *all* candidate
pivots, offsets and lengths of this parent (not merely its actual child). -/
theorem parent_child_relabel (P : Finset ℕ) (a : ℤ) {d : ℕ} (hd : 0 < d)
    (hP : ∀ p ∈ P, p.Prime ∧ ¬p ∣ d) (q k n : ℕ) :
    LargeF0Five.child P (fun _ ↦ 0) (a + Keys.base (-a) d) d q k n =
      LargeF0Five.child P (fun _ ↦ -Row15.first a d) 0 1 q k n := by
  apply filter_congr; intro t _
  apply forall_congr'; intro p; apply forall_congr'; intro hp
  simp only [Nat.cast_one, one_mul, zero_add]
  exact not_congr (parent_label a hd (hP p hp).1 (hP p hp).2 _)

/-- The per-parent relabeling also works directly on the actual catalog key,
*at every candidate start*. Only the parent (not the candidate `q`) is
required to be a unit at the supported coordinates for this equality. -/
theorem key_core_relabel (a : ℤ) (Y M : ℕ) {d : ℕ} (hd : 0 < d) (P : Finset ℕ)
    (hP : Physical18.Controls P d M) (q k n : ℕ) :
    Keys.core P (fun _ ↦ -a) n (Keys.row M q (Keys.key (-a) Y M d) k) =
      LargeF0Five.child P (fun _ ↦ -Row15.first a d) 0 1 q k n := by
  apply filter_congr; intro t _
  apply forall_congr'; intro p; apply forall_congr'; intro hp
  obtain ⟨hp', hnd, hpM⟩ := hP p hp
  have hmod (z : ℕ) : ((z%M : ℕ) : ZMod p) = (z : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd hpM (Nat.mod_modEq z M))
  apply not_congr
  simp only [Nat.cast_one, one_mul, zero_add]
  rw [← parent_label a hd hp' hnd, Keys.affine _ hpM, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  dsimp only [Keys.key]
  rw [hmod, hmod]
  constructor <;> intro h <;> linear_combination h

/-- The start interval is exactly `[0,q)`, and `n(k)` is the exact integer
catalog length (with its genuine endpoint correction). `B` may test
both the length gates and any strict or non-strict deviation. No step in
this equality uses or re-proves per-start rarity. -/
theorem catalog_relabel (a : ℤ) (Y M : ℕ) {d : ℕ} (hd : 0 < d) (P : Finset ℕ)
    (hP : Physical18.Controls P d M) (B : ℕ → ℕ → Prop) (q : ℕ) :
    Keys.catalog (Physical18.coreTest a P B) M q (Keys.key (-a) Y M d) =
      (Ico 0 q).filter (fun k ↦ let n := Keys.count (Keys.length (-a) Y d) k q
        B n (LargeF0Five.child P (fun _ ↦ -Row15.first a d) 0 1 q k n).card) := by
  simp only [Keys.catalog, Physical18.coreTest, key_core_relabel a Y M hd P hP, Nat.Ico_zero_eq_range]
  rfl

/-- The *same* signed f380 finset also equals the encoded `Key` child. With
`m=0,L=q` the pivot starts in f570 are precisely `range q`. For signed `a`
the relative target is `-a`, not zero. -/
theorem signed_key_child (a : ℤ) (Y M : ℕ) {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (P : Finset ℕ) (hP : Physical18.Controls P (d*q) M) :
    let v := Keys.key (-a) Y M d
    let k := Keys.digit (-a) d q
    Row15.avoid (Row15.slotHit a (d*q)) P (Row15.size a Y (d*q)) =
      LargeF0Five.child P (fun _ ↦ -a) v.v v.u q k (Keys.count v.n k q) := by
  dsimp only
  rw [size_eq_count a Y hd hq, Physical18.avoid_eq_core a (Nat.mul_pos hd hq) P _ hP,
    ← Keys.pivot_row (-a) Y M hd hq]
  exact core_eq_key_child P _ (fun p hp ↦ (hP p hp).2.2) _ _ _ _

/-- Identical Euler center for the signed observer and f570. -/
theorem volume_eq (P : Finset ℕ) : Row15.V P = LargeF0Five.V P := by
  simp only [Row15.V, LargeF0Five.V, Core5.mass, Core5.recp, one_div]

/-- Literal strict signed F0 test on the left, the same strict signed F0
at the true key-child on the right. A caller of `.child_rarity` can weaken
strict to non-strict for its upper bound. -/
theorem f0_iff_key_child (ε : ℝ) (a : ℤ) (Y M : ℕ) {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (P : Finset ℕ) (hP : Physical18.Controls P (d*q) M) :
    (let n := Row15.size a Y (d*q)
     ε*n*Row15.V P < |((Row15.avoid (Row15.slotHit a (d*q)) P n).card : ℝ) - n*Row15.V P|) ↔
    (let v := Keys.key (-a) Y M d; let k := Keys.digit (-a) d q; let n := Keys.count v.n k q
     ε*n*LargeF0Five.V P < |((LargeF0Five.child P (fun _ ↦ -a) v.v v.u q k n).card : ℝ) - n*LargeF0Five.V P|) := by
  dsimp only
  rw [signed_key_child a Y M hd hq P hP, size_eq_count a Y hd hq, volume_eq]
  rfl

end
end Erdos970.RowF05
