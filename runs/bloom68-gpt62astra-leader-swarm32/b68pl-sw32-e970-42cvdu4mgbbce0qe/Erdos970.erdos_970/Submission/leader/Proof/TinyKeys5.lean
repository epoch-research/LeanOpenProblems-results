import Submission.Proof.RowF05

/-! # The zero-order test in the sparse inverse catalog
Used parents are tested on their *own* key and their true rounded child lengths.
Neither the change from the relative table back to the signed physical sites
nor the integral power in the fiscal receipt introduces a new loss.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.TinyKeys5
open Filter Finset Brun18.DelMeso
noncomputable section

/-- The signed degree-zero deviation test on the relative parent key. -/
def test (a : ℤ) (w : ℕ) (ε : ℝ) : Keys.Test :=
  Physical18.coreTest a w.primesLE (fun n U =>
    ε*n*Row15.V w.primesLE < |(U : ℝ) - n*Row15.V w.primesLE|)

/-- On the observed child this is Row15's physical F0, with identical Euler center. -/
theorem true_iff (a : ℤ) (w : ℕ) (ε : ℝ) (H : ℕ) {m : ℕ} (hm : 0 < m)
    (rough : ∀ p∈w.primesLE, ¬ p ∣ m) :
    test a w ε (Keys.length (-a) H m) (Keys.trueRow (-a) (primorial w) m) ↔
    let n := Row15.size a H m
    ε*n*Row15.V w.primesLE <
      |((Row15.avoid (Row15.slotHit a m) w.primesLE n).card : ℝ) - n*Row15.V w.primesLE| := by
  have hp : Physical18.Controls w.primesLE m (primorial w) := fun p h =>
    ⟨(Nat.mem_primesLE.mp h).2, rough p h,(Nat.mem_primesLE.mp h).2.dvd_primorial_iff.mpr (Nat.mem_primesLE.mp h).1⟩
  simp only [test,Physical18.coreTest,Physical18.size_eq_length a H hm,
    Physical18.avoid_eq_core a hm w.primesLE _ hp]

/-- At all sufficiently large natural sieve caps, for every active-window
candidate pivot and the same signed primorial key, pay the requested power. -/
theorem rare {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (L Z : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ (a : ℤ) (H m q : ℕ), 0 < m →
      (∀ p∈w.primesLE, m.Coprime p ∧ q.Coprime p) → primorial w ≤ q →
      (∀ k : ℕ, (w:ℝ)^(c/2) ≤ (Keys.count (Keys.length (-a) H m) k q:ℝ) ∧
        Keys.count (Keys.length (-a) H m) k q ≤ w^(L+1)) →
      (Keys.catalog (test a w ε) (primorial w) q (Keys.key (-a) H (primorial w) m)).card * w^Z ≤ q := by
  classical
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually <|
    LargeF0Five.child_rarity (half_pos hc) hε (Nat.cast_nonneg Z) (Nat.cast_nonneg (L+1))
  filter_upwards [he,eventually_ge_atTop 1] with w hw hw1
  intro a H m q hm hu hq hn
  let n := fun k => Keys.count (Keys.length (-a) H m) k q
  let P := w.primesLE
  let r := fun (_:ℕ) => -Row15.first a m
  let B := fun (b U : ℕ) => ε*b*Row15.V P < |(U:ℝ)-b*Row15.V P|
  have ht := hw P (fun p hp => ⟨(Nat.mem_primesLE.mp hp).2,Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1⟩)
    r 0 1 q 0 q (fun p h => ⟨Nat.coprime_one_left _,(hu p h).2⟩) hq n
  have hctrl : Physical18.Controls P m (primorial w) := fun p h =>
    ⟨(Nat.mem_primesLE.mp h).2, (Nat.mem_primesLE.mp h).2.coprime_iff_not_dvd.mp (hu p h).1.symm,
     (Nat.mem_primesLE.mp h).2.dvd_primorial_iff.mpr (Nat.mem_primesLE.mp h).1⟩
  let card0 := (Keys.catalog (test a w ε) (primorial w) q (Keys.key (-a) H (primorial w) m)).card
  have substCard : (card0:ℝ) ≤ q*(w:ℝ)^(-(Z:ℝ)) := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ht
    change Keys.catalog (Physical18.coreTest a P B) (primorial w) q (Keys.key (-a) H (primorial w) m) ⊆ _
    rw [RowF05.catalog_relabel a H (primorial w) hm P hctrl B q]
    intro k hk
    obtain ⟨hk,hs⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨by simpa only [zero_add] using hk,(hn k).1, ?_, ?_⟩
    · rw [Real.rpow_natCast]; exact_mod_cast (hn k).2
    · simpa only [B,n,P,r,RowF05.volume_eq] using hs.le
  rw [Real.rpow_neg (Nat.cast_nonneg w),Real.rpow_natCast,←div_eq_mul_inv] at substCard
  have ww : 0 < (w:ℝ)^Z := pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hw1)) _
  have fin := (le_div_iff₀ ww).mp substCard
  exact_mod_cast fin

end
end Erdos970.TinyKeys5
