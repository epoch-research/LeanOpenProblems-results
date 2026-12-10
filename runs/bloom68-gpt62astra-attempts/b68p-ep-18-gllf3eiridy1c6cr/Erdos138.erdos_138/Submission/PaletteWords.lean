import Submission.PaletteBounds
import Submission.PaletteCodes
import Submission.PaletteQuadratic

/-! # Word counts for the exact and reduced quadratic palettes -/

namespace VDW.PaletteProof

open Finset
open scoped Classical

private abbrev Four (m : ℕ) := Fin m × Fin m × Fin m × Fin m

private lemma card_four (m : ℕ) : Fintype.card (Four m) = m^4 := by
  simp [Four, pow_succ, Nat.mul_assoc]

variable {n : ℕ} {V Z : Type} [Fintype V] [Fintype Z]
    {w : V → Fin (K n) → Z} {r : V → Fin (K n) → Fin (B n+1)}

private lemma four_bound {F : Type} {m : ℕ} (f : V → Fin (K n) → F) (code : V → Z → Four m)
    (hZ : Fintype.card Z ≤ Wd n) (hw : (wordSet w).card ≤ Wd n)
    (det : ∀ v v' a j, w v j = a → w v' j = a → code v a = code v' a → f v j = f v' j) :
    (localSet w f).card ≤ Wd n * Wd n * m^4 := by
  apply (local_card_of_code w f code det).trans
  rw [card_four]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hw hZ)

/-- On the selected fiber, equality of the four exact parameters gives equal
radii by cancellation of the nonzero square denominator. -/
lemma fine_count (hn : 64 ≤ n) (d : Params w r) (hZ : Fintype.card Z ≤ Wd n)
    (hw : (wordSet w).card ≤ Wd n) :
    (localSet w (fun v j ↦ (w v j, r v j))).card ≤ Tests₃ n := by
  have hM : 0 < B n := pow_pos (by decide) _
  let g (v : V) : Fin (4*B n) := ⟨d.g v, by
    have := (d.gle v).trans (length_le_bound hn)
    omega⟩
  let A (v : V) : Fin (4*B n) := ⟨d.A v, by have := d.Ale v; omega⟩
  let code (v : V) (a : Z) : Four (4*B n) :=
    (g v, A v, signedDigit hM _ (d.ble v a), signedDigit hM _ (d.cle v a))
  apply le_trans (four_bound _ code hZ hw ?_) (fine_budget hn)
  intro v v' a j hj hj' he
  obtain ⟨hg, hrest⟩ := Prod.mk.inj he
  obtain ⟨hA, hrest⟩ := Prod.mk.inj hrest
  obtain ⟨hb, hc⟩ := Prod.mk.inj hrest
  have hg' : d.g v = d.g v' := congrArg Fin.val hg
  have hA' : d.A v = d.A v' := congrArg Fin.val hA
  have hb' := signedDigit_inj hM (d.ble v a) (d.ble v' a) hb
  have hc' := signedDigit_inj hM (d.cle v a) (d.cle v' a) hc
  have e := d.equation v a j hj
  rw [hg', hA', hb', hc'] at e
  have hden : (d.g v' : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (d.gpos v').ne'
  have hr := mul_left_cancel₀ (pow_ne_zero 2 hden) (e.trans (d.equation v' a j hj').symm)
  exact Prod.ext (hj.trans hj'.symm) (Fin.ext (Int.ofNat_inj.mp hr))

/-- For reduced colors it suffices to record four residues, even at a bad
label: only the denominator, not the leading coefficient, is canceled here. -/
lemma middle_count (hn : 64 ≤ n) (d : Params w r) (p : Z → ℕ)
    (hp : ∀ a, (p a).Prime ∧ K n < p a ∧ p a ≤ 2^(2*n^32))
    (hZ : Fintype.card Z ≤ Wd n) (hw : (wordSet w).card ≤ Wd n) :
    (localSet w (fun v j ↦ reduceRadius p (w v j, r v j))).card ≤ Tests₂ n := by
  let digit (a : Z) := residueDigit (hp a).1 (hp a).2.2
  let code (v : V) (a : Z) : Four (2^(2*n^32)) :=
    (digit a (d.g v : ZMod (p a)), digit a (d.A v : ZMod (p a)),
      digit a (d.b v a : ZMod (p a)), digit a (d.c v a : ZMod (p a)))
  apply le_trans (four_bound _ code hZ hw ?_) (middle_budget hn)
  intro v v' a j hj hj' he
  let : Fact (p a).Prime := ⟨(hp a).1⟩
  obtain ⟨hg, hrest⟩ := Prod.mk.inj he
  obtain ⟨hA, hrest⟩ := Prod.mk.inj hrest
  obtain ⟨hb, hc⟩ := Prod.mk.inj hrest
  have inj : Function.Injective (digit a) := residueDigit_injective ..
  have e := d.eq_mod (p a) v a j hj
  rw [inj hg, inj hA, inj hb, inj hc] at e
  have hden : (d.g v' : ZMod (p a)) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp
    (Nat.not_dvd_of_pos_of_lt (d.gpos v') ((d.gle v').trans_lt (hp a).2.1))
  have hr := mul_left_cancel₀ (pow_ne_zero 2 hden) (e.trans (d.eq_mod (p a) v' a j hj').symm)
  have hm : (r v j).val % (p a) = (r v' j).val % (p a) := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hr
  refine Prod.ext (hj.trans hj'.symm) (Fin.ext ?_)
  change (r v j).val % p (w v j) = (r v' j).val % p (w v' j)
  simpa only [hj, hj'] using hm

end VDW.PaletteProof
