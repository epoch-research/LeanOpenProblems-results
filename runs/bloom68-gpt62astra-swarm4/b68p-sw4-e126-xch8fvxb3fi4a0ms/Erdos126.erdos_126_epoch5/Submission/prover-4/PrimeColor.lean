import FormalConjecturesUtil

/-! # A coherent choice of signs for all prime-power moduli -/

namespace Erdos126

private abbrev notSelfOpp (p k a : ℕ) : Prop :=
  (a : ZMod (p^k)) ≠ -(a : ZMod (p^k))

private noncomputable def sepLvl (p a : ℕ) := sInf {k | notSelfOpp p k a}

private noncomputable def phase {q : ℕ} (x : ZMod q) : Bool := decide (x.val < (-x).val)

private noncomputable def phaseAt (p k a : ℕ) := phase (a : ZMod (p^k))

/-- Canonical sign on all the non-fixed residue classes in a prime-power tower:
use the *first* power where the residue ceases to equal its negative. -/
noncomputable def powerColor (p a : ℕ) : Bool :=
  phaseAt p (sepLvl p a) a

private theorem level_comparison {p k a b : ℕ} (ha : notSelfOpp p k a) (hb : notSelfOpp p k b)
    (h : ∀ j ≤ k, notSelfOpp p j a ↔ notSelfOpp p j b) : sepLvl p a = sepLvl p b := by
  have la : sepLvl p a ≤ k := Nat.sInf_le ha
  have lb : sepLvl p b ≤ k := Nat.sInf_le hb
  have ha' : notSelfOpp p (sepLvl p a) a := Nat.sInf_mem (show ∃ j, notSelfOpp p j a from ⟨k, ha⟩)
  have hb' : notSelfOpp p (sepLvl p b) b := Nat.sInf_mem (show ∃ j, notSelfOpp p j b from ⟨k, hb⟩)
  exact le_antisymm (Nat.sInf_le ((h _ lb).mpr hb')) (Nat.sInf_le ((h _ la).mp ha'))

private theorem eq_below {p k a b : ℕ} (h : (a : ZMod (p^k)) = (b : ZMod (p^k)))
    (j : ℕ) (hj : j ≤ k) : (a : ZMod (p^j)) = (b : ZMod (p^j)) := by
  let φ := ZMod.castHom (pow_dvd_pow p hj) (ZMod (p^j))
  simpa only [map_natCast] using congrArg φ h

private theorem neg_below {p k a b : ℕ} (h : (a : ZMod (p^k)) = -(b : ZMod (p^k)))
    (j : ℕ) (hj : j ≤ k) : (a : ZMod (p^j)) = -(b : ZMod (p^j)) := by
  let φ := ZMod.castHom (pow_dvd_pow p hj) (ZMod (p^j))
  simpa only [map_natCast, map_neg] using congrArg φ h

/-- Equal non-self-opposite residues get the same color. -/
theorem powerColor_eq {p k a b : ℕ} (ha : (a : ZMod (p^k)) ≠ -(a : ZMod (p^k)))
    (h : (a : ZMod (p^k)) = (b : ZMod (p^k))) : powerColor p a = powerColor p b := by
  have e := eq_below h
  have same : ∀ j ≤ k, notSelfOpp p j a ↔ notSelfOpp p j b :=
    fun j hj => by simp only [notSelfOpp, e j hj]
  have l := level_comparison ha ((same _ le_rfl).mp ha) same
  have lb : sepLvl p b ≤ k := Nat.sInf_le ((same _ le_rfl).mp ha)
  rw [powerColor, powerColor, l]
  exact congrArg phase (e _ lb)

/-- Opposite non-self-opposite residues get opposite colors. -/
theorem powerColor_ne {p k a b : ℕ} (hp : 0 < p)
    (ha : (a : ZMod (p^k)) ≠ -(a : ZMod (p^k)))
    (h : (a : ZMod (p^k)) = -(b : ZMod (p^k))) : powerColor p a ≠ powerColor p b := by
  have e := neg_below h
  have same : ∀ j ≤ k, notSelfOpp p j a ↔ notSelfOpp p j b :=
    fun j hj => by simp only [notSelfOpp, e j hj, neg_neg, ne_comm]
  have hbk := (same _ le_rfl).mp ha
  have l := level_comparison ha hbk same
  have lb : sepLvl p b ≤ k := Nat.sInf_le hbk
  let : NeZero (p^(sepLvl p b)) := ⟨pow_ne_zero _ hp.ne'⟩
  have hb : (b : ZMod (p^(sepLvl p b))) ≠ -(b : ZMod (p^(sepLvl p b))) :=
    Nat.sInf_mem (show ∃ j, notSelfOpp p j b from ⟨k,hbk⟩)
  have hv := mt (ZMod.val_injective _ (a₁ := (b : ZMod (p^(sepLvl p b)))) (a₂ := -(b : ZMod (p^(sepLvl p b))))) hb
  rw [powerColor, powerColor, l]
  unfold phaseAt
  rw [e _ lb]
  simp only [phase, neg_neg]
  rcases lt_or_gt_of_ne hv with h' | h' <;> simp only [h', not_lt_of_gt h', decide_true, decide_false] <;> decide

end Erdos126
