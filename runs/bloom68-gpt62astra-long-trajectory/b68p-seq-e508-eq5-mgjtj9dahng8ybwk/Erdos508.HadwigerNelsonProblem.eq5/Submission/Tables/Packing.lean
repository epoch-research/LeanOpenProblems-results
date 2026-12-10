import Submission.Tables.Encoding
import Mathlib.Data.Fintype.Powerset

/-! Bridge from named finite sets to the finite-domain queries. The only
brute-force calculations here concern *one* mask or *two* masks. In
particular the cone test is transported by set operations on whole masks. -/

namespace Erdos508.Tables.Checked

def standard : Mask := Finset.univ.erase 4

def pack (S : Mask) : Code := Fin.ofNat 32 <|
  (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 2 else 0) + (if 2 ∈ S then 4 else 0) +
  (if 3 ∈ S then 8 else 0) + (if 4 ∈ S then 16 else 0)

def unpackMask (m : Code) : Mask := Finset.univ.filter fun i => m.val.testBit i.val

private theorem unpack_pack : ∀ S, unpackMask (pack S) = S := by decide +kernel

theorem pack_injective : Function.Injective pack := fun _ _ h => by
  simpa [unpack_pack] using congrArg unpackMask h

private theorem pack_union : ∀ A B : Mask, (pack (A ∪ B)).val = (pack A).val ||| (pack B).val := by
  decide +kernel
private theorem pack_diff : ∀ A B : Mask, (pack (A \ B)).val =
    (pack A).val ^^^ ((pack A).val &&& (pack B).val) := by decide +kernel
private theorem two_iff : ∀ A : Mask, two (pack A) = true ↔ 2 ≤ A.card := by decide +kernel
private theorem not_three : ∀ A : Mask, two ((pack A).val &&& ((pack A).val-1)) = false ↔
    A.card < 3 := by decide +kernel
private theorem disjoint_ok : ∀ A B : Mask, Disjoint A B → ((pack A).val &&& (pack B).val == 0) = true := by
  decide +kernel
private theorem sub_ok : ∀ A B : Mask, subB (pack A) (pack B) = true ↔ A ⊆ B := by decide +kernel

private theorem pin_ok {A B : Mask} (h : Pin A B) : pinB (pack A) (pack B) = true := by
  rcases h with h | ⟨ha,hb⟩
  · simp [pinB, disjoint_ok A B h]
  · simp [pinB, (two_iff A).mpr ha, (two_iff B).mpr hb]

private theorem cone_ok {P A B : Mask} (h : Cone P A B) : coneB (pack P) (pack A) (pack B) = true := by
  by_cases hp : 3 ≤ P.card
  · have hc := (two_iff _).mpr (h hp)
    rw [pack_diff, pack_union] at hc
    simp [coneB, hc]
  · simp [coneB, (not_three P).mpr (by omega)]

private theorem menu_ok {A B : Mask} (h : (B \ A).Nonempty) : (!subB (pack B) (pack A)) = true := by
  obtain ⟨x,hx⟩ := h
  have hn : ¬B ⊆ A := fun hh => (Finset.mem_sdiff.mp hx).2 (hh (Finset.mem_sdiff.mp hx).1)
  by_cases hh : subB (pack B) (pack A) = true
  · exact (hn ((sub_ok B A).mp hh)).elim
  · simpa using hh

private theorem regularMask : ∀ S : Mask, 1 ≤ S.card ∧ S.card ≤ 2 →
    (0x117177e : Nat).testBit (pack S).val = true := by decide +kernel
private theorem fixedMask : ∀ S : Mask, 1 ≤ S.card ∧ S.card ≤ 4 →
    (0x7ffffffe : Nat).testBit (pack S).val = true := by decide +kernel
private theorem rootMask : ∀ S : Mask, 1 ≤ S.card ∧ S.card ≤ 2 → Pin S standard →
    (0x1171668 : Nat).testBit (pack S).val = true := by unfold Pin; decide +kernel
private theorem internalMask : ∀ S : Mask, 1 ≤ S.card ∧ S.card ≤ 2 → Pin S standard → 4 ∉ S →
    (0x1668 : Nat).testBit (pack S).val = true := by unfold Pin; decide +kernel
private theorem exteriorMask : ∀ S : Mask, 1 ≤ S.card ∧ S.card ≤ 2 → 4 ∈ S →
    (0x1170000 : Nat).testBit (pack S).val = true := by decide +kernel
private theorem secondMask : ∀ S : Mask, 1 ≤ S.card ∧ S.card ≤ 2 → Pin S standard → 4 ∉ S →
    Disjoint ({0,1} : Mask) S → (bit 12).testBit (pack S).val = true := by unfold Pin; decide +kernel

/-- Relative to this cyclic start and enumeration of the names, `false` is
the non-alternating, changed-word query; `true` is the alternating,
opposite-phase, neither-word-repeated query. -/
structure Pattern (q : Bool) (B : Fresh) (j : Fin 6) : Prop where
  first : B 0 6 0 = {0,1}
  second : q = false → 4 ∉ B 0 6 1
  change : q = false → B 0 6 j ≠ B 1 6 j
  bits : q = true → ∀ (a : Fin 2) k, (4 ∉ B a 6 k ↔ a.val = k.val % 2)
  diverse : q = true → ∀ (a : Fin 2), let k : Fin 6 := a.castLE (by decide)
    B a 6 k ≠ B a 6 (k+2) ∨ B a 6 k ≠ B a 6 (k+4)

def encoded (P : Feet) (B : Fresh) (j : Fin 6) : Assignment
  | .fixed i => pack (P i)
  | .cell a i k => pack (B a i k)
  | .selector => j.castLE (by decide)

theorem model_of_rules {W D P B j q} (h : Rules standard W D P B) (p : Pattern q B j) :
    Model q (encoded P B j) := by
  have pin (a k) : Pin (B a 6 k) standard := h.center ▸ h.pin a 6 k
  constructor
  · intro s; cases s with
    | selector => exact (show ∀ t : Fin 6, (63 : Nat).testBit t.val = true by decide) j
    | fixed i =>
      by_cases hi : i = 6
      · subst i; simp only [encoded, dom, h.center]; decide
      · simpa [encoded, dom, hi] using fixedMask _ (h.fixedSize i)
    | cell a i k =>
      by_cases hi : i = 6
      · subst i; by_cases h0 : a = 0 ∧ k = 0
        · obtain ⟨rfl,rfl⟩ := h0; simp only [dom, and_self, if_true,
            encoded, p.first]; decide
        · cases q with
          | false =>
            by_cases h1 : a = 0 ∧ k = 1
            · obtain ⟨rfl,rfl⟩ := h1
              have hd : Disjoint ({0,1} : Mask) (B 0 6 1) := p.first ▸ h.row 0 6 0
              exact secondMask _ (h.small ..) (pin ..) (p.second rfl) hd
            · simpa [dom, h0, h1, encoded] using rootMask _ (h.small ..) (pin ..)
          | true =>
            by_cases hb : a.val = k.val % 2
            · simpa [dom, h0, hb, encoded] using internalMask _ (h.small ..) (pin ..) ((p.bits rfl a k).mpr hb)
            · have hm : 4 ∈ B a 6 k := by by_contra hn; exact hb ((p.bits rfl a k).mp hn)
              simpa [dom, h0, hb, encoded] using exteriorMask _ (h.small ..) hm
      · simpa [dom, hi, encoded] using regularMask _ (h.small a i k)
  · intro e; cases e with
    | pin a i k => exact pin_ok (h.pin a i k)
    | row a i k => exact disjoint_ok _ _ (h.row a i k)
    | rim a i k => exact disjoint_ok _ _ (h.rim a i k)
    | spoke a i k => exact disjoint_ok _ _ (h.spoke a i k)
    | inclusion a r => exact (sub_ok ..).mpr (h.arrive a r).1
    | menu a r b l => exact menu_ok ((h.arrive a r).2 b l)
    | hubCone a k =>
      have hh : Cone standard (B a 6 k) (B a 6 (k+3)) := h.center ▸ h.cone a 6 k
      exact cone_ok hh
  · intro e; cases e with
    | cone a i k => exact cone_ok (h.cone a i.castSucc k)
    | change k =>
      cases q <;> simp only [Triple.rule, encoded, Bool.false_or, Bool.true_or, Bool.or_eq_true,
        bne_iff_ne, ne_eq, Fin.val_castLE, Fin.val_inj]
      by_cases hj : j = k
      · subst k; exact Or.inr (fun eq => p.change rfl (pack_injective eq))
      · exact Or.inl hj
    | diverse a =>
      cases q <;> simp only [Triple.rule, encoded, Bool.not_false, Bool.not_true, Bool.false_or,
        Bool.true_or, Bool.or_eq_true, bne_iff_ne, ne_eq, Fin.val_inj]
      exact (p.diverse rfl a).imp (fun h h' => h (pack_injective h')) (fun h h' => h (pack_injective h'))

end Erdos508.Tables.Checked
