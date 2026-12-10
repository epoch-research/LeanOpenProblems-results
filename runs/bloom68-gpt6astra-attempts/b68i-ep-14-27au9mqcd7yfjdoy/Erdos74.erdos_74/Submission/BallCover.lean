import FormalConjecturesUtil

/-!
# Finite separated ball covers

Starting with a nonempty finite set of centers and a positive uniform radius,
merge a close pair by deleting one center and multiplying the radius by eight.
The triangle inequality preserves the cover. Induction on the centers gives a
separated cover with an exponential radius bound, without weights or a finiteness
assumption on the ambient type.
-/

namespace Erdos74Aux

universe u

variable {V : Type u}

/-- A finite positive-radius cover can be coarsened to a separated cover. Each
merge deletes one center and multiplies the uniform radius by eight. -/
theorem separated_ball_cover_of_cover
    (d : V → V → ℕ)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (S C : Finset V) (a : ℕ)
    (hC : C.Nonempty) (ha : 0 < a)
    (hcover : ∀ s ∈ S, ∃ c ∈ C, d c s ≤ a) :
    ∃ (D : Finset V) (b : ℕ),
      D.Nonempty ∧ D ⊆ C ∧ 0 < b ∧ b ≤ 8 ^ C.card * a ∧
      (∀ s ∈ S, ∃ c ∈ D, d c s ≤ b) ∧
      (∀ c ∈ D, ∀ c' ∈ D, c ≠ c' → 4 * b + 2 < d c c') := by
  classical
  induction C using Finset.strongInductionOn generalizing a with
  | _ C ih =>
    by_cases hsep : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 4 * a + 2 < d c c'
    · refine ⟨C, a, hC, Finset.Subset.refl C, ha, ?_, hcover, hsep⟩
      have hp : 1 ≤ (8 : ℕ) ^ C.card := one_le_pow₀ (by norm_num)
      simpa using Nat.mul_le_mul_right a hp
    · push Not at hsep
      obtain ⟨c, hc, c', hc', hne, hclose⟩ := hsep
      have hc_keep : c ∈ C.erase c' := Finset.mem_erase.mpr ⟨hne, hc⟩
      have hC_keep : (C.erase c').Nonempty := ⟨c, hc_keep⟩
      have hcover_keep : ∀ s ∈ S, ∃ x ∈ C.erase c', d x s ≤ 8 * a := by
        intro s hs
        obtain ⟨x, hx, hxs⟩ := hcover s hs
        by_cases hxc : x = c'
        · subst x
          refine ⟨c, hc_keep, ?_⟩
          have ht := htriangle c c' s
          omega
        · refine ⟨x, Finset.mem_erase.mpr ⟨hxc, hx⟩, ?_⟩
          omega
      obtain ⟨D, b, hD, hDC, hb, hbound, hcoverD, hsepD⟩ :=
        ih (C.erase c') (Finset.erase_ssubset hc') (8 * a) hC_keep
          (by omega) hcover_keep
      refine ⟨D, b, hD, hDC.trans (Finset.erase_subset c' C), hb, ?_, hcoverD, hsepD⟩
      calc
        b ≤ 8 ^ (C.erase c').card * (8 * a) := hbound
        _ = 8 ^ ((C.erase c').card + 1) * a := by rw [pow_succ]; ring
        _ = 8 ^ C.card * a := by rw [Finset.card_erase_add_one hc']

/-- A nonempty finite set in a natural-valued pseudometric space has a nonempty
subset of centers covering it at a positive uniform radius at most `8 ^ S.card`,
with distinct centers at distance strictly greater than `4 * a + 2`.

Symmetry is included for the pseudometric formulation, but the proof only needs
the diagonal and triangle assumptions. -/
theorem separated_ball_cover
    (d : V → V → ℕ)
    (_hsymm : ∀ x y, d x y = d y x)
    (hzero : ∀ x, d x x = 0)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ (C : Finset V) (a : ℕ),
      C.Nonempty ∧ C ⊆ S ∧ 0 < a ∧ a ≤ 8 ^ S.card ∧
      (∀ s ∈ S, ∃ c ∈ C, d c s ≤ a) ∧
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 4 * a + 2 < d c c') := by
  have hcover : ∀ s ∈ S, ∃ c ∈ S, d c s ≤ 1 := by
    intro s hs
    exact ⟨s, hs, by rw [hzero]; omega⟩
  simpa only [Nat.mul_one] using
    separated_ball_cover_of_cover d htriangle S S 1 hS (by omega) hcover

/-- If there are at most `b` centers and `a ≤ 8 ^ b`, some integer radius in
`[r, 2 * r]` avoids the closed radial band of width `2 * a + 2` around every
center, provided `9 * b * 8 ^ b < r`.

This is purely a finite counting statement: no metric axioms are needed. -/
theorem radial_exclusion
    (d : V → V → ℕ) (v : V) (C : Finset V) (b a r : ℕ)
    (hcard : C.card ≤ b) (ha_bound : a ≤ 8 ^ b) (ha_pos : 0 < a)
    (hr : 9 * b * 8 ^ b < r) :
    ∃ t ∈ Finset.Icc r (2 * r),
      ∀ c ∈ C, d v c + 2 * a + 2 < t ∨ t + 2 * a + 2 < d v c := by
  classical
  let bad : V → Finset ℕ := fun c ↦
    Finset.Icc (d v c - (2 * a + 2)) (d v c + (2 * a + 2))
  have hbad_card : ∀ c ∈ C, (bad c).card ≤ 4 * a + 5 := by
    intro c _
    dsimp [bad]
    rw [Nat.card_Icc]
    omega
  have hwidth : 4 * a + 5 ≤ 9 * 8 ^ b := by
    calc
      4 * a + 5 ≤ 9 * a := by omega
      _ ≤ 9 * 8 ^ b := Nat.mul_le_mul_left 9 ha_bound
  have hunion : (C.biUnion bad).card ≤ 9 * b * 8 ^ b := by
    calc
      (C.biUnion bad).card ≤ C.card * (4 * a + 5) :=
        Finset.card_biUnion_le_card_mul C bad (4 * a + 5) hbad_card
      _ ≤ b * (9 * 8 ^ b) := Nat.mul_le_mul hcard hwidth
      _ = 9 * b * 8 ^ b := by ring
  have hlt : (C.biUnion bad).card < (Finset.Icc r (2 * r)).card := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨t, ht, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, ht, ?_⟩
  intro c hc
  have htc : t ∉ bad c := by
    intro hmem
    exact ht_not (Finset.mem_biUnion.mpr ⟨c, hc, hmem⟩)
  simp only [bad, Finset.mem_Icc] at htc
  omega

end Erdos74Aux
