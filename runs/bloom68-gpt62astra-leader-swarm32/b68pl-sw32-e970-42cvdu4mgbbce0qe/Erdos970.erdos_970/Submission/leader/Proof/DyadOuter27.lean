import Submission.Proof.DyadTypes27

/-!
# From frozen shell blocks to globally occupied rectangles

`GR` selects the gcd/Möbius layers; `J` and `L` independently truncate the two
coefficient openings. Each shell retains the full off-bank on each arm. The mode may
depend on the shell, because every active address records its shell in either mode.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Dyad27
open Finset HostFreeze29 Volume27
noncomputable section

/-- Store `((g,r),(j,k))` first, so the remaining pair `(E,E')` can range over banks
that depend on these indices. No quotienting or multiplicity is involved. -/
private def shellLayout : (Σ _ : Pair × Pair, Pair) ≃ Shell where
  toFun i := ⟨i.1.1.1, i.1.1.2, i.2.1, i.2.2, i.1.2.1, i.1.2.2⟩
  invFun z := ⟨((z.g, z.r), (z.j, z.k)), (z.E, z.E')⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (C : Palette) (A B : Arm) (R J L : ℕ) (GR : Finset (ℕ × ℕ))

/-- Exactly the six-tuples occurring in the selected, truncated shell blocks. -/
def shells : Finset Shell :=
  ((GR ×ˢ (Icc 1 J ×ˢ Icc 1 L)).sigma fun i ↦
    let K := i.1.1 * i.1.2
    offBank C A i.2.1 K (R / K) ×ˢ offBank C B i.2.2 K (R / K)).map shellLayout.toEmbedding

/-- The union of the true local supports, using the mode chosen for each shell. -/
def occupied (mode : Shell → Bool) : Finset Rect :=
  (shells C A B R J L GR).biUnion fun z ↦ active C A B R z (mode z)

section Membership
variable {C A B R J L GR} {mode : Shell → Bool} {z : Shell} {b : Rect}

/-- Shell membership recovers every outer range, including both dependent off-banks. -/
theorem mem_shells : z ∈ shells C A B R J L GR ↔
    (z.g, z.r) ∈ GR ∧ z.j ∈ Icc 1 J ∧ z.k ∈ Icc 1 L ∧
      z.E ∈ offBank C A z.j z.K (z.X R) ∧ z.E' ∈ offBank C B z.k z.K (z.X R) := by
  simp only [shells, mem_map_equiv, mem_sigma, mem_product, and_assoc]
  rfl

private theorem recovered_shell {large : Bool} (hb : b ∈ active C A B R z large) :
    shell b = z := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hb
  exact shell_addr z large x

/-- An occupied address lies in the support of its *own* shell and mode. -/
theorem mem_occupied : b ∈ occupied C A B R J L GR mode ↔
    shell b ∈ shells C A B R J L GR ∧ b ∈ active C A B R (shell b) (mode (shell b)) := by
  constructor
  · intro hb
    obtain ⟨z, hz, ha⟩ := mem_biUnion.mp hb
    rw [recovered_shell ha]
    exact ⟨hz, ha⟩
  · rintro ⟨hz, ha⟩
    exact mem_biUnion.mpr ⟨shell b, hz, ha⟩

/-- Coordinate-level recovery, with an actual admissible quadruple as witness (not
just containment in an ambient rectangle). Conversely any such witness suffices. -/
theorem mem_occupied_iff : b ∈ occupied C A B R J L GR mode ↔
    (b.a 0, b.a 1) ∈ GR ∧ b.j 0 ∈ Icc 1 J ∧ b.j 1 ∈ Icc 1 L ∧
      b.a 2 ∈ offBank C A (b.j 0) (shell b).K ((shell b).X R) ∧
      b.a 3 ∈ offBank C B (b.j 1) (shell b).K ((shell b).X R) ∧
      ∃ x ∈ quads C A B R (shell b), addr (shell b) (mode (shell b)) x = b := by
  rw [mem_occupied, mem_shells]
  simp only [active, mem_image, and_assoc]
  rfl

/-- Zero or oversized layers in `GR` produce no shells: the first off-bank already
forces `1 ≤ R / (g*r)`. -/
theorem gr_bounds_of_mem_shells (hz : z ∈ shells C A B R J L GR) :
    0 < z.g ∧ 0 < z.r ∧ z.K ≤ R := by
  classical
  obtain ⟨_, _, _, hE, _⟩ := mem_shells.mp hz
  have hI : z.E ∈ Icc 1 (z.X R) := (mem_filter.mp hE).1
  obtain ⟨hpos, hle⟩ := mem_Icc.mp hI
  have hX := hpos.trans hle
  have hK : 0 < z.K := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [Shell.X, h] at hX
  exact ⟨Nat.pos_of_mul_pos_right hK, Nat.pos_of_mul_pos_left hK, (Nat.one_le_div_iff hK).mp hX⟩

/-- The recovered gcd/Möbius coordinates belong to the selected *positive* layers. -/
theorem gr_bounds_of_mem_occupied (hb : b ∈ occupied C A B R J L GR mode) :
    (b.a 0, b.a 1) ∈ GR ∧ 0 < b.a 0 ∧ 0 < b.a 1 ∧ b.a 0 * b.a 1 ≤ R := by
  have hz := (mem_occupied.mp hb).1
  exact ⟨(mem_shells.mp hz).1, gr_bounds_of_mem_shells hz⟩

end Membership

/-- The local supports are disjoint across distinct shells, even with nonconstant mode. -/
theorem occupied_pairwiseDisjoint (mode : Shell → Bool) :
    (↑(shells C A B R J L GR) : Set Shell).PairwiseDisjoint (fun z ↦ active C A B R z (mode z)) := by
  intro z _ w _ hzw
  exact disjoint_left.mpr fun _ hb hb' ↦ hzw ((recovered_shell hb).symm.trans (recovered_shell hb'))

/-- Expand a sum over `shells` in the order of the original outer indices. -/
theorem sum_shells {M : Type*} [AddCommMonoid M] (f : Shell → M) :
    ∑ z ∈ shells C A B R J L GR, f z =
      ∑ gr ∈ GR, ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 L,
        ∑ E ∈ offBank C A j (gr.1 * gr.2) (R / (gr.1 * gr.2)),
          ∑ E' ∈ offBank C B k (gr.1 * gr.2) (R / (gr.1 * gr.2)),
            f ⟨gr.1, gr.2, E, E', j, k⟩ := by
  simp only [shells, sum_map, sum_sigma, sum_product]
  rfl

/-- Sum a shell-dependent observable over the disjoint union, recovering the shell
from the address on the left. -/
theorem sum_occupied {M : Type*} [AddCommMonoid M] (mode : Shell → Bool) (F : Shell → Rect → M) :
    ∑ b ∈ occupied C A B R J L GR mode, F (shell b) b =
      ∑ z ∈ shells C A B R J L GR, ∑ b ∈ active C A B R z (mode z), F z b := by
  rw [occupied, sum_biUnion (occupied_pairwiseDisjoint C A B R J L GR mode)]
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun b hb ↦ ?_
  rw [recovered_shell hb]

/-- Open the *actual* `HostFreeze29.shellBlock`: distribute its Möbius factor over
the two off-banks, leaving exactly the nested `pnSum`s in `raw`. -/
theorem shellBlock_eq_sum_raw (g r j k : ℕ) (D : ℕ → ℝ) :
    shellBlock C A B R g r j k D =
      ∑ E ∈ offBank C A j (g * r) (R / (g * r)), ∑ E' ∈ offBank C B k (g * r) (R / (g * r)),
        let z : Shell := ⟨g, r, E, E', j, k⟩
        shellPref z * raw C A B R z (test C z D) := by
  simp only [shellBlock, shellPref, raw, test, Shell.X, Shell.K, mul_sum, mul_assoc]

/-- Finite outer reindexing before any dyadic reindexing of the matched variables. -/
theorem sum_shellBlock_eq_sum_shells (D : ℕ → ℝ) :
    (∑ gr ∈ GR, ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 L, shellBlock C A B R gr.1 gr.2 j k D) =
      ∑ z ∈ shells C A B R J L GR, shellPref z * raw C A B R z (test C z D) := by
  rw [sum_shells]
  simp only [shellBlock_eq_sum_raw]

/-- Flatten the selected shell blocks into a single sum over globally occupied addresses.
The sole input about the dyadic cells is the *local* identity `hreindex`. -/
theorem sum_shellBlock_eq_sum_occupied (mode : Shell → Bool) (D : ℕ → ℝ)
    (hreindex : ∀ z : Shell, raw C A B R z (test C z D) =
      ∑ b ∈ active C A B R z (mode z), axisPref b (mode z) * cell C A B R b (mode z) (test C z D)) :
    (∑ gr ∈ GR, ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 L, shellBlock C A B R gr.1 gr.2 j k D) =
      ∑ b ∈ occupied C A B R J L GR mode, shellPref (shell b) * axisPref b (mode (shell b)) *
        cell C A B R b (mode (shell b)) (test C (shell b) D) := by
  rw [sum_shellBlock_eq_sum_shells, sum_occupied C A B R J L GR mode (fun z b ↦
    shellPref z * axisPref b (mode z) * cell C A B R b (mode z) (test C z D))]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [hreindex z, mul_sum]
  simp only [mul_assoc]

end
end Erdos970.Dyad27
