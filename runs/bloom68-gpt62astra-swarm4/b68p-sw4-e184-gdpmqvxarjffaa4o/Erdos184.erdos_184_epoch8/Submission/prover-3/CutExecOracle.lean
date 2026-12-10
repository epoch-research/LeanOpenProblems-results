import Submission.PoolRoutes
import Submission.RouteMany

/-!
# A deterministic routing oracle on cut-dense blocks

The oracle's degree bound counts forbidden neighbors in `S`. Restricting that count to
`K c ⊆ S` gives the bound needed by `EG.cutDense_shortPath` on the requested block.
The threshold `Zcap + 2 * D + 1` includes the case `Z.card = Zcap`.
-/

namespace EG.RouteMany

variable {V C : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X : Finset V} {K : C → Finset V} {L D Zcap : ℕ}

/-- A block-dependent density suffices. The blocks need neither be disjoint nor cover `S`. -/
theorem oracle_of_cutDense_varying (d : C → ℝ) (hK : ∀ c, K c ⊆ S)
    (hd : ∀ c, 0 < d c) (hd1 : ∀ c, d c ≤ 1)
    (hblocks : ∀ c, 2 ≤ (K c).card ∧ CutDense G (K c) (d c))
    (hL : ∀ c, 2 * ⌈8 / d c⌉₊ + 2 ≤ L)
    (hroom : ∀ c, ((Zcap + 2 * D : ℕ) : ℝ) < d c ^ 2 * (K c).card / 4) :
    Oracle G S K L D (Zcap + 2 * D + 1) := by
  intro c x hx y hy Z H instH hdeg hcost
  have hdegK (v : V) (hv : v ∈ K c) : degreeOn H (K c) v ≤ D := calc
    degreeOn H (K c) v ≤ degreeOn H S v :=
      Finset.card_le_card (Finset.filter_subset_filter _ (hK c))
    _ ≤ D := hdeg v (hK c hv)
  have hle : Z.card + 2 * D ≤ Zcap + 2 * D := Nat.le_of_lt_succ hcost
  obtain ⟨p, hp, hlen, hsupp, hedges⟩ :=
    cutDense_shortPath G (K c) (d c) (hblocks c).2 (hd c) (hd1 c) (hblocks c).1 Z H D hdegK
      ((Nat.cast_le.mpr hle).trans_lt (hroom c)) x hx y hy
  exact ⟨p, hp, hlen.trans (hL c), hsupp, hedges⟩

/-- The uniform-density oracle, with common length bound `L` and deletion cap `Zcap`. -/
theorem oracle_of_cutDense (δ : ℝ) (hK : ∀ c, K c ⊆ S) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hblocks : ∀ c, 2 ≤ (K c).card ∧ CutDense G (K c) δ)
    (hL : 2 * ⌈8 / δ⌉₊ + 2 ≤ L)
    (hroom : ∀ c, ((Zcap + 2 * D : ℕ) : ℝ) < δ ^ 2 * (K c).card / 4) :
    Oracle G S K L D (Zcap + 2 * D + 1) :=
  oracle_of_cutDense_varying (fun _ => δ) hK (fun _ => hδ) (fun _ => hδ1) hblocks (fun _ => hL) hroom

/-- For a partition of `X ⊆ S`, use actual parts as labels. All density and budget
hypotheses are restricted to members of `P.parts`, even if `d` is defined elsewhere. -/
theorem oracle_of_cutDense_parts_varying (P : Finpartition X) (hXS : X ⊆ S) (d : Finset V → ℝ)
    (hd : ∀ A ∈ P.parts, 0 < d A) (hd1 : ∀ A ∈ P.parts, d A ≤ 1)
    (hblocks : ∀ A ∈ P.parts, 2 ≤ A.card ∧ CutDense G A (d A))
    (hL : ∀ A ∈ P.parts, 2 * ⌈8 / d A⌉₊ + 2 ≤ L)
    (hroom : ∀ A ∈ P.parts, ((Zcap + 2 * D : ℕ) : ℝ) < d A ^ 2 * A.card / 4) :
    Oracle G S (Subtype.val : ↥P.parts → Finset V) L D (Zcap + 2 * D + 1) :=
  oracle_of_cutDense_varying (fun c : P.parts => d c.val) (fun c => (P.subset c.property).trans hXS)
    (fun c => hd _ c.property) (fun c => hd1 _ c.property) (fun c => hblocks _ c.property)
    (fun c => hL _ c.property) (fun c => hroom _ c.property)

/-- Partition oracle for a uniform density; no hypotheses on nonparts are needed. -/
theorem oracle_of_cutDense_parts (P : Finpartition X) (hXS : X ⊆ S) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hblocks : ∀ A ∈ P.parts, 2 ≤ A.card ∧ CutDense G A δ)
    (hL : 2 * ⌈8 / δ⌉₊ + 2 ≤ L)
    (hroom : ∀ A ∈ P.parts, ((Zcap + 2 * D : ℕ) : ℝ) < δ ^ 2 * A.card / 4) :
    Oracle G S (Subtype.val : ↥P.parts → Finset V) L D (Zcap + 2 * D + 1) :=
  oracle_of_cutDense_parts_varying P hXS (fun _ => δ) (fun _ _ => hδ) (fun _ _ => hδ1)
    hblocks (fun _ _ => hL) hroom

end EG.RouteMany
