import Submission.Proof.PacketChoices
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Sparsity of diameter sites

A pair of pins at distance two determines just one unit-circle center, its
midpoint. After halving all coordinates, common neighbors in the distance-two
graph become common unit neighbors, of which two distinct pins have at most two.
-/

namespace Audit104.PairRoots

noncomputable section

/-- Unordered pairs of pins at distance exactly two. -/
def diamEdges (P : Finset ℂ) : Finset (Sym2 ℂ) :=
  (edges P).filter fun e ↦ length e = 2

/-- The midpoint does not depend on which endpoint is first. -/
def pairMidpoint : Sym2 ℂ → ℂ :=
  Sym2.lift ⟨fun a b ↦ (a + b) / 2, fun a b ↦ congrArg (· / 2) (add_comm a b)⟩

/-- All midpoints of distance-two pairs, counted without repetitions. -/
def diameterSites (P : Finset ℂ) : Finset ℂ := (diamEdges P).image pairMidpoint

theorem mem_diameterSites_of_nonempty {P : Finset ℂ} {z : ℂ} :
    (diameters P z).Nonempty → z ∈ diameterSites P := by
  rintro ⟨e, he⟩
  revert he
  refine e.ind ?_
  intro a b he
  obtain ⟨hedge, hd⟩ := Finset.mem_filter.mp he
  obtain ⟨ha, hb, hab⟩ := mk_mem_edges.mp hedge
  obtain ⟨haP, haz⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbP, hbz⟩ := Finset.mem_filter.mp hb
  change ‖a - b‖ = 2 at hd
  have hswap := (center_eq_swap_iff hab hd.le).mpr hd
  have hz : z = center a b := by
    simpa only [mem_choices, ← hswap, or_self] using mem_choices_of_unit hab haz hbz
  refine Finset.mem_image.mpr ⟨s(a,b), Finset.mem_filter.mpr
    ⟨mk_mem_edges.mpr ⟨haP, hbP, hab⟩, hd⟩, ?_⟩
  change (a + b) / 2 = z
  rw [hz, ← center_add_swap a b, ← hswap]
  ring

private def diamNeighbors (P : Finset ℂ) (a : ℂ) : Finset ℂ := P.filter fun x ↦ ‖a - x‖ = 2

/-- Halving is injective and takes the common distance-two neighbors of `a,b`
into the two unit choices for `a / 2, b / 2`. -/
private theorem card_common_le_two (P : Finset ℂ) {a b : ℂ} (hab : a ≠ b) :
    (P.filter fun x ↦ ‖x - a‖ = 2 ∧ ‖x - b‖ = 2).card ≤ 2 := by
  have hinj : Function.Injective (fun x : ℂ ↦ x / 2) :=
    fun _ _ h ↦ (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp h
  have unit {x c : ℂ} (h : ‖x - c‖ = 2) : ‖c / 2 - x / 2‖ = 1 := by
    rw [← sub_div, Complex.norm_div, norm_sub_rev c x, h, Complex.norm_two]
    norm_num
  refine (Finset.card_le_card_of_injOn (fun x : ℂ ↦ x / 2)
    (t := choices (a / 2) (b / 2)) ?_ hinj.injOn).trans (card_choices_le ..)
  intro x hx
  obtain ⟨_, hxa, hxb⟩ := Finset.mem_filter.mp hx
  exact mem_choices_of_unit (hinj.ne hab) (unit hxa) (unit hxb)

private theorem card_diamEdges_le_sum (P : Finset ℂ) :
    (diamEdges P).card ≤ ∑ a ∈ P, (diamNeighbors P a).card := by
  classical
  have hsub : diamEdges P ⊆ P.biUnion (fun a ↦ (diamNeighbors P a).image (Sym2.mk a)) := by
    apply Sym2.ind
    intro a b he
    obtain ⟨hedge, hd⟩ := Finset.mem_filter.mp he
    obtain ⟨ha, hb, _⟩ := mk_mem_edges.mp hedge
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr
      ⟨b, Finset.mem_filter.mpr ⟨hb, hd⟩, rfl⟩⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le

/-- For the ordered edge count `m` and number of pins `n`, we have
`m² ≤ n (m + 2 n²)`: count pairs of distinct neighbors by their endpoints. -/
private theorem ordered_edge_energy (P : Finset ℂ) :
    (∑ x ∈ P, (diamNeighbors P x).card) ^ 2 ≤
      P.card * ((∑ x ∈ P, (diamNeighbors P x).card) + 2 * P.card ^ 2) := by
  classical
  let r (x : ℂ) (p : ℂ × ℂ) := ‖x - p.1‖ = 2 ∧ ‖x - p.2‖ = 2
  have above (x : ℂ) : P.offDiag.bipartiteAbove r x = (diamNeighbors P x).offDiag := by
    ext p
    simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, diamNeighbors, Finset.mem_filter, r]
    tauto
  have off : (∑ x ∈ P, (diamNeighbors P x).offDiag.card) ≤ 2 * P.card ^ 2 := calc
    _ = ∑ p ∈ P.offDiag, (P.bipartiteBelow r p).card := by
      simpa only [above] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := P) (t := P.offDiag))
    _ ≤ ∑ _ ∈ P.offDiag, 2 := Finset.sum_le_sum fun p hp ↦
      card_common_le_two P (Finset.mem_offDiag.mp hp).2.2
    _ ≤ 2 * P.card ^ 2 := by
      simp only [Finset.sum_const, smul_eq_mul, Finset.offDiag_card, sq]
      rw [mul_comm 2]
      exact Nat.mul_le_mul_right 2 (Nat.sub_le ..)
  have hsplit (x : ℂ) : (diamNeighbors P x).card ^ 2 =
      (diamNeighbors P x).card + (diamNeighbors P x).offDiag.card := by
    rw [sq, Finset.offDiag_card, Nat.add_sub_of_le (Nat.le_mul_self _)]
  calc
    _ ≤ P.card * ∑ x ∈ P, (diamNeighbors P x).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      simp_rw [hsplit, Finset.sum_add_distrib]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left off _)

/-- An explicit bound, with no size threshold. -/
theorem diameterSites_sq_le (P : Finset ℂ) : (diameterSites P).card ^ 2 ≤ 3 * P.card ^ 3 := by
  have hm : (∑ x ∈ P, (diamNeighbors P x).card) ≤ P.card ^ 2 := calc
    _ ≤ ∑ _ ∈ P, P.card := Finset.sum_le_sum fun x _ ↦ Finset.card_filter_le ..
    _ = P.card ^ 2 := by simp [sq]
  calc
    (diameterSites P).card ^ 2 ≤ (∑ x ∈ P, (diamNeighbors P x).card) ^ 2 :=
      Nat.pow_le_pow_left (Finset.card_image_le.trans (card_diamEdges_le_sum P)) _
    _ ≤ _ := ordered_edge_energy P
    _ ≤ P.card * (P.card ^ 2 + 2 * P.card ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _)
    _ = 3 * P.card ^ 3 := by ring

theorem sparse_diameterSites : ∀ b : ℕ, ∃ N : ℕ, ∀ P : Finset ℂ,
    N ≤ P.card → b * (diameterSites P).card ≤ P.card ^ 2 := by
  intro b
  refine ⟨3 * b ^ 2, fun P hN ↦ ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (b * (diameterSites P).card) ^ 2 = b ^ 2 * (diameterSites P).card ^ 2 := mul_pow ..
    _ ≤ b ^ 2 * (3 * P.card ^ 3) := Nat.mul_le_mul_left _ (diameterSites_sq_le P)
    _ = (3 * b ^ 2) * P.card ^ 3 := by ring
    _ ≤ P.card * P.card ^ 3 := Nat.mul_le_mul_right _ hN
    _ = (P.card ^ 2) ^ 2 := by ring

end
end Audit104.PairRoots
