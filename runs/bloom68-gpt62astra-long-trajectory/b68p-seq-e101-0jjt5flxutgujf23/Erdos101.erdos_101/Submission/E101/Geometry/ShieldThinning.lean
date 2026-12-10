import Mathlib

/-!
# Counting light rows and choosing a single live alphabet

The arguments are finite double counts. In the second, a column is an
entire live subset of wire names, not a separate choice of bits at each row.
-/
namespace E101.Shield
noncomputable section
open Finset
open scoped Classical

variable {R W : Type*} [Fintype W]

/-- Threshold on list size for row density `a`, wire bound `B`, and
per-wire strip coefficient `K`. In particular it does not depend on `L`. -/
def cutoff (a B K : ℝ) : ℕ := ⌈2*B*K/a⌉₊ + 1

/-- At least half the input rows have lists of size at most `cutoff`.
The only load premise is on the *transposed* incidence lists (one per wire). -/
theorem half_light (A : Finset R) (N : R → Finset W) {a B K L : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (wires : (Fintype.card W : ℝ) ≤ B*L) (dense : a*L^2 ≤ A.card)
    (strip : ∀ i, ((A.filter fun p => i ∈ N p).card : ℝ) ≤ K*L) :
    A.card ≤ 2 * (A.filter fun p => (N p).card ≤ cutoff a B K).card := by
  let M := cutoff a B K
  let H := A.filter fun p => ¬ (N p).card ≤ M
  let r (p : R) (i : W) := i ∈ N p
  have lo (p : R) (hp : p ∈ H) : (M : ℝ) ≤ (univ.bipartiteAbove r p).card := by
    have eq : univ.bipartiteAbove r p = N p := by ext; simp [r]
    rw [eq, Nat.cast_le]
    exact (lt_of_not_ge (mem_filter.mp hp).2).le
  have hi (i : W) (_ : i ∈ univ) : ((H.bipartiteBelow r i).card : ℝ) ≤ K*L := by
    apply le_trans _ (strip i)
    apply Nat.cast_le.mpr (card_le_card ?_)
    intro p hp
    obtain ⟨hp', near⟩ := (mem_bipartiteBelow r).mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp').1, near⟩
  have count : (H.card : ℝ)*M ≤ (Fintype.card W : ℝ)*(K*L) := by
    simpa only [nsmul_eq_mul, card_univ] using card_nsmul_le_card_nsmul r lo hi
  have cap : 2*B*K ≤ (M : ℝ)*a := by
    apply (div_le_iff₀ ha).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have pay : 2*(H.card : ℝ)*M ≤ (A.card : ℝ)*M := calc
    _ ≤ 2*((Fintype.card W : ℝ)*(K*L)) := by linarith only [count]
    _ ≤ 2*(B*L*(K*L)) := by gcongr
    _ = (2*B*K)*L^2 := by ring
    _ ≤ ((M : ℝ)*a)*L^2 := mul_le_mul_of_nonneg_right cap (sq_nonneg L)
    _ = (a*L^2)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right dense (Nat.cast_nonneg _)
  have pos : 0 < (M : ℝ) := by dsimp [M, cutoff]; positivity
  have half : 2*H.card ≤ A.card := by exact_mod_cast le_of_mul_le_mul_right pay pos
  have split : (A.filter fun p => (N p).card ≤ M).card + H.card = A.card := card_filter_add_card_filter_not _
  change A.card ≤ 2 * (A.filter fun p => (N p).card ≤ M).card
  omega

/-- Exact number of masks with prescribed live bits `I` on the closed list `N`.
The other `card W - N.card` bits are free. -/
theorem mask_count {I N : Finset W} (sub : I ⊆ N) :
    ((univ : Finset (Finset W)).filter fun b => b ∩ N = I).card = 2^(Fintype.card W - N.card) := by
  have eq : (univ.filter fun b : Finset W => b ∩ N = I) = Icc I (I ∪ Nᶜ) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Icc]
    constructor
    · intro e
      refine ⟨e ▸ inter_subset_left, fun i hi => ?_⟩
      by_cases hn : i ∈ N
      · exact mem_union_left _ (e ▸ mem_inter.mpr ⟨hi, hn⟩)
      · exact mem_union_right _ (mem_compl.mpr hn)
    · rintro ⟨lo, hi⟩
      apply Subset.antisymm _ (subset_inter lo sub)
      intro i h
      obtain ⟨hb, hn⟩ := mem_inter.mp h
      exact (mem_union.mp (hi hb)).resolve_right (fun hc => (mem_compl.mp hc) hn)
  have disj : Disjoint I Nᶜ := disjoint_left.mpr fun _ hi hc => (mem_compl.mp hc) (sub hi)
  rw [eq, card_Icc_finset subset_union_left, card_union_of_disjoint disj, card_compl, Nat.add_sub_cancel_left]

/-- For a common uniform mask, each bounded-list row succeeds with probability
at least `2⁻ᴹ`. Double count the successful `(row, mask)` pairs and choose a
maximizing mask. This also works when `M > card W`. -/
theorem exists_live_mask (G : Finset R) (N I : R → Finset W) {M : ℕ}
    (inside : ∀ p ∈ G, I p ⊆ N p) (light : ∀ p ∈ G, (N p).card ≤ M) :
    ∃ b : Finset W, G.card ≤ 2^M * (G.filter fun p => b ∩ N p = I p).card := by
  let r (p : R) (b : Finset W) := b ∩ N p = I p
  let rows (b : Finset W) := G.bipartiteBelow r b
  let n := Fintype.card W
  obtain ⟨b, _, best⟩ := (univ : Finset (Finset W)).exists_max_image (fun b => (rows b).card) univ_nonempty
  have prob (p : R) (hp : p ∈ G) : 2^(n-M) ≤ (univ.bipartiteAbove r p).card := calc
    _ ≤ 2^(n-(N p).card) := Nat.pow_le_pow_right (by decide) (by have := light p hp; omega)
    _ = _ := (mask_count (inside p hp)).symm
  have count : G.card * 2^(n-M) ≤ 2^n * (rows b).card := by
    simpa only [card_univ, Fintype.card_finset] using card_mul_le_card_mul r prob best
  have power : (2 : ℕ)^n ≤ 2^(n-M)*2^M := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨b, Nat.le_of_mul_le_mul_left (c := 2^(n-M)) ?_ (by positivity)⟩
  calc
    _ = G.card * 2^(n-M) := Nat.mul_comm ..
    _ ≤ 2^n * (rows b).card := count
    _ ≤ (2^(n-M)*2^M) * (rows b).card := Nat.mul_le_mul_right _ power
    _ = _ := Nat.mul_assoc ..

end
end E101.Shield
