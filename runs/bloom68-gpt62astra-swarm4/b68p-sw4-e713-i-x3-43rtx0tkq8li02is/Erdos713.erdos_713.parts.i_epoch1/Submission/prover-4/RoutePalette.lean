import Submission.RoutingDefs

/-!
# Thick common-neighbor palettes

A copy-free graph cannot contain a complete bipartite graph with one side of
size `s r + 1` and the other of size `Fintype.card (Right r)`. Counting the
possible small sides bounds the number of neighbors that see too much of a
palette. Double-counting incidences then bounds the palette itself.
-/

namespace Erdos713.Routing
open Erdos713.Fan Finset SimpleGraph
set_option backward.isDefEq.respectTransparency false

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- All vertices with codegree at least `d / q` (threshold tested by
cross multiplication). The diagonal is not removed. -/
noncomputable def thick (H : SimpleGraph W) (d q : ℕ) (x : W) : Finset W :=
  univ.filter fun y ↦ d ≤ q * (Nbh H x ∩ Nbh H y).card

@[simp] theorem mem_thick {H : SimpleGraph W} {d q : ℕ} {x y : W} :
    y ∈ thick H d q x ↔ d ≤ q * (Nbh H x ∩ Nbh H y).card := by simp [thick]

theorem thick_symm (H : SimpleGraph W) (d q : ℕ) (x y : W) :
    y ∈ thick H d q x ↔ x ∈ thick H d q y := by rw [mem_thick, mem_thick, inter_comm]

theorem mem_thick_self {H : SimpleGraph W} {d q : ℕ} {x : W} :
    x ∈ thick H d q x ↔ d ≤ q * (Nbh H x).card := by simp

theorem mul_codeg_lt_of_not_mem_thick {H : SimpleGraph W} {d q : ℕ} {x z : W}
    (hz : z ∉ thick H d q x) : q * (Nbh H x ∩ Nbh H z).card < d :=
  lt_of_not_ge (mt mem_thick.mpr hz)

theorem codeg_mul_le_of_not_mem_thick {H : SimpleGraph W} {d q : ℕ} {x z : W}
    (hz : z ∉ thick H d q x) : (Nbh H x ∩ Nbh H z).card * q ≤ d := by
  rw [mul_comm]; exact (mul_codeg_lt_of_not_mem_thick hz).le

private lemma palette_card_clone (r : ℕ) : Fintype.card (Clone r) = s r + 1 := by
  rw [← Fintype.card_congr (Clone.proxyTypeEquiv r)]
  have ho : Fintype.card OddSlot = 32 := by decide
  have hg : Fintype.card Guard = 15 := by decide
  have hb : Fintype.card Bundle = 9 := by decide
  simp [Fintype.card_sigma, ho, hg, hb, EvenSlot, s]
  ring

omit [Fintype W] [DecidableEq W] in
/-- A complete bipartite pair of the indicated sizes would already contain a
copy of the fan. No separate disjointness hypothesis is needed: a cross-edge
prevents any identification of a left vertex with a right one. -/
theorem fanFree_biclique_cap {r : ℕ} {H : SimpleGraph W} (hf : (G r).Free H)
    {P B : Finset W} (hP : s r < P.card) (hadj : ∀ a ∈ P, ∀ b ∈ B, H.Adj a b) :
    B.card < Fintype.card (Right r) := by
  classical
  by_contra! hB
  obtain ⟨l, hl⟩ := Function.Embedding.exists_of_card_le_finset (α := Clone r) (s := P)
    (by rw [palette_card_clone]; exact hP)
  obtain ⟨j, hj⟩ := Function.Embedding.exists_of_card_le_finset (α := Right r) hB
  have cross (a b) : H.Adj (l a) (j b) := hadj _ (hl ⟨a, rfl⟩) _ (hj ⟨b, rfl⟩)
  apply hf
  refine ⟨⟨⟨Sum.elim l j, ?_⟩, ?_⟩⟩
  · rintro (a|b) (a'|b') he
    · simp [G, fromRel] at he
    · exact cross a b'
    · exact (cross a' b).symm
    · simp [G, fromRel] at he
  · rintro (a|b) (a'|b') he
    · exact congrArg Sum.inl (l.injective he)
    · exact ((cross a b').ne he).elim
    · exact ((cross a' b).ne he.symm).elim
    · exact congrArg Sum.inr (j.injective he)

/-- Every exceptional vertex in `X` sees a size-`s r + 1` subset of `Y`.
A fixed subset can be seen by fewer than `Fintype.card (Right r)` vertices. -/
theorem overcap_card_le {r : ℕ} {H : SimpleGraph W} (hf : (G r).Free H) (X Y : Finset W) :
    (X.filter fun z ↦ s r < (Nbh H z ∩ Y).card).card ≤ Fintype.card (Right r) * 2^Y.card := by
  classical
  let B (P : Finset W) := X.filter fun z ↦ P ⊆ Nbh H z
  have cap (P) (hp : P ∈ Y.powersetCard (s r + 1)) : (B P).card ≤ Fintype.card (Right r) := by
    apply (fanFree_biclique_cap hf (P := P) (B := B P) ?_ ?_).le
    · rw [(mem_powersetCard.mp hp).2]; exact Nat.lt_succ_self _
    · intro a ha z hz
      exact (mem_Nbh.mp ((mem_filter.mp hz).2 ha)).symm
  have cover : (X.filter fun z ↦ s r < (Nbh H z ∩ Y).card) ⊆
      (Y.powersetCard (s r + 1)).biUnion B := by
    intro z hz
    obtain ⟨hzX, hzY⟩ := mem_filter.mp hz
    obtain ⟨P,hP,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hzY)
    exact mem_biUnion.mpr ⟨P, mem_powersetCard.mpr ⟨hP.trans inter_subset_right, hc⟩,
      mem_filter.mpr ⟨hzX, hP.trans inter_subset_left⟩⟩
  have hc : (Y.powersetCard (s r + 1)).card ≤ 2^Y.card := by
    rw [← card_powerset, powersetCard_eq_filter]; exact card_filter_le ..
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ P ∈ Y.powersetCard (s r + 1), (B P).card := card_biUnion_le
    _ ≤ ∑ _P ∈ Y.powersetCard (s r + 1), Fintype.card (Right r) := sum_le_sum cap
    _ = Fintype.card (Right r) * (Y.powersetCard (s r + 1)).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hc

/-- Two counts of incidences between a candidate palette and `Nbh H x`.
This identity does not require the two sides to be disjoint. -/
theorem sum_codeg_eq_sum_inter (H : SimpleGraph W) (x : W) (Y : Finset W) :
    (∑ y ∈ Y, (Nbh H x ∩ Nbh H y).card) = ∑ b ∈ Nbh H x, (Nbh H b ∩ Y).card := by
  classical
  have ha (y : W) : Nbh H x ∩ Nbh H y = (Nbh H x).bipartiteAbove H.Adj y := by
    ext z; simp only [mem_inter, mem_bipartiteAbove, mem_Nbh]
  have hb (b : W) : Nbh H b ∩ Y = Y.bipartiteBelow H.Adj b := by
    ext z; simp only [mem_inter, mem_bipartiteBelow, mem_Nbh]; rw [adj_comm, and_comm]
  simp_rw [ha, hb]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow H.Adj

/-- In the second count, charge at most `k` to each neighbor, and at most
`Y.card` extra to each exceptional neighbor. -/
theorem sum_codeg_le_of_overcap (H : SimpleGraph W) (x : W) (Y : Finset W) (k : ℕ) :
    (∑ y ∈ Y, (Nbh H x ∩ Nbh H y).card) ≤ k * (Nbh H x).card +
      Y.card * ((Nbh H x).filter fun b ↦ k < (Nbh H b ∩ Y).card).card := by
  rw [sum_codeg_eq_sum_inter]
  let f (b : W) := (Nbh H b ∩ Y).card
  have hpt (b : W) : f b ≤ k + (if k < f b then Y.card else 0) := by
    split_ifs with h
    · exact (card_le_card inter_subset_right).trans (Nat.le_add_left ..)
    · omega
  calc
    _ ≤ ∑ b ∈ Nbh H x, (k + if k < f b then Y.card else 0) := sum_le_sum fun b _ ↦ hpt b
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [f, mul_comm]

/-- Test size used to rule out large thick palettes. -/
def paletteSize (r A q : ℕ) : ℕ := (s r + 2) * (A + 1) * (q + 1)

/-- Uniform bound on exceptional neighbors after the palette size is bounded. -/
noncomputable def paletteFlags (r A q : ℕ) : ℕ := Fintype.card (Right r) * 2^(paletteSize r A q)

/-- Explicit bounds; only the degree of the single vertex `x` needs to be
controlled. Even `q = 0` causes no problem for the cross-multiplied proof. -/
theorem thick_bounds_explicit {r A q d : ℕ} {H : SimpleGraph W}
    (hd : q * (paletteSize r A q * paletteFlags r A q) < d) (hf : (G r).Free H)
    (x : W) (hdeg : (Nbh H x).card ≤ A*d) :
    (thick H d q x).card < paletteSize r A q ∧
      ((Nbh H x).filter fun z ↦ s r < (Nbh H z ∩ thick H d q x).card).card ≤ paletteFlags r A q := by
  let h := paletteSize r A q
  let E := paletteFlags r A q
  let T := thick H d q x
  have ht : T.card < h := by
    by_contra! hlarge
    obtain ⟨Y, hYT, hY⟩ := exists_subset_card_eq hlarge
    have hlo : h*d ≤ q * ∑ y ∈ Y, (Nbh H x ∩ Nbh H y).card := calc
      h*d = ∑ _y ∈ Y, d := by simp [hY]
      _ ≤ ∑ y ∈ Y, q * (Nbh H x ∩ Nbh H y).card := sum_le_sum fun _ hy ↦ mem_thick.mp (hYT hy)
      _ = _ := (mul_sum ..).symm
    have hex : ((Nbh H x).filter fun z ↦ s r < (Nbh H z ∩ Y).card).card ≤ E := by
      simpa only [hY, h, E, paletteFlags] using overcap_card_le hf (Nbh H x) Y
    have hhi : (∑ y ∈ Y, (Nbh H x ∩ Nbh H y).card) ≤ s r*(A*d) + h*E :=
      (sum_codeg_le_of_overcap H x Y (s r)).trans
        (Nat.add_le_add (Nat.mul_le_mul_left _ hdeg) (Nat.mul_le_mul hY.le hex))
    have gap : q*s r*A + 1 ≤ h := by
      apply Nat.succ_le_of_lt
      calc
        q*s r*A = (s r*A)*q := by ring
        _ ≤ ((s r+2)*(A+1))*q := by gcongr <;> omega
        _ < ((s r+2)*(A+1))*(q+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self q) (by positivity)
    have hc := (Nat.mul_le_mul_right d gap).trans (hlo.trans (Nat.mul_le_mul_left q hhi))
    have : d ≤ q*(h*E) := by nlinarith only [hc]
    exact (not_lt_of_ge this) hd
  exact ⟨ht, (overcap_card_le hf (Nbh H x) T).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht.le))⟩

/-- A single constant bounds the palette size and the number of over-cap
neighbors, uniformly over all graph orders and all sufficiently large scales. -/
theorem exists_thick_bounds (r A q : ℕ) (_hq : 0 < q) :
    ∃ c d0 : ℕ, ∀ d ≥ d0, ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      (G r).Free H → (∀ x, (Nbh H x).card ≤ A*d) → ∀ x,
        (thick H d q x).card ≤ c ∧
        ((Nbh H x).filter fun z ↦ s r < (Nbh H z ∩ thick H d q x).card).card ≤ c := by
  let h := paletteSize r A q
  let E := paletteFlags r A q
  refine ⟨max h E, q*(h*E) + 1, ?_⟩
  intro d hd V _ _ H hf hdeg x
  obtain ⟨hT, hB⟩ := thick_bounds_explicit hd hf x (hdeg x)
  exact ⟨hT.le.trans (le_max_left ..), hB.trans (le_max_right ..)⟩

/-- First-moment identity for the thick palette, including diagonal codegrees. -/
theorem thick_first_moment (H : SimpleGraph W) (d q : ℕ) (x : W) :
    (∑ y ∈ thick H d q x, (Nbh H x ∩ Nbh H y).card) =
      ∑ z ∈ Nbh H x, (Nbh H z ∩ thick H d q x).card :=
  sum_codeg_eq_sum_inter H x _

/-- Apply both caps from `exists_thick_bounds` to get the desired additive
`c^2` error in the first moment. -/
theorem thick_first_moment_le {H : SimpleGraph W} {r d q c : ℕ} {x : W}
    (hT : (thick H d q x).card ≤ c)
    (hB : ((Nbh H x).filter fun z ↦ s r < (Nbh H z ∩ thick H d q x).card).card ≤ c) :
    (∑ y ∈ thick H d q x, (Nbh H x ∩ Nbh H y).card) ≤ s r * (Nbh H x).card + c^2 := by
  rw [sq]
  exact (sum_codeg_le_of_overcap H x _ (s r)).trans (Nat.add_le_add_left (Nat.mul_le_mul hT hB) _)

end Erdos713.Routing
