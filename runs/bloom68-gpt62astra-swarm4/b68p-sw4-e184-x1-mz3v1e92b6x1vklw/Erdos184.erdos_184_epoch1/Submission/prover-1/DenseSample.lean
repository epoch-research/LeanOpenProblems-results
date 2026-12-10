import Submission.DenseTypes
import Submission.DenseSampleBuild

/-!
# Sampling the client graph and its bridge reservoirs

`EGDense.exists_sample_of_thinning` uses a single generic simultaneous thinning step.
Its test indices are vertices (internal neighborhoods), ordered pairs of vertices
(descending fans), and ordered pairs of cell labels (interface loads). Restricting to
the tests above the weight threshold gives exactly the hypotheses of the thinning lemma.
-/

open SimpleGraph Finset

namespace EGDense

universe u
variable {V : Type u} [Fintype V]

open Classical in
/-- The generic thinning guarantee, localized to the given scale and marked set. -/
def SampleThinning (b : ℕ) (T : Finset V) : Prop :=
  ∀ (I : Type u) [Fintype I], Fintype.card I ≤ b ^ 202 → ∀ w : I → V → ℕ,
    (∀ i, b ^ 88 ≤ ∑ v, w i v) → (∀ i v, w i v ≤ b ^ 40) →
    ∃ S₀ : Finset V, T.card ≤ 64 * (S₀ ∩ T).card ∧ ∀ i, 4 * (∑ v ∈ S₀, w i v) ≤ ∑ v, w i v

namespace SampleAux

open Classical in
/-- Apply thinning only to the large tests, keeping the original indexing for the output. -/
private theorem thin_large {b : ℕ} {T : Finset V} (thin : SampleThinning b T)
    {I : Type u} [Fintype I] (hI : Fintype.card I ≤ b ^ 202) (w : I → V → ℕ)
    (hcap : ∀ i v, w i v ≤ b ^ 40) : ∃ S₀ : Finset V, T.card ≤ 64 * (S₀ ∩ T).card ∧
      ∀ i, b ^ 88 ≤ ∑ v, w i v → 4 * (∑ v ∈ S₀, w i v) ≤ ∑ v, w i v := by
  classical
  let L := {i : I // b ^ 88 ≤ ∑ v, w i v}
  have hL : Fintype.card L ≤ b ^ 202 := (Fintype.card_subtype_le _).trans hI
  obtain ⟨S₀, hm, h⟩ := thin L hL (fun i ↦ w i.val) (fun i ↦ i.property) (fun i ↦ hcap i.val)
  exact ⟨S₀, hm, fun i hi ↦ h ⟨i, hi⟩⟩

private abbrev TestIdx (V : Type u) (b : ℕ) := V ⊕ ((V × V) ⊕ PairIdx b)

private theorem card_testIdx {b : ℕ} (hb : 2 ≤ b) (hhi : Fintype.card V ≤ b ^ 100) :
    Fintype.card (TestIdx V b) ≤ b ^ 202 := by
  have hbpos : 0 < b := by omega
  have h₁ := hhi.trans (Nat.pow_le_pow_right hbpos (by decide : 100 ≤ 200))
  have h₂ : Fintype.card V * Fintype.card V ≤ b ^ 200 :=
    (Nat.mul_le_mul hhi hhi).trans_eq (pow_add b 100 100).symm
  have h₃ := Nat.pow_le_pow_right hbpos (by decide : 8 ≤ 200)
  calc
    Fintype.card (TestIdx V b) = Fintype.card V + (Fintype.card V * Fintype.card V + b ^ 8) := by
      change Fintype.card (V ⊕ ((V × V) ⊕ PairIdx b)) = _
      rw [Fintype.card_sum, Fintype.card_sum, card_pairIdx, Fintype.card_prod]
    _ ≤ 3 * b ^ 200 := by omega
    _ ≤ b ^ 2 * b ^ 200 := Nat.mul_le_mul_right _
      ((by decide : 3 ≤ (2 : ℕ) ^ 2).trans (Nat.pow_le_pow_left hb 2))
    _ = b ^ 202 := (pow_add b 2 200).symm

open Classical in
private noncomputable def indicator (A : Finset V) (v : V) : ℕ := if v ∈ A then 1 else 0

open Classical in
omit [Fintype V] in
private theorem sum_indicator (S A : Finset V) : (∑ v ∈ S, indicator A v) = (S ∩ A).card := by
  rw [← filter_mem_eq_inter, card_filter]; rfl

omit [Fintype V] in
private theorem indicator_cap (A : Finset V) (v : V) : indicator A v ≤ 1 := by
  unfold indicator; split_ifs <;> decide

open Classical in
/-- An upper bound on the selected mass of an indicator leaves enough options outside. -/
private theorem options_of_test {b : ℕ} (hb : 2 ≤ b) {A S₀ : Finset V} (hbig : b ^ 88 ≤ A.card)
    (htest : 4 * (∑ v ∈ S₀, indicator A v) ≤ ∑ v, indicator A v) : b ^ 87 ≤ (A \ S₀).card := by
  rw [sum_indicator, sum_indicator, univ_inter, inter_comm] at htest
  have hsum := card_sdiff_add_card_inter A S₀
  have hgap : 2 * b ^ 87 ≤ b ^ 88 := (Nat.mul_le_mul_right _ hb).trans_eq (pow_succ' b 87).symm
  omega

end SampleAux

open SampleAux

/-- Conditional construction of all the fields of `Sample`, valid already for `b ≥ 2`.
`thin` can be supplied by `exists_sample_subset_of_two_le` from `Submission.DenseRandom`. -/
theorem exists_sample_of_thinning (G : SimpleGraph V) (b : ℕ) (hb : 2 ≤ b)
    (hlo : b ^ 99 ≤ Fintype.card V) (hhi : Fintype.card V ≤ b ^ 100)
    (C : CellData G b) (F : FanData G b C) (T : Finset V) (hT : Fintype.card V ≤ 8 * T.card)
    (thin : SampleThinning b T) : Nonempty (Sample G b C F T) := by
  classical
  let P := chooseInterfaces C
  let w : TestIdx V b → V → ℕ
    | .inl x => indicator (nb G (fiber C.lab (C.lab x)) x)
    | .inr (.inl yx) => indicator (F.down yx.1 yx.2)
    | .inr (.inr p) => load (P p).edges
  have hbpos : 0 < b := by omega
  have hw (i : TestIdx V b) (v : V) : w i v ≤ b ^ 40 := by
    rcases i with x | (yx | p)
    · exact (indicator_cap _ _).trans (Nat.one_le_pow _ _ hbpos)
    · exact (indicator_cap _ _).trans (Nat.one_le_pow _ _ hbpos)
    · exact (P p).load_le v
  obtain ⟨S₀, hm, h⟩ := thin_large thin (card_testIdx hb hhi) w hw
  apply assemble C F P hb hlo T S₀ hT hm
  · intro x
    have hsize := (Nat.pow_le_pow_right hbpos (by decide : 88 ≤ 93)).trans (C.deg x)
    apply options_of_test hb hsize
    apply h (.inl x)
    simpa only [w, sum_indicator, univ_inter] using hsize
  · intro y x hxy hn
    have hsize := F.large y x hxy hn
    apply options_of_test hb hsize
    apply h (.inr (.inl (y,x)))
    simpa only [w, sum_indicator, univ_inter] using hsize
  · intro p hbig
    have htotal := total_load (P p).edges (fun e he ↦ (mem_between.mp ((P p).sub he)).2.2.ne)
    have hbound := (Nat.pow_le_pow_right hbpos (by decide : 88 ≤ 90)).trans hbig
    have htest : b ^ 88 ≤ ∑ v, load (P p).edges v := by omega
    exact (h (.inr (.inr p)) htest).trans htotal.le

end EGDense
