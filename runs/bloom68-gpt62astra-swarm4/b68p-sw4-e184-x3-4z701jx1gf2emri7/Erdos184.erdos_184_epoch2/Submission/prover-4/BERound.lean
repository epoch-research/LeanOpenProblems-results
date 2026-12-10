import Submission.EGCost
import Submission.EGOracles
import Submission.EGPackingTransfer

/-!
# Extraction from bounded bags and strong cores

First remove edge-disjoint long cycles. On the short remainder, split the
bags into cores. If they overlap too much, retry on their vertex union. Each
retry at least halves the support; all dropped edges, including those from
previous retries, are counted as weak.
-/

namespace Erdos184.BackupExtraction
open EG Finset
universe u
variable {V : Type u}

open Classical in
/-- The peeled edges have an actual partition, all of whose parts are long cycles. -/
theorem peel_long_cycles (E : Edges V) (k : ℕ) :
    ∃ (F : Edges V) (D : Finset (Edges V)), F ⊆ E ∧ Short F k ∧ Partitions D (E \ F) ∧
      ∀ A ∈ D, ∃ p : List V, p.Nodup ∧ 3 ≤ p.length ∧ k < p.length ∧ cycleEdges p = A := by
  induction E using Finset.strongInductionOn with | _ E ih =>
  by_cases h : Short E k
  · exact ⟨E, ∅, Subset.rfl, h, by simp, by simp⟩
  simp only [Short, not_forall, not_le] at h
  obtain ⟨p, hn, h₃, hpE, hp⟩ := h
  let A := cycleEdges p
  have hAE : A ⊆ E := hpE
  have hA : A.Nonempty := card_pos.mp (by
    rw [show A.card = p.length from PackingTransfer.card_cycleEdges hn h₃]
    omega)
  obtain ⟨F, D, hF, hshort, hD, hlong⟩ := ih (E \ A) (sdiff_ssubset hAE hA)
  have hsub : E \ A ⊆ E := sdiff_subset
  have hdis : Disjoint A ((E \ A) \ F) := disjoint_sdiff.mono_right sdiff_subset
  have hcover : A ∪ ((E \ A) \ F) = E \ F := by
    simpa only [Finset.sdiff_sdiff_eq_self hAE] using sdiff_union_sdiff_cancel hsub hF
  refine ⟨F, {A} ∪ D, hF.trans hsub, hshort, hcover ▸ (partitions_singleton A).union hD hdis, ?_⟩
  intro B hB
  rcases mem_union.mp hB with hB | hB
  · exact ⟨p, hn, h₃, hp, (mem_singleton.mp hB).symm⟩
  · exact hlong B hB

open Classical in
/-- Measure the long-cycle partition in units of `k` edges per part. -/
private theorem peel_with_budget (E : Edges V) (k : ℕ) :
    ∃ F ⊆ E, Short F k ∧ cost (E \ F) * k ≤ E.card := by
  obtain ⟨F, D, hF, hs, hd, hp⟩ := peel_long_cycles E k
  have hpiece : ∀ A ∈ D, IsPiece A := by
    intro A hA
    obtain ⟨p, hn, h₃, _, rfl⟩ := hp A hA
    exact isPiece_cycleEdges hn h₃
  have hn : cost (E \ F) ≤ D.card := cost_le_of_admits ⟨D, hpiece, hd, le_rfl⟩
  refine ⟨F, hF, hs, ?_⟩
  calc
    cost (E \ F) * k ≤ D.card * k := Nat.mul_le_mul_right _ hn
    _ = ∑ _ ∈ D, k := by simp
    _ ≤ ∑ A ∈ D, A.card := by
      apply Finset.sum_le_sum
      intro A hA
      obtain ⟨p, hn, h₃, hlen, rfl⟩ := hp A hA
      exact (PackingTransfer.card_cycleEdges hn h₃).symm ▸ hlen.le
    _ = (E \ F).card := hd.card_eq_sum.symm
    _ ≤ E.card := card_le_card sdiff_subset

open Classical in
/-- Retry on the union of retained cores until their overlap is acceptable.
The loss is measured against the *initial* short graph, with factor two for
all retries combined. -/
theorem repack_cores {k a M L : ℕ}
    (step : ∀ (S : Finset V) (F : Edges V), Loopless F → Supported F S → Short F k →
      ∃ c : Cores F S a M, bankMass c.banks ≤ 3 * S.card ∧
        (F \ bankEdges c.banks).card ≤ S.card * L)
    (S : Finset V) (F : Edges V) (hl : Loopless F) (hs : Supported F S) (hk : Short F k) :
    ∃ c : Cores F S a M, bankMass c.banks ≤ 8 * (bankUnion c.banks).card ∧
      (F \ bankEdges c.banks).card ≤ (2 * S.card) * L := by
  obtain ⟨c, hm, hw⟩ := step S F hl hs hk
  by_cases h : bankMass c.banks ≤ 8 * (bankUnion c.banks).card
  · exact ⟨c, h, hw.trans (Nat.mul_le_mul_right L (by omega))⟩
  have hU : bankUnion c.banks ⊆ S := bankUnion_subset_iff.mpr c.domains
  have hhalf : 2 * (bankUnion c.banks).card ≤ S.card := by omega
  obtain ⟨d, hd, hwd⟩ := repack_cores step (bankUnion c.banks) (bankEdges c.banks)
    (hl.mono c.sub) (supported_bankEdges c.supports)
    (fun p hn h₃ hpe => hk p hn h₃ (hpe.trans c.sub))
  let result : Cores F S a M := { d with
    domains := fun b hb => (d.domains b hb).trans hU
    sub := d.sub.trans c.sub }
  refine ⟨result, hd, ?_⟩
  change (F \ bankEdges d.banks).card ≤ _
  rw [card_sdiff_of_subset (d.sub.trans c.sub), Nat.two_mul, Nat.add_mul]
  rw [card_sdiff_of_subset c.sub] at hw
  rw [card_sdiff_of_subset d.sub] at hwd
  have := hwd.trans (Nat.mul_le_mul_right L hhalf)
  omega
termination_by S.card
decreasing_by omega

section Scales

set_option exponentiation.threshold 10020

/-- The bag size bound fits in the round's upper size limit. -/
private theorem size_at_scale {T : ℕ} (hT : 65536 ≤ T) : 4 * T ^ 10010 ≤ T ^ 10020 := by
  calc
    4 * T ^ 10010 ≤ T ^ 10 * T ^ 10010 := Nat.mul_le_mul_right _
      ((show 4 ≤ T by omega).trans (Nat.le_self_pow (by decide) T))
    _ = _ := (Nat.pow_add T 10 10010).symm

/-- The geometric factor `2`, bag-mass factor `3` and split logarithm all
fit in the five powers of `T` between the cut and weak-edge thresholds. -/
private theorem loss_at_scale {T : ℕ} (hT : 65536 ≤ T) :
    2 * (3 * T ^ 9990 * ((4 * T ^ 10010).log2 + 1)) ≤ T ^ 9995 := by
  have hM : 4 * T ^ 10010 ≤ 2 ^ (2 + T * 10010) := by
    calc
      4 * T ^ 10010 ≤ 4 * (2 ^ T) ^ 10010 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [Nat.pow_add, Nat.pow_mul]
  have hlog : (4 * T ^ 10010).log2 ≤ 2 + T * 10010 := by
    calc
      _ ≤ (2 ^ (2 + T * 10010)).log2 := by
        simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hM
      _ = _ := Nat.log2_two_pow
  have h₂ : 6 * ((4 * T ^ 10010).log2 + 1) ≤ T ^ 2 := by
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_right T (show 60061 ≤ T by omega)
    omega
  calc
    2 * (3 * T ^ 9990 * ((4 * T ^ 10010).log2 + 1)) =
        T ^ 9990 * (6 * ((4 * T ^ 10010).log2 + 1)) := by
      rw [show (6 : ℕ) = 2 * 3 by decide]; ac_rfl
    _ ≤ T ^ 9990 * T ^ 5 := Nat.mul_le_mul_left _
      (h₂.trans (Nat.pow_le_pow_right (by omega) (by decide)))
    _ = _ := (Nat.pow_add T 9990 5).symm

open Classical in
/-- Uniform extraction from a bounded-bag decomposition and a strong-core
split, with no assumptions on the ambient finite type other than finiteness. -/
theorem extracts_of_helpers
    (Hbag : ∀ {V : Type u} [Fintype V] (E : Edges V) (S : Finset V) (k : ℕ),
      Loopless E → Supported E S → 2 ≤ k → Short E k → Nonempty (BagData E S (4 * k)))
    (Hsplit : ∀ {V : Type u} [Fintype V] {E : Edges V} {S : Finset V} {M : ℕ}
      (input : BagData E S M), Loopless E → ∀ a : ℕ, 1 ≤ a →
      ∃ c : Cores E S a M, bankMass c.banks ≤ bankMass input.bags ∧
        (E \ bankEdges c.banks).card ≤ bankMass input.bags * a * (Nat.log2 M + 1)) :
    ∃ T₀ : ℕ, ∀ {V : Type u} [Fintype V], Extracts V T₀ := by
  refine ⟨65536, ?_⟩
  intro V _ T hT S E hl hs he
  let k := T ^ 10010
  let a := T ^ 9990
  let M := 4 * k
  let L := 3 * a * (Nat.log2 M + 1)
  have ht : 0 < T := by omega
  have hk : 2 ≤ k := (show 2 ≤ T by omega).trans (Nat.le_self_pow (by decide) T)
  have ha : 1 ≤ a := Nat.one_le_pow _ _ ht
  obtain ⟨F, hFE, hshort, hcost⟩ := peel_with_budget E k
  have hdebit : cost (E \ F) * T ^ 10 ≤ S.card := by
    apply (Nat.mul_le_mul_right_iff (Nat.pow_pos ht : 0 < T ^ 10000)).mp
    calc
      (cost (E \ F) * T ^ 10) * T ^ 10000 = cost (E \ F) * T ^ (10 + 10000) := by
        rw [Nat.mul_assoc, Nat.pow_add]
      _ ≤ S.card * T ^ 10000 := hcost.trans he
  have step : ∀ (U : Finset V) (G : Edges V), Loopless G → Supported G U → Short G k →
      ∃ c : Cores G U a M, bankMass c.banks ≤ 3 * U.card ∧
        (G \ bankEdges c.banks).card ≤ U.card * L := by
    intro U G hG hsG hshortG
    obtain ⟨b⟩ := Hbag G U k hG hsG hk hshortG
    obtain ⟨c, hm, hw⟩ := Hsplit b hG a ha
    refine ⟨c, hm.trans b.mass_le, ?_⟩
    calc
      (G \ bankEdges c.banks).card ≤ bankMass b.bags * a * (Nat.log2 M + 1) := hw
      _ ≤ (3 * U.card) * a * (Nat.log2 M + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b.mass_le)
      _ = U.card * L := by dsimp only [L]; ac_rfl
  obtain ⟨c, hoverlap, hweak⟩ :=
    repack_cores step S F (hl.mono hFE) (hs.mono_edges hFE) hshort
  have hcover : bankEdges c.banks ∪ (F \ bankEdges c.banks) = F := union_sdiff_of_subset c.sub
  exact ⟨{
    banks := c.banks
    weak := F \ bankEdges c.banks
    domains := c.domains
    supports := c.supports
    strong := c.strong
    sizes := fun b hb => ⟨(c.sizes b hb).1, (c.sizes b hb).2.trans (size_at_scale hT)⟩
    disjoint := c.disjoint
    weakDisj := Finset.disjoint_sdiff
    kept := by rwa [hcover]
    weakSmall := calc
      _ ≤ (2 * S.card) * L := hweak
      _ = S.card * (2 * L) := by ac_rfl
      _ ≤ S.card * T ^ 9995 := Nat.mul_le_mul_left _ (loss_at_scale hT)
    overlap := hoverlap
    debit := by rwa [hcover] }⟩

end Scales
end Erdos184.BackupExtraction
