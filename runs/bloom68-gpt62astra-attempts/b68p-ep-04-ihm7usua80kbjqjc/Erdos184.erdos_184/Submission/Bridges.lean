import Submission.BridgesSelection

/-! Bridge pools between pairs of router labels. Small rows are paid for by
edge removals. A large row either reaches the truncation level (and can supply
the capped demand), or contains every demand edge because the selected
terminals avoid saturated endpoints. -/

namespace EG
open Finset BridgeConstruction

private theorem inside_le {V : Type*} [Fintype V] {G : SimpleGraph V} {A T : Finset V}
    (h : A ⊆ T) : inside G A ⊆ inside G T := by
  classical
  intro e he
  obtain ⟨heg, heA⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨heg, fun v hv => h (heA v hv)⟩

open Classical in
/-- At an endpoint, one of the two labels is fixed. Only the other label
needs to be summed over, rather than all pairs of labels. -/
private theorem endpoint_load {V : Type*} [Fintype V] {G : SimpleGraph V} {W S : Finset V} {k : ℕ}
    (R : Routers G W S k) (Q : Finset (Sym2 (Finset V))) (H : Sym2 (Finset V) → Finset (Sym2 V))
    {F : Finset (Sym2 V)} (hf : F ⊆ Q.biUnion H) {L : ℕ}
    (hsub : ∀ q, H q ⊆ betweenLabels (inside G R.T) R.label q) (hdeg : ∀ q v, inc (H q) v ≤ L)
    (v : V) : inc F v ≤ R.clusters.card * L := by
  classical
  let J (c : Finset V) := (H s(R.label v, c)).filter (fun e => v ∈ e)
  have hs : F.filter (fun e => v ∈ e) ⊆ R.clusters.biUnion J := by
    intro e he
    obtain ⟨heF, hv⟩ := mem_filter.mp he
    obtain ⟨q, _, heH⟩ := mem_biUnion.mp (hf heF)
    obtain ⟨hin, hq⟩ := mem_filter.mp (hsub q heH)
    obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv
    have huT := (mem_filter.mp hin).2 u (show u ∈ e by rw [hu]; exact Sym2.mem_mk_right v u)
    have heq : s(R.label v, R.label u) = q := by simpa only [hu, Sym2.map_mk] using hq
    exact mem_biUnion.mpr ⟨R.label u, R.label_mem u huT, mem_filter.mpr ⟨by rwa [heq], hv⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le_card_mul _ J L fun c _ => hdeg _ v)

set_option exponentiation.threshold 2000 in
/-- Construct the bridge sets and their per-label-pair capacity certificates. -/
theorem makeBridges {V : Type*} [Fintype V] {G : SimpleGraph V} {W S : Finset V} {k : ℕ}
    (R : Routers G W S k) (hk : Scale k S.card) : Nonempty (Bridges R) := by
  classical
  let Q := R.clusters.sym2.filter (fun q => ¬q.IsDiag)
  have hQcard : Q.card ≤ R.clusters.card * R.clusters.card := calc
    _ ≤ R.clusters.sym2.card := card_filter_le ..
    _ ≤ _ := by rw [sym2_eq_image]; exact card_image_le.trans (card_product ..).le
  have b := budget hk R.count hQcard
  let E (q : Sym2 (Finset V)) := betweenLabels (inside G R.T) R.label q
  choose H hsub hcap hdeg hmax using fun q => exists_truncated (E q) (k^700) (64*S.card)
  obtain ⟨A, hA, hsize, hfree, hthin⟩ := select_terminals Q H R.T b R.sizeT
    (fun i _ => hcap i) (fun i _ => hdeg i)
  let small := Q.filter (fun q => (H q).card < k^850)
  let removed := (inside G A) ∩ small.biUnion H
  let avail := (Q.biUnion H) ∩ inside G (R.T \ A)
  have hrem : removed.card ≤ S.card := calc
    _ ≤ (small.biUnion H).card := card_le_card inter_subset_right
    _ ≤ small.card*k^850 := card_biUnion_le_card_mul _ _ _ fun q hq => (mem_filter.mp hq).2.le
    _ ≤ Q.card*k^850 := Nat.mul_le_mul_right _ (card_filter_le ..)
    _ ≤ _ := b.removal
  -- In a row below its edge cutoff, both endpoints of an inside-A edge are free.
  have captured (q : Sym2 (Finset V)) (hq : q ∈ Q) (hlt : (H q).card < 64*S.card) :
      betweenLabels (inside G A) R.label q ⊆ H q := by
    intro e he
    obtain ⟨heA, hl⟩ := mem_filter.mp he
    apply hmax q hlt e (mem_filter.mpr ⟨inside_le hA heA, hl⟩)
    exact fun v hv => hfree q hq v ((mem_filter.mp heA).2 v hv)
  -- Every row edge that does not meet A is available in its original label pair.
  have kept (q : Sym2 (Finset V)) (hq : q ∈ Q) :
      H q \ hit (H q) A ⊆ betweenLabels avail R.label q := by
    intro e he
    obtain ⟨heH, havoid⟩ := mem_sdiff.mp he
    obtain ⟨hin, hl⟩ := mem_filter.mp (hsub q heH)
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨q, hq, heH⟩, ?_⟩, hl⟩
    refine mem_filter.mpr ⟨(mem_filter.mp hin).1, fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hin).2 v hv, ?_⟩⟩
    exact fun hvA => havoid (mem_hit.mpr ⟨heH, v, hv, hvA⟩)
  refine ⟨{ A := A, subT := hA, sizeA := hsize, removed := removed, remSub := inter_subset_left,
            remCard := hrem, avail := avail, availSub := inter_subset_right,
            load := fun v => (endpoint_load R Q H (F := avail) inter_subset_left hsub hdeg v).trans b.load,
            cap := ?_ }⟩
  intro q hnd
  let D := betweenLabels (inside G A \ removed) R.label q
  change min (16*S.card) D.card ≤ (betweenLabels avail R.label q).card
  obtain hzero | ⟨e₀, he₀⟩ := D.eq_empty_or_nonempty
  · simp [hzero]
  have hD : D ⊆ betweenLabels (inside G A) R.label q := filter_subset_filter _ sdiff_subset
  obtain ⟨hin, hl⟩ := mem_filter.mp (hD he₀)
  have hq : q ∈ Q := by
    refine mem_filter.mpr ⟨mem_sym2_iff.mpr (fun c hc => ?_), hnd⟩
    rw [← hl] at hc
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hc
    exact R.label_mem v (hA ((mem_filter.mp hin).2 v hv))
  -- Nonempty demand rules out a small row: all its inside-A edges were removed.
  have hlarge : k^850 ≤ (H q).card := by
    by_contra! hsmall
    have hlt : (H q).card < 64*S.card := by have := b.threshold; omega
    have hrm : e₀ ∈ removed := mem_inter.mpr ⟨hin, mem_biUnion.mpr ⟨q,
      mem_filter.mpr ⟨hq, hsmall⟩, captured q hq hlt (hD he₀)⟩⟩
    exact (mem_sdiff.mp (mem_filter.mp he₀).1).2 hrm
  have hhit : 2*(hit (H q) A).card ≤ (H q).card :=
    (Nat.mul_le_mul_left _ (card_hit_le _ _)).trans (hthin q hq hlarge)
  have hsplit : (H q \ hit (H q) A).card + (hit (H q) A).card = (H q).card :=
    card_sdiff_add_card_eq_card (fun _ he => (mem_hit.mp he).1)
  have hsupply := card_le_card (kept q hq)
  by_cases hlt : (H q).card < 64*S.card
  · have hdemand : D ⊆ hit (H q) A := by
      intro e he
      have heA := (mem_filter.mp (hD he)).1
      exact mem_hit.mpr ⟨captured q hq hlt (hD he), e.out.1, Sym2.out_fst_mem e,
        (mem_filter.mp heA).2 _ (Sym2.out_fst_mem e)⟩
    exact (min_le_right _ _).trans ((card_le_card hdemand).trans (by omega))
  · exact (min_le_left _ _).trans (by omega)

end EG
