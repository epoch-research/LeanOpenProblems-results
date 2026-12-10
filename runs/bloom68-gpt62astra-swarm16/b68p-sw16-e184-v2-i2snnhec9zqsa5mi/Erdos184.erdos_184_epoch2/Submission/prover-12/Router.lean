import FormalConjecturesUtil

/-! # Robust paths in a cut-dense block

A graph dense across each cut of a finite block admits short connecting paths after the
removal of a small vertex set and a graph of small maximum degree. -/

namespace EGConnect

open Finset SimpleGraph
open scoped Classical

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V]

/-- Every cut in `B` has at least the `1/k` fraction of its potential edges. -/
def CutDense (G : SimpleGraph V) (B : Finset V) (k : ℕ) : Prop :=
  ∀ S ⊆ B, S.card * (B \ S).card ≤ k * (Rel.interedges G.Adj S (B \ S)).card

/-- Allowed vertices from which one can reach `a` via at most `n` edges. -/
private noncomputable def near (H : SimpleGraph V) (A : Finset V) (a : V) (n : ℕ) : Finset V :=
  A.filter (fun v ↦ ∃ p : H.Walk v a, p.length ≤ n ∧ ∀ z ∈ p.support, z ∈ A)

private lemma near_sub (H : SimpleGraph V) (A : Finset V) (a : V) (n : ℕ) :
    near H A a n ⊆ A := Finset.filter_subset ..

private lemma mem_near {H : SimpleGraph V} {A : Finset V} {a v : V} {n : ℕ} :
    v ∈ near H A a n ↔ v ∈ A ∧ ∃ p : H.Walk v a, p.length ≤ n ∧ ∀ z ∈ p.support, z ∈ A := by
  classical
  exact Finset.mem_filter

private lemma self_mem_near (H : SimpleGraph V) {A : Finset V} {a : V} (ha : a ∈ A) (n : ℕ) :
    a ∈ near H A a n :=
  mem_near.mpr ⟨ha, .nil, Nat.zero_le _, by simpa using ha⟩

private lemma near_mono (H : SimpleGraph V) (A : Finset V) (a : V) {n m : ℕ} (hn : n ≤ m) :
    near H A a n ⊆ near H A a m := by
  intro v hv
  obtain ⟨ha, p, hlen, hs⟩ := mem_near.mp hv
  exact mem_near.mpr ⟨ha, p, hlen.trans hn, hs⟩

private lemma adj_near {H : SimpleGraph V} {A : Finset V} {a v w : V} {n : ℕ}
    (hv : v ∈ near H A a n) (hw : w ∈ A) (h : H.Adj v w) : w ∈ near H A a (n+1) := by
  obtain ⟨_, p, hL, hs⟩ := mem_near.mp hv
  exact mem_near.mpr ⟨hw, .cons h.symm p, by simpa using hL, by simpa using And.intro hw hs⟩

private lemma interedges_le_neighbor_cap (G : SimpleGraph V) (S T : Finset V) (r : ℕ)
    (h : ∀ v ∈ S, (T.filter (G.Adj v)).card ≤ r) : (Rel.interedges G.Adj S T).card ≤ S.card * r := by
  classical
  rw [Rel.interedges_eq_biUnion]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun a ha ↦ by simpa using h a ha)

/-- Each additional breadth-first search round gains at least `#B / (4k)` vertices
while the available ball contains at most half of `B`. -/
private theorem grow (G used : SimpleGraph V) (B X : Finset V) (k r : ℕ)
    (hc : CutDense G B k) (hdeg : ∀ v ∈ B, used.degree v ≤ r)
    (hroom : 4 * k * (X.card + r) ≤ B.card) {a : V} (ha : a ∈ B \ X) (n : ℕ)
    (hsmall : 2 * (near (G \ used) (B \ X) a n).card ≤ B.card) :
    B.card ≤ 4 * k * ((near (G \ used) (B \ X) a (n+1)) \ (near (G \ used) (B \ X) a n)).card := by
  classical
  let S := near (G \ used) (B \ X) a n
  let T := near (G \ used) (B \ X) a (n+1)
  have hSB : S ⊆ B := (near_sub ..).trans Finset.sdiff_subset
  have hspos : 0 < S.card := Finset.card_pos.mpr ⟨a, self_mem_near _ ha n⟩
  have ht : ∀ v ∈ S, ((B \ S).filter (G.Adj v)).card ≤ (T \ S).card + (X.card + r) := by
    intro v hv
    have hin : (B \ S).filter (G.Adj v) ⊆ (T \ S) ∪ (X ∪ used.neighborFinset v) := by
      intro w hw
      obtain ⟨hB, he⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwB, hnS⟩ := Finset.mem_sdiff.mp hB
      by_cases hx : w ∈ X
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
      by_cases hu : used.Adj v w
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ ((used.mem_neighborFinset v w).mpr hu))
      have hT : w ∈ T := adj_near hv (Finset.mem_sdiff.mpr ⟨hwB, hx⟩) ((sdiff_adj ..).mpr ⟨he, hu⟩)
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hT, hnS⟩)
    calc
      _ ≤ _ := Finset.card_le_card hin
      _ ≤ _ := Finset.card_union_le ..
      _ ≤ (T \ S).card + (X.card + (used.neighborFinset v).card) := Nat.add_le_add_left (Finset.card_union_le ..) _
      _ ≤ _ := by rw [card_neighborFinset_eq_degree]; exact Nat.add_le_add_left (Nat.add_le_add_left (hdeg v (hSB hv)) _) _
  have h0 := (hc S hSB).trans (Nat.mul_le_mul_left _ (interedges_le_neighbor_cap G S (B \ S) _ ht))
  rw [show k * (S.card * ((T \ S).card + (X.card + r))) = S.card * (k * ((T \ S).card + (X.card + r))) by ring] at h0
  have h1 := Nat.le_of_mul_le_mul_left h0 hspos
  have h2 := Finset.card_sdiff_add_card_eq_card hSB
  change 2 * S.card ≤ B.card at hsmall
  change B.card ≤ 4*k * (T \ S).card
  nlinarith

private lemma near_large (G used : SimpleGraph V) (B X : Finset V) (k r : ℕ)
    (hk : 0 < k) (hc : CutDense G B k) (hdeg : ∀ v ∈ B, used.degree v ≤ r)
    (hroom : 4 * k * (X.card + r) ≤ B.card) {a : V} (ha : a ∈ B \ X) :
    B.card < 2 * (near (G \ used) (B \ X) a (4*k)).card := by
  classical
  let f := near (G \ used) (B \ X) a
  by_contra! h
  change 2*(f (4*k)).card ≤ B.card at h
  have hi : ∀ n ≤ 4*k, n * B.card ≤ 4*k * (f n).card := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      intro hn
      have hm : n ≤ 4*k := by omega
      have hmn : f n ⊆ f (4*k) := near_mono _ _ _ hm
      have hsmall : 2 * (f n).card ≤ B.card := (Nat.mul_le_mul_left 2 (Finset.card_le_card hmn)).trans h
      have hgain := grow G used B X k r hc hdeg hroom ha n hsmall
      change B.card ≤ 4 * k * (f (n+1) \ f n).card at hgain
      have hsum := Finset.card_sdiff_add_card_eq_card (show f n ⊆ f (n+1) from near_mono _ _ _ (by omega))
      have htotal := Nat.mul_le_mul_left (4*k) hsum.le
      have := IH hm
      nlinarith
  have hlast := Nat.le_of_mul_le_mul_left (hi _ le_rfl) (show 0 < 4*k by positivity)
  have hnon : 0 < B.card := Finset.card_pos.mpr ⟨a, (Finset.mem_sdiff.mp ha).1⟩
  omega

/-- Short path in a block avoiding all forbidden vertices and used edges. -/
theorem exists_clean_path (G used : SimpleGraph V) (B X : Finset V) (k r : ℕ)
    (hk : 0 < k) (hc : CutDense G B k) (hdeg : ∀ v ∈ B, used.degree v ≤ r)
    (hroom : 4 * k * (X.card + r) ≤ B.card) {a b : V} (ha : a ∈ B \ X) (hb : b ∈ B \ X) :
    ∃ p : (G \ used).Walk a b, p.IsPath ∧ p.length ≤ 8*k ∧ ∀ z ∈ p.support, z ∈ B \ X := by
  classical
  let A := near (G \ used) (B \ X) a (4*k)
  let C := near (G \ used) (B \ X) b (4*k)
  have hA := near_large G used B X k r hk hc hdeg hroom ha
  have hC := near_large G used B X k r hk hc hdeg hroom hb
  change B.card < 2*A.card at hA
  change B.card < 2*C.card at hC
  have hu : A ∪ C ⊆ B := Finset.union_subset ((near_sub ..).trans Finset.sdiff_subset)
    ((near_sub ..).trans Finset.sdiff_subset)
  have hne : (A ∩ C).Nonempty := by
    have := Finset.card_union_add_card_inter A C
    have := Finset.card_le_card hu
    exact Finset.card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hne
  obtain ⟨_, p, hp, hps⟩ := mem_near.mp (Finset.mem_inter.mp hz).1
  obtain ⟨_, q, hq, hqs⟩ := mem_near.mp (Finset.mem_inter.mp hz).2
  let w := p.reverse.append q
  refine ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans ?_, fun v hv ↦ ?_⟩
  · simp only [w, Walk.length_append, Walk.length_reverse]
    omega
  · obtain h | h := (Walk.mem_support_append_iff ..).mp (w.support_bypass_subset_support hv)
    · apply hps v; simpa using h
    · exact hqs v h

end EGConnect
