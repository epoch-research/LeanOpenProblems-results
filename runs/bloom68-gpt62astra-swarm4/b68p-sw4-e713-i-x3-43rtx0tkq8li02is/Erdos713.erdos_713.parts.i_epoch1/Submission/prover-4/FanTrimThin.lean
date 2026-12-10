import Submission.FanTrimCut

/-! # Deterministic degree-budget thinning

Choose an inclusion-maximal subgraph with a prescribed integral degree cap `L`.
Every missing edge has a saturated endpoint. Charging its cost in the original
graph and using the handshaking lemma gives a bound with no rounding or divisions.
-/

namespace Erdos713.Fan.Trim
open SimpleGraph Finset

open scoped Classical in
private theorem can_add_edge {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V)
    {a b : V} (hne : a ≠ b) {L : ℕ} (hd : ∀ v, J.degree v ≤ L)
    (ha : J.degree a < L) (hb : J.degree b < L) : ∀ v, (J ⊔ edge a b).degree v ≤ L := by
  intro v
  let T : Finset V := if v = a then {b} else if v = b then {a} else ∅
  have hs : (edge a b).neighborFinset v ⊆ T := by
    intro x hx
    rcases ((edge_adj ..).mp ((mem_neighborFinset ..).mp hx)).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [T]
    · simp [T, Ne.symm hne]
  calc
    _ = (J.neighborFinset v ∪ (edge a b).neighborFinset v).card := by
      rw [← neighborFinset_sup, card_neighborFinset_eq_degree]
    _ ≤ (J.neighborFinset v).card + ((edge a b).neighborFinset v).card := card_union_le ..
    _ ≤ J.degree v + T.card := Nat.add_le_add_left (card_le_card hs) _
    _ ≤ L := by
      by_cases hva : v = a
      · subst v; simpa [T] using ha
      by_cases hvb : v = b
      · subst v; simpa [T, hva] using hb
      · simpa [T, hva, hvb] using hd v

open scoped Classical in
/-- A spanning subgraph of maximum degree at most `L`, with a lower edge bound
valid for any real upper bound `Δ` on the old degrees, even when `L = 0`. -/
theorem thin {V : Type*} [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj] (L : ℕ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd : ∀ v, (Q.degree v : ℝ) ≤ Δ) :
    ∃ J : SimpleGraph V, J ≤ Q ∧ (∀ v, J.degree v ≤ L) ∧
      (Q.edgeFinset.card : ℝ) * L ≤ J.edgeFinset.card * (L + 2 * Δ) := by
  let A : Set (SimpleGraph V) := {J | J ≤ Q ∧ ∀ v, J.degree v ≤ L}
  have hem : (⊥ : SimpleGraph V) ∈ A :=
    ⟨bot_le, fun v => by simp⟩
  obtain ⟨J, hm⟩ := A.toFinite.exists_maximal ⟨⊥, hem⟩
  have hJ : J ≤ Q ∧ ∀ v, J.degree v ≤ L := hm.1
  let S := univ.filter fun v => J.degree v = L
  have hit {a b} (hab : Q.Adj a b) (hj : ¬ J.Adj a b) : a ∈ S ∨ b ∈ S := by
    by_contra! hn
    have ha : J.degree a ≠ L := fun h => hn.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hb : J.degree b ≠ L := fun h => hn.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hmem : J ⊔ edge a b ∈ A := by
      refine ⟨sup_le hJ.1 (Q.edge_le_iff.mpr (Or.inr hab)), fun v => ?_⟩
      convert! can_add_edge J hab.ne hJ.2 ((hJ.2 a).lt_of_ne ha) ((hJ.2 b).lt_of_ne hb) v
    exact (J.lt_sup_edge a b hab.ne hj).not_ge (hm.2 hmem le_sup_left)
  have hc := edge_cost Q J S (fun {_ _} => hit)
  have hcost : (Q.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + (S.card : ℝ) * Δ := by
    have hvol : (↑(∑ v ∈ S, Q.degree v) : ℝ) ≤ (S.card : ℝ) * Δ := by
      rw [Nat.cast_sum]; simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (s := S) fun v _ => hd v)
    exact (show (Q.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + ↑(∑ v ∈ S, Q.degree v) by
      exact_mod_cast hc).trans (by gcongr)
  have hsat : (S.card : ℝ) * L ≤ 2 * (J.edgeFinset.card : ℝ) := by
    exact_mod_cast calc
      S.card * L = ∑ _v ∈ S, L := by simp
      _ = ∑ v ∈ S, J.degree v := sum_congr rfl fun _ hv => (mem_filter.mp hv).2.symm
      _ ≤ ∑ v, J.degree v := sum_le_sum_of_subset (subset_univ S)
      _ = _ := J.sum_degrees_eq_twice_card_edges
  refine ⟨J, hJ.1, hJ.2, ?_⟩
  calc
    _ ≤ ((J.edgeFinset.card : ℝ) + S.card * Δ) * L := by gcongr
    _ = (J.edgeFinset.card : ℝ) * L + (S.card * (L : ℝ)) * Δ := by ring
    _ ≤ (J.edgeFinset.card : ℝ) * L + (2 * J.edgeFinset.card) * Δ := by gcongr
    _ = _ := by ring

end Erdos713.Fan.Trim

