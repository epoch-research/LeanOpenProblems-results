import Submission.SparsePath

/-! # Greedily peeling long cycles, with a lifting statement for `Parts` -/
namespace EG.Sparse

open Finset
variable {V : Type*} [DecidableEq V]

/-- Increase a partition budget. -/
theorem relax {E : Edges V} {a b : ℝ} (h : Parts E a) (hab : a ≤ b) : Parts E b := by
  obtain ⟨D, hg, hd, hu, hc⟩ := h
  exact ⟨D, hg, hd, hu, hc.trans hab⟩

/-- Combine partitions of disjoint edge sets. -/
theorem combine {F G : Edges V} {a b : ℝ} (hd : Disjoint F G) (hf : Parts F a)
    (hg : Parts G b) : Parts (F ∪ G) (a+b) := by
  classical
  obtain ⟨D, hD, pD, rfl, bD⟩ := hf
  obtain ⟨T, hT, pT, rfl, bT⟩ := hg
  refine ⟨D ∪ T, fun x hx => (mem_union.mp hx).elim (hD x) (hT x), ?_, union_biUnion .., ?_⟩
  · rw [coe_union]; exact pD.union pT (fun _ hi _ hj _ =>
      hd.mono (subset_biUnion_of_mem id hi) (subset_biUnion_of_mem id hj))
  · exact (show ((D ∪ T).card : ℝ) ≤ D.card + T.card by exact_mod_cast card_union_le D T).trans
      (add_le_add bD bT)

theorem one_piece {C : Edges V} (hg : Good C) : Parts C 1 := by
  classical
  exact ⟨{C}, by simpa using hg, by simp, by simp, by simp⟩

theorem singles (E : Edges V) : Parts E E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | insert e E he ih =>
    have h1 : Good ({e} : Edges V) := .inl (card_singleton _)
    simpa [he, add_comm] using combine (disjoint_singleton_left.mpr he) (one_piece h1) ih

/-- Stop at a `k`-short remainder. Every partition of the remainder lifts,
using at most one new piece per `k` edges actually removed. -/
theorem peel (E : Edges V) (k : ℕ) (hk : 0 < k) :
    ∃ F ⊆ E, Short F k ∧ ∀ b, Parts F b →
      Parts E (b + ((E.card : ℝ) - F.card) / k) := by
  classical
  by_cases hs : Short E k
  · exact ⟨E, Subset.rfl, hs, fun b h => by simpa using h⟩
  simp only [Short, not_forall, not_lt] at hs
  obtain ⟨C, hCE, hg, hlong⟩ := hs
  let G := E \ C
  have hcard : G.card + C.card = E.card := card_sdiff_add_card_eq_card hCE
  have hlt : G.card < E.card := by omega
  obtain ⟨F, hFG, hshort, lift⟩ := peel G k hk
  refine ⟨F, hFG.trans sdiff_subset, hshort, ?_⟩
  intro b hp
  have hd : Disjoint G C := sdiff_disjoint
  have hu : G ∪ C = E := sdiff_union_of_subset hCE
  have h := hu ▸ combine hd (lift b hp) (one_piece hg)
  apply relax h
  have hpos : (0:ℝ) < k := by exact_mod_cast hk
  have count : (G.card : ℝ) + C.card = E.card := by exact_mod_cast hcard
  have hle : (k : ℝ) ≤ C.card := by exact_mod_cast hlong
  field_simp; nlinarith
termination_by E.card

end EG.Sparse
