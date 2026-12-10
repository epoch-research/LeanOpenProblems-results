import FormalConjecturesUtil

/-! A bound-free finite two-colour hypergraph Ramsey theorem. -/
namespace ErdosSzekeresExistence

variable {α : Type*}

/-- All subsets of the given size have the same colour. -/
def Homogeneous (r : ℕ) (c : Finset α → Bool) (S : Finset α) (b : Bool) : Prop :=
  ∀ e ⊆ S, e.card = r → c e = b

lemma Homogeneous.mono {r : ℕ} {c : Finset α → Bool} {S T : Finset α} {b : Bool}
    (h : Homogeneous r c S b) (hTS : T ⊆ S) : Homogeneous r c T b :=
  fun e he => h e (he.trans hTS)

lemma homogeneous_empty (r : ℕ) (c : Finset α → Bool) (b : Bool) :
    Homogeneous (r + 1) c ∅ b := by
  intro e he hc
  have : e = ∅ := Finset.subset_empty.mp he
  subst e
  simp at hc

lemma Homogeneous.insert [DecidableEq α] {r : ℕ} {c : Finset α → Bool}
    {S : Finset α} {a : α} {b : Bool} (h : Homogeneous (r + 1) c S b)
    (hlink : Homogeneous r (fun e => c (insert a e)) S b) :
    Homogeneous (r + 1) c (insert a S) b := by
  intro e he hc
  by_cases ha : a ∈ e
  · have hsub : e.erase a ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp (he (Finset.mem_of_mem_erase hx)) with hxa | hxs
      · exact ((Finset.ne_of_mem_erase hx) hxa).elim
      · exact hxs
    have hcard : (e.erase a).card = r := by
      have := Finset.card_erase_add_one ha
      omega
    simpa only [Finset.insert_erase ha] using hlink (e.erase a) hsub hcard
  · apply h e _ hc
    intro x hx
    rcases Finset.mem_insert.mp (he hx) with rfl | hxs
    · exact (ha hx).elim
    · exact hxs

/-- Finite Ramsey existence, simultaneously for two possibly different target sizes.
The induction only chooses thresholds; it does not expand a numerical bound. -/
theorem finite_ramsey (α : Type*) [DecidableEq α] :
    ∀ r s t : ℕ, ∃ N : ℕ, ∀ S : Finset α, N ≤ S.card → ∀ c : Finset α → Bool,
      ∃ T ⊆ S, (T.card = s ∧ Homogeneous r c T true) ∨
        (T.card = t ∧ Homogeneous r c T false) := by
  intro r
  induction r with
  | zero =>
    intro s t
    refine ⟨max s t, ?_⟩
    intro S hS c
    cases hb : c ∅ with
    | false =>
      obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq ((le_max_right s t).trans hS)
      refine ⟨T, hT, Or.inr ⟨hcard, ?_⟩⟩
      intro e _ he
      simpa only [Finset.card_eq_zero.mp he] using hb
    | true =>
      obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq ((le_max_left s t).trans hS)
      refine ⟨T, hT, Or.inl ⟨hcard, ?_⟩⟩
      intro e _ he
      simpa only [Finset.card_eq_zero.mp he] using hb
  | succ r ihr =>
    intro s
    induction s with
    | zero =>
      intro t
      refine ⟨0, fun S _ c => ⟨∅, Finset.empty_subset S, Or.inl ?_⟩⟩
      exact ⟨Finset.card_empty, homogeneous_empty r c true⟩
    | succ s ihs =>
      intro t
      induction t with
      | zero =>
        refine ⟨0, fun S _ c => ⟨∅, Finset.empty_subset S, Or.inr ?_⟩⟩
        exact ⟨Finset.card_empty, homogeneous_empty r c false⟩
      | succ t iht =>
        obtain ⟨Ns, hs⟩ := ihs (t + 1)
        obtain ⟨Nt, ht⟩ := iht
        obtain ⟨N, hN⟩ := ihr (max Ns Nt) (max Ns Nt)
        refine ⟨N + 1, ?_⟩
        intro S hS c
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
        have herase : N ≤ (S.erase a).card := by
          have := Finset.card_erase_add_one ha
          omega
        obtain ⟨T, hT, hcol⟩ := hN (S.erase a) herase (fun e => c (insert a e))
        have hTS : T ⊆ S := hT.trans (Finset.erase_subset a S)
        have hnot : a ∉ T := fun h => Finset.notMem_erase a S (hT h)
        rcases hcol with ⟨hcard, hred⟩ | ⟨hcard, hblue⟩
        · obtain ⟨U, hU, hcolU⟩ := hs T (hcard ▸ le_max_left Ns Nt) c
          rcases hcolU with ⟨hsize, hmono⟩ | ⟨hsize, hmono⟩
          · refine ⟨insert a U, Finset.insert_subset ha (hU.trans hTS), Or.inl ⟨?_, ?_⟩⟩
            · rw [Finset.card_insert_of_notMem (fun h => hnot (hU h)), hsize]
            · exact hmono.insert (hred.mono hU)
          · exact ⟨U, hU.trans hTS, Or.inr ⟨hsize, hmono⟩⟩
        · obtain ⟨U, hU, hcolU⟩ := ht T (hcard ▸ le_max_right Ns Nt) c
          rcases hcolU with ⟨hsize, hmono⟩ | ⟨hsize, hmono⟩
          · exact ⟨U, hU.trans hTS, Or.inl ⟨hsize, hmono⟩⟩
          · refine ⟨insert a U, Finset.insert_subset ha (hU.trans hTS), Or.inr ⟨?_, ?_⟩⟩
            · rw [Finset.card_insert_of_notMem (fun h => hnot (hU h)), hsize]
            · exact hmono.insert (hblue.mono hU)

/-- The diagonal form, including target size zero. -/
theorem finite_ramsey_diagonal (α : Type*) [DecidableEq α] (r n : ℕ) :
    ∃ N : ℕ, ∀ S : Finset α, N ≤ S.card → ∀ c : Finset α → Bool,
      ∃ T ⊆ S, T.card = n ∧ ∃ b, Homogeneous r c T b := by
  obtain ⟨N, hN⟩ := finite_ramsey α r n n
  refine ⟨N, ?_⟩
  intro S hS c
  obtain ⟨T, hT, h⟩ := hN S hS c
  rcases h with ⟨hcard, hmono⟩ | ⟨hcard, hmono⟩
  · exact ⟨T, hT, hcard, true, hmono⟩
  · exact ⟨T, hT, hcard, false, hmono⟩

end ErdosSzekeresExistence
