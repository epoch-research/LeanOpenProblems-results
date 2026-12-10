import Submission.CFSLayerGrowthCounting

/-!
# Layering certificates from cut expansion

Start with the root and all its neighbors, and simultaneously add all vertices
having at least `q` neighbors already present. Expansion proves that every step
either finishes or adds at least `q` vertices. Least entry times give the ranks.
-/

namespace CFS

open scoped Classical
open SimpleGraph

variable {V : Type*} [Fintype V]

/-- The root and its original neighbors, before threshold growth starts. -/
noncomputable def growthSeed (G : SimpleGraph V) (root : V) : Finset V :=
  insert root (growthNeighbors G Finset.univ root)

@[simp] theorem mem_growthSeed (G : SimpleGraph V) (root v : V) :
    v ∈ growthSeed G root ↔ v = root ∨ G.Adj v root := by
  simp [growthSeed, G.adj_comm]

/-- Stage zero is the closed root neighborhood; later stages are simultaneous
fixed-threshold growth steps. A nonroot rank is its first stage number plus one. -/
noncomputable def growthSequence (G : SimpleGraph V) (root : V) (q : ℕ) : ℕ → Finset V
  | 0 => growthSeed G root
  | t + 1 => growthStep G q (growthSequence G root q t)

@[simp] theorem growthSequence_zero (G : SimpleGraph V) (root : V) (q : ℕ) :
    growthSequence G root q 0 = growthSeed G root := rfl

@[simp] theorem growthSequence_succ (G : SimpleGraph V) (root : V) (q t : ℕ) :
    growthSequence G root q (t + 1) = growthStep G q (growthSequence G root q t) := rfl

theorem growthSequence_monotone (G : SimpleGraph V) (root : V) (q : ℕ) :
    Monotone (growthSequence G root q) := by
  apply monotone_nat_of_le_succ
  intro t
  exact subset_growthStep G q _

theorem growthSeed_subset_growthSequence (G : SimpleGraph V) (root : V) (q t : ℕ) :
    growthSeed G root ⊆ growthSequence G root q t :=
  growthSequence_monotone G root q (Nat.zero_le t)

theorem CutExpansion.growthSeed_card_ge {G : SimpleGraph V} {s : ℕ}
    (hexp : CutExpansion G s) (hn : 2 ≤ Fintype.card V) (root : V) :
    s ≤ (growthSeed G root).card := by
  apply (hexp.growthNeighbors_univ_card_ge hn root).trans
  exact Finset.card_le_card (Finset.subset_insert _ _)

theorem CutExpansion.growthSequence_card_ge {G : SimpleGraph V} {s : ℕ}
    (hexp : CutExpansion G s) (hn : 2 ≤ Fintype.card V) (root : V) (q t : ℕ) :
    s ≤ (growthSequence G root q t).card :=
  (hexp.growthSeed_card_ge hn root).trans
    (Finset.card_le_card (growthSeed_subset_growthSequence G root q t))

/-- Before termination, growth has accumulated at least `q` vertices per step. -/
theorem CutExpansion.growthSequence_eq_univ_or_card_ge {G : SimpleGraph V} {s q : ℕ}
    (hexp : CutExpansion G s) (hn : 2 ≤ Fintype.card V)
    (hquad : 4 * Fintype.card V * q ≤ s * s) (hqs : 2 * q ≤ s)
    (root : V) (t : ℕ) :
    growthSequence G root q t = Finset.univ ∨
      s + q * t ≤ (growthSequence G root q t).card := by
  induction t with
  | zero =>
    right
    simpa using hexp.growthSeed_card_ge hn root
  | succ t ih =>
    rcases ih with hu | hc
    · left
      simp [hu]
    · rcases hexp.growthStep_eq_univ_or_card_ge hn hquad hqs
        (growthSequence G root q t) (hexp.growthSequence_card_ge hn root q t) with hu | hg
      · exact Or.inl hu
      · right
        calc
          s + q * (t + 1) = (s + q * t) + q := by ring
          _ ≤ (growthSequence G root q t).card + q := Nat.add_le_add_right hc q
          _ ≤ (growthSequence G root q (t + 1)).card := hg

/-- The natural budget `n ≤ q*L` forces the `L`th growth stage to cover all vertices. -/
theorem CutExpansion.growthSequence_eq_univ {G : SimpleGraph V} {s q L : ℕ}
    (hexp : CutExpansion G s) (hn : 2 ≤ Fintype.card V) (hq : 0 < q)
    (hquad : 4 * Fintype.card V * q ≤ s * s)
    (hL : Fintype.card V ≤ q * L) (hqs : 2 * q ≤ s) (root : V) :
    growthSequence G root q L = Finset.univ := by
  rcases hexp.growthSequence_eq_univ_or_card_ge hn hquad hqs root L with hu | hc
  · exact hu
  · have hb := Finset.card_le_univ (growthSequence G root q L)
    omega

/-- Least entry times into the growth sequence produce a layering. Only the root
has rank zero; stage-zero vertices other than the root have rank one. -/
noncomputable def layeringOfGrowthSequence (G : SimpleGraph V) (root : V) (q L : ℕ)
    (hcover : growthSequence G root q L = Finset.univ) : Layering G root (L + 1) q := by
  let covered : ∀ v : V, ∃ t : ℕ, v ∈ growthSequence G root q t := fun v ↦
    ⟨L, by rw [hcover]; exact Finset.mem_univ v⟩
  let r : V → ℕ := fun v ↦ if v = root then 0 else Nat.find (covered v) + 1
  have hrmem (v : V) (t : ℕ) (hv : v ∈ growthSequence G root q t) : r v ≤ t + 1 := by
    dsimp [r]
    split_ifs with h
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right (Nat.find_min' (covered v) hv) 1
  refine {
    rank := r
    rank_root := by simp [r]
    eq_root_of_rank_zero := ?_
    rank_le := ?_
    adj_root_of_rank_one := ?_
    pred_card_ge := ?_
  }
  · intro v hv
    by_contra hne
    simp [r, hne] at hv
  · intro v
    apply hrmem v L
    rw [hcover]
    exact Finset.mem_univ v
  · intro v hv
    have hne : v ≠ root := by
      rintro rfl
      simp [r] at hv
    have hfind : Nat.find (covered v) = 0 := by simpa [r, hne] using hv
    have hentry := Nat.find_spec (covered v)
    rw [hfind, growthSequence_zero, mem_growthSeed] at hentry
    exact hentry.resolve_left hne
  · intro v hv
    have hne : v ≠ root := by
      rintro rfl
      simp [r] at hv
    have hv' : 2 ≤ Nat.find (covered v) + 1 := by simpa [r, hne] using hv
    let t := Nat.find (covered v) - 1
    have hfind : Nat.find (covered v) = t + 1 := by dsimp [t]; omega
    have hnot : v ∉ growthSequence G root q t := Nat.find_min (covered v) (by omega)
    have hentry := Nat.find_spec (covered v)
    rw [hfind, growthSequence_succ, mem_growthStep] at hentry
    have hg : q ≤ (growthNeighbors G (growthSequence G root q t) v).card :=
      hentry.resolve_left hnot
    apply hg.trans
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hwN, hadj⟩ := (mem_growthNeighbors G (growthSequence G root q t) v w).mp hw
    apply (mem_predecessors G r v w).mpr
    refine ⟨hadj, ?_⟩
    have hwr := hrmem w t hwN
    have hvr : r v = t + 2 := by simp [r, hne, hfind, Nat.add_assoc]
    omega

/-- Cut expansion gives a root-based fixed-threshold layering. There is no order
lower bound in the interface: types of cardinality at most one use the zero rank. -/
theorem CutExpansion.nonempty_layering {G : SimpleGraph V} {s q L : ℕ}
    (hexp : CutExpansion G s) (hq : 0 < q)
    (hquad : 4 * Fintype.card V * q ≤ s * s)
    (hL : Fintype.card V ≤ q * L) (hqs : 2 * q ≤ s) :
    ∀ root : V, Nonempty (Layering G root (L + 1) q) := by
  intro root
  by_cases hn : 2 ≤ Fintype.card V
  · exact ⟨layeringOfGrowthSequence G root q L
      (hexp.growthSequence_eq_univ hn hq hquad hL hqs root)⟩
  · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨{
      rank := fun _ ↦ 0
      rank_root := rfl
      eq_root_of_rank_zero := fun v _ ↦ Subsingleton.elim v root
      rank_le := fun _ ↦ Nat.zero_le _
      adj_root_of_rank_one := ?_
      pred_card_ge := ?_
    }⟩
    · intro v hv
      omega
    · intro v hv
      omega

/-- Natural-parameter expansion-to-layering interface, with the original constants. -/
theorem layering_of_cutExpansion (G : SimpleGraph V) (s q L : ℕ)
    (hq : 0 < q) (hquad : 4 * Fintype.card V * q ≤ s * s)
    (hL : Fintype.card V ≤ q * L) (hqs : 2 * q ≤ s)
    (hexp : CutExpansion G s) :
    ∀ root : V, Nonempty (Layering G root (L + 1) q) :=
  hexp.nonempty_layering hq hquad hL hqs

end CFS
