import Submission.Core

/-! Minimum-degree times squared-order score on subsets of the remaining graph. -/

namespace EG.ScoreBlocks

open Finset

/-- Neighbors of `x` among `S`, in the original edge set. -/
def nbr (E : Edges) (S : Finset ℕ) (x : ℕ) : Finset ℕ :=
  S.filter fun y => s(x,y) ∈ E

@[simp] theorem mem_nbr {E : Edges} {S : Finset ℕ} {x y : ℕ} :
    y ∈ nbr E S x ↔ y ∈ S ∧ s(x,y) ∈ E := Finset.mem_filter

theorem nbr_mono {E : Edges} {S T : Finset ℕ} (h : S ⊆ T) (x : ℕ) :
    nbr E S x ⊆ nbr E T x := Finset.filter_subset_filter _ h

private noncomputable def delta (E : Edges) (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.inf' h (fun x => (nbr E S x).card) else 0

/-- A positive-score maximizer. The last field also applies to any certified lower
bound on the minimum degree, so it can be used on enlarged and on peeled sets. -/
structure Best (E : Edges) (W P : Finset ℕ) (d : ℕ) : Prop where
  sub : P ⊆ W
  ne : P.Nonempty
  pos : 0 < d
  degree : ∀ x ∈ P, d ≤ (nbr E P x).card
  bound : ∀ S ⊆ W, ∀ k, (∀ x ∈ S, k ≤ (nbr E S x).card) → k * S.card ^ 2 ≤ d * P.card ^ 2

theorem exists_best {W : Finset ℕ} {E : Edges}
    (he : ∃ x ∈ W, ∃ y ∈ W, s(x,y) ∈ E) : ∃ P d, Best E W P d := by
  classical
  obtain ⟨P, hP, hmax⟩ := W.powerset.exists_max_image
    (fun S => delta E S * S.card ^ 2) W.powerset_nonempty
  have bound : ∀ S ⊆ W, ∀ k, (∀ x ∈ S, k ≤ (nbr E S x).card) →
      k * S.card ^ 2 ≤ delta E P * P.card ^ 2 := by
    intro S hSW k hk
    by_cases hs : S.Nonempty
    · have hd : k ≤ delta E S := by
        simpa only [delta, dif_pos hs] using Finset.le_inf' hs _ hk
      exact (Nat.mul_le_mul_right _ hd).trans (hmax S (mem_powerset.mpr hSW))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨x, hx, y, hy, hxy⟩ := he
  let Q : Finset ℕ := {x,y}
  have hQ : Q ⊆ W := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hpos : 0 < Q.card := Finset.card_pos.mpr ⟨x, by simp [Q]⟩
  have hbd := bound Q hQ 1 (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.card_pos.mpr ⟨y, mem_nbr.mpr ⟨by simp [Q], hxy⟩⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.card_pos.mpr ⟨x, mem_nbr.mpr ⟨by simp [Q], Sym2.eq_swap ▸ hxy⟩⟩)
  have hprod : 0 < delta E P * P.card ^ 2 := (mul_pos Nat.zero_lt_one (pow_pos hpos 2)).trans_le hbd
  have hd : 0 < delta E P := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hprod
  have hpn : P.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hprod
  refine ⟨P, delta E P, ⟨mem_powerset.mp hP, hpn, hd, ?_, bound⟩⟩
  intro z hz
  simpa only [delta, dif_pos hpn] using (Finset.inf'_le (fun u => (nbr E P u).card) hz)

/-- A minimum-degree peel can remove any of the first ceiling-half vertices
at a cost of at most `4*d` later neighbors per vertex. -/
theorem exists_peel_vertex {E : Edges} {W P S : Finset ℕ} {d : ℕ} (b : Best E W P d)
    (hSP : S ⊆ P) (hS : S.Nonempty) (half : P.card ≤ 2 * S.card) :
    ∃ x ∈ S, (nbr E S x).card ≤ 4 * d := by
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image (fun z => (nbr E S z).card) hS
  refine ⟨x, hx, le_of_mul_le_mul_right (a := S.card ^ 2) ?_ (pow_pos (Finset.card_pos.mpr hS) 2)⟩
  calc
    (nbr E S x).card * S.card ^ 2 ≤ d * P.card ^ 2 := b.bound S (hSP.trans b.sub) _ hmin
    _ ≤ d * (2 * S.card) ^ 2 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left half 2)
    _ = (4 * d) * S.card ^ 2 := by ring

end EG.ScoreBlocks
