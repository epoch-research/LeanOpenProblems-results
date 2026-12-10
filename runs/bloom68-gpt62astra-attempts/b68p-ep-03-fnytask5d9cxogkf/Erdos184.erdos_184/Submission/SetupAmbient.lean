import Submission.SetupDegrees

/-! The ambient sets for the compact graphs: seven near bands and the dense far receivers. -/
namespace EG.Bands.SetupConstruction
open Finset OrderTools

variable {V : Type*} [DecidableEq V] {m : ℕ}

/-- The seven potentially near indices include the owner itself. -/
def near (W : Fin m → Finset V) (i : Fin m) : Finset V :=
  (univ.filter (fun j : Fin m => i ≤ j ∧ (j : ℕ) < (i : ℕ) + 7)).biUnion W

theorem mem_near {W : Fin m → Finset V} {i : Fin m} {z : V} :
    z ∈ near W i ↔ ∃ j, i ≤ j ∧ (j : ℕ) < (i : ℕ) + 7 ∧ z ∈ W j := by
  simp [near, and_assoc]

theorem mem_far_bands {W : Fin m → Finset V} {i : Fin m} {z : V} :
    z ∈ farH W i ↔ ∃ j : Fin m, (i : ℕ) + 7 ≤ j ∧ z ∈ W j := by simp [farH]

/-- Incoming neighbours from this particular band in the nonreserved graph `R`. -/
def incoming (R : Ed V) (W : Fin m → Finset V) (i : Fin m) (z : V) : Finset V :=
  (W i).filter (fun u => s(u,z) ∈ R)

def dense (R : Ed V) (W : Fin m → Finset V) (i : Fin m) : Finset V :=
  (farH W i).filter (fun z => K i ≤ (incoming R W i z).card)

def ambient (R : Ed V) (W : Fin m → Finset V) (i : Fin m) := near W i ∪ dense R W i

theorem own_subset (R : Ed V) (W : Fin m → Finset V) (i : Fin m) : W i ⊆ ambient R W i :=
  fun _ hz => mem_union_left _ (mem_near.mpr ⟨i, le_rfl, by omega, hz⟩)

omit [DecidableEq V] in
theorem unique_band {W : Fin m → Finset V} (hW : Pairwise fun i j => Disjoint (W i) (W j))
    {z : V} {i j : Fin m} (hi : z ∈ W i) (hj : z ∈ W j) : i = j := by
  by_contra h
  exact Finset.disjoint_left.mp (hW h) hi hj

variable [Fintype V]

/-- Counting incidences from below at dense receivers and from above at owners. -/
theorem dense_bound {R : Ed V} {W : Fin m → Finset V} (i : Fin m)
    (hd : ∀ u ∈ W i, (nbr R u).card ≤ K i) : (dense R W i).card ≤ (W i).card := by
  apply Nat.le_of_mul_le_mul_right _ (K_pos i)
  apply card_mul_le_card_mul (fun z u => s(u,z) ∈ R)
  · intro z hz
    exact (mem_filter.mp hz).2
  · intro u hu
    apply le_trans (card_le_card ?_) (hd u hu)
    intro z hz
    exact mem_nbr.mpr (mem_filter.mp hz).2

/-- Reindex by vertex. If `z ∈ W j`, the offset `j-i` is an injection of its near
appearances into `{0,...,6}`, even at the first and last bands. -/
private theorem sum_near {W : Fin m → Finset V} (hW : Pairwise fun i j => Disjoint (W i) (W j)) :
    ∑ i, (near W i).card ≤ 7 * Fintype.card V := by
  classical
  let U := univ.biUnion (near W)
  have count (z : V) (hz : z ∈ U) : (univ.filter (fun i => z ∈ near W i)).card ≤ 7 := by
    obtain ⟨_, _, hi⟩ := mem_biUnion.mp hz
    obtain ⟨j, _, _, hj⟩ := mem_near.mp hi
    have window (a : Fin m) (ha : z ∈ near W a) : (a : ℕ) ≤ j ∧ (j : ℕ) < (a : ℕ) + 7 := by
      obtain ⟨k, h₁, h₂, hk⟩ := mem_near.mp ha
      have he := unique_band hW hk hj
      subst k
      exact ⟨h₁, h₂⟩
    rw [← card_range 7]
    apply card_le_card_of_injOn (fun a : Fin m => j.val - a.val)
    · intro a ha
      have := window a (mem_filter.mp ha).2
      apply mem_range.mpr; change j.val - a.val < 7; omega
    · intro a ha b hb he
      have := (window a (mem_filter.mp ha).2).1
      have := (window b (mem_filter.mp hb).2).1
      change j.val - a.val = j.val - b.val at he
      apply Fin.ext; omega
  calc
    _ = ∑ z ∈ U, (univ.filter (fun i => z ∈ near W i)).card := by
      simpa only [mem_univ, true_and] using sum_card_eq_sum_biUnion_card (near W) univ
    _ ≤ U.card * 7 := U.sum_le_card_nsmul _ _ count
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 7 U.card_le_univ

theorem ambient_bound {R : Ed V} {W : Fin m → Finset V} (hW : Pairwise fun i j => Disjoint (W i) (W j))
    (hd : ∀ i u, u ∈ W i → (nbr R u).card ≤ K i) :
    ∑ i, (ambient R W i).card ≤ 8 * Fintype.card V := by
  have hsum : ∑ i, (W i).card ≤ Fintype.card V := by
    rw [← card_biUnion (fun _ _ _ _ hij => hW hij)]
    exact card_le_univ _
  calc
    _ ≤ ∑ i, ((near W i).card + (W i).card) := sum_le_sum fun i _ =>
      (card_union_le ..).trans (Nat.add_le_add_left (dense_bound i (hd i)) _)
    _ ≤ _ := by rw [sum_add_distrib]; have := sum_near hW; omega

end EG.Bands.SetupConstruction
