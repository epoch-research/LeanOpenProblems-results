import FormalConjecturesUtil

/-! # Predicting true residue labels from an average signed score -/

namespace Grid15

open Finset
noncomputable section

/-- A total ordering by decreasing squared score, breaking ties by a finite index. -/
def precedes {α : Type*} [Fintype α] (z : α → ℝ) (x y : α) : Prop :=
  z y ^ 2 < z x ^ 2 ∨ (z y ^ 2 = z x ^ 2 ∧ Fintype.equivFin α x < Fintype.equivFin α y)

private theorem precedes_irrefl {α : Type*} [Fintype α] (z : α → ℝ) (x : α) : ¬ precedes z x x := by
  simp [precedes]

private theorem precedes_trans {α : Type*} [Fintype α] {z : α → ℝ} {x y w : α}
    (h : precedes z x y) (h' : precedes z y w) : precedes z x w := by
  rcases h with h | ⟨h, h₁⟩ <;> rcases h' with h' | ⟨h', h₂⟩
  · exact Or.inl (h'.trans h)
  · exact Or.inl (h' ▸ h)
  · exact Or.inl (h ▸ h')
  · exact Or.inr ⟨h'.trans h, h₁.trans h₂⟩

private theorem precedes_or {α : Type*} [Fintype α] {z : α → ℝ} {x y : α} (hxy : x ≠ y) :
    precedes z x y ∨ precedes z y x := by
  rcases lt_trichotomy (z x ^ 2) (z y ^ 2) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases lt_or_gt_of_ne ((Fintype.equivFin α).injective.ne hxy) with h' | h'
    · exact Or.inl (Or.inr ⟨h.symm,h'⟩)
    · exact Or.inr (Or.inr ⟨h,h'⟩)
  · exact Or.inl (Or.inl h)

def predecessors {α : Type*} [Fintype α] (z : α → ℝ) (x : α) : Finset α :=
  open Classical in Finset.univ.filter fun y ↦ precedes z y x

def scoreRank {α : Type*} [Fintype α] (z : α → ℝ) (x : α) : ℕ :=
  (predecessors z x).card + 1

@[simp] theorem mem_predecessors {α : Type*} [Fintype α] {z : α → ℝ} {x y : α} :
    y ∈ predecessors z x ↔ precedes z y x := by classical simp [predecessors]

private theorem rank_lt_of_precedes {α : Type*} [Fintype α] {z : α → ℝ} {x y : α}
    (h : precedes z x y) : scoreRank z x < scoreRank z y := by
  apply Nat.succ_lt_succ
  apply Finset.card_lt_card
  rw [ssubset_iff_subset_ne]
  constructor
  · intro w hw
    exact mem_predecessors.mpr (precedes_trans (mem_predecessors.mp hw) h)
  · intro he
    have : x ∈ predecessors z x := he ▸ mem_predecessors.mpr h
    exact precedes_irrefl z x (mem_predecessors.mp this)

theorem scoreRank_injective {α : Type*} [Fintype α] (z : α → ℝ) : Function.Injective (scoreRank z) := by
  intro x y h
  by_contra hxy
  rcases precedes_or (z := z) hxy with h' | h'
  · exact (ne_of_lt (rank_lt_of_precedes h')) h
  · exact (ne_of_gt (rank_lt_of_precedes h')) h

theorem scoreRank_mem_Icc {α : Type*} [Fintype α] (z : α → ℝ) (x : α) :
    scoreRank z x ∈ Icc 1 (Fintype.card α) := by
  classical
  have hn : x ∉ predecessors z x := fun h ↦ precedes_irrefl z x (mem_predecessors.mp h)
  have hc := card_le_univ (insert x (predecessors z x))
  simpa [scoreRank, card_insert_of_notMem hn] using hc

/-- The squared score times its rank is bounded by the total energy in that column. -/
theorem rank_mul_sq_le_energy {α : Type*} [Fintype α] (z : α → ℝ) (x : α) :
    (scoreRank z x : ℝ) * z x ^ 2 ≤ ∑ y, z y ^ 2 := by
  classical
  let T := insert x (predecessors z x)
  have hc : T.card = scoreRank z x := by
    simp [T, scoreRank, card_insert_of_notMem (show x ∉ predecessors z x from
      fun h ↦ precedes_irrefl z x (mem_predecessors.mp h))]
  calc
    _ = ∑ _y ∈ T, z x ^ 2 := by simp [hc]
    _ ≤ ∑ y ∈ T, z y ^ 2 := Finset.sum_le_sum fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hr
      · rfl
      · exact (mem_predecessors.mp hr).elim le_of_lt (fun h ↦ h.1.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

/-- The word using a prescribed score rank, independently of every target label. -/
def labelAtRank {α : Type*} [Fintype α] [Nonempty α] (z : α → ℝ) (j : ℕ) : α :=
  open Classical in if h : ∃ a, scoreRank z a = j then h.choose else Classical.choice inferInstance

@[simp] theorem labelAtRank_own {α : Type*} [Fintype α] [Nonempty α] (z : α → ℝ) (x : α) :
    labelAtRank z (scoreRank z x) = x := by
  unfold labelAtRank
  split
  next h => exact scoreRank_injective z h.choose_spec
  next h => exact (h ⟨x, rfl⟩).elim

section Agreement
variable {σ : Type*} {A : σ → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def agreements (S : Finset σ) (z : ∀ i, A i → ℝ) (labels : ∀ i, A i) (j : ℕ) : ℕ :=
  open Classical in (S.filter fun i ↦ labelAtRank (z i) j = labels i).card

/-- For a nonempty candidate-rank range there is a rank whose agreement count,
multiplied by the harmonic number, dominates the total inverse rank mass. -/
theorem exists_rank_agreement (S : Finset σ) (z : ∀ i, A i → ℝ) (labels : ∀ i, A i) {N : ℕ}
    (hN : 1 ≤ N) (hA : ∀ i ∈ S, Fintype.card (A i) ≤ N) :
    ∃ j ∈ Icc 1 N, (∑ i ∈ S, (scoreRank (z i) (labels i) : ℝ)⁻¹) ≤
      agreements S z labels j * (1 + Real.log N) := by
  classical
  let r : σ → ℕ := fun i ↦ scoreRank (z i) (labels i)
  let K := Icc 1 N
  have hm : ∀ i ∈ S, r i ∈ K := fun i hi ↦ by
    obtain ⟨hr,hr'⟩ := mem_Icc.mp (scoreRank_mem_Icc (z i) (labels i))
    exact mem_Icc.mpr ⟨hr, hr'.trans (hA i hi)⟩
  have hK : K.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  obtain ⟨j,hj,hmax⟩ := K.exists_max_image (agreements S z labels) hK
  refine ⟨j,hj,?_⟩
  calc
    _ = ∑ i ∈ S, ∑ k ∈ K, if r i = k then (k:ℝ)⁻¹ else 0 := by
      exact sum_congr rfl fun i hi ↦ (by simp [hm i hi, r])
    _ = ∑ k ∈ K, ∑ i ∈ S, if r i = k then (k:ℝ)⁻¹ else 0 := sum_comm
    _ ≤ ∑ k ∈ K, agreements S z labels k * (k:ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      calc
        _ = (↑(S.filter (fun i ↦ r i = k)).card : ℝ) * (k:ℝ)⁻¹ := by simp [← sum_filter]
        _ ≤ _ := by
          gcongr
          apply Finset.card_le_card
          intro i hi
          obtain ⟨hi', he⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hi', he ▸ labelAtRank_own (z i) (labels i)⟩
    _ ≤ ∑ k ∈ K, agreements S z labels j * (k:ℝ)⁻¹ := by gcongr with k hk; exact hmax _ hk
    _ = agreements S z labels j * (harmonic N : ℝ) := by
      simp [K, harmonic_eq_sum_Icc, mul_sum]
    _ ≤ _ := by gcongr; exact harmonic_le_one_add_log _

/-- Extract one common rank-word from any finite correlated score table. All alphabets can vary. -/
theorem exists_correlated_rank (S : Finset σ) (z : ∀ i, A i → ℝ) (labels : ∀ i, A i) {N : ℕ}
    (hN : 1 ≤ N) (hA : ∀ i ∈ S, Fintype.card (A i) ≤ N) :
    ∃ j ∈ Icc 1 N, (∑ i ∈ S, z i (labels i)) ^ 2 ≤
      (∑ i ∈ S, ∑ a, (z i a)^2) * (agreements S z labels j * (1 + Real.log N)) := by
  obtain ⟨j,hj,hj'⟩ := exists_rank_agreement S z labels hN hA
  refine ⟨j,hj, le_trans ?_ (mul_le_mul_of_nonneg_left hj' (sum_nonneg fun i hi ↦ by positivity))⟩
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intros; positivity
  · intros; positivity
  · intro i hi
    have hx := (Finset.mem_Icc.mp (scoreRank_mem_Icc (z i) (labels i))).1
    have hpos : (0:ℝ) < scoreRank (z i) (labels i) := Nat.cast_pos.mpr (by omega)
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact rank_mul_sq_le_energy (z i) (labels i)

end Agreement
end
end Grid15
