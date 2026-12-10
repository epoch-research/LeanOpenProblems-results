import Submission.KeyEdges

/-! # From a selected additive set to its finite key graph -/
namespace Erdos66.ExactToGraph

open Finset AdditiveCombinatorics Erdos66.ProductBernoulli Erdos66.KeyEdges
noncomputable section
variable {V : Type*} [LinearOrder V]

/-- Independent inclusion decisions are read off the keys of admissible integers. -/
def selected (A : Set ℕ) (key : ℕ → V) (ω : Finset V) : Set ℕ :=
  {a | a ∈ A ∧ key a ∈ ω}

/-- Deterministically valid ordered representations before key activation. -/
def pairs (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical exact (HasAntidiagonal.antidiagonal n).filter (fun z ↦ z.1 ∈ A ∧ z.2 ∈ A)

def near (A : Set ℕ) (n : ℕ) (P : ℕ × ℕ → Prop) : Finset (ℕ × ℕ) := by
  classical exact (pairs A n).filter P

def far (A : Set ℕ) (n : ℕ) (P : ℕ × ℕ → Prop) : Finset (ℕ × ℕ) := by
  classical exact (pairs A n).filter (fun z ↦ ¬ P z)

def left (k : ℕ → V) (z : ℕ × ℕ) := k z.1

lemma mem_pairs (A : Set ℕ) (n : ℕ) (z : ℕ × ℕ) :
    z ∈ pairs A n ↔ z.1 + z.2 = n ∧ z.1 ∈ A ∧ z.2 ∈ A := by classical simp [pairs]

lemma mem_near (A : Set ℕ) (n : ℕ) (P : ℕ × ℕ → Prop) (z : ℕ × ℕ) :
    z ∈ near A n P ↔ z ∈ pairs A n ∧ P z := by classical simp [near]

lemma near_rev (A : Set ℕ) (n : ℕ) (P : ℕ × ℕ → Prop)
    (hP : ∀ z ∈ pairs A n, P z → P z.swap) :
    ∀ z ∈ near A n P, z.swap ∈ near A n P := by
  intro z hz
  obtain ⟨hp,h⟩ := (mem_near _ _ _ _).mp hz
  have h' := (mem_pairs _ _ _).mp hp
  exact (mem_near ..).mpr ⟨(mem_pairs ..).mpr ⟨(Nat.add_comm ..).trans h'.1,h'.2.2,h'.2.1⟩, hP z hp h⟩

lemma count_eq (A : Set ℕ) (n : ℕ) (k : ℕ → V) (ω : Finset V) :
    (sumRep (selected A k ω) n : ℝ) = ∑ z ∈ pairs A n, hit (support Prod.swap (left k) z) ω := by
  classical
  simp only [sumRep_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    pairs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ h
  simp only [selected, Set.mem_setOf_eq, support, left, Prod.swap,
    hit, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  split_ifs <;> tauto

lemma count_parts (A : Set ℕ) (n : ℕ) (P : ℕ × ℕ → Prop) (k : ℕ → V) (ω : Finset V) :
    (sumRep (selected A k ω) n : ℝ) =
      (∑ z ∈ near A n P, hit (support Prod.swap (left k) z) ω) +
      ∑ z ∈ far A n P, hit (support Prod.swap (left k) z) ω := by
  classical rw [count_eq]
  simp only [near, far, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl; intro i hi; by_cases h : P i <;> simp [h]

lemma count_parts_edges (A : Set ℕ) (n : ℕ) (P : ℕ × ℕ → Prop) (k : ℕ → V) (ω : Finset V)
    (hP : ∀ z ∈ pairs A n, P z → P z.swap) :
    let C := near A n P
    let E₁ := units C Prod.swap (left k)
    let E₂ := heavy C Prod.swap (left k)
    (sumRep (selected A k ω) n : ℝ) =
      2*((∑ e ∈ E₁, hit e ω) + ∑ e ∈ E₂, (mult C Prod.swap (left k) e:ℝ)*hit e ω) +
      (∑ z ∈ loops C Prod.swap (left k), hit (support Prod.swap (left k) z) ω) +
      ∑ z ∈ far A n P, hit (support Prod.swap (left k) z) ω := by
  dsimp only
  rw [count_parts A n P, selected_sum _ _ _ (near_rev _ _ _ hP) (fun z _ ↦ Prod.swap_swap z)]

/-- A deterministic upper bound for the nuisance terms in the graph's baseline. -/
lemma two_unit_mean_lower (A : Set ℕ) (n : ℕ) (P : ℕ × ℕ → Prop) (k : ℕ → V) (p : V → ℝ)
    (hp : Legal p) (hP : ∀ z ∈ pairs A n, P z → P z.swap) (Bad : ℕ × ℕ → Prop)
    [DecidablePred Bad]
    (hbad : ∀ i ∈ small (near A n P) Prod.swap (left k), ∀ j ∈ small (near A n P) Prod.swap (left k),
      i ≠ j → support Prod.swap (left k) i = support Prod.swap (left k) j → Bad i) :
    let C := near A n P
    (∑ z ∈ C, p (k z.1)*p (k z.2)) - ((loops C Prod.swap (left k)).card : ℝ) -
      2 * (∑ z ∈ C.filter Bad, p (k z.1)*p (k z.2)) ≤
      2 * ∑ e ∈ units C Prod.swap (left k), coeff p e := by
  classical
  dsimp only
  have h1 := baseline_sum (near A n P) Prod.swap (left k) (near_rev _ _ _ hP) (fun z _ ↦ Prod.swap_swap z) p
  have h2 := heavy_mean_le_raw_bad (near A n P) Prod.swap (left k) Bad p (fun v ↦ (hp v).1) hbad
  have h3 : ∑ z ∈ loops (near A n P) Prod.swap (left k), p (k z.1)*p (k z.2) ≤
      ((loops (near A n P) Prod.swap (left k)).card : ℝ) := by
    calc _ ≤ ∑ z ∈ loops (near A n P) Prod.swap (left k), (1:ℝ) :=
           sum_le_sum fun z _ ↦ mul_le_one₀ (hp _).2 (hp _).1 (hp _).2
      _ = _ := by simp
  simp only [left, Prod.fst_swap] at h1 h2
  linarith

/-- The simple means, even with the true multiplicities on heavy keys, do not exceed
one half the baseline mass. -/
lemma two_weighted_mean_upper (A : Set ℕ) (n : ℕ) (P : ℕ × ℕ → Prop) (k : ℕ → V) (p : V → ℝ)
    (hp : Legal p) (hP : ∀ z ∈ pairs A n, P z → P z.swap) :
    let C := near A n P
    2*((∑ e ∈ units C Prod.swap (left k), coeff p e) +
      ∑ e ∈ heavy C Prod.swap (left k), (mult C Prod.swap (left k) e:ℝ) * coeff p e) ≤
      ∑ z ∈ C, p (k z.1)*p (k z.2) := by
  dsimp only
  have h := baseline_sum (near A n P) Prod.swap (left k) (near_rev _ _ _ hP) (fun z _ ↦ Prod.swap_swap z) p
  simp only [left,Prod.fst_swap] at h
  rw [h]
  apply le_add_of_nonneg_right
  exact sum_nonneg (fun i _ ↦ mul_nonneg (hp _).1 (hp _).1)

/-- Build the finite universe of potentially selected keys by restricting the decisions to
integers at most `N`. All key tests affecting a `sumRep` constraint up to `N` occur here. -/
def ground (k : ℕ → V) (N : ℕ) := (range (N+1)).image k

lemma support_ground {A : Set ℕ} {n N : ℕ} (hn : n ≤ N) (k : ℕ → V) {z : ℕ × ℕ}
    (hz : z ∈ pairs A n) : support Prod.swap (left k) z ⊆ ground k N := by
  have h := (mem_pairs A n z).mp hz |>.1
  rw [support, insert_subset_iff, singleton_subset_iff]
  exact ⟨mem_image_of_mem _ (mem_range.mpr (by omega)),
    mem_image_of_mem _ (mem_range.mpr (by change z.2 < N+1; omega))⟩

lemma edges_ground {A : Set ℕ} {P : ℕ × ℕ → Prop} {n N : ℕ} (hn : n ≤ N) (k : ℕ → V)
    {e : Finset V} (he : e ∈ edges (near A n P) Prod.swap (left k)) : e ⊆ ground k N := by
  rcases mem_image.mp he with ⟨z,hz,rfl⟩
  exact support_ground hn k ((mem_near ..).mp (mem_filter.mp hz).1).1

end
end Erdos66.ExactToGraph
