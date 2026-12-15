import Submission.CubeGrouping

/-!
# Hamming spheres and covering directions

For a fixed vertex `v`, centers at distance `r+1` cover exactly `r+1` of the
neighbours of `v` by their spheres of radius `r`. We count how many `k`-sets
of directions survive such a covering, summed over all these centers.
-/

namespace Erdos181.Hamming
open Finset
variable {n : ℕ}

def diff (v c : Vertex n) : Finset (Fin n) := {i | v i ≠ c i}

@[simp] lemma mem_diff {v c : Vertex n} {i : Fin n} : i ∈ diff v c ↔ v i ≠ c i := by
  simp [diff]

lemma diff_comm (v c : Vertex n) : diff v c = diff c v := by
  ext i
  simp [ne_comm]

def flip (v : Vertex n) (s : Finset (Fin n)) : Vertex n :=
  fun i ↦ if i ∈ s then !v i else v i

@[simp] lemma diff_flip (v : Vertex n) (s : Finset (Fin n)) : diff v (flip v s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [h, flip]

@[simp] lemma flip_diff (v c : Vertex n) : flip v (diff v c) = c := by
  ext i
  simp only [flip, mem_diff]
  cases v i <;> cases c i <;> decide

lemma diff_star_of_mem {v c : Vertex n} {i : Fin n} (h : i ∈ diff v c) :
    diff (star v i) c = (diff v c).erase i := by
  ext j
  by_cases e : j = i
  · subst j
    rw [mem_diff] at h
    simp only [mem_diff, star_apply, ↓reduceIte, mem_erase]
    cases hv : v i <;> cases hc : c i <;> simp_all
  · simp [e, star_apply]

lemma diff_star_of_notMem {v c : Vertex n} {i : Fin n} (h : i ∉ diff v c) :
    diff (star v i) c = insert i (diff v c) := by
  ext j
  by_cases e : j = i
  · subst j
    simp only [mem_diff, not_not] at h
    simp [star_apply, h]
  · simp [e, star_apply]

lemma star_covered {v c : Vertex n} {r : ℕ} {i : Fin n} :
    #(diff (star v i) c) = r ↔
        (#(diff v c) = r + 1 ∧ i ∈ diff v c) ∨
        (#(diff v c) + 1 = r ∧ i ∉ diff v c) := by
  by_cases hi : i ∈ diff v c
  · have hp := card_pos.mpr (show (diff v c).Nonempty from ⟨_,hi⟩)
    rw [diff_star_of_mem hi, card_erase_of_mem hi]
    simp only [hi, and_true, not_true_eq_false, and_false, or_false]
    omega
  · rw [diff_star_of_notMem hi, card_insert_of_notMem hi]
    simp only [hi, and_false, not_false_eq_true, and_true, false_or]

def sphere (v : Vertex n) (r : ℕ) : Finset (Vertex n) := {c | #(diff v c) = r}

@[simp] lemma mem_sphere {v c : Vertex n} {r : ℕ} : c ∈ sphere v r ↔ #(diff v c) = r := by
  simp [sphere]

lemma sphere_avoiding (v : Vertex n) (r : ℕ) (s : Finset (Fin n)) :
    #{c ∈ sphere v r | Disjoint s (diff v c)} = (n - #s).choose r := by
  have he : #(univ \ s) = n - #s := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [← he, ← card_powersetCard]
  refine card_bij (fun c _ ↦ diff v c) ?_ ?_ ?_
  · intro c hc
    obtain ⟨h, hd⟩ := mem_filter.mp hc
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _, hd.symm⟩, mem_sphere.mp h⟩
  · intro c _ c' _ h
    simpa only [flip_diff] using congrArg (flip v) h
  · intro t ht
    obtain ⟨h,hr⟩ := mem_powersetCard.mp ht
    refine ⟨flip v t, mem_filter.mpr ?_, diff_flip _ _⟩
    rw [mem_sphere, diff_flip]
    exact ⟨hr, (subset_sdiff.mp h).2.symm⟩

@[simp] lemma card_sphere (v : Vertex n) (r : ℕ) : #(sphere v r) = n.choose r := by
  simpa using sphere_avoiding v r ∅

lemma uncovered (v : Vertex n) (r k : ℕ) (d : Finset (Fin n)) :
    ∑ c ∈ sphere v r, (#(d \ diff v c)).choose k = (#d).choose k * (n-k).choose r := by
  have hv (c : Vertex n) : powersetCard k (d \ diff v c) =
      (powersetCard k d).filter (fun s ↦ Disjoint s (diff v c)) := by
    ext s
    simp only [mem_powersetCard, subset_sdiff, mem_filter]
    tauto
  simp_rw [← card_powersetCard k (d \ _), hv, card_filter]
  rw [sum_comm, ← card_powersetCard, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro s hs
  rw [← card_filter, sphere_avoiding, (mem_powersetCard.mp hs).2]

end Erdos181.Hamming
