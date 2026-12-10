import Submission.Erdos571PathDefs

/-! # Bounds on fibers of clean sandwiches and heavy paths

Between fixed outer vertices, a sandwich is determined by its inner segment.
At a fixed interior vertex, it is determined by its prefix and suffix instead.
A heavy path with fixed first vertex is determined by its clean tail.
-/

noncomputable section
namespace Erdos571.PathCount

variable {V : Type*}

/-- Equal segments determine all values in their common index interval. -/
private lemma eq_at_of_seg_eq {n o m : ℕ} {p q : Seq V n} {h : o + m ≤ n}
    (hs : seg p o m h = seg q o m h) (i : Fin (n + 1)) (hl : o ≤ i.val)
    (hr : i.val ≤ o + m) : p i = q i := by
  have he := DFunLike.congr_fun hs (⟨i.val - o, by omega⟩ : Fin (m + 1))
  simpa only [seg_apply, Nat.add_sub_of_le hl] using he

variable [Fintype V] (G : SimpleGraph V) (M : ℕ → ℕ)

/-- A segment of length at most the cleanliness cap is clean up to its full length. -/
private lemma clean_segment_mem {n k o m : ℕ} {p : Seq V n} (hp : p ∈ cleanChains G M k n)
    (h : o + m ≤ n) (hm : m ≤ k) : seg p o m h ∈ cleanChains G M m m := by
  obtain ⟨hpath, hclean⟩ := mem_cleanChains.mp hp
  exact mem_cleanChains.mpr ⟨hpath.seg h, (hclean.seg h).mono hm⟩

open scoped Classical in
/-- Fixing the two outer and two inner endpoints leaves at most `L` sandwiches. -/
theorem sandwich_pair_le {k L : ℕ} (hk : 1 ≤ k)
    (hL : ∀ m ≤ k, ∀ x y : V, (endpoints (cleanChains G M m m) x y).card ≤ L)
    (x y u v : V) :
    ((cleanChains G M k (k + 2)).filter fun p =>
      p 0 = x ∧ p (Fin.last (k + 2)) = y ∧
      p ⟨1, by omega⟩ = u ∧ p ⟨k + 1, by omega⟩ = v).card ≤ L := by
  classical
  have h : 1 + k ≤ k + 2 := by omega
  refine (Finset.card_le_card_of_injOn (fun p : Seq V (k + 2) => seg p 1 k h) ?_ ?_).trans
    (hL k le_rfl u v)
  · intro p hp
    obtain ⟨hp, _, _, hu, hv⟩ := Finset.mem_filter.mp hp
    exact mem_endpoints.mpr ⟨clean_segment_mem G M hp h le_rfl, by simpa using hu,
      by simpa [Fin.last, Nat.add_comm] using hv⟩
  · intro p hp q hq hs
    obtain ⟨_, hpx, hpy, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hqx, hqy, _⟩ := Finset.mem_filter.mp hq
    apply Function.Embedding.ext
    intro i
    by_cases h0 : i = 0
    · subst i; exact hpx.trans hqx.symm
    by_cases hn : i = Fin.last (k + 2)
    · subst i; exact hpy.trans hqy.symm
    simp only [Fin.ext_iff, Fin.val_zero] at h0
    simp only [Fin.ext_iff, Fin.val_last] at hn
    exact eq_at_of_seg_eq hs i (by omega) (by omega)

open scoped Classical in
/-- Fixing the endpoints and the vertex at an interior cut bounds the fiber by `L²`. -/
theorem sandwich_split_le {k L : ℕ} (_hk : 1 ≤ k)
    (hL : ∀ m ≤ k, ∀ x y : V, (endpoints (cleanChains G M m m) x y).card ≤ L)
    (i : Fin (k + 3)) (hi₁ : 1 < i.val) (hi₂ : i.val < k + 1) (x y z : V) :
    ((cleanChains G M k (k + 2)).filter fun p =>
      p 0 = x ∧ p (Fin.last (k + 2)) = y ∧ p i = z).card ≤ L ^ 2 := by
  classical
  have hl : 0 + i.val ≤ k + 2 := by omega
  have hr : i.val + (k + 2 - i.val) = k + 2 := by omega
  have hlk : i.val ≤ k := by omega
  have hrk : k + 2 - i.val ≤ k := by omega
  rw [pow_two]
  refine le_trans ?_ (Nat.mul_le_mul (hL i.val hlk x z) (hL (k + 2 - i.val) hrk z y))
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p : Seq V (k + 2) =>
    (seg p 0 i.val hl, seg p i.val (k + 2 - i.val) hr.le))
  · intro p hp
    obtain ⟨hp, hx, hy, hz⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_product.mpr
    constructor
    · exact mem_endpoints.mpr ⟨clean_segment_mem G M hp hl hlk,
        by simpa using hx, by simpa using hz⟩
    · exact mem_endpoints.mpr ⟨clean_segment_mem G M hp hr.le hrk, by simpa using hz,
        by simpa [Fin.last, hr] using hy⟩
  · intro p _ q _ he
    obtain ⟨hleft, hright⟩ := Prod.mk.inj he
    apply Function.Embedding.ext
    intro a
    by_cases ha : a.val ≤ i.val
    · exact eq_at_of_seg_eq hleft a (Nat.zero_le _) (by omega)
    · exact eq_at_of_seg_eq hright a (by omega) (by omega)

open scoped Classical in
/-- The clean tail of a heavy path has fixed endpoints once the pivot and end are fixed. -/
theorem heavy_triple_le {j L : ℕ} (hj : 2 ≤ j)
    (hL : ∀ x y : V, (endpoints (cleanChains G M (j - 1) (j - 1)) x y).card ≤ L)
    (u pivot z : V) :
    ((heavyChains G M j).filter fun p =>
      p 0 = u ∧ p ⟨1, by omega⟩ = pivot ∧ p (Fin.last j) = z).card ≤ L := by
  classical
  have h : 1 + (j - 1) = j := by omega
  refine (Finset.card_le_card_of_injOn (fun p : Seq V j => seg p 1 (j - 1) h.le) ?_ ?_).trans
    (hL pivot z)
  · intro p hp
    obtain ⟨hp, _, hpiv, hz⟩ := Finset.mem_filter.mp hp
    have hp' : p ∈ cleanChains G M (j - 1) j := mem_cleanChains.mpr (mem_heavyChains.mp hp).1
    exact mem_endpoints.mpr ⟨clean_segment_mem G M hp' h.le le_rfl, by simpa using hpiv,
      by simpa [Fin.last, h] using hz⟩
  · intro p hp q hq hs
    apply Function.Embedding.ext
    intro i
    by_cases h0 : i = 0
    · subst i
      exact (Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm
    simp only [Fin.ext_iff, Fin.val_zero] at h0
    exact eq_at_of_seg_eq hs i (by omega) (by omega)

end Erdos571.PathCount
