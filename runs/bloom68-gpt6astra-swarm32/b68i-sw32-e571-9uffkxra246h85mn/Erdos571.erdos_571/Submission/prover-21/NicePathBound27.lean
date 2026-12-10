import Submission.NicePathCompatibility27

/-! # Upper bound for all short-good paths in anchored-subdivision-free graphs -/

open Finset SimpleGraph Function
namespace Erdos571.NicePathBound27

open LightPathBound27 NicePathCounts19 NicePathCompatibility27

variable {V A B : Type*}

/-- A uniform bound for the short-path cutoffs used by the light-path argument. -/
def cutoffMax (f : ℕ → ℕ) (k : ℕ) : ℕ := (Icc 2 (k + 1)).sup f

/-- The constant from three-color separation and disjoint-support extraction. -/
def lightFactor (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  3 ^ (k + 2) * (k * (k * cutoffMax f k ^ 2) + f (k + 1))

/-- Fixed-anchor, all-good paths have at most a constant times the extremal
number of the branch pool; the pool has at most twice the maximum degree. -/
theorem card_le_fixed
    [Fintype V] [DecidableEq V] [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k : ℕ) (f : ℕ → ℕ) (hdegree : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 4) → V)) (x y : V)
    (hP : ∀ p ∈ P, Nice G f (k + 1) x y p)
    (hfree : (AnchoredPaths.graph F k).Free G) :
    ∃ m ≤ 2 * D, P.card ≤ lightFactor f k * extremalNumber m F := by
  apply card_le_fixed_anchors F hF hA hB G D k
    (k * cutoffMax f k ^ 2) (f (k + 1)) hdegree P x y
  · exact fun p hp => (hP p hp).isPathSeq.1
  · exact fun p hp => (hP p hp).isPathSeq.2
  · exact fun p hp => (hP p hp).first_eq
  · exact fun p hp => (hP p hp).last_eq
  · intro v
    simpa only [support_eq_branchInterior, Nat.add_sub_cancel, cutoffMax] using
      branch_interior_fiber_card_le_max G f P x y hP v
  · exact branch_key_fiber_card_le G f P x y hP
  · exact hfree

/-- The light-path upper bound, with a real bound on all possible branch-pool
extremal numbers. No heavy-path or abundance hypothesis is assumed here. -/
theorem card_le_all
    [Fintype V] [DecidableEq V] [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k : ℕ) (f : ℕ → ℕ) (hdegree : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 4) → V))
    (hP : ∀ p ∈ P, Nice G f (k + 1) (p 0) (p (Fin.last (k + 3))) p)
    (hfree : (AnchoredPaths.graph F k).Free G)
    (E : ℝ) (hE : ∀ m ≤ 2 * D, (extremalNumber m F : ℝ) ≤ E) :
    (P.card : ℝ) ≤ (Fintype.card V : ℝ)^2 * lightFactor f k * E := by
  classical
  have hNice (xy : V × V) :
      ∀ p ∈ P.filter (fun p => anchors p = xy), Nice G f (k + 1) xy.1 xy.2 p := by
    intro p hp
    obtain ⟨hp, hxy⟩ := mem_filter.mp hp
    exact ⟨(hP p hp).isPathSeq, congrArg Prod.fst hxy,
      congrArg Prod.snd hxy, (hP p hp).good_segments⟩
  have hv (xy : V × V) (v : V) :
      (P.filter (fun p => anchors p = xy ∧ v ∈ support p)).card ≤
        k * cutoffMax f k ^ 2 := by
    have h := branch_interior_fiber_card_le_max G f
      (P.filter (fun p => anchors p = xy)) xy.1 xy.2 (hNice xy) v
    simpa only [← support_eq_branchInterior, Finset.filter_filter,
      Nat.add_sub_cancel, cutoffMax] using h
  have he (xy e : V × V) :
      (P.filter (fun p => anchors p = xy ∧ key p = e)).card ≤ f (k + 1) := by
    have h := branch_key_fiber_card_le G f
      (P.filter (fun p => anchors p = xy)) xy.1 xy.2 (hNice xy) e
    convert h using 1
    congr 1
    ext p
    constructor
    · intro hp
      obtain ⟨hp, ha, hk⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp, ha⟩, hk⟩
    · intro hp
      obtain ⟨hp, hk⟩ := mem_filter.mp hp
      obtain ⟨hp, ha⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, ha, hk⟩
  have h := card_le_all_anchors_real F hF hA hB G D k
    (k * cutoffMax f k ^ 2) (f (k + 1)) hdegree P
    (fun p hp => (hP p hp).isPathSeq.1)
    (fun p hp => (hP p hp).isPathSeq.2) hv he hfree E hE
  simpa only [lightFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h

/-- Substitute a pointwise power-law upper bound for the original graph. -/
theorem card_le_all_rpow
    [Fintype V] [DecidableEq V] [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hupper : ∀ m : ℕ, (extremalNumber m F : ℝ) ≤ C * (m : ℝ)^r)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k : ℕ) (f : ℕ → ℕ) (hdegree : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 4) → V))
    (hP : ∀ p ∈ P, Nice G f (k + 1) (p 0) (p (Fin.last (k + 3))) p)
    (hfree : (AnchoredPaths.graph F k).Free G) :
    (P.card : ℝ) ≤ (lightFactor f k * C * (2 : ℝ)^r) *
      (Fintype.card V : ℝ)^2 * (D : ℝ)^r := by
  have hm (m : ℕ) (hm : m ≤ 2 * D) :
      (extremalNumber m F : ℝ) ≤ C * (2 * (D : ℝ)) ^ r := by
    apply (hupper m).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow (Nat.cast_nonneg m) _ hr
    exact_mod_cast hm
  have h := card_le_all F hF hA hB G D k f hdegree P hP hfree
    (C * (2 * (D : ℝ)) ^ r) hm
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg D)] at h
  convert h using 1 <;> ring

end Erdos571.NicePathBound27
