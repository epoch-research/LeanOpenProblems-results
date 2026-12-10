import Submission.LFMask
import Submission.LFMultiplicity

/-! # Simultaneous estimates on AP probes and word-fiber probes

The number of upper (sparsity) tests grows with the number of full progressions.
The lower tests are encoded by a label word, a label, and a profile on that
fiber, so they do not incur the cost of counting the full progressions.
-/

namespace Erdos138.LF
open Finset

variable {k : ℕ} {Z : Type*} [DecidableEq Z]

/-- Indices where a given label word has the specified value. -/
def probeFiber (w : Fin k → Z) (z : Z) : Finset (Fin k) :=
  univ.filter (fun t => w t = z)

/-- Attach the same label to each value observed along a single fiber. -/
noncomputable def putProbe {I : Finset (Fin k)} (z : Z) (q : I → ℕ) : Finset (Z × ℕ) :=
  I.attach.image (fun t => (z, q t))

/-- All distinct lower tests, cut off at the desired lower size. -/
noncomputable def probeCatalog [Fintype Z] (W : Finset (Fin k → Z))
    (P : Z → (I : Finset (Fin k)) → Finset (I → ℕ)) (L : ℝ) : Finset (Finset (Z × ℕ)) :=
  ((W.product univ).biUnion (fun p => (P p.2 (probeFiber p.1 p.2)).image (putProbe p.2))).filter
    (fun s => L ≤ (s.card : ℝ))

theorem probeCatalog_card [Fintype Z] (W : Finset (Fin k → Z))
    (P : Z → (I : Finset (Fin k)) → Finset (I → ℕ)) (L : ℝ) {B : ℕ}
    (hB : ∀ z I, (P z I).card ≤ B) : (probeCatalog W P L).card ≤ W.card * Fintype.card Z * B := by
  classical
  refine card_filter_le .. |>.trans <| (card_biUnion_le ..).trans ?_
  calc
    ∑ p ∈ W.product (univ : Finset Z), ((P p.2 (probeFiber p.1 p.2)).image (putProbe p.2)).card
      ≤ ∑ _p ∈ W.product (univ : Finset Z), B := sum_le_sum fun p _ => card_image_le.trans (hB _ _)
    _ = W.card * Fintype.card Z * B := by simp

theorem mem_probeCatalog [Fintype Z] {W : Finset (Fin k → Z)}
    {P : Z → (I : Finset (Fin k)) → Finset (I → ℕ)} {L : ℝ} {w : Fin k → Z} {z : Z}
    {Y : Fin k → ℕ} (hw : w ∈ W)
    (hP : (fun t : probeFiber w z => Y t.val) ∈ P z (probeFiber w z))
    (hL : L ≤ (((probeFiber w z).image (fun t => (w t, Y t))).card : ℝ)) :
    (probeFiber w z).image (fun t => (w t, Y t)) ∈ probeCatalog W P L := by
  classical
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨(w,z), mem_product.mpr ⟨hw,mem_univ _⟩, ?_⟩, hL⟩
  refine mem_image.mpr ⟨_, hP, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨t.val, t.property, Prod.ext (mem_filter.mp t.property).2 rfl⟩
  · intro hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨t,ht⟩, mem_attach _ _, Prod.ext (mem_filter.mp ht).2.symm rfl⟩

/-- A single sparse mask on the global address space. In the whole-window
inequality only `Udom` is counted (for the first mask it excludes the degenerate
fibers); any sufficiently large fiber with multiplicity cap two receives both bits.
-/
theorem exists_probe_mask {β : Type*} [Fintype Z] (J : Finset β)
    (W : Finset (Fin k → Z)) (P : Z → (I : Finset (Fin k)) → Finset (I → ℕ))
    (w : β → Fin k → Z) (Y : β → Fin k → ℕ) (Udom : β → Finset (Fin k))
    {δ U L : ℝ} {B : ℕ} (hw : ∀ j ∈ J, w j ∈ W)
    (hP : ∀ j ∈ J, ∀ z : Z, (fun t : probeFiber (w j) z => Y j t.val) ∈ P z (probeFiber (w j) z))
    (hB : ∀ z I, (P z I).card ≤ B)
    (hcap : ∀ j ∈ J, FiberCap (Udom j) (fun t => (w j t, Y j t)) 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hbudget : (J.card : ℝ) * Real.exp ((k : ℝ) - U * Real.log (1/δ)) +
      2 * ((W.card * Fintype.card Z * B : ℕ) : ℝ) * Real.exp (-(δ * L / 4)) < 1) :
    ∃ c : Z × ℕ → Bool,
      (∀ j ∈ J, (((Udom j).filter (fun t => c (w j t,Y j t) = true)).card : ℝ) ≤ 2*U) ∧
      ∀ j ∈ J, ∀ z : Z,
        FiberCap (probeFiber (w j) z) (fun t => (w j t, Y j t)) 2 →
        2*L ≤ ((probeFiber (w j) z).card : ℝ) → ∀ b : Bool,
          δ * ((probeFiber (w j) z).card : ℝ) / 8 ≤
            (((probeFiber (w j) z).filter (fun t => c (w j t,Y j t) = b)).card : ℝ) := by
  classical
  let key (j : β) (t : Fin k) := (w j t, Y j t)
  let hi := J.image (fun j => (Udom j).image (key j))
  let lo := probeCatalog W P L
  have hchi : (hi.card : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast card_image_le
  have hclo : (lo.card : ℝ) ≤ (↑(W.card * Fintype.card Z * B) : ℝ) := by
    exact_mod_cast probeCatalog_card W P L hB
  have hbudget' : (hi.card : ℝ) * Real.exp ((k : ℝ) - U * Real.log (1/δ)) +
      2 * (lo.card : ℝ) * Real.exp (-(δ * L/4)) < 1 := by
    refine lt_of_le_of_lt (add_le_add ?_ ?_) hbudget
    · exact mul_le_mul_of_nonneg_right hchi (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hclo (by norm_num)) (Real.exp_pos _).le
  obtain ⟨c,hhi,hlo⟩ := exists_sparse_mask lo hi δ U L k hδ hδ' (by
    intro s hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    simpa only [Fintype.card_fin] using card_image_le.trans (card_le_univ (Udom j)))
    (fun _ hs => (mem_filter.mp hs).2) hbudget'
  refine ⟨c, ?_, ?_⟩
  · intro j hj
    exact mask_occurrence_upper (Udom j) (key j) (hcap j hj) c (hhi _ (mem_image_of_mem _ hj))
  · intro j hj z hcapF hLF b
    let I := probeFiber (w j) z
    have hcard : (I.card : ℝ) ≤ 2 * ((I.image (key j)).card : ℝ) := by
      exact_mod_cast (image_card_bounds_of_cap I (key j) hcapF).2
    have hin : I.image (key j) ∈ lo := mem_probeCatalog (hw j hj) (hP j hj z) (by linarith)
    exact mask_occurrence_lower I (key j) hcapF c (hlo _ hin b)

end Erdos138.LF
