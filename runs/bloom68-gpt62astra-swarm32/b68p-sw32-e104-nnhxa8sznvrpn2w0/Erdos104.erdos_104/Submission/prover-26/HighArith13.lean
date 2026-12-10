import Submission.HighLowEnd13

/-! # A high-column test from arithmetic over the working field

The finite classifier is applied downstairs, to the two individually injective coordinates
of the *same* fixed pin prefix. Only the resulting center and the circle equations are sent
to the ambient field used by the low/generic branch. Squares must hold downstairs.
-/

namespace Erdos104.HighArith13

open Filter Finset RectCircle25 HighLowEnd13 FixedPalette26

variable {F L I R B : Type*} [Field F] [Field L]

open scoped Classical in
/-- Specialization to a full `Fin m` of the high-column arithmetic classification. The height
cutoff is signed, may depend on *all* prefix coordinates, and is never required to be uniform. -/
def FiniteClassifier (h : F → ℤ) (q t : ℕ) : Prop :=
  ∀ m : ℕ, q ≤ m → ∀ a b : Fin m → F, Function.Injective a → Function.Injective b →
    ∃ C : ℤ, ∀ x y : F, C < h x → h x = h y →
      (∀ i, IsSquare (let z := (x-a i)*(y-b i); z*(z-4))) →
      ∃ o u : F, (x-o)*(y-u) = 1 ∧ ((univ : Finset (Fin m)).filter fun i ↦ (a i-o)*(b i-u) ≠ 1).card ≤ t

/-- Coordinatewise injection of the working field into the field used by the generic
low-column argument. -/
def liftPt (σ : F →+* L) (p : F × F) : L × L := (σ p.1, σ p.2)

@[simp] theorem mem_liftPt (σ : F →+* L) {p s : F × F} :
    liftPt σ p ∈ splitUnit (liftPt σ s) ↔ p ∈ splitUnit s := by
  change (σ p.1 - σ s.1) * (σ p.2 - σ s.2) = 1 ↔ (p.1 - s.1)*(p.2 - s.2) = 1
  rw [← map_sub, ← map_sub, ← map_mul, map_eq_one_iff σ σ.injective]

/-- Literal finite-prefix bridge. `e` can carry arbitrary label types, and lives in the
larger field `L`: a high true label has its two coordinates from a *single* pair downstairs.
The height tag may be bounded via the signed-to-natural cutoff conversion `cut`.
Square lenses are only required on actual neighbors at the individually good pin stages. -/
theorem highTest_of_finiteClassifier (σ : F →+* L) (U : Ultrafilter R)
    (e : Endpoint I R (L × L) (L × L) B) (a : I → F × F) (p : R × B → F × F)
    (pin : I → L × L) (hpin : ∀ i, pin i = liftPt σ (a i))
    (h : F → ℤ) (tag : R × B → ℕ) (q t : ℕ) (cl : FiniteClassifier h q t)
    (az : Function.Injective (fun i ↦ (a i).1)) (aw : Function.Injective (fun i ↦ (a i).2))
    (col : ∀ᶠ r in U, ∀ b ∈ e.window r, e.point (r,b) = liftPt σ (p (r,b)))
    (cut : ∀ C : ℤ, ∃ D : ℕ, ∀ᶠ r in U, ∀ b ∈ e.window r, D < tag (r,b) → C < h (p (r,b)).1)
    (equal : ∀ᶠ r in U, ∀ b ∈ e.window r, h (p (r,b)).1 = h (p (r,b)).2)
    (sq : ∀ i, ∀ᶠ r in U, ∀ b ∈ e.window r, e.adj i (r,b) →
      IsSquare (let z := ((p (r,b)).1-(a i).1)*((p (r,b)).2-(a i).2); z*(z-4))) :
    HighTest U e pin splitUnit tag q t := by
  classical
  intro f m hm
  let g : Fin m → I := fun n ↦ f n.val
  have gi : Function.Injective g := f.injective.comp Fin.val_injective
  obtain ⟨C,hC⟩ := cl m hm (fun n ↦ (a (g n)).1) (fun n ↦ (a (g n)).2)
    (az.comp gi) (aw.comp gi)
  obtain ⟨D,hD⟩ := cut C
  refine ⟨D,?_⟩
  filter_upwards [col, equal, hD, eventually_all.mpr (fun n : Fin m ↦ sq (g n))] with r hr he ht hs
  intro b hb hh hadj
  obtain ⟨o,u,on_col,off⟩ := hC (p (r,b)).1 (p (r,b)).2 (ht b hb hh) (he b hb)
    (fun n ↦ hs n b hb (hadj n.val n.isLt))
  refine ⟨liftPt σ (o,u), ?_, ?_⟩
  · rw [hr b hb, mem_liftPt]
    exact on_col
  · apply le_trans (b := _) ?_ off
    apply Nat.le_of_eq
    apply card_bij (fun n hn ↦ (⟨n, mem_range.mp (mem_filter.mp hn).1⟩ : Fin m))
    · intro n hn
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun eqn ↦ (mem_filter.mp hn).2 ?_⟩
      rw [hpin,mem_liftPt]
      exact eqn
    · intro _ _ _ _ hh'
      exact congrArg Fin.val hh'
    · intro j hj
      refine ⟨j.val,mem_filter.mpr ⟨mem_range.mpr j.isLt,?_⟩,rfl⟩
      rw [hpin, mem_liftPt]
      exact (mem_filter.mp hj).2

/-- For a tag bounded above by twice the nonnegative part of the height, any high tag
exceeds a specified *signed* arithmetic cutoff after doubling its nonnegative part.
Neither height has to be nonzero, and the tag need not be exactly the height. -/
theorem twice_cut {U : Ultrafilter R} {V : R → Finset B} {tag : R × B → ℕ} {v : R × B → ℤ}
    (hle : ∀ᶠ r in U, ∀ b ∈ V r, tag (r,b) ≤ 2*(v (r,b)).toNat) :
    ∀ C : ℤ, ∃ D : ℕ, ∀ᶠ r in U, ∀ b ∈ V r, D < tag (r,b) → C < v (r,b) := by
  intro C
  refine ⟨2*C.toNat, hle.mono fun r hh b hb ht ↦ ?_⟩
  have := hh b hb
  omega

end Erdos104.HighArith13
