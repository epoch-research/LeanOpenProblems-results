import Submission.Proof.Work.RQEBlock
import Submission.Proof.Work.RQEDependence

/-! # Uniform definability of coordinate-rank tests in real fibers

The baseline rank test is that the image under a specified coordinate projection has nonempty
real interior. It is semialgebraic in *all* remaining parameter slots simultaneously.  This
makes rank thresholds, variable low-dimensional supports, and subsequent projection tests
available in bounded format; one need not choose new unrelated tests at each individual fiber.
-/

noncomputable section

namespace Erdos1083.RQE

open MvPolynomial Finset

variable {ι σ τ K : Type*} [CommRing K] (h : K →+* ℝ)
    {P : (ι ⊕ σ → ℝ) → Prop}

private theorem imp_sa {ν : Type*} {A B : (ν → ℝ) → Prop}
    (ha : Semialgebraic h A) (hb : Semialgebraic h B) :
    Semialgebraic h (fun q => A q → B q) := by
  classical
  exact ((ha.not h).or h hb).congr h (fun _ => by tauto)

/-- The whole projected family, with the parameters still free, is semialgebraic. -/
theorem Semialgebraic.coordinateImage [Finite σ] [Finite τ] (hP : Semialgebraic h P)
    (j : τ → σ) : Semialgebraic h (coordinateImageFamily P j) := by
  let k : ι ⊕ σ → σ ⊕ (ι ⊕ τ) := Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl
  have hmatch : Semialgebraic h (fun v : σ ⊕ (ι ⊕ τ) → ℝ =>
      ∀ i : τ, v (.inl (j i)) = v (.inr (.inr i))) := by
    apply Semialgebraic.finite_all
    intro i
    simpa only [eval₂_X] using Semialgebraic.poly_eq h
      (.X (.inl (j i)) : MvPolynomial (σ ⊕ (ι ⊕ τ)) K) (.X (.inr (.inr i)))
  apply (((hP.reindex h k).and h hmatch).exBlock h).congr h
  intro v
  have val (x : σ → ℝ) : Sum.elim x v ∘ k = Sum.elim (v ∘ Sum.inl) x := by
    funext i; cases i <;> rfl
  change (∃ x : σ → ℝ, P (Sum.elim x v ∘ k) ∧ ∀ i, x (j i) = v (.inr i)) ↔ _
  simp only [val]
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, funext he⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨x, hx, fun i => congrFun he i⟩

/-- Nonempty interior of a fiber in finite real-coordinate space is a first-order property.
The assertion includes the zero-dimensional fiber convention without any nonemptiness premise. -/
theorem Semialgebraic.fiberInterior [Finite σ] (hP : Semialgebraic h P) :
    Semialgebraic h (fun a : ι → ℝ => (interior (fiberSet P a)).Nonempty) := by
  classical
  let _ := Fintype.ofFinite σ
  let k : ι ⊕ σ → σ ⊕ (Option σ ⊕ ι) := Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl
  let rad : Option σ ⊕ ι := Sum.inl none
  let ctr (i : σ) : Option σ ⊕ ι := Sum.inl (some i)
  have hp : Semialgebraic h (fun b : Option σ ⊕ ι → ℝ => 0 < b rad) := by
    simpa only [eval₂_zero, eval₂_X] using Semialgebraic.poly_lt h 0 (X rad)
  have box : Semialgebraic h (fun v : σ ⊕ (Option σ ⊕ ι) → ℝ => ∀ i,
      v (.inr (ctr i)) - v (.inr rad) < v (.inl i) ∧
        v (.inl i) < v (.inr (ctr i)) + v (.inr rad)) := by
    apply Semialgebraic.finite_all
    intro i
    apply Semialgebraic.and
    · have hh := Semialgebraic.poly_lt h
        (X (.inr (ctr i)) - X (.inr rad) : MvPolynomial (σ ⊕ (Option σ ⊕ ι)) K) (X (.inl i))
      simp only [eval₂_sub,eval₂_X] at hh
      exact hh
    · have hh := Semialgebraic.poly_lt h
        (X (.inl i)) (X (.inr (ctr i)) + X (.inr rad) : MvPolynomial (σ ⊕ (Option σ ⊕ ι)) K)
      simp only [eval₂_add,eval₂_X] at hh
      exact hh
  have incl := (imp_sa h box (hP.reindex h k)).allBlock h
  apply ((hp.and h incl).exBlock h).congr h
  intro a
  have val (b : Option σ → ℝ) (y : σ → ℝ) : Sum.elim y (Sum.elim b a) ∘ k = Sum.elim a y := by
    funext i; cases i <;> rfl
  constructor
  · rintro ⟨b, hb, hc⟩
    change 0 < b none at hb
    refine ⟨fun i => b (some i), mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)⟩
    refine ⟨b none, hb, ?_⟩
    intro y hy
    have hd := (dist_pi_lt_iff hb).mp hy
    change P (Sum.elim a y)
    rw [← val b y]
    apply hc y
    intro i
    have hd' := abs_lt.mp (show |y i - b (some i)| < b none by simpa only [Real.dist_eq] using hd i)
    change b (some i) - b none < y i ∧ y i < b (some i) + b none
    constructor <;> linarith
  · rintro ⟨c,hc⟩
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    refine ⟨fun i => i.elim r c, hr, ?_⟩
    intro y hy
    rw [val]
    apply hs
    apply (dist_pi_lt_iff hr).mpr
    intro i
    have hh : c i - r < y i ∧ y i < c i + r := hy i
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

/-- Nonempty interior of any fixed coordinate image is a semialgebraic high-fiber locus. -/
theorem Semialgebraic.coordinateInterior [Finite σ] [Finite τ] (hP : Semialgebraic h P)
    (j : τ → σ) : Semialgebraic h (fun a =>
      (interior ((fun x => x ∘ j) '' fiberSet P a)).Nonempty) :=
  (hP.coordinateImage h j).fiberInterior h

/-- Fiber rank at least `m` = some projection onto `m` coordinates has nonempty interior. -/
def RankGE (P : (ι ⊕ σ → ℝ) → Prop) (m : ℕ) (a : ι → ℝ) : Prop :=
  ∃ j : Fin m ↪ σ, (interior ((fun x => x ∘ j) '' fiberSet P a)).Nonempty

theorem Semialgebraic.rankGE [Finite σ] (hP : Semialgebraic h P) (m : ℕ) :
    Semialgebraic h (RankGE P m) :=
  Semialgebraic.finite_ex h (fun j : Fin m ↪ σ => hP.coordinateInterior h j)

/-- All coordinate-subset projection certificates at once, no projected-family hypothesis. -/
theorem Semialgebraic.allCoordinateRelations [Finite σ] (hP : Semialgebraic h P) :
    ∃ D : ℕ, ∀ (J : Finset σ) (a : ι → ℝ),
      interior ((fun x => x ∘ ((↑) : J → σ)) '' fiberSet P a) = ∅ →
      HasPolynomialRelation (parameterField h a).subtype
        ((fun x => x ∘ ((↑) : J → σ)) '' fiberSet P a) D :=
  uniform_coordinateSubsetRelations h (fun J => hP.coordinateImage h ((↑) : J → σ))

end Erdos1083.RQE
