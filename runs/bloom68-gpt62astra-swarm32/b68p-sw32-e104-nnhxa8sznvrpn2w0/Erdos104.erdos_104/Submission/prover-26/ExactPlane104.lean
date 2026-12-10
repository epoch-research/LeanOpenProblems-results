import Submission.ExactCompact104
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.Algebraic.Defs

/-! # Plane-coordinate interface for the exact compactness lemma
Use the sum of site labels and primary labels for `S`, or use the slots themselves
and impose their true equalities and disequalities. `Plane.compact` needs no
bounds, separation estimates, ordering of planar points, or choice of origins.
-/
namespace Erdos104.ExactCompact.Plane

open MvPolynomial

noncomputable section

variable {S K ι : Type*}

def distSq [Ring K] (a b : K × K) : K := (a.1 - b.1)^2 + (a.2 - b.2)^2

/-- A single geometric requirement. To enforce transcendence over ℚ, include
`avoids a b p` for every nonzero rational polynomial `p`. -/
inductive Req (S : Type*) where
  | same (a b : S)
  | apart (a b : S)
  | unit (a b : S)
  | avoids (a b : S) (p : Polynomial ℚ)

def Req.Holds [Field K] [CharZero K] : Req S → (S → K × K) → Prop
  | .same a b, z => z a = z b
  | .apart a b, z => z a ≠ z b
  | .unit a b, z => distSq (z a) (z b) = 1
  | .avoids a b p, z => Polynomial.aeval (distSq (z a) (z b)) p ≠ 0

/-- The nonzero-polynomial label set for transcendence is indeed countable. -/
theorem polynomial_countable (R : Type*) [Semiring R] [Countable R] : Countable (Polynomial R) :=
  (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable

theorem transcendental_iff_avoids [Field K] [CharZero K] (z : S → K × K) (a b : S) :
    Transcendental ℚ (distSq (z a) (z b)) ↔
      ∀ p : Polynomial ℚ, p ≠ 0 → (Req.avoids a b p).Holds z := by
  simp [Transcendental, IsAlgebraic, Req.Holds]

/-- Polynomial for squared distance on flattened coordinates. -/
def poly (a b : S) : MvPolynomial (S × Bool) ℚ :=
  (X (a, false) - X (b, false))^2 + (X (a, true) - X (b, true))^2

def Req.atom : Req S → Atom (S × Bool) ℚ
  | .same a b => ⟨poly a b, .eqZero⟩
  | .apart a b => ⟨poly a b, .neZero⟩
  | .unit a b => ⟨poly a b - 1, .eqZero⟩
  | .avoids a b p => ⟨p.eval₂ C (poly a b), .neZero⟩

/-- Collect the two coordinate variables into one planar point. -/
def pairs (x : S × Bool → K) (a : S) : K × K := (x (a, false), x (a, true))

theorem Req.atom_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t : Req S) (x : S × Bool → K) :
    t.atom.Holds (Rat.castHom K) x ↔ t.Holds (pairs x) := by
  cases t with
  | same a b | apart a b =>
    have h := add_eq_zero_iff_of_nonneg (sq_nonneg (x (a, false) - x (b, false)))
      (sq_nonneg (x (a, true) - x (b, true)))
    simp [Req.atom, Atom.Holds, Test.Holds, poly, Req.Holds, pairs, h, Prod.ext_iff, sub_eq_zero]
  | unit a b => simp [Req.atom, Atom.Holds, Test.Holds, poly, Req.Holds, distSq, pairs, sub_eq_zero]
  | avoids a b p =>
    let e := eval₂Hom (Rat.castHom K) x
    change e (p.eval₂ C (poly a b)) ≠ 0 ↔ _
    rw [Polynomial.hom_eval₂]
    have hc : e.comp C = algebraMap ℚ K := Subsingleton.elim _ _
    simp [hc, e, poly, Req.Holds, distSq, pairs, Polynomial.aeval_def]

/-- A countably labeled diagram of true planar incidence, identity, distinctness,
and distance avoidance, finitely realizable over ℝ. All conditions hold at once
on the *same* map from the labels into the hyperreal plane. -/
theorem compact [Countable ι] (D : ι → Req S)
    (h : ∀ s : Finset ι, ∃ z : S → ℝ × ℝ, ∀ i ∈ s, (D i).Holds z) :
    ∃ z : S → Hyperreal × Hyperreal, ∀ i, (D i).Holds z := by
  have hf (s : Finset ι) : ∃ x : S × Bool → ℝ,
      ∀ i ∈ s, (D i).atom.Holds (Rat.castHom ℝ) x := by
    obtain ⟨z, hz⟩ := h s
    let x (v : S × Bool) : ℝ := if v.2 then (z v.1).2 else (z v.1).1
    have hx : pairs x = z := by funext a; exact Prod.mk.eta
    exact ⟨x, fun i hi => ((D i).atom_iff x).2 (hx.symm ▸ hz i hi)⟩
  obtain ⟨x, hx⟩ := compact_finset (Rat.castHom ℝ) (fun i => (D i).atom) hf
  exact ⟨pairs x, fun i => ((D i).atom_iff x).1 (by simpa only [hyperCoeff_rat] using hx i)⟩

/-- A ready-to-use chart form: the finite real drawing need only avoid a *finite*
list of polynomial roots at finitely many distinguished pairs. At the resulting
hyperreal drawing every distinguished squared distance is transcendental over ℚ. -/
theorem compact_with_transcendentals {E : Type*} [Countable ι] [Countable E]
    (D : ι → Req S) (edge : E → S × S)
    (h : ∀ (J : Finset ι) (A : Finset E) (P : Finset (Polynomial ℚ)),
      ∃ z : S → ℝ × ℝ, (∀ j ∈ J, (D j).Holds z) ∧
        ∀ e ∈ A, ∀ p ∈ P, p ≠ 0 → Polynomial.aeval (distSq (z (edge e).1) (z (edge e).2)) p ≠ 0) :
    ∃ z : S → Hyperreal × Hyperreal, (∀ j, (D j).Holds z) ∧
      ∀ e, Transcendental ℚ (distSq (z (edge e).1) (z (edge e).2)) := by
  classical
  let _ := polynomial_countable ℚ
  let D' : ι ⊕ (E × {p : Polynomial ℚ // p ≠ 0}) → Req S :=
    Sum.elim D (fun i => .avoids (edge i.1).1 (edge i.1).2 i.2.1)
  obtain ⟨z, hz⟩ := compact D' fun s => by
    obtain ⟨z, hJ, hP⟩ := h s.toLeft (s.toRight.image Prod.fst) (s.toRight.image (fun i => i.2.1))
    refine ⟨z, ?_⟩
    rintro (j | ⟨e, p⟩) hj
    · exact hJ j (Finset.mem_toLeft.2 hj)
    · have hm := Finset.mem_toRight.2 hj
      exact hP e (Finset.mem_image_of_mem _ hm) p.1 (Finset.mem_image_of_mem _ hm) p.2
  exact ⟨z, fun j => hz (.inl j), fun e => (transcendental_iff_avoids z _ _).2
    (fun p hp => hz (.inr (e, ⟨p, hp⟩)))⟩

end
end Erdos104.ExactCompact.Plane
