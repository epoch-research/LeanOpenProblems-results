import Submission.Parts.AlgebraicLower
import Submission.Parts.ProjectionLower

/-! A coefficient choice and a uniform relation for finitely many incidence layouts. -/

noncomputable section
namespace ET.LowerBound
open MvPolynomial

variable {K : Type} [Field K] [Infinite K]

/-- The input of each of `m` edges, its output, and the scalar observations are
 coordinate selections from `V`. `T` indexes a finite list of layouts (in the
 graph application: orientations and pivot coordinates). -/
theorem incidence_relation {D A S V T : Type} [Fintype D] [Fintype A] [Fintype S]
    [Fintype V] [Fintype T] {m : ℕ}
    (inp : T → Fin m → D → V) (out : T → Fin m → A → V) (obs : T → S → V)
    (hdim : Fintype.card V + 1 < Fintype.card A * m + Fintype.card S) :
    ∃ (f : A → MvPolynomial D K) (q : MvPolynomial S K), q ≠ 0 ∧
      ∀ (k : T) (v : V → K), Function.Injective (fun i d => v (inp k i d)) →
        (∀ i a, v (out k i a) = eval (fun d => v (inp k i d)) (f a)) →
        eval (fun i => v (obs k i)) q = 0 := by
  classical
  obtain ⟨L, hL, w, hsep⟩ := finite_projections (K := K) D m
  let proj (k : T) (l : L) (i : Fin m) : MvPolynomial V K :=
    project (C ∘ w l) (fun d => X (inp k i d))
  have hproj (k l i) (v : V → K) : eval v (proj k l i) = project (w l) (fun d => v (inp k i d)) := by
    simp [proj, project]
  let layout (r : T × L) := interpolation_relation r.2 (proj r.1)
    (fun a i => X (out r.1 i a)) (fun i => X (obs r.1 i)) hdim
  choose cert hcert hall using layout
  let P := ∏ r, cert r
  have hn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r _ => hcert r)
  obtain ⟨c, q, hq, he⟩ := specialize_relation hn
  let f (a : A) : MvPolynomial D K := generator (C ∘ c) (fun l => project (C ∘ w l) X) a
  have hef (u : D → K) (a) : eval u (f a) = generator c (fun l => project (w l) u) a := by
    simp [f, generator, project]
  refine ⟨f, q, hq, fun k v hv hy => ?_⟩
  obtain ⟨l, hl⟩ := hsep _ hv
  rw [he, show P = ∏ r, cert r from rfl, _root_.map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (k,l))
  have h := hall (k,l) v c (by simpa only [hproj] using hl)
    (fun a i => by simpa only [eval_X, hproj, hef] using hy i a)
  simpa only [eval_X] using h

end ET.LowerBound
