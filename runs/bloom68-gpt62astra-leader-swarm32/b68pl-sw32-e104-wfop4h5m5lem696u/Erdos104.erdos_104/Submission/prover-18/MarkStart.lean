import Submission.MarkRows
import Submission.SevenSeeds
import Submission.MarkGeneric

/-!
# A generic mark with both finite seed rosters

An input row is a finite type of genuine marks and two projections to the
moving sites. We first thin to represented marks with seven ordinary witness
circles at each participating site. Then we choose a single mark ultrafilter
on this array. Its unary pushforwards refer to the same sites as the retained
marks, and every joint event has positive quadratic density on actual rows.
-/
noncomputable section
open Filter Finset Function Set
namespace Erdos104.MarkRows

/-- Quantitative return from a density-generic filter. This also applies to
intersections with true incidences not used when selecting the filter. -/
theorem returns_of_density (E : ℕ→Type*) [∀n,Fintype (E n)] {w : ℕ→ℕ} {D : ℕ}
    (hd : ∀ᶠ n in atTop, w n^2 ≤ D*Fintype.card (E n)) {V : Ultrafilter (Sigma E)}
    (hV : (V : Filter _)≤MarkGeneric.densityFilter E) : Returns w V := by
  classical
  intro P hp
  let S : Set (Sigma E) := {m | P m}
  have hs : S∈(V:Filter _) := hp
  have hS : ∃M:ℕ, ∃ᶠ n in atTop, Fintype.card (E n) < M*MarkGeneric.sectionCount E S n := by
    by_contra! h
    have hc : Sᶜ∈(V:Filter _) := by
      apply hV
      change ∀m:ℕ, ∀ᶠ n in atTop, m*MarkGeneric.sectionCount E Sᶜᶜ n ≤ Fintype.card (E n)
      simpa only [compl_compl] using h
    exact (Filter.Eventually.and hs hc).exists.elim fun _ hh => hh.2 hh.1
  obtain ⟨M,hM⟩ := hS
  refine ⟨D*M, hM.mp ?_⟩
  filter_upwards [hd] with n hn hm
  exact hn.trans ((Nat.mul_le_mul_left D hm.le).trans_eq (mul_assoc ..).symm)

/-- Final startup: two actual opposite seed rosters and a common marked limit,
returned together. The two projections `S.πB`, `S.πC` land in the *used*
site rosters, for which `S.witnessB` and `S.witnessC` provide genuine
seven (or any fixed number of) original distinct marks per site. -/
theorem startup {E B C : ℕ→Type*} [∀n,Fintype (E n)] [∀n,Fintype (B n)] [∀n,Fintype (C n)]
    (b : ∀n,E n→B n) (c : ∀n,E n→C n) {w : ℕ→ℕ} (hw : Tendsto w atTop atTop)
    (μ D r : ℕ) (hμ : 0<μ) (hD : 0<D) (hb : ∀n, Fintype.card (B n) ≤ w n)
    (hc : ∀n, Fintype.card (C n) ≤ w n) (hp : ∀n,Capped univ (b n) (c n) μ)
    (hd : ∀n,w n^2 ≤ D * Fintype.card (E n)) (hl : ∀n,(r+1)*(8*μ*D)≤w n) :
    ∃ S : Selected b c r, (∀n, w n^2 ≤ SevenSeeds.densityLoss μ D r * (S.H n).card) ∧
      ∃ T : S.Limit w, (T.V : Filter _) ≤ MarkGeneric.densityFilter fun n => ↥(S.H n) := by
  classical
  choose bs cs H hdH hH using (fun n => SevenSeeds.select_dense (b n) (c n) μ D (w n) r
    (hb n) (hc n) (hp n) hμ hD (hd n) (hl n))
  let S := Selected.ofMarked H bs cs (fun n {_} he => (hH n _ he).1) (fun n {_} he => (hH n _ he).2)
  have hSH (n) : S.H n = H n := rfl
  refine ⟨S,fun n => hSH n ▸ hdH n,?_⟩
  have hden : ∀ᶠ n in atTop, w n*w n ≤ SevenSeeds.densityLoss μ D r * Fintype.card ↥(S.H n) :=
    .of_forall fun n => by simpa only [Fintype.card_coe,pow_two,hSH] using hdH n
  obtain ⟨V,hV⟩ := MarkGeneric.choose_marks_scale (fun n => ↥(S.H n)) hw hden
  have hR : Returns w V := returns_of_density (fun n => ↥(S.H n)) (by simpa only [sq] using hden) hV
  exact ⟨⟨V,hR⟩,hV⟩

end Erdos104.MarkRows
