import Submission.Base

/-! Composing requirements on the three independently slowed parameters. -/

namespace Erdos66.Roll
open Filter Finset
open scoped Topology

abbrev Test := ℕ → ℕ → ℝ → Prop
/-- Width first, then the label scale, then the log of the physical scale. -/
def Test.admissible (P : Test) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ l : ℝ in atTop, P d j l

lemma Test.admissible_and {P Q : Test} (hp : P.admissible) (hq : Q.admissible) :
    Test.admissible (fun d j l => P d j l ∧ Q d j l) := by
  filter_upwards [hp,hq] with d hd hd'
  filter_upwards [hd,hd'] with j hj hj'
  exact hj.and hj'

lemma Test.admissible_all {ι : Type*} [Finite ι] {P : ι → Test} (h : ∀ i, (P i).admissible) :
    Test.admissible (fun d j l => ∀ i, P i d j l) := by
  have h' : ∀ᶠ d : ℕ in atTop, ∀ i, ∀ᶠ j : ℕ in atTop, ∀ᶠ l : ℝ in atTop, P i d j l :=
    eventually_all.mpr h
  filter_upwards [h'] with d hd
  filter_upwards [eventually_all.mpr hd] with j hj
  exact eventually_all.mpr hj

/-- Joint satisfaction in physical windows. `d` is the full (untruncated) width. -/
def Model.meets (M : Model) (d j : ℕ → ℕ) (P : Test) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ d' ∈ Icc (d t - 1) (d t + 1), ∀ j' ∈ Icc (j t - 1) (j t + 1),
    ∀ x : ℝ, Real.log (M.U (t - 6*d t - 10)) ≤ x → P d' j' x

lemma Model.meets_mono {M : Model} {d j : ℕ → ℕ} {P Q : Test} (h : M.meets d j P)
    (hPQ : ∀ w s x, P w s x → Q w s x) : M.meets d j Q := by
  filter_upwards [h] with t ht
  intro w hw s hs x hx
  exact hPQ _ _ _ (ht w hw s hs x hx)

lemma Model.meets_self {M : Model} {d j : ℕ → ℕ} {P : Test} (h : M.meets d j P)
    (u : ℕ → ℝ) (hu : ∀ᶠ t in atTop, Real.log (M.U (t-6*d t-10)) ≤ u t) :
    ∀ᶠ t in atTop, P (d t) (j t) (u t) := by
  filter_upwards [h,hu] with t ht hut
  exact ht (d t) (mem_Icc.mpr (by omega)) (j t) (mem_Icc.mpr (by omega)) (u t) hut

/-- A demand that can be guaranteed merely by requesting enough scale separation. -/
def Enforceable {W : Type*} (sat : W → Test → Prop) (Q : W → Prop) : Prop :=
  ∃ P : Test, P.admissible ∧ ∀ w, sat w P → Q w

namespace Enforceable
variable {W : Type*} {sat : W → Test → Prop}
variable (mono : ∀ w P Q, (∀ d j l, P d j l → Q d j l) → sat w P → sat w Q)
include mono in
lemma and {A B : W → Prop} (ha : Enforceable sat A) (hb : Enforceable sat B) :
    Enforceable sat (fun w => A w ∧ B w) := by
  rcases ha with ⟨P,hp,hP⟩; rcases hb with ⟨Q,hq,hQ⟩
  refine ⟨_, Test.admissible_and hp hq, ?_⟩
  intro w hw
  exact ⟨hP w (mono w _ _ (fun _ _ _ h => h.1) hw), hQ w (mono w _ _ (fun _ _ _ h => h.2) hw)⟩

lemma map {A B : W → Prop} (h : Enforceable sat A) (f : ∀ w, A w → B w) : Enforceable sat B := by
  rcases h with ⟨P,hp,hP⟩
  exact ⟨P,hp,fun w hw => f w (hP w hw)⟩

lemma realize (supply : ∀ P : Test, P.admissible → ∃ w, sat w P) {A : W → Prop}
    (h : Enforceable sat A) : ∃ w, A w := by
  obtain ⟨P,hP,hA⟩ := h
  obtain ⟨w,hw⟩ := supply P hP
  exact ⟨w,hA w hw⟩
end Enforceable

end Erdos66.Roll
