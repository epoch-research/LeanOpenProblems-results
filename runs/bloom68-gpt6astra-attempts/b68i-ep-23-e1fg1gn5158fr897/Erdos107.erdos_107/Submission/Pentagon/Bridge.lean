import Submission.Pointed
import Submission.Pentagon.Geometry
import Submission.Pentagon.BaekMainMain

/-! # The pointed eight-point contradiction

We use Baek's four-cap-or-five-gon theorem with the orientation relation reversed.
Thus its caps are the geometric cups forbidden by the pointed reduction. Its
cups are geometric caps. In a purported counterexample, the two sides of the
abstract five-gon must have lengths three and four. `cup3_cap4_pentagon` converts
precisely that case into actual convex-hull independence.
-/

open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower ErdosSzekeresUpper

namespace ErdosSzekeresPentagon
noncomputable section

local instance : LinearOrder ℝ² := planeOrder

/-- Reflection of the orientation colouring, without changing the point set.
For general-position ordered triples its cups are the original geometric caps. -/
def reflectedConfig : Baek.Config ℝ² where
  Cup3 a b c := ¬ 0 < turn a b c
  DecidableCup3 := fun _ _ _ => Classical.propDecidable _

private lemma consecutive_of_chain3' {α : Type*} {R T : α → α → α → Prop}
    (hRT : ∀ a b c, R a b c → T a b c) {l : List α}
    (h : List.Chain3' R l) : Paths.Consecutive T l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rcases l with _ | ⟨b, _ | ⟨c, t⟩⟩
    · trivial
    · exact Paths.consecutive_pair a b
    · exact Paths.consecutive_cons3.mpr
        ⟨hRT a b c (List.chain3'_cons.mp h).1, ih (List.chain3'_cons.mp h).2⟩

private lemma sorted_x {Q : Finset ℝ²} {l : List ℝ²} (hx : DistinctX Q)
    (hi : l.In Q) (hs : l.IsChain (· < ·)) :
    l.Pairwise (fun a b => a 0 < b 0) := by
  exact (List.isChain_iff_pairwise.mp hs).imp_of_mem
    (fun ha hb hab => x_lt_of_plane_lt hx (hi _ ha) (hi _ hb) hab)

/-- A cap for the reversed colouring is an actual cup on its vertex set. -/
lemma cup_of_reflected_cap {Q : Finset ℝ²} {l : List ℝ²} (hx : DistinctX Q)
    (hi : l.In Q) (h : reflectedConfig.Cap l) : Cup l.toFinset := by
  apply cup_of_consecutive (sorted_x hx hi h.1)
  apply consecutive_of_chain3' (R := reflectedConfig.Cap3) _ h.2
  intro a b c hh
  exact Classical.not_not.mp hh

/-- General position makes the weak opposite colouring strictly negative. -/
lemma cap_of_reflected_cup {Q : Finset ℝ²} {l : List ℝ²} (hx : DistinctX Q)
    (hg : NonTrilinear (Q : Set ℝ²)) (hi : l.In Q)
    (h : reflectedConfig.Cup l) : Cap l.toFinset := by
  apply cap_of_consecutive (sorted_x hx hi h.1)
    (orderedGP_mono (orderedGP_of_nonTrilinear hg)
      (fun _ hp => hi _ (List.mem_toFinset.mp hp)))
  exact consecutive_of_chain3' (fun _ _ _ hh => hh) h.2

private lemma reflected_gon_impossible {Q : Finset ℝ²} (hx : DistinctX Q)
    (hg : NonTrilinear (Q : Set ℝ²)) (hno : ¬ HasConvexNGon 5 Q)
    (hcups : ∀ C ⊆ Q, Cup C → C.card ≤ 3)
    (hgon : reflectedConfig.HasNGon 5 Q) : False := by
  classical
  obtain ⟨l₁, l₂, ⟨⟨h₁ge, h₁, h₂ge, h₂, hhead, hlast⟩, hlen⟩, hi₁, hi₂⟩ := hgon
  have hsub₁ : l₁.toFinset ⊆ Q := fun _ hp => hi₁ _ (List.mem_toFinset.mp hp)
  have hsub₂ : l₂.toFinset ⊆ Q := fun _ hp => hi₂ _ (List.mem_toFinset.mp hp)
  have hcard₁ : l₁.toFinset.card = l₁.length :=
    List.toFinset_card_of_nodup (List.isChain_iff_pairwise.mp h₁.1).nodup
  have hcard₂ : l₂.toFinset.card = l₂.length :=
    List.toFinset_card_of_nodup (List.isChain_iff_pairwise.mp h₂.1).nodup
  have hcup := cup_of_reflected_cap hx hi₁ h₁
  have hcap := cap_of_reflected_cup hx hg hi₂ h₂
  have hsmall₁ := hcups l₁.toFinset hsub₁ hcup
  have hsmall₂ := ErdosSzekeresPointed.card_lt_of_noConvexNGon hno hsub₂
    (convexIndep_of_cap (distinctX_mono hx hsub₂) hcap)
  have hlen₁ : l₁.length = 3 := by omega
  have hlen₂ : l₂.length = 4 := by omega
  obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.mp hlen₁
  obtain ⟨a', c, d, e', rfl⟩ := List.length_eq_four.mp hlen₂
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst a'
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
  subst e'
  have hs₁ := sorted_x hx hi₁ h₁.1
  have hs₂ := sorted_x hx hi₂ h₂.1
  have hab : a 0 < b 0 := (List.pairwise_cons.mp hs₁).1 b (by simp)
  have hbe : b 0 < e 0 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hs₁).2).1 e (by simp)
  have hac : a 0 < c 0 := (List.pairwise_cons.mp hs₂).1 c (by simp)
  have hcd : c 0 < d 0 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hs₂).2).1 d (by simp)
  have hde : d 0 < e 0 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs₂).2).2).1 e
      (by simp)
  obtain ⟨hfive, hconv⟩ := cup3_cap4_pentagon hab hbe hac hcd hde
    (hcup a (by simp) b (by simp) e (by simp) hab hbe)
    (hcap a (by simp) c (by simp) d (by simp) hac hcd)
    (hcap a (by simp) c (by simp) e (by simp) hac (hcd.trans hde))
    (hcap a (by simp) d (by simp) e (by simp) (hac.trans hcd) hde)
    (hcap c (by simp) d (by simp) e (by simp) hcd hde)
  apply hno
  refine ⟨{a, b, e, d, c}, hfive, ?_, hconv⟩
  intro p hp
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact hi₁ p (by simp)
  · exact hi₁ p (by simp)
  · exact hi₁ p (by simp)
  · exact hi₂ p (by simp)
  · exact hi₂ p (by simp)

/-- There is no eight-point pointed pentagon counterconfiguration. -/
theorem pointed_eight_contradiction (Q : Finset ℝ²) (hcard : 8 ≤ Q.card)
    (hg : NonTrilinear (Q : Set ℝ²)) (hx : DistinctX Q)
    (hno : ¬ HasConvexNGon 5 Q) (hcups : ∀ C ⊆ Q, Cup C → C.card ≤ 3) : False := by
  obtain hcap | hgon := Baek.ErdosTuzaValtr.main 2 reflectedConfig Q (by simpa [Nat.choose] using hcard)
  · obtain ⟨l, ⟨hc, hlen⟩, hi⟩ := hcap
    have hh := hcups l.toFinset
      (fun _ hp => hi _ (List.mem_toFinset.mp hp)) (cup_of_reflected_cap hx hi hc)
    have hlcard := List.toFinset_card_of_nodup (List.isChain_iff_pairwise.mp hc.1).nodup
    omega
  · exact reflected_gon_impossible hx hg hno hcups hgon

end
end ErdosSzekeresPentagon
