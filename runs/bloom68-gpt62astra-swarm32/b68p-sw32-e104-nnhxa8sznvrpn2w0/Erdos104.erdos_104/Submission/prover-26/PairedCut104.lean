import Submission.PacketCurve104

/-! Joint event descent for actual co-dense marked occurrences; all three roles
use the SAME ultrafilter. The mark type is not required to be injectively encoded. -/
namespace Erdos104.PairedCut
open Filter Set MvPolynomial PacketGerm DenseSampling PacketCurve
open scoped ComplexConjugate
noncomputable section

variable {I M : Type*} {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M}
  {hN : ∀ᶠ i in U, 0 < N i} {V : Ultrafilter (I × M)}

/-- Split complex coordinates of a sampled real point. -/
def split (V : Ultrafilter (I × M)) (z : I × M → ℂ) : Fin 2 → K V ℂ :=
  ![(z : K V ℂ), ((fun j => conj (z j)) : K V ℂ)]

/-- Nondominance gives a bounded ordinary real support on a *named event* in the
original sampler, before decreasing to any one of its stage-count lower bounds. -/
theorem one_cut (hV : ↑V ≤ coDense U N w hN) (z : I × M → ℂ) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    ¬ AlgebraicIndependent (K U ℂ) (split V z) →
      ∃ (D : ℕ) (S : Set (I × M)), S ∈ V ∧
        ∀ᶠ i in U, ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
          ∀ m, (i,m) ∈ S → eval ![(z (i,m)).re,(z (i,m)).im] P = 0 := by
  intro h
  let := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
  let x (j : I × M) (t : Fin 2) : ℂ := (![↑(z j).re, ↑(z j).im] : Fin 2 → ℂ) t
  let v (t : Fin 2) : K V ℂ := ((fun j => x j t) : K V ℂ)
  have hg : ¬ AlgebraicIndependent (K U ℂ) v := by
    intro hi; apply h
    have hv : ![v 0, v 1] = v := by funext t; fin_cases t <;> rfl
    let s : K U ℂ := (Complex.I : ℂ)
    have hs : s ≠ 0 := fun hz => Complex.I_ne_zero (Germ.const_inj.mp hz)
    have hind := split_independent (hv ▸ hi) hs
    convert! hind using 1
    funext t
    fin_cases t
    · apply Germ.coe_eq.mpr; filter_upwards [] with j
      change z j = (z j).re + Complex.I * ↑(z j).im
      simpa [mul_comm] using (Complex.re_add_im (z j)).symm
    · apply Germ.coe_eq.mpr; filter_upwards [] with j
      change conj (z j) = (z j).re - Complex.I * ↑(z j).im
      apply Complex.ext <;> simp
  rw [algebraicIndependent_iff] at hg
  push Not at hg
  obtain ⟨p, hp, hne⟩ := hg
  let S : Set (I × M) := {j | eval (x j) (polyRep p j.1) = 0}
  have hS : S ∈ V := (aeval_eq_zero_iff Prod.fst (tendsto_fst hV) p x).mp hp
  refine ⟨p.totalDegree, S, hS, ?_⟩
  filter_upwards [eventually_polyRep_ne_zero hne] with i hpi
  obtain ⟨P,hP,hD,hzero⟩ := real_equation hpi
  refine ⟨P,hP,hD.trans (totalDegree_polyRep_le p i),?_⟩
  intro m hm
  apply hzero
  have eq : (fun t => (( ![(z (i,m)).re,(z (i,m)).im] t : ℝ) : ℂ)) = x (i,m) := by
    funext t; fin_cases t <;> rfl
  exact eq ▸ hm

open scoped Classical in
private lemma mem_fiber {s : Set (I × M)} {i : I} {e : M} (he : e ∈ fiber w s i) :
    e ∈ w i ∧ (i,e) ∈ s := Finset.mem_filter.mp he

private lemma fiber_sub (s : Set (I × M)) (i : I) : fiber w s i ⊆ w i := fun _ he => (mem_fiber he).1

/-- First intersect any finite family of cuts in the joint sampler (also an optional
extra event); only THEN charge its stage fibers. This would not follow by intersecting
positive-fraction subsets chosen separately for the roles. -/
theorem joint_cut {J : Type*} [Fintype J] (hV : ↑V ≤ coDense U N w hN) (z : J → I × M → ℂ)
    (H : Set (I × M)) (hm : H ∈ V) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    (∀ j, ¬ AlgebraicIndependent (K U ℂ) (split V (z j))) →
      ∃ D k : ℕ, ∀ᶠ i in U, ∃ S ⊆ w i, N i ≤ k * S.card ∧ (∀e∈S, (i,e) ∈ H) ∧
        ∃ F : J → MvPolynomial (Fin 2) ℝ, (∀ j, F j ≠ 0 ∧ (F j).totalDegree ≤ D) ∧
          ∀ j e, e∈S → eval ![(z j (i,e)).re,(z j (i,e)).im] (F j) = 0 := by
  let := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
  intro dep
  choose D B hB hb using fun j => one_cut hV (z j) (dep j)
  let A : Set (I × M) := {p | p ∈ H ∧ ∀ j, p ∈ B j}
  have hBj : ∀ᶠ p in V, ∀ j, p∈B j := Filter.eventually_all.mpr hB
  have hA : A ∈ V := Filter.Eventually.and hm hBj
  obtain ⟨k,hk⟩ := dense_of_mem hV hA
  refine ⟨Finset.univ.sup D,k,?_⟩
  filter_upwards [hk,Filter.eventually_all.mpr hb] with i hi hiF
  let S := fiber w A i
  choose F hF hD hEv using hiF
  refine ⟨S,fiber_sub A i,hi,fun e he => (show (i,e)∈A from (mem_fiber he).2).1,F,
    fun j => ⟨hF j,(hD j).trans (Finset.le_sup (f:=D) (Finset.mem_univ j))⟩,?_⟩
  intro j e he
  exact hEv j e ((show (i,e)∈A from (mem_fiber he).2).2 j)

/-- The common split-line constants can vary with the stage, but one pair of
coefficients is shared by *every* named role at that stage. -/
theorem line_cut {J : Type*} [Finite J] (hV : ↑V ≤ coDense U N w hN) (z : J → I × M → ℂ)
    (H : Set (I × M)) (hm : H ∈ V) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    (∃ u v : K U ℂ, ∀ j, split V (z j) 1 = algebraMap _ _ u * split V (z j) 0 + algebraMap _ _ v) →
      ∃ k : ℕ, ∀ᶠ i in U, ∃ S ⊆ w i, N i ≤ k * S.card ∧ (∀e∈S,(i,e)∈H) ∧
        ∃ u v : ℂ, ∀ j e, e ∈ S → conj (z j (i,e)) = u * z j (i,e) + v := by
  let := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
  rintro ⟨u,v,huv⟩
  obtain ⟨f,rfl⟩ : ∃f : I → ℂ, (f : K U ℂ) = u := Germ.inductionOn u (fun f => ⟨f,rfl⟩)
  obtain ⟨g,rfl⟩ : ∃g : I → ℂ, (g : K U ℂ) = v := Germ.inductionOn v (fun g => ⟨g,rfl⟩)
  have W (j) : ∀ᶠ p : I × M in V, conj (z j p) = f p.1 * z j p + g p.1 := Germ.coe_eq.mp (huv j)
  let A : Set (I × M) := {p | p ∈ H ∧ ∀ j, conj (z j p) = f p.1 * z j p + g p.1}
  have hA : A ∈ V := Filter.Eventually.and hm (Filter.eventually_all.mpr W)
  obtain ⟨k,hk⟩ := dense_of_mem hV hA
  refine ⟨k,hk.mono fun i hi => ⟨fiber w A i,fiber_sub A i,hi,fun e he => ?_,f i,g i,?_⟩⟩
  · exact (show (i,e) ∈ A from (mem_fiber he).2).1
  · intro j e he; exact (show (i,e) ∈ A from (mem_fiber he).2).2 j

end
end Erdos104.PairedCut
