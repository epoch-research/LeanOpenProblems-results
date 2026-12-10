import Submission.HNLocal.StencilInverse
import Submission.HNLocal.StencilMask
import Submission.HNLocal.StencilFormula
import Submission.HNLocal.Trace

namespace HNLocal.Stencil
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology

noncomputable def angle (i : Site) : ℝ := (point i).arg
noncomputable def moved (p w : ℂ) (t : ℝ) (j : Site) : ℂ := p + phase t * (point j + w)

private abbrev Inc := {ij : Site × Site // Rim ij.1 ∧ Edge ij.1 ij.2}

/-- Pose transfer with an arbitrary conull side condition on the nominal rotation.
For each mixed incidence the color is sampled at the *moved* endpoint, but it
avoids the list at the *nominal* rim phase. -/
theorem placement {C : Ink → Set ℂ} (hC : Core C) (p : ℂ)
    {Q : ℝ → Prop} (hQ : ∀ᵐ t : ℝ, Q t) :
    ∃ w : ℂ, ∃ t : ℝ, Q t ∧ (∀ j, ∃ c, moved p w t j ∈ C c) ∧
    ∀ i j, Rim i → Edge i j → ∀ c, moved p w t j ∈ C c → c ∉ lists C p (t+angle i) := by
  classical
  have inv (e : Inc) := local_summand ((rim_iff _).1 e.2.1) (radius e.1.2)
    (show ‖point e.1.2-point e.1.1‖ = 1 by rw [← dist_eq_norm,dist_comm]; exact (edge_iff ..).1 e.2.2)
  choose d hd hs using inv
  let A (k : Inc × Ink) := {t | k.2 ∈ lists C p (t + angle k.1.1.1)}
  have hA (k : Inc × Ink) : MeasurableSet (A k) :=
    (measurableSet_mem_lists hC.meas p k.2).preimage (by fun_prop : Measurable (fun t : ℝ => t + angle k.1.1.1))
  let siteOK (x : ℂ) := (∃ c, x ∈ C c) ∧ ∀ a b : ℝ, p + phase a + phase b = x →
      ∀ c, x ∈ C c → c ∉ lists C p a ∧ c ∉ lists C p b
  have hsite : ∀ᵐ x : ℂ, siteOK x := hC.cover.and (sum_avoid hC.meas p)
  have hOK : ∀ᵐ w : ℂ, ∀ᵐ t : ℝ, Q t ∧ ∀ j, siteOK (moved p w t j) := by
    filter_upwards [ae_all_iff.2 fun j : Site => ae_moved_site hsite p (point j)] with w hw
    exact hQ.and (ae_all_iff.2 hw)
  obtain ⟨w,t,hrep,⟨ht,hw⟩,hmask⟩ := select_pose hA (fun k => hd k.1) hOK (eventually_all.2 hs)
  refine ⟨w,t,ht,fun j => (hw j).1,?_⟩
  intro i j hi hij c hc hmem
  let e : Inc := ⟨(i,j),hi,hij⟩
  obtain ⟨s,he⟩ := hrep e
  have hn := (hmask (e,c)).2 hmem
  have hsum : p + phase (t+d e w+angle i) + phase (t+s) = moved p w t j := by
    change phase (angle i + d e w) + phase s = point j + w at he
    rw [show t+d e w+angle i = t+(angle i+d e w) by ring, phase_add, phase_add t s, add_assoc, ← mul_add, he]; rfl
  exact ((hw j).2 _ _ hsum c hc).1 hn

/-- Omission of every singleton prevents any list from being a singleton. If
all labels are active, list membership itself is strong exposure. -/
theorem pairs_of_all_active {C : Ink → Set ℂ} {p : ℂ} (hall : ∀ i, Active C p i)
    (hsize : ∀ᵐ t : ℝ, (lists C p t).Nonempty ∧ (lists C p t).card ≤ 2)
    (hex : ∀ᵐ t : ℝ, ∀ i, Expose (lists C p) (Active C p) t i →
      ¬Expose (lists C p) (Active C p) (t+step) i)
    (hom : ∀ i, Active C p i → CanOmit (lists C p) {i}) :
    ∀ᵐ t : ℝ, (lists C p t).card = 2 ∧ Disjoint (lists C p t) (lists C p (t+step)) := by
  filter_upwards [hsize,hex,ae_all_iff.2 fun i => hom i (hall i)] with t ⟨hne,hle⟩ ht ho
  obtain ⟨i,hi⟩ := hne
  obtain ⟨w,hw,how⟩ := ho i
  have hmem : w 0 ∈ lists C p t := by simpa using hw.1 0
  have hneq : w 0 ≠ i := by simpa using how 0
  have hlt := Finset.one_lt_card.2 ⟨w 0,hmem,i,hi,hneq⟩
  refine ⟨by omega,Finset.disjoint_left.2 ?_⟩
  intro j h₁ h₂; exact ht j ⟨h₁,fun k _ _ => hall k⟩ ⟨h₂,fun k _ _ => hall k⟩

private theorem rim_conditions {C : Ink → Set ℂ} {p : ℂ}
    (h : ∀ᵐ t : ℝ, (lists C p t).card = 2 ∧ Disjoint (lists C p t) (lists C p (t+step))) :
    ∀ᵐ t : ℝ, (∀ i, Rim i → (lists C p (t+angle i)).card = 2) ∧
      ∀ i j, Rim i → Rim j → Edge i j → Disjoint (lists C p (t+angle i)) (lists C p (t+angle j)) := by
  filter_upwards [ae_all_iff.2 fun i => (measurePreserving_add_right volume (angle i)).quasiMeasurePreserving.ae h] with t ht
  refine ⟨fun i _ => (ht i).1,?_⟩
  have H (i j : Site) (hi : Rim i) (hj : Rim j) (hturn : phase step * point i = point j) :
      Disjoint (lists C p (t+angle i)) (lists C p (t+angle j)) := by
    have e : phase (t+angle i+step) = phase (t+angle j) := by
      simp only [phase_add,angle,phase_arg_unit _ ((rim_iff _).1 hi),phase_arg_unit _ ((rim_iff _).1 hj)]
      rw [← hturn]; ring
    have eqL : lists C p (t+angle i+step) = lists C p (t+angle j) := by simp only [lists,e]
    rw [← eqL]; exact (ht i).2
  intro i j hi hj hij
  rcases rim_edge_turn hi hj hij with he | he
  · exact H i j hi hj he
  · exact (H j i hj hi he).symm

private theorem moved_dist (p w : ℂ) (t : ℝ) (i j : Site) :
    dist (moved p w t i) (moved p w t j) = dist (point i) (point j) := by
  simp only [moved,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,add_sub_add_right_eq_sub,norm_mul,norm_phase,one_mul]

/-- The downstream contradiction is purely finite. This lemma records its exact
separation from the joint placement argument. -/
theorem assignment_of_pairs {C : Ink → Set ℂ} (hC : Core C) (p : ℂ)
    (h : ∀ᵐ t : ℝ, (lists C p t).card = 2 ∧ Disjoint (lists C p t) (lists C p (t+step))) :
    ∃ D : Site → Finset Ink, Assignment D := by
  classical
  obtain ⟨w,t,⟨htwo,hrim⟩,hcov,hmix⟩ := placement hC p (rim_conditions h)
  choose c hc using hcov
  let D (i : Site) := if Rim i then lists C p (t+angle i) else {c i}
  refine ⟨D,⟨?_,?_,?_⟩⟩
  · intro i; dsimp only [D]; split
    next h => exact Finset.card_pos.1 (by rw [htwo i h]; decide)
    next => exact Finset.singleton_nonempty _
  · intro i hi; simp [D,hi,htwo i hi]
  · intro i j he
    by_cases hi : Rim i <;> by_cases hj : Rim j
    · simpa [D,hi,hj] using hrim i j hi hj he
    · simpa [D,hi,hj] using hmix i j hi he (c j) (hc j)
    · simpa [D,hi,hj] using hmix j i hj (edge_symm he) (c i) (hc i)
    · suffices hne : c i ≠ c j by simpa [D,hi,hj]
      intro eqc
      apply hC.indep (c i) _ (hc i) _ (eqc ▸ hc j)
      rw [moved_dist]; exact (edge_iff ..).1 he

end HNLocal.Stencil
