import Submission.Proof.GuideDetectorStrands

/-! # Double counting sliding subrows with an external puncture mask -/

namespace Erdos138.GuideDetector

open Finset

/-- For a dense external mask, sliding the mesoscopic block still gives an eighth
of the *actual* outside mass, not just an eighth of its promised lower bound. -/
theorem sliding_relative {l t M d k : ℕ} (hM : 0<M) (ht : 0<t) (hl : l=16*M*t)
    (hspan : 4*M*(d*l)≤k) (O G : ℕ → Prop) [DecidablePred O] [DecidablePred G]
    (hdense : k≤M*((range k).filter O).card)
    (hblock : ∀ u : ℕ, (univ.filter (fun j : Fin l ↦ O (u+j.val*d))).card ≤
      4*(univ.filter (fun j : Fin l ↦ G (u+j.val*d))).card + 4*t) :
    ((range k).filter O).card ≤ 8*((range k).filter G).card := by
  classical
  let m := k-d*l
  have hfit : d*l≤k := (Nat.le_mul_of_pos_left (d*l) (by positivity : 0<4*M)).trans hspan
  have inj (P : ℕ → Prop) [DecidablePred P] (j : Fin l) :
      ((range m).filter (fun u ↦ P (u+j.val*d))).card ≤ ((range k).filter P).card := by
    apply card_le_card_of_injOn (fun u : ℕ ↦ u+j.val*d)
    · intro u hu
      obtain ⟨hu,hc⟩ := mem_filter.mp hu
      have hu' := mem_range.mp hu
      have hh := Nat.mul_le_mul_right d j.isLt.le
      rw [Nat.mul_comm l d] at hh
      exact mem_filter.mpr ⟨mem_range.mpr (by change u+j.val*d<k; dsimp [m] at hu'; omega),hc⟩
    · intro a _ b _ he; exact Nat.add_right_cancel he
  have hin (j : Fin l) : ((range k).filter O).card ≤ ((range m).filter (fun u ↦ O (u+j.val*d))).card + d*l := by
    have hf := inj (fun a ↦ ¬O a) j
    have h1 := card_filter_add_card_filter_not (s:=range m) (p:=fun u ↦ O (u+j.val*d))
    have h2 := card_filter_add_card_filter_not (s:=range k) (p:=O)
    simp only [card_range] at h1 h2
    have hm : m+d*l=k := Nat.sub_add_cancel hfit
    omega
  have swap (P : ℕ → Prop) [DecidablePred P] :
      (∑ u ∈ range m, (univ.filter (fun j : Fin l ↦ P (u+j.val*d))).card) =
      ∑ j : Fin l, ((range m).filter (fun u ↦ P (u+j.val*d))).card := by
    simp only [card_filter]; rw [sum_comm]
  have hcnt : l*((range k).filter O).card ≤ 4*(l*((range k).filter G).card) + m*(4*t) + l*(d*l) := calc
    _ = ∑ _j : Fin l, ((range k).filter O).card := by simp
    _ ≤ ∑ j : Fin l, (((range m).filter (fun u ↦ O (u+j.val*d))).card + d*l) := sum_le_sum fun j _ ↦ hin j
    _ = (∑ u ∈ range m, (univ.filter (fun j : Fin l ↦ O (u+j.val*d))).card) + l*(d*l) := by
      rw [sum_add_distrib,←swap]; simp
    _ ≤ (∑ u ∈ range m, (4*(univ.filter (fun j : Fin l ↦ G (u+j.val*d))).card + 4*t)) + l*(d*l) := by
      exact Nat.add_le_add_right (sum_le_sum fun u _ ↦ hblock u) _
    _ = 4*(∑ j : Fin l, ((range m).filter (fun u ↦ G (u+j.val*d))).card) + m*(4*t) + l*(d*l) := by
      rw [sum_add_distrib,←mul_sum,swap]; simp
    _ ≤ 4*(∑ _j : Fin l, ((range k).filter G).card) + m*(4*t) + l*(d*l) := by
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_le_sum fun j _ ↦ inj G j)) _) _
    _ = _ := by simp
  have hspanO : 4*(d*l) ≤ ((range k).filter O).card := by
    apply Nat.le_of_mul_le_mul_left _ hM
    calc M*(4*(d*l)) = 4*M*(d*l) := by ring
         _ ≤ _ := hspan.trans hdense
  have hmO : m ≤ M*((range k).filter O).card := (Nat.sub_le ..).trans hdense
  have hcost : 4*(m*(4*t)) ≤ l*((range k).filter O).card := calc
    _ ≤ 4*((M*((range k).filter O).card)*(4*t)) := by gcongr
    _ = _ := by rw [hl]; ring
  have hz : l*((range k).filter O).card ≤ l*(8*((range k).filter G).card) := by
    nlinarith only [hcnt,hcost,Nat.mul_le_mul_left l hspanO]
  exact Nat.le_of_mul_le_mul_left hz (by rw [hl]; positivity)

end Erdos138.GuideDetector
