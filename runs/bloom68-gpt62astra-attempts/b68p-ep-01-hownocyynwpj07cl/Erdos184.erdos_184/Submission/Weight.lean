import Submission.Interfaces
import Submission.WeightGraph
import Submission.WeightLight

/-! Assembly of the weighted induction, conditional only on the rotation
witness and the dense-neighborhood deletion step. -/
namespace EG184.Weight
open Finset

/-- An integral piece count, charged against a real-valued budget. -/
private def Budgeted (M : ℕ) (E : Edges) (V : Finset ℕ) : Prop :=
  ∃ a : ℕ, Sol E a ∧ (a : ℝ) ≤ (M : ℝ) * V.card + potential E V

/-- A vertex deletion spends the fixed credits of the exhausted vertices.
The accumulated degree budget cannot increase in the residual graph. -/
private lemma spend_vertices {M : ℕ} {E D : Edges} {V I : Finset ℕ}
    (hIV : I ⊆ V) (hD : D ⊆ E) (hs : Sol D (M * I.card))
    (hr : Budgeted M (E \ D) (V \ I)) : Budgeted M E V := by
  obtain ⟨a,ha,hpaid⟩ := hr
  refine ⟨M * I.card + a,reassemble hD hs ha,?_⟩
  have hc : ((V \ I).card : ℝ) + I.card = V.card := by exact_mod_cast card_sdiff_add_card_eq_card hIV
  have hp : potential (E \ D) (V \ I) ≤ potential E V :=
    potential_mono (deg_mono sdiff_subset) sdiff_subset
  rw [Nat.cast_add,Nat.cast_mul,← hc,mul_add]
  linarith only [hpaid,hp]

/-- A heavy cycle costs one piece and releases at least one unit of degree budget. -/
private lemma spend_cycle {M : ℕ} {E : Edges} {V : Finset ℕ} {l : List ℕ}
    (hd : l.Nodup) (hl : 3 ≤ l.length) (hE : cycleEdges l ⊆ E) (hV : l.toFinset ⊆ V)
    (hh : 1 ≤ charge E l.toFinset) (hr : Budgeted M (E \ cycleEdges l) V) : Budgeted M E V := by
  obtain ⟨a,ha,hpaid⟩ := hr
  refine ⟨1 + a,reassemble hE (Sol.cycle l hd hl) ha,?_⟩
  have hp := potential_drop hV (deg_mono sdiff_subset) (fun _ hv => cycle_deg_lt hE hv)
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hpaid,hh,hp]

end EG184.Weight

namespace EG184
open Finset Weight

/-- The rotation witness and `DenseStep` imply a uniform linear bound on
cycle-and-edge decompositions of finite loopless graphs. -/
theorem weighted_bound {K C : ℕ}
    (rotation_witness : ∀ (E : Edges) (V : Finset ℕ), On E V → V.Nonempty →
      (∀ v ∈ V, 2 ≤ deg E v) → ∃ (l : List ℕ) (R U : Finset ℕ), l.Nodup ∧ 3 ≤ l.length ∧
      cycleEdges l ⊆ E ∧ l.toFinset ⊆ V ∧ R.Nonempty ∧ R ⊆ U ∧ U ⊆ l.toFinset ∧
      U.card ≤ 3*R.card ∧ (∀ v ∈ R, nb E v ⊆ U))
    (step : DenseStep K C) :
    ∃ c : ℕ, ∀ (E : Edges) (V : Finset ℕ), On E V → Sol E (c * V.card) := by
  classical
  let M := (K+4)^80 + C
  have hM : (K+4)^80 ≤ M := Nat.le_add_right ..
  have hC : C ≤ M := Nat.le_add_left ..
  have htwo : 2 ≤ M := (show 2 ≤ K+4 by omega).trans ((Nat.le_self_pow (by decide) _).trans hM)
  have aux (n : ℕ) : ∀ (E : Edges) (V : Finset ℕ), On E V → V.card + E.card = n →
      Budgeted M E V := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro E V hOn hsize
      by_cases hV : V.Nonempty
      case neg =>
        have hE : E = ∅ := by
          apply eq_empty_of_forall_notMem
          rintro ⟨x,y⟩ he
          exact hV ⟨x,(hOn x y he).1⟩
        rw [hE,not_nonempty_iff_eq_empty.mp hV]
        exact ⟨0,Sol.empty,by simp [potential]⟩
      -- Both the single-star and dense cases exhaust a nonempty set `I`.
      have exhaust (I : Finset ℕ) (D : Edges) (hI : I.Nonempty) (hIV : I ⊆ V) (hD : D ⊆ E)
          (hexh : ∀ x ∈ I, ∀ y, s(x,y) ∈ E → s(x,y) ∈ D) (hs : Sol D (M * I.card)) :
          Budgeted M E V := by
        have hdec : (V \ I).card + (E \ D).card < n := by
          have := card_sdiff_add_card_eq_card hIV
          have := card_pos.mpr hI
          have : (E \ D).card ≤ E.card := card_le_card sdiff_subset
          omega
        exact spend_vertices hIV hD hs (ih _ hdec _ _ (residual_on hOn hexh) rfl)
      by_cases hlow : ∃ v ∈ V, deg E v ≤ M
      · obtain ⟨v,hv,hd⟩ := hlow
        obtain ⟨D,hD,hexh,hs⟩ := star hOn v
        apply exhaust {v} D (singleton_nonempty _) (singleton_subset_iff.mpr hv) hD
        · intro x hx; obtain rfl := mem_singleton.mp hx; exact hexh
        · simpa only [card_singleton,Nat.mul_one] using Sol.mono hd hs
      have high (v) (hv : v ∈ V) : M < deg E v := lt_of_not_ge fun h => hlow ⟨v,hv,h⟩
      obtain ⟨l,R,U,hd,hl,hE,hSV,hR,hRU,hUS,hcard,hnear⟩ :=
        rotation_witness E V hOn hV (fun v hv => htwo.trans (high v hv).le)
      have hRS := hRU.trans hUS
      have hRV := hRS.trans hSV
      obtain ⟨r,hr⟩ := hR
      by_cases hh : 1 ≤ charge E l.toFinset
      · obtain ⟨w,hw⟩ := cycle_incident (hRS hr)
        have hdec : V.card + (E \ cycleEdges l).card < n := by
          have := card_sdiff_add_card_eq_card hE
          have := card_pos.mpr (show (cycleEdges l).Nonempty from ⟨s(r,w),hw⟩)
          omega
        have hOn' : On (E \ cycleEdges l) V := fun x y he => hOn x y (sdiff_subset he)
        exact spend_cycle hd hl hE hSV hh (ih _ hdec _ _ hOn' rfl)
      · have hu : (K+4)^80 < U.card :=
          (hM.trans_lt (high r (hRV hr))).trans_le (card_le_card (hnear r hr))
        have hlight := (charge_mono E hRS).trans_lt (lt_of_not_ge hh)
        obtain ⟨I,D,hI,hIR,hD,hexh,hs⟩ := dense_of_light step hRU hcard hnear hu
          (fun v hv => (Nat.zero_le M).trans_lt (high v (hRV hv))) hlight
          (fun v h => (hOn v v h).2.2 rfl)
        exact exhaust I D hI (hIR.trans hRV) hD hexh (Sol.mono (Nat.mul_le_mul_right _ hC) hs)
  obtain ⟨B,hB⟩ := exists_nat_ge (∑' n, term n)
  refine ⟨M+B,fun E V hOn => ?_⟩
  obtain ⟨a,ha,hpaid⟩ := aux _ E V hOn rfl
  have hreal : (a : ℝ) ≤ ((M+B)*V.card : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_add,add_mul]
    linarith only [hpaid,potential_le E V hB]
  exact Sol.mono (by exact_mod_cast hreal) ha

end EG184
