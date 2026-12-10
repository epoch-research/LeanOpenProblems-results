import Submission.E773.AxisBudget15
import Submission.E773.PeakBudget15
import Submission.E773.Chart7
import Submission.E773.HalfFactors7
import Submission.E773.RichChart4
import Submission.E773.FrontReady4

/-! # From the physical trade response to a rich family of chart peaks

The total chart family is arbitrary outside the admissible axes; all estimates
and all selected labels stay on the original axes.  `of_rich` uses only
the two bounded-leg tail sums on the *actual* rich family. -/
noncomputable section
namespace E773.FrontCharts15
open Finset TrianglePeaks15

abbrev Label := ℕ × ℕ × ℤ

theorem odd_of_palette {Y m : ℕ} (hY : 5 ≤ Y) (hm : m ∈ palette Y) : Odd m := by
  obtain ⟨hp, h⟩ := (mem_filter.mp hm).2
  exact hp.odd_of_ne_two (by omega)

private def Ax (Y m n : ℕ) := m ∈ palette Y ∧ n ∈ palette Y ∧ m ≠ n ∧ 5 ≤ Y

/-- Total family of physical charts. Values outside the admissible palette
are never sampled; the positive unit moduli there avoid any zero-period table. -/
def family (Y : ℕ) (f h k : Wave) (l : Label) : Chart := by
  classical
  let m := l.1
  let n := l.2.1
  by_cases ha : Ax Y m n
  · let fact := HalfFactors7.prime_triple (mem_filter.mp ha.1).2.1 (mem_filter.mp ha.2.1).2.1
      ha.2.2.1 (odd_of_palette ha.2.2.2 ha.1) (odd_of_palette ha.2.2.2 ha.2.1)
    exact Chart7.ofAxis m n l.2.2 f h k fact.1 fact.2.1 fact.2.2.1
      fact.2.2.2.1 fact.2.2.2.2.1 fact.2.2.2.2.2
  · exact ⟨1, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide,
      fun _ => false, fun _ _ _ => 0⟩

/-- The genuine prime and CRT witnesses for *this* axis, with no hypothesis
on the signed shift.  Thus the same labels can be read by independent modules. -/
theorem family_eq {Y m n : ℕ} (d : ℤ) (f h k : Wave) (hY : 5 ≤ Y)
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n) :
    ∃ ha hb hc hab hac hbc, family Y f h k (m,n,d) = Chart7.ofAxis m n d f h k ha hb hc hab hac hbc := by
  have H : Ax Y m n := ⟨hm,hn,hne,hY⟩
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := HalfFactors7.prime_triple (mem_filter.mp hm).2.1
    (mem_filter.mp hn).2.1 hne (odd_of_palette hY hm) (odd_of_palette hY hn)
  exact ⟨ha,hb,hc,hab,hac,hbc,by simp only [family,dif_pos H]⟩

end E773.FrontCharts15

namespace E773.Front15
open Finset TrianglePeaks15 FrontCharts15

def scale (K : ℕ) := 64 * RichLabels.cost K
def threshold (K : ℕ) := scale K ^ 1112
def height (K : ℕ) := scale K ^ 11120
def loss (K : ℕ) := (scale K * threshold K)^50

lemma cost_le_scale (K : ℕ) : RichLabels.cost K ≤ scale K := by unfold scale; omega
lemma le_scale (K : ℕ) : K ≤ scale K := by
  apply le_trans _ (cost_le_scale K)
  calc K ≤ K^5 := Nat.le_pow (by decide)
       _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide : 0 < 2^20)

/-- The common physical Wigner mean on the zero-erased signed interval. -/
abbrev wigner (Y : ℕ) (v : Wave) (t : ℤ) (ξ : ℝ) :=
  mean Y (fun z => v (z+t)*star (v z)*e (ξ*(z:ℝ)))

/-- Uniform on the selected triples, with ONE common lift parameter per triple. -/
def truePeaks (Y K : ℕ) (G : Finset Label) (a fp fm : Wave) (u : Label → ℝ) : Prop :=
  ∀ m n d, (m,n,d) ∈ G →
    1/(K:ℝ) ≤ ‖wigner Y a (2*(m:ℤ)*n*d) ((m:ℝ)*n*u (m,n,d))‖ ∧
    1/(K:ℝ) ≤ ‖wigner Y fp (((m:ℤ)^2+(n:ℤ)^2)*d) (((-(((m:ℤ)^2+(n:ℤ)^2)/2):ℤ):ℝ)*u (m,n,d))‖ ∧
    1/(K:ℝ) ≤ ‖wigner Y fm (((n:ℤ)^2-(m:ℤ)^2)*d) (((-(((m:ℤ)^2-(n:ℤ)^2)/2):ℤ):ℝ)*u (m,n,d))‖

def Peaks (Y K : ℕ) (f h k : Wave) : Prop :=
  ∃ (p : Fin 2) (G : Finset Label) (u : Label → ℝ),
    (∀ m n d, (m,n,d)∈G → m∈palette Y ∧ n∈palette Y ∧ d≠0 ∧ d∈intBox (8*gapH Y)) ∧
    rootN Y ≤ loss K*G.card ∧ truePeaks Y (loss K) G (part p f) (part p h) (part p k) u

abbrev Good (Y K : ℕ) (f h k : Wave) :=
  RichLabels.Good Y K f (fun m n d => Fiber15.S Y m n d f h k)

def Tails (Y K : ℕ) (T : Finset Label) (F : Label → Chart) : Prop :=
  ∀ (p : Fin 2) (ω : Label → ℝ),
  (∑ l ∈ T, (F l).tailSq (rootN Y) (rootBox Y) (1/(threshold K:ℝ)) 1 p (ω l)) ≤ (rootN Y:ℝ)/(scale K:ℝ)^50 ∧
  (∑ l ∈ T, (F l).tailSq (rootN Y) (rootBox Y) (1/(threshold K:ℝ)) 2 p (ω l)) ≤ (rootN Y:ℝ)/(scale K:ℝ)^50

/-- Rich, separated physical labels with the calibrated bounded-leg sieve
extract actual signed Wigner peaks. No cutoff of the heavy spectrum occurs. -/
theorem of_rich {Y K : ℕ} {f h k : Wave} (T : Finset Label)
    (hK : 2 ≤ K) (hY : 5 ≤ Y) (hf : Supported Y f) (hh : Supported Y h) (hk : Supported Y k)
    (hmf : massSq Y f ≤ 1) (hbh : UnitBound h) (hbk : UnitBound k)
    (hden : rootN Y ≤ RichLabels.cost K * T.card) (hgood : ∀ l∈T, Good Y K f h k l)
    (hsieve : Tails Y K T (family Y f h k)) : Peaks Y K f h k := by
  let F := family Y f h k
  have hB := hK.trans (le_scale K)
  have hA : 0 < RichLabels.cost K := by unfold RichLabels.cost; positivity
  have hAB := cost_le_scale K
  have work (l : Label) (hl : l ∈ T) :
      (1/(scale K:ℝ) ≤ ((F l).planeSum (rootBox Y) (longU Y)).re) ∧
      Y^6 ≤ scale K * (F l).P ∧ (∀ i, (F l).q i ≤ rootN Y) ∧
      (∀ i p, massSq Y ((F l).w i p) ≤ ![(scale K:ℝ), 2, 2] i) ∧
      (∀ i p, AxisBudget15.massOne Y ((F l).w i p) ≤ 2) := by
    obtain ⟨m,n,d⟩ := l
    obtain ⟨hm,hn,hmn,_,_,hsep,hE,hS⟩ := hgood (m,n,d) hl
    obtain ⟨ha,hb,hc,hab,hac,hbc,hF⟩ := family_eq d f h k hY hm hn hmn
    change F (m,n,d) = _ at hF
    rw [hF]
    have eh : Cap.derivEnergy Y f (2*(m:ℤ)*n*d) ≤ (scale K:ℝ) := by
      rw [AxisBudget15.derivEnergy_eq]; exact hE.trans (by exact_mod_cast hAB)
    obtain ⟨hsp,hq,hen,hms,_⟩ := AxisBudget15.physical_inputs
      (Chart7.ofAxis m n d f h k ha hb hc hab hac hbc) (by omega : 2 ≤ Y) hm hn hsep
      hf hmf hbh hbk eh rfl rfl rfl (fun _ _ => rfl)
    refine ⟨?_,hsp,hq,hen,hms⟩
    rw [← Chart7.S_eq_planeSum ha hb hc hab hac hbc hm hn hmn
      (odd_of_palette hY hm) (odd_of_palette hY hn) hf hh hk]
    exact (one_div_le_one_div_of_le (by exact_mod_cast hA) (by exact_mod_cast hAB)).trans hS
  obtain ⟨p,G,hGT,u,hsize,hpeak⟩ := PeakBudget15.plane_peaks_poly T F (A:=scale K) (S:=threshold K)
    hB (pow_pos (by omega : 0<scale K) _) (hden.trans <| Nat.mul_le_mul_right _ hAB)
    (fun l hl => (work l hl).1) (fun l hl => (work l hl).2.1) (fun l hl => (work l hl).2.2.1)
    (fun l hl => (work l hl).2.2.2.1) (fun l hl => (work l hl).2.2.2.2) hsieve
  refine ⟨p,G,u,?_,hsize,?_⟩
  · intro m n d hl
    obtain ⟨hm,hn,_,hb,hd,_⟩ := hgood _ (hGT hl)
    exact ⟨hm,hn,hd,hb⟩
  · intro m n d hl
    obtain ⟨hm,hn,hmn,_⟩ := hgood _ (hGT hl)
    obtain ⟨ha,hb,hc,hab,hac,hbc,hF⟩ := family_eq d f h k hY hm hn hmn
    change F (m,n,d) = _ at hF
    have all := hpeak (m,n,d) hl
    simp only [hF,Chart7.W_eq ha hb hc hab hac hbc Y (odd_of_palette hY hm) (odd_of_palette hY hn)] at all
    refine ⟨?_,all 1,all 2⟩
    have hz : (Chart7.signed m n 0 : ℝ) = (m:ℝ)*n := by
      change (((m:ℤ)*n:ℤ):ℝ) = _
      push_cast; rfl
    have h0 := all 0
    rw [hz] at h0
    exact h0

end E773.Front15
