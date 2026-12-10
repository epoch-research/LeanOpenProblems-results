import Submission.Proof.RetuneShore
import Submission.Proof.RetuneBridge
import Submission.Proof.F160Upper
import Submission.Proof.SectorHeavy

/-! Source-specific normalization constants. Only the generic R115 payments
and heavy subset witnesses are reused; every source specialization is F160's. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

theorem hereditary_116 (G : SimpleGraph V) (hf : F160.graph.Free G) :
    Sector713.HereditaryDensity G 116 := by
  intro U
  have hfree : F160.graph.Free (G.induce (U : Set V)) := by
    rintro ⟨f⟩
    exact hf ⟨(SimpleGraph.Copy.induce G (U : Set V)).comp f⟩
  have h := F160.Upper.edges_le_116 (G.induce (U : Set V)) hfree
  simpa [Sector713.edgesOn,Fintype.card_coe] using h

/-- A slightly sharper unoriented estimate implies the stated oriented-size
280 and 87/4 budget. Demand, not just the union mass, is controlled. -/
theorem sector_payment_7288 (G : SimpleGraph V) (hf : F160.graph.Free G)
    (w : Balance713.SquareWeight G) (B : SimpleGraph V) (K : ℕ)
    (hK : ∀ x, B.degree x ≤ K) {β : ℝ} (hb : 0 ≤ β)
    (hq : ∀ x z v, w.q s(x,z) v ≤ β * w.edgeLoad s(x,v))
    (hl : ∀ e, w.edgeLoad e ≤ 1/2) :
    (toSector w).sectorDemand B ≤ 280*β*w.mass +
      (87/4:ℝ) * (Fintype.card V : ℝ) * (K.choose 71 : ℝ) := by
  have h := (toSector w).unoriented_sector_payment (toSector w) le_rfl
    (fun _ _ => le_rfl) B (k := 71) (t := 88) (Source.biclique_free G hf)
    hb (by norm_num : (0:ℝ) ≤ 1/2) hq hl
  have hc : (∑ x, ((B.degree x).choose 71 : ℝ)) ≤
      (Fintype.card V : ℝ) * (K.choose 71 : ℝ) := by
    calc
      _ ≤ ∑ _x : V, (K.choose 71 : ℝ) := sum_le_sum
        (fun x _ => Nat.cast_le.mpr (Nat.choose_le_choose 71 (hK x)))
      _ = _ := by simp
  norm_num at h
  have hm := w.mass_nonneg
  have hz : 0 ≤ β*w.mass := mul_nonneg hb hm
  have hn : 0 ≤ (Fintype.card V : ℝ)*(K.choose 71 : ℝ) := by positivity
  nlinarith

/-- Global degree is preparatory only. The mesocap is chosen AFTER the weak width. -/
def K (D u : ℝ) : ℕ := ⌊8*116^2*D^2/u^2⌋₊
def heavyThreshold (n : ℕ) (u : ℝ) : ℕ := ⌈u*Real.sqrt (n:ℝ)⌉₊
def frozen (J : SimpleGraph V) (u : ℝ) : SimpleGraph V :=
  Sector713.heavyPairs J (heavyThreshold (Fintype.card V) u)

theorem codegree_sector (G : SimpleGraph V) (x z : V) :
    Gibbs713.codegree G x z = Sector713.codegree G x z := by
  unfold Gibbs713.codegree Gibbs713.commonRoots Sector713.codegree
  congr 1
  ext v
  simp

/-- Actual-subset hereditary 116, with the necessary guard and the exact floor. -/
theorem frozen_degree (J : SimpleGraph V) (hf : F160.graph.Free J)
    {D u : ℝ} (_hD : 0 < D) (hu : 0 < u)
    (hdeg : ∀ x, (J.degree x : ℝ) ≤ D*Real.sqrt (Fintype.card V))
    (hguard : (K D u+1:ℕ)/u ≤ Real.sqrt (Fintype.card V)) :
    ∀ x, (frozen J u).degree x ≤ K D u := by
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  let h := heavyThreshold (Fintype.card V) u
  have hc : u*s ≤ (h:ℝ) := Nat.le_ceil _
  have hs : 0 < s := lt_of_lt_of_le (by positivity : 0 < (K D u+1:ℕ)/u) hguard
  have hn : 0 < n := Real.sqrt_pos.mp hs
  have hs2 : s^2 = n := Real.sq_sqrt hn.le
  have hguard' : K D u+1 ≤ h := by
    have hh : ((K D u+1:ℕ):ℝ) ≤ (h:ℝ) :=
      ((div_le_iff₀ hu).mp hguard).trans (by simpa only [mul_comm] using hc)
    exact_mod_cast hh
  intro x
  by_contra hbad
  obtain ⟨Z,hZ,hZm,W,hW,hWm,havg,hi⟩ := Sector713.heavy_degree_witness J
    (by norm_num : (0:ℝ) ≤ 116) (hereditary_116 J hf) h (K D u+1)
    (by omega) hguard' x (by change ¬(Sector713.heavyPairs J h).degree x ≤ K D u at hbad; omega)
  have hd2 := pow_le_pow_left₀ (Nat.cast_nonneg (J.degree x)) (hdeg x) 2
  have hd2' : (J.degree x:ℝ)^2 ≤ D^2*n := by
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg (Fintype.card V))] using hd2
  have hi' : (K D u+1:ℕ)*(h:ℝ)^2 ≤ 8*116^2*D^2*n :=
    hi.trans (by nlinarith [hd2'])
  have hsquare : u^2*n ≤ (h:ℝ)^2 := by
    simpa only [mul_pow,hs2] using pow_le_pow_left₀ (mul_nonneg hu.le hs.le) hc 2
  have ha := mul_le_mul_of_nonneg_left hsquare (show (0:ℝ) ≤ (K D u+1:ℕ) by positivity)
  have hmn : ((K D u+1:ℕ)*u^2)*n ≤ (8*116^2*D^2)*n := by nlinarith only [ha,hi']
  have hm : (K D u+1:ℕ) ≤ 8*116^2*D^2/u^2 :=
    (le_div_iff₀ (sq_pos_of_pos hu)).2 ((mul_le_mul_iff_left₀ hn).mp hmn)
  have hfloor := Nat.lt_floor_add_one (8*116^2*D^2/u^2)
  simp only [Nat.cast_add,Nat.cast_one] at hm
  exact (not_le_of_gt hfloor) hm

/-- All later hosts use this ORIGINAL J cap, never a recomputed relation. -/
theorem off_frozen_codegree {J G : SimpleGraph V} (hG : G ≤ J) (u : ℝ)
    (x z : V) (hne : x ≠ z) (hp : s(x,z) ∉ (frozen J u).edgeFinset) :
    Gibbs713.codegree G x z < heavyThreshold (Fintype.card V) u := by
  have hn : ¬ heavyThreshold (Fintype.card V) u ≤ Sector713.codegree J x z := by
    intro hc
    exact hp (SimpleGraph.mem_edgeFinset.mpr ⟨hne,hc⟩)
  rw [← codegree_sector] at hn
  exact (Gibbs713.codegree_mono hG x z).trans_lt (lt_of_not_ge hn)

/-- Integer ceil is exact, even at integral u√n: there is NO rounding error. -/
theorem off_frozen_codegree_real {J G : SimpleGraph V} (hG : G ≤ J) (u : ℝ)
    (x z : V) (hne : x ≠ z) (hp : s(x,z) ∉ (frozen J u).edgeFinset) :
    (Gibbs713.codegree G x z:ℝ) < u*Real.sqrt (Fintype.card V) :=
  Nat.lt_ceil.mp (off_frozen_codegree hG u x z hne hp)

end
end Retune713
