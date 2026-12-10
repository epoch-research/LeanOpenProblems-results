import Submission.Proof.CoreAggregate
import Submission.Proof.CoreInput

/-! Original dyadic classes and geometric bills. All shore bounds and root
charges below are derived from the frozen COMPLETE product. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def delta (R : ℝ) : ℝ := 1 - 10/R

theorem delta_lower {R : ℝ} (hR : 320 ≤ R) : 31/32 ≤ delta R := by
  have hRp : 0 < R := by linarith
  have hh : (10:ℝ)/R ≤ 1/32 := (div_le_iff₀ hRp).mpr (by linarith)
  unfold delta
  linarith

theorem delta_pos {R : ℝ} (hR : 320 ≤ R) : 0 < delta R := lt_of_lt_of_le (by norm_num) (delta_lower hR)

def binPartners (G B : SimpleGraph V) (t : Sym2 V → ℝ) (R H z : ℝ) (a : V) : Finset V :=
  univ.filter (fun c => Mid G B t R H s(a,c) ∧ z ≤ width G t s(a,c) ∧ width G t s(a,c) < 2*z)

def partnerBound (V : Type u) [Fintype V] (D k R z : ℝ) : ℝ :=
  D * (Fintype.card V : ℝ) / (2*k*delta R*z^2)

namespace Input
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d : ℝ} {a0 : Sym2 V → ℝ} (I : Input G B w t D k σ θ d a0)
include I

theorem relative_demand {R H : ℝ} (hR : 320 ≤ R) {p : Sym2 V} (hp : Mid G B t R H p) :
    (k/sqrtOrder V) * delta R * (width G t p)^2 ≤ 2 * w.demand p := by
  induction p using Sym2.inductionOn with
  | _ a c =>
    have hac : a ≠ c := by simpa only [Sym2.mk_isDiag_iff] using hp.1
    have hB : ¬B.Adj a c := by simpa using hp.2.1
    have hl := I.product.demand_lower I.local_nine a c hac hB
    have hZ := I.product.width_nonneg s(a,c)
    have hRp : 0 < R := by linarith
    have hx : 10 ≤ (10/R) * width G t s(a,c) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hRp).mpr
      nlinarith [hp.2.2.1]
    have hm := mul_le_mul_of_nonneg_right hx hZ
    have hb := mul_le_mul_of_nonneg_left hm I.product.b_pos.le
    unfold delta
    nlinarith only [hl,hb]

theorem bin_partners_bound {R H z : ℝ} (hR : 320 ≤ R) (hz : 0 < z) (a : V) :
    ((binPartners G B t R H z a).card : ℝ) ≤ partnerBound V D k R z := by
  let W := binPartners G B t R H z a
  let b := k/sqrtOrder V
  have hpoint (c : V) (hc : c ∈ W) : b*delta R*z^2 ≤ 2*w.demand s(a,c) := by
    have hc' := (mem_filter.mp hc).2
    have hZ := I.product.width_nonneg s(a,c)
    have hz2 : z^2 ≤ (width G t s(a,c))^2 := by nlinarith [hc'.2.1]
    exact (mul_le_mul_of_nonneg_left hz2
      (mul_nonneg I.product.b_pos.le (delta_pos hR).le)).trans (I.relative_demand hR hc'.1)
  have hs : (W.card : ℝ)*(b*delta R*z^2) ≤ w.vertexLoad a := by
    calc
      _ = ∑ _c ∈ W, b*delta R*z^2 := by simp
      _ ≤ ∑ c ∈ W, 2*w.demand s(a,c) := sum_le_sum hpoint
      _ ≤ ∑ c : V, 2*w.demand s(a,c) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => mul_nonneg (by norm_num) (w.demand_nonneg _))
      _ = _ := by
        have hh := Actual.pair_vertex_incidence w a
        rw [sum_sym2_at] at hh
        exact hh
  have hden : 0 < 2*k*delta R*z^2 := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) I.k_pos) (delta_pos hR)) (sq_pos_of_pos hz)
  unfold partnerBound
  apply (le_div_iff₀ hden).mpr
  calc
    (W.card:ℝ)*(2*k*delta R*z^2) = ((W.card:ℝ)*(b*delta R*z^2))*(2*sqrtOrder V) := by
      dsimp [b]
      field_simp [(ne_of_gt I.sqrt_pos)]
      <;> ring
    _ ≤ (D*sqrtOrder V/2)*(2*sqrtOrder V) :=
      mul_le_mul_of_nonneg_right (hs.trans (I.vertex_upper a)) (mul_nonneg (by norm_num) I.sqrt_pos.le)
    _ = D*(sqrtOrder V)^2 := by ring
    _ = D*(Fintype.card V : ℝ) := by rw [I.sqrt_sq]

theorem bin_q_cap {R H z : ℝ} {a c : V} (hc : c ∈ binPartners G B t R H z a) (u : V) :
    w.q s(a,c) u < 2*k*z/sqrtOrder V := by
  have hc' := (mem_filter.mp hc).2
  have hac : a ≠ c := by simpa only [Sym2.mk_isDiag_iff] using hc'.1.1
  have hB : ¬B.Adj a c := by simpa using hc'.1.2.1
  calc
    _ ≤ (k/sqrtOrder V) * width G t s(a,c) := I.product.q_upper a c u hac hB
    _ < (k/sqrtOrder V) * (2*z) := mul_lt_mul_of_pos_left hc'.2.2 I.product.b_pos
    _ = _ := by ring
end Input

def binRecords (G : SimpleGraph V) (t : Sym2 V → ℝ) (L : List (Event V))
    (z : ℝ) (eight : Bool) : Finset (GeoRecord V) :=
  (records L).filter (fun r => r.eight = eight ∧ z ≤ width G t s(r.anchor,r.partner) ∧
    width G t s(r.anchor,r.partner) < 2*z)

/-- The bin bill BEFORE expanding real powers. It is already a closed numeric
expression in the original n,D,k,R,z,f, not a failure-bill premise. -/
def binBill (V : Type u) [Fintype V] (D k R z : ℝ) (f : ℕ) (eight : Bool) : ℝ :=
  (Fintype.card V : ℝ) * ((2*k*z/sqrtOrder V) * Sampling.Q f *
    anchorCost eight (D*sqrtOrder V) (partnerBound V D k R z))

theorem anchorCost_mono (eight : Bool) {N N' M M' : ℝ}
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hNN : N ≤ N') (hMM : M ≤ M') :
    anchorCost eight N M ≤ anchorCost eight N' M' := by
  have hN' := hN.trans hNN
  have hM' := hM.trans hMM
  cases eight <;> unfold anchorCost <;> simp only [Bool.false_eq_true,if_false,if_true] <;> gcongr <;> positivity

namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d : ℝ} {a0 : Sym2 V → ℝ} {α R H : ℝ} {f : ℕ}
    {C : Finset (SquareKey V)} {L : List (Event V)}

/-- The geometric mass bill for one ORIGINAL bin and ONE recorded failed
length, including all physical anchors and all ten local colors. -/
theorem bin_failure_bill (I : Input G B w t D k σ θ d a0)
    (run : Run w B α f (midMask G B t R H) C L)
    (hR : 320 ≤ R) (z : ℝ) (hz : 0 < z) (eight : Bool) :
    (∑ r ∈ binRecords G t L z eight, w.q s(r.anchor,r.partner) r.root) ≤
      binBill V D k R z f eight := by
  obtain ⟨color,hcolor⟩ := exists_anchor_coloring G B I.local_nine
  let X := binRecords G t L z eight
  let Xa (a : V) := X.filter (fun r => r.anchor = a)
  have hclass (a : V) : ((Xa a).card : ℝ) ≤ Sampling.Q f *
      anchorCost eight (D*sqrtOrder V) (partnerBound V D k R z) := by
    have hm (r : GeoRecord V) (hr : r ∈ Xa a) :
        Sum.inr r ∈ L ∧ r.anchor = a ∧ r.length = (if eight then 8 else 6) ∧
        r.root ∈ G.neighborFinset a ∧ r.partner ∈ binPartners G B t R H z a := by
      have hr' := mem_filter.mp hr
      have hh := mem_filter.mp hr'.1
      have hrec := (mem_records r L).mp hh.1
      have hmid := run.record_mid hrec
      have hw := Actual.positive_q_actual _ (run.charge_current hrec)
      have hphys := (isWedge_mk G r.anchor r.partner r.root).mp hw
      refine ⟨hrec,hr'.2,?_,?_,?_⟩
      · simp only [GeoRecord.length,hh.2.1]
      · exact (G.mem_neighborFinset a r.root).mpr (hr'.2 ▸ hphys.2.1)
      · apply mem_filter.mpr
        exact ⟨mem_univ _, by simpa only [hr'.2] using And.intro hmid hh.2.2⟩
    have hc := run.anchor_failure_bound (Xa a) a eight (G.neighborFinset a)
      (binPartners G B t R H z a)
      (fun r hr => (hm r hr).1) (fun r hr => (hm r hr).2.1)
      (fun r hr => (hm r hr).2.2.1) (fun r hr => (hm r hr).2.2.2.1)
      (fun r hr => (hm r hr).2.2.2.2) (color a)
      (fun x hx y hy hxy => hcolor a x y ((G.mem_neighborFinset a x).mp hx)
        ((G.mem_neighborFinset a y).mp hy) hxy)
    refine hc.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by unfold Sampling.Q; positivity)
    apply anchorCost_mono eight (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · simpa only [card_neighborFinset_eq_degree] using I.degree a
    · exact I.bin_partners_bound hR hz a
  have hq (r : GeoRecord V) (hr : r ∈ X) : w.q s(r.anchor,r.partner) r.root ≤ 2*k*z/sqrtOrder V := by
    have hh := mem_filter.mp hr
    have hm := run.record_mid ((mem_records r L).mp hh.1)
    exact (I.bin_q_cap (mem_filter.mpr ⟨mem_univ _,hm,hh.2.2⟩) r.root).le
  have hcap : 0 ≤ 2*k*z/sqrtOrder V :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) I.k_pos.le) hz.le) I.sqrt_pos.le
  have ha (a : V) : (∑ r ∈ Xa a, w.q s(r.anchor,r.partner) r.root) ≤
      (2*k*z/sqrtOrder V)*Sampling.Q f * anchorCost eight (D*sqrtOrder V) (partnerBound V D k R z) := by
    calc
      _ ≤ ∑ _r ∈ Xa a, (2*k*z/sqrtOrder V) := sum_le_sum (fun r hr => hq r (mem_filter.mp hr).1)
      _ = (2*k*z/sqrtOrder V) * (Xa a).card := by simp [mul_comm]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (hclass a) hcap
        simpa only [mul_assoc] using hh
  have hs := sum_le_sum (s := (univ : Finset V)) (fun a _ => ha a)
  have he : (∑ a, ∑ r ∈ Xa a, w.q s(r.anchor,r.partner) r.root) =
      ∑ r ∈ X, w.q s(r.anchor,r.partner) r.root := by
    exact sum_color_partition X GeoRecord.anchor _
  rw [he] at hs
  simpa only [sum_const,card_univ,nsmul_eq_mul,binBill] using hs

end Run
end
end SquareCore
