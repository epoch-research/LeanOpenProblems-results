import Submission.Proof.CoreReservoir

/-! Both ordered local degrees, the global pair degree, and the fixed high-Z
cutoff. Every graph in the statements is a physical graph on the original V. -/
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

def rootGraph {G : SimpleGraph V} (v : SquareWeight G) (u : V) : SimpleGraph V where
  Adj a c := 0 < v.q s(a,c) u
  symm := ⟨by intro a c h; simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨by intro a h; have hw := Actual.positive_q_actual v h; simpa [isWedge_mk] using hw⟩

theorem positive_demand_proper {G : SimpleGraph V} (v : SquareWeight G)
    {p : Sym2 V} (hp : 0 < v.demand p) : ¬p.IsDiag := by
  have hq : 0 < ∑ u, v.q p u := by rw [v.total_q]; positivity
  obtain ⟨u,_,hu⟩ := (sum_pos_iff_of_nonneg (fun u _ => v.q_nonneg p u)).mp hq
  exact (Actual.positive_q_actual v hu).1

def pairGraph {G : SimpleGraph V} (v : SquareWeight G) : SimpleGraph V where
  Adj a c := 0 < v.demand s(a,c)
  symm := ⟨by intro a c h; simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨by intro a h; have hw := positive_demand_proper v h; simpa using hw⟩

def supportedGraph {G : SimpleGraph V} (v : SquareWeight G) : SimpleGraph V where
  Adj a u := 0 < v.edgeLoad s(a,u)
  symm := ⟨by intro a u h; simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨by
    intro a h
    have hz := v.edgeLoad_zero_off (e := s(a,a)) (by simp)
    linarith⟩

theorem supportedGraph_le {G : SimpleGraph V} (v : SquareWeight G) : supportedGraph v ≤ G := by
  intro a u h
  have hh : 0 < v.edgeLoad s(a,u) := h
  exact v.load_pos_adj (r := (a,u)) (by simpa only [v.edgeLoad_mk (a,u)] using hh)

def xi : ℝ := 1/568
def high (n : ℕ) : ℝ := (n:ℝ)^(1/2-xi)

theorem high_pos {n : ℕ} (hn : 0 < n) : 0 < high n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem sqrt_div_high {n : ℕ} (hn : 0 < n) : Real.sqrt (n:ℝ) / high n = (n:ℝ)^xi := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold high
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn']
  congr 1
  ring

theorem order_div_high_sq {n : ℕ} (hn : 0 < n) : (n:ℝ) / (high n)^2 = (n:ℝ)^(2*xi) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold high
  rw [← Real.rpow_mul_natCast hn'.le]
  calc
    _ = (n:ℝ)^(1:ℝ) / (n:ℝ)^((1/2-xi)*(2:ℝ)) := by rw [Real.rpow_one]; norm_num
    _ = (n:ℝ)^(1-(1/2-xi)*2) := (Real.rpow_sub hn' _ _).symm
    _ = _ := by congr 1; ring

namespace NumericalTerminal
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R H : ℝ} {a0 : Sym2 V → ℝ} {A : Finset (SquareKey V)}
    (I : Input G B w t D k σ θ d a0) (hA : A ⊆ midMask G B t R H)
    (term : NumericalTerminal w alpha A)
include I hA term

theorem positive_q_cap {a c u : V} (hq : 0 < (w.restrict A).q s(a,c) u) :
    (w.restrict A).q s(a,c) u < (k/sqrtOrder V)*H := by
  have hm := positive_q_mid w t R H hA hq
  have hac : a ≠ c := by simpa only [Sym2.mk_isDiag_iff] using hm.1
  have hB : ¬B.Adj a c := by simpa using hm.2.1
  exact ((w.q_mono (w.restrict_le A) _ _).trans (I.product.q_upper a c u hac hB)).trans_lt
    (mul_lt_mul_of_pos_left hm.2.2.2 I.product.b_pos)

theorem local_degree_floor (hH : 0 < H) {a u : V}
    (he : (supportedGraph (w.restrict A)).Adj a u) :
    alpha*θ/((k/sqrtOrder V)*H) < ((rootGraph (w.restrict A) u).degree a : ℝ) := by
  let v := w.restrict A
  have hepos : 0 < v.edgeLoad s(a,u) := he
  have hold : 0 < w.edgeLoad s(a,u) := hepos.trans_le (w.edgeLoad_mono (w.restrict_le A) _)
  have hf : alpha*θ < v.edgeLoad s(a,u) :=
    (mul_le_mul_of_nonneg_left (I.edge_floor _ hold) alpha_pos.le).trans_lt (term.edge_floor hepos)
  have heq : v.edgeLoad s(a,u) = ∑ c ∈ (rootGraph v u).neighborFinset a, v.q s(a,c) u := by
    rw [← v.one_incidence a u]
    symm
    apply sum_subset (subset_univ _)
    intro c _ hc
    apply le_antisymm _ (v.q_nonneg _ _)
    exact le_of_not_gt (fun h => hc ((rootGraph v u).mem_neighborFinset a c |>.mpr h))
  have hs : v.edgeLoad s(a,u) ≤ ((rootGraph v u).degree a : ℝ) * ((k/sqrtOrder V)*H) := by
    rw [heq]
    calc
      _ ≤ ∑ _c ∈ (rootGraph v u).neighborFinset a, (k/sqrtOrder V)*H := by
        apply sum_le_sum
        intro c hc
        exact (positive_q_cap I hA term ((rootGraph v u).mem_neighborFinset a c |>.mp hc)).le
      _ = _ := by simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]
  exact (div_lt_iff₀ (mul_pos I.product.b_pos hH)).mpr (hf.trans_le hs)

theorem positive_pair_cap (hH : 0 < H) {p : Sym2 V} (hp : 0 < (w.restrict A).demand p) :
    2*(w.restrict A).demand p ≤ (k/sqrtOrder V)*H^2 := by
  have hm := positive_demand_mid w t R H hA hp
  have hupper := I.product.masked_twoDemand_upper A hm.1 hm.2.1
  have hcur := I.product.currentWidth_nonneg (w.restrict A) p
  have hch : currentWidth t (w.restrict A) p ≤ H := (I.product.currentWidth_le_old _ _).trans hm.2.2.2.le
  have hsq : (currentWidth t (w.restrict A) p)^2 ≤ H^2 := by nlinarith
  exact hupper.trans (mul_le_mul_of_nonneg_left hsq I.product.b_pos.le)

theorem global_pair_degree_floor (hH : 0 < H) {a : V} (ha : 0 < (w.restrict A).vertexLoad a) :
    alpha*d*sqrtOrder V/((k/sqrtOrder V)*H^2) < ((pairGraph (w.restrict A)).degree a : ℝ) := by
  let v := w.restrict A
  have hold : 0 < w.vertexLoad a := ha.trans_le (w.vertexLoad_mono (w.restrict_le A) a)
  have hf : alpha*d*sqrtOrder V < v.vertexLoad a := by
    have hh := (mul_le_mul_of_nonneg_left (I.vertex_floor a hold) alpha_pos.le).trans_lt (term.vertex_floor ha)
    simpa only [mul_assoc] using hh
  have heq : v.vertexLoad a = ∑ c ∈ (pairGraph v).neighborFinset a, 2*v.demand s(a,c) := by
    have h := Actual.pair_vertex_incidence v a
    rw [sum_sym2_at] at h
    rw [← h]
    symm
    apply sum_subset (subset_univ _)
    intro c _ hc
    have hz : v.demand s(a,c) = 0 := le_antisymm
      (le_of_not_gt (fun h => hc ((pairGraph v).mem_neighborFinset a c |>.mpr h))) (v.demand_nonneg _)
    rw [hz,mul_zero]
  have hs : v.vertexLoad a ≤ ((pairGraph v).degree a : ℝ) * ((k/sqrtOrder V)*H^2) := by
    rw [heq]
    calc
      _ ≤ ∑ _c ∈ (pairGraph v).neighborFinset a, (k/sqrtOrder V)*H^2 := by
        apply sum_le_sum
        intro c hc
        exact positive_pair_cap I hA term hH ((pairGraph v).mem_neighborFinset a c |>.mp hc)
      _ = _ := by simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]
  exact (div_lt_iff₀ (mul_pos I.product.b_pos (sq_pos_of_pos hH))).mpr (hf.trans_le hs)
end NumericalTerminal

/-- Local degree floor in BOTH orientations at the requested high cutoff. -/
theorem terminal_local_power_degree {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R : ℝ} {a0 : Sym2 V → ℝ} {A : Finset (SquareKey V)}
    (I : Input G B w t D k σ θ d a0)
    (hA : A ⊆ midMask G B t R (high (Fintype.card V))) (term : NumericalTerminal w alpha A)
    {a u : V} (he : (supportedGraph (w.restrict A)).Adj a u) :
    (alpha*θ/k) * (Fintype.card V : ℝ)^xi < ((rootGraph (w.restrict A) u).degree a : ℝ) := by
  have h := term.local_degree_floor I hA (high_pos I.order_pos) he
  have heq : alpha*θ/((k/sqrtOrder V)*high (Fintype.card V)) =
      (alpha*θ/k) * (Fintype.card V : ℝ)^xi := by
    rw [← sqrt_div_high I.order_pos]
    change alpha*θ/((k/sqrtOrder V)*high (Fintype.card V)) = (alpha*θ/k)*(sqrtOrder V/high (Fintype.card V))
    field_simp [ne_of_gt I.sqrt_pos,ne_of_gt I.k_pos,ne_of_gt (high_pos I.order_pos)]
  rwa [heq] at h

theorem terminal_global_power_degree {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R : ℝ} {a0 : Sym2 V → ℝ} {A : Finset (SquareKey V)}
    (I : Input G B w t D k σ θ d a0)
    (hA : A ⊆ midMask G B t R (high (Fintype.card V))) (term : NumericalTerminal w alpha A)
    {a : V} (ha : 0 < (w.restrict A).vertexLoad a) :
    (alpha*d/k) * (Fintype.card V : ℝ)^(2*xi) < ((pairGraph (w.restrict A)).degree a : ℝ) := by
  have h := term.global_pair_degree_floor I hA (high_pos I.order_pos) ha
  have heq : alpha*d*sqrtOrder V/((k/sqrtOrder V)*(high (Fintype.card V))^2) =
      (alpha*d/k) * (Fintype.card V : ℝ)^(2*xi) := by
    rw [← order_div_high_sq I.order_pos, ← I.sqrt_sq]
    field_simp [ne_of_gt I.sqrt_pos,ne_of_gt I.k_pos,ne_of_gt (high_pos I.order_pos)]
    <;> ring
  rwa [heq] at h

end
end SquareCore
