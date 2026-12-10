import Submission.Proof.CoreGeometry

/-! The frozen explicit incoming physical interface. No source-existence,
star-retuning output, global B-degree, or robustness oracle is a field. -/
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

def sqrtOrder (V : Type u) [Fintype V] : ℝ := Real.sqrt (Fintype.card V : ℝ)
def scale (V : Type u) [Fintype V] : ℝ := (Fintype.card V : ℝ) * sqrtOrder V

def Mid (G B : SimpleGraph V) (t : Sym2 V → ℝ) (R H : ℝ) (p : Sym2 V) : Prop :=
  ¬p.IsDiag ∧ p ∉ B.edgeFinset ∧ R < width G t p ∧ width G t p < H

def midMask (G B : SimpleGraph V) (t : Sym2 V → ℝ) (R H : ℝ) : Finset (SquareKey V) :=
  (squares G).filter (fun Q => ∀ p ∈ Q, Mid G B t R H p)

/-- Each square is counted ONCE if AT LEAST ONE original diagonal is outside. -/
def midError {G : SimpleGraph V} (w : SquareWeight G) (B : SimpleGraph V)
    (t : Sym2 V → ℝ) (R H : ℝ) : ℝ :=
  ∑ Q ∈ squares G, if ¬ (∀ p ∈ Q, Mid G B t R H p) then w.weight Q else 0

structure Input (G B : SimpleGraph V) (w : SquareWeight G) (t : Sym2 V → ℝ)
    (D k σ θ d : ℝ) (oldActivity : Sym2 V → ℝ) : Prop where
  order_pos : 0 < Fintype.card V
  D_pos : 0 < D
  k_pos : 0 < k
  sigma_pos : 0 < σ
  theta_pos : 0 < θ
  d_pos : 0 < d
  product : CompleteProduct G B (k/sqrtOrder V) t w
  degree : ∀ a, (G.degree a : ℝ) ≤ D * sqrtOrder V
  density : σ * scale V ≤ w.mass
  edge_floor : ∀ e, 0 < w.edgeLoad e → θ ≤ w.edgeLoad e
  vertex_floor : ∀ x, 0 < w.vertexLoad x → d * sqrtOrder V ≤ w.vertexLoad x
  activity : ∀ e, 2 * w.edgeLoad e ≤ oldActivity e ∧ oldActivity e ≤ 1
  local_nine : LocalNine G B

namespace Input
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d : ℝ} {a0 : Sym2 V → ℝ} (I : Input G B w t D k σ θ d a0)
include I

theorem sqrt_pos : 0 < sqrtOrder V := Real.sqrt_pos.mpr (by exact_mod_cast I.order_pos)
theorem sqrt_sq : (sqrtOrder V)^2 = (Fintype.card V : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
theorem mass_pos : 0 < w.mass :=
  (mul_pos I.sigma_pos (mul_pos (by exact_mod_cast I.order_pos) I.sqrt_pos)).trans_le I.density

theorem edge_cap (e : Sym2 V) : w.edgeLoad e ≤ 1/2 := by
  have h := (I.activity e).1.trans (I.activity e).2
  linarith

theorem vertex_upper (a : V) : w.vertexLoad a ≤ D * sqrtOrder V / 2 := by
  have he : w.vertexLoad a = ∑ y ∈ G.neighborFinset a, w.edgeLoad s(a,y) := by
    change (∑ y, w.load (a,y)) = _
    simp_rw [← w.edgeLoad_mk (a,_)]
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    exact w.edgeLoad_zero_off (by
      intro hh
      exact hy ((G.mem_neighborFinset a y).mpr (mem_edgeFinset.mp hh)))
  rw [he]
  calc
    _ ≤ ∑ _y ∈ G.neighborFinset a, (1/2:ℝ) := sum_le_sum (fun y _ => I.edge_cap _)
    _ = (G.degree a : ℝ) / 2 := by simp only [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (I.degree a) (by norm_num)
end Input

theorem midMask_subset (G B : SimpleGraph V) (t : Sym2 V → ℝ) (R H : ℝ) :
    midMask G B t R H ⊆ squares G := filter_subset _ _

theorem mid_initial_mass {G : SimpleGraph V} (w : SquareWeight G) (B : SimpleGraph V)
    (t : Sym2 V → ℝ) (R H : ℝ) :
    maskMass w (midMask G B t R H) = w.mass - midError w B t R H := by
  unfold maskMass midMask midError SquareWeight.mass
  rw [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro Q _
  split_ifs <;> simp_all

theorem mask_matrix_pos {G : SimpleGraph V} (w : SquareWeight G)
    (A : Finset (SquareKey V)) {p r : Sym2 V} (h : 0 < (w.restrict A).matrix p r) :
    s(p,r) ∈ A ∧ s(p,r) ∈ squares G ∧ 0 < w.weight s(p,r) := by
  by_cases hsq : s(p,r) ∈ squares G
  · have hm : s(p,r) ∈ A := by
      by_contra hn
      simp [SquareWeight.matrix,SquareWeight.restrict,hsq,hn] at h
    exact ⟨hm,hsq,by simpa [SquareWeight.matrix,SquareWeight.restrict,hsq,hm] using h⟩
  · simp [SquareWeight.matrix,hsq] at h

theorem positive_q_mid {G B : SimpleGraph V} (w : SquareWeight G) (t : Sym2 V → ℝ)
    (R H : ℝ) {A : Finset (SquareKey V)} (hA : A ⊆ midMask G B t R H)
    {p : Sym2 V} {u : V} (h : 0 < (w.restrict A).q p u) : Mid G B t R H p := by
  obtain ⟨z,_,hz⟩ := (sum_pos_iff_of_nonneg (fun z _ => (w.restrict A).matrix_nonneg p s(u,z))).mp h
  have hQ := hA (mask_matrix_pos w A hz).1
  exact (mem_filter.mp hQ).2 p (Sym2.mem_mk_left _ _)

theorem positive_demand_mid {G B : SimpleGraph V} (w : SquareWeight G) (t : Sym2 V → ℝ)
    (R H : ℝ) {A : Finset (SquareKey V)} (hA : A ⊆ midMask G B t R H)
    {p : Sym2 V} (h : 0 < (w.restrict A).demand p) : Mid G B t R H p := by
  have hq : 0 < ∑ u, (w.restrict A).q p u := by rw [(w.restrict A).total_q]; linarith
  obtain ⟨u,_,hu⟩ := (sum_pos_iff_of_nonneg (fun u _ => (w.restrict A).q_nonneg p u)).mp hq
  exact positive_q_mid w t R H hA hu

namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {α R H : ℝ} {f : ℕ} {C : Finset (SquareKey V)} {L : List (Event V)}

theorem record_mid (run : Run w B α f (midMask G B t R H) C L)
    {r : GeoRecord V} (hr : Sum.inr r ∈ L) : Mid G B t R H s(r.anchor,r.partner) :=
  positive_q_mid w t R H Subset.rfl (run.charge_current hr)

end Run
end
end SquareCore
