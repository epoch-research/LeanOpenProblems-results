import Submission.Proof.BalanceMatrix

/-! Exact physical accounting, with the two incidence roles kept separate. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

theorem mask_add (P : Prop) [Decidable P] (a b : ℝ) :
    (if P then a + b else 0) = (if P then a else 0) + (if P then b else 0) := by
  split_ifs <;> ring

theorem mask_div (P : Prop) [Decidable P] (a t : ℝ) :
    (if P then a / t else 0) = (if P then a else 0) / t := by
  split_ifs <;> simp


theorem funding_eq_sum {G : SimpleGraph V} {mu : WedgeKey V → ℝ}
    (hoff : ∀ r, r ∉ wedges G → mu r = 0) (p : Sym2 V) :
    funding G mu p = ∑ v, mu (p,v) :=
  sum_subset (subset_univ _) (fun v _ hv => hoff (p,v) (by simpa using hv))

theorem fundLoad_eq_sum {G : SimpleGraph V} {mu : WedgeKey V → ℝ}
    (hoff : ∀ r, r ∉ wedges G → mu r = 0) (e : Sym2 V) :
    fundLoad G mu e = ∑ r, if e ∈ wedgeEdges r then mu r else 0 := by
  apply sum_subset (subset_univ _)
  intro r _ hr
  simp only [hoff r hr, ite_self]

theorem mem_wedgeEdges_iff (p : Sym2 V) (v x y : V) :
    s(x,y) ∈ wedgeEdges (p,v) ↔ (v = y ∧ x ∈ p) ∨ (v = x ∧ y ∈ p) := by
  simp only [wedgeEdges, mem_image, Sym2.mem_toFinset, Sym2.eq_iff]
  constructor
  · rintro ⟨z,hz,he⟩
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact ⟨x,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨y,h,Or.inr ⟨rfl,rfl⟩⟩

theorem supported_fund_self {G : SimpleGraph V} {mu : WedgeKey V → ℝ}
    (hoff : ∀ r, r ∉ wedges G → mu r = 0) {p : Sym2 V} {x : V} (hx : x ∈ p) :
    mu (p,x) = 0 := by
  apply hoff
  intro h
  have hw := (mem_wedges _ _).mp h
  exact G.irrefl (hw.2 x hx)

/-- ALL cross-root debits are present: each of the two roles is summed. -/
theorem fundLoad_mk {G : SimpleGraph V} {mu : WedgeKey V → ℝ}
    (hoff : ∀ r, r ∉ wedges G → mu r = 0) (x y : V) :
    fundLoad G mu s(x,y) = (∑ z, mu (s(x,z),y)) + (∑ z, mu (s(y,z),x)) := by
  classical
  rw [fundLoad_eq_sum hoff, Fintype.sum_prod_type]
  have ht (p : Sym2 V) (v : V) :
      (if s(x,y) ∈ wedgeEdges (p,v) then mu (p,v) else 0) =
        (if v = y then (if x ∈ p then mu (p,y) else 0) else 0) +
        (if v = x then (if y ∈ p then mu (p,x) else 0) else 0) := by
    by_cases hxy : x = y
    · subst y
      by_cases hv : v = x
      · subst v
        by_cases hx : x ∈ p
        · simp [mem_wedgeEdges_iff,hx,supported_fund_self hoff hx]
        · simp [mem_wedgeEdges_iff,hx]
      · simp [mem_wedgeEdges_iff,hv]
    · by_cases hvy : v = y
      · subst v
        simp [mem_wedgeEdges_iff,Ne.symm hxy]
      · by_cases hvx : v = x
        · subst v; simp [mem_wedgeEdges_iff,hxy]
        · simp [mem_wedgeEdges_iff,hvx,hvy]
  simp_rw [ht]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rw [sum_sym2_at, sum_sym2_at]

 theorem fundLoad_add (G : SimpleGraph V) (mu nu : WedgeKey V → ℝ) (e : Sym2 V) :
    fundLoad G (fun r => mu r + nu r) e = fundLoad G mu e + fundLoad G nu e := by
  simp only [fundLoad, mask_add, sum_add_distrib]

 theorem fundLoad_scale (G : SimpleGraph V) (t : ℝ) (mu : WedgeKey V → ℝ) (e : Sym2 V) :
    fundLoad G (fun r => t * mu r) e = t * fundLoad G mu e := by
  simp only [fundLoad, mul_sum, mul_ite, mul_zero]

 theorem funding_add (G : SimpleGraph V) (mu nu : WedgeKey V → ℝ) (p : Sym2 V) :
    funding G (fun r => mu r + nu r) p = funding G mu p + funding G nu p := sum_add_distrib

 theorem funding_scale (G : SimpleGraph V) (t : ℝ) (mu : WedgeKey V → ℝ) (p : Sym2 V) :
    funding G (fun r => t * mu r) p = t * funding G mu p := (mul_sum ..).symm

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

def balanced : WedgeKey V → ℝ := fun r => w.q r.1 r.2 / 2

 theorem balanced_nonneg (r : WedgeKey V) : 0 ≤ w.balanced r := div_nonneg (w.q_nonneg _ _) (by norm_num)

 theorem balanced_off (r : WedgeKey V) (hr : r ∉ wedges G) : w.balanced r = 0 := by
  rw [balanced,w.q_off (by simpa using hr),zero_div]

 theorem balanced_tight (p : Sym2 V) : funding G w.balanced p = w.demand p := by
  rw [funding_eq_sum w.balanced_off]
  simp only [balanced, ← sum_div, w.total_q]
  ring

 theorem balanced_load (e : Sym2 V) : fundLoad G w.balanced e = w.edgeLoad e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [fundLoad_mk w.balanced_off]
    simp only [balanced, ← sum_div, w.one_incidence]
    rw [show s(y,x) = s(x,y) from Sym2.eq_swap]
    ring

 theorem balanced_activity (e : Sym2 V) : activity w w.balanced e = 2 * w.edgeLoad e := by
  rw [activity,w.balanced_load]; ring

 def scale (t : ℝ) (ht : 0 ≤ t) : SquareWeight G where
  weight q := t * w.weight q
  nonneg q := mul_nonneg ht (w.nonneg q)

 def add (v : SquareWeight G) : SquareWeight G where
  weight q := w.weight q + v.weight q
  nonneg q := add_nonneg (w.nonneg q) (v.nonneg q)

 @[simp] theorem scale_weight (t : ℝ) (ht : 0 ≤ t) (q : SquareKey V) :
    (w.scale t ht).weight q = t * w.weight q := rfl
 @[simp] theorem add_weight (v : SquareWeight G) (q : SquareKey V) :
    (w.add v).weight q = w.weight q + v.weight q := rfl
 theorem scale_matrix (t : ℝ) (ht : 0 ≤ t) (p r : Sym2 V) :
    (w.scale t ht).matrix p r = t * w.matrix p r := by
  unfold matrix; simp only [scale_weight]; split_ifs <;> ring
 theorem add_matrix (v : SquareWeight G) (p r : Sym2 V) :
    (w.add v).matrix p r = w.matrix p r + v.matrix p r := by
  unfold matrix; simp only [add_weight]; split_ifs <;> ring
 theorem scale_q (t : ℝ) (ht : 0 ≤ t) (p : Sym2 V) (v : V) :
    (w.scale t ht).q p v = t * w.q p v := by simp only [q,scale_matrix,mul_sum]
 theorem add_q (v : SquareWeight G) (p : Sym2 V) (x : V) :
    (w.add v).q p x = w.q p x + v.q p x := by simp only [q,add_matrix,sum_add_distrib]
 theorem scale_load (t : ℝ) (ht : 0 ≤ t) (e : Sym2 V) :
    (w.scale t ht).edgeLoad e = t * w.edgeLoad e := by
  simp only [edgeLoad,scale_weight,mul_sum,mul_ite,mul_zero]
 theorem add_load (v : SquareWeight G) (e : Sym2 V) :
    (w.add v).edgeLoad e = w.edgeLoad e + v.edgeLoad e := by
  simp only [edgeLoad,add_weight,mask_add,sum_add_distrib]
 theorem scale_demand (t : ℝ) (ht : 0 ≤ t) (p : Sym2 V) :
    (w.scale t ht).demand p = t * w.demand p := by
  simp only [demand,scale_weight,mul_sum,mul_ite,mul_zero]
 theorem add_demand (v : SquareWeight G) (p : Sym2 V) :
    (w.add v).demand p = w.demand p + v.demand p := by
  simp only [demand,add_weight,mask_add,sum_add_distrib]
 theorem scale_mass (t : ℝ) (ht : 0 ≤ t) : (w.scale t ht).mass = t * w.mass := by
  simp only [mass,scale_weight,mul_sum]
 theorem add_mass (v : SquareWeight G) : (w.add v).mass = w.mass + v.mass := by
  simp only [mass,add_weight,sum_add_distrib]
end SquareWeight

namespace Channel
variable {G : SimpleGraph V} (C : Channel G)

 theorem role_transpose (x y : V) :
    (∑ z, C.transpose.root s(x,z) y) = ∑ z, C.root s(y,z) x := by
  simp only [root,transpose_val]
  rw [sum_comm]

 theorem root_supported (r : WedgeKey V) (hr : r ∉ wedges G) : C.root r.1 r.2 = 0 :=
  C.root_off (by simpa using hr)

 theorem root_funding (p : Sym2 V) : funding G (fun r => C.root r.1 r.2) p = 2 * C.row p := by
  rw [funding_eq_sum C.root_supported]
  exact C.total_root p

 theorem root_load (e : Sym2 V) : fundLoad G (fun r => C.root r.1 r.2) e = C.pack.edgeLoad e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [fundLoad_mk C.root_supported, ← C.pack.one_incidence x y]
    simp only [pack_q,sum_add_distrib,C.role_transpose]

 theorem transpose_pack : C.transpose.pack = C.pack := by
  apply SquareWeight.ext
  intro q
  induction q using Sym2.inductionOn with
  | _ p r => simp only [pack_weight,transpose_val,add_comm]

 theorem opposite_load (e : Sym2 V) :
    fundLoad G (fun r => C.transpose.root r.1 r.2 / 2) e = C.pack.edgeLoad e / 2 := by
  have h := C.transpose.root_load e
  simp only [fundLoad,mask_div,← sum_div,C.transpose_pack] at h ⊢
  exact congrArg (fun t : ℝ => t / 2) h
end Channel

namespace FundedPack
variable {G : SimpleGraph V} {b M : ℝ} (F : FundedPack G b M)

 theorem load_le_one (e : Sym2 V) : F.pack.edgeLoad e ≤ 1 := by
  by_cases he : e ∈ G.edgeFinset
  · have h := F.budget e he
    have hn := fundLoad_nonneg (G := G) F.mu_nonneg e
    unfold activity at h; linarith
  · rw [F.pack.edgeLoad_zero_off he]; norm_num

 theorem q_le_one (p : Sym2 V) (v : V) : F.pack.q p v ≤ 1 := by
  induction p using Sym2.inductionOn with
  | _ x z => exact (F.pack.q_le_edgeLoad x z v).trans (F.load_le_one _)

 theorem mu_le {M : ℝ} (F : FundedPack G b M) (hM : 0 < M) (r : WedgeKey V) : F.mu r ≤ 1/M := by
  by_cases hr : r ∈ wedges G
  · exact F.wedge_cap r hr
  · rw [F.wedge_off r hr]; positivity

 theorem weight_le (hb : 0 ≤ b) (q : SquareKey V) : F.pack.weight q ≤ b := by
  by_cases hq : q ∈ squares G
  · exact F.square_cap q hq
  · rw [F.square_off q hq]; exact hb
end FundedPack
end
end Balance713
