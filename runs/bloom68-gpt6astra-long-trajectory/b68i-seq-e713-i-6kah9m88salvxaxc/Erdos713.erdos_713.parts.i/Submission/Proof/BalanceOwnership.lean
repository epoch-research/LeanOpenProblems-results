import Submission.Proof.BalancePhysical

/-! A finite actual choice of ONE bad diagonal, and fractional selective
retention: low roots fully, high/high roots half each. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

variable {G : SimpleGraph V}

def Bad (w : SquareWeight G) (eta : ℝ) (p r : Sym2 V) : Prop :=
  ∃ v ∈ r, eta < w.q p v

def BadAt (w : SquareWeight G) (eta : ℝ) (q : SquareKey V) (p : Sym2 V) : Prop :=
  ∃ r, q = s(p,r) ∧ Bad w eta p r

/-- Only finite combinatorial ownership data. Existence is constructed below;
no balance, cap, activity, or analytic estimate is a field. -/
structure Ownership (w : SquareWeight G) (eta : ℝ) where
  owner : SquareKey V → Option (Sym2 V)
  good : ∀ q p, owner q = some p → BadAt w eta q p
  complete : ∀ q, owner q = none ↔ ¬∃ p, BadAt w eta q p

namespace Ownership
variable (w : SquareWeight G) (eta : ℝ)

def choose : Ownership w eta where
  owner q := if h : ∃ p, BadAt w eta q p then some h.choose else none
  good q p hp := by
    split_ifs at hp with h
    · have he : h.choose = p := Option.some.inj hp
      exact he ▸ h.choose_spec
  complete q := by
    split_ifs with h <;> simp [h]

variable {w eta} (O : Ownership w eta)

theorem owner_bad {p r : Sym2 V} (h : O.owner s(p,r) = some p) : Bad w eta p r := by
  obtain ⟨r',he,hb⟩ := O.good _ _ h
  have hr : r = r' := Sym2.congr_right.mp he
  exact hr ▸ hb

theorem owner_mem {q : SquareKey V} {p : Sym2 V} (h : O.owner q = some p) : p ∈ q := by
  obtain ⟨r,rfl,_⟩ := O.good _ _ h
  exact Sym2.mem_mk_left _ _

 def light : SquareWeight G := w.restrict ((squares G).filter (fun q => O.owner q = none))

 def assigned : Channel G where
  val p r := if O.owner s(p,r) = some p then w.matrix p r else 0
  nonneg p r := by split_ifs <;> first | exact w.matrix_nonneg _ _ | exact le_rfl
  off p r h := by simp only [w.matrix_off h,ite_self]

 theorem assigned_val (p r : Sym2 V) :
    O.assigned.val p r = if O.owner s(p,r) = some p then w.matrix p r else 0 := rfl

 theorem assigned_le (p r : Sym2 V) : O.assigned.val p r ≤ w.matrix p r := by
  rw [assigned_val]; split_ifs <;> first | exact le_rfl | exact w.matrix_nonneg _ _

 theorem assigned_bad {p r : Sym2 V} (h : O.assigned.val p r ≠ 0) : Bad w eta p r := by
  by_cases ho : O.owner s(p,r) = some p
  · exact O.owner_bad ho
  · simp [assigned_val,ho] at h

 theorem light_off (q : SquareKey V) (hq : q ∉ squares G) : O.light.weight q = 0 := by
  simp [light,SquareWeight.restrict,hq]

 theorem light_le (q : SquareKey V) : O.light.weight q ≤ w.weight q := w.restrict_le _ q

 theorem light_matrix (p r : Sym2 V) :
    O.light.matrix p r = if O.owner s(p,r) = none then w.matrix p r else 0 := by
  simp only [SquareWeight.matrix,light,SquareWeight.restrict,mem_filter]
  split_ifs <;> simp_all

 theorem split_matrix (p r : Sym2 V) :
    O.light.matrix p r + O.assigned.val p r + O.assigned.val r p = w.matrix p r := by
  by_cases ha : s(p,r) ∈ squares G
  · have hne := pair_actual_ne ha
    rw [light_matrix,assigned_val,assigned_val,w.matrix_symm r p]
    rw [show s(r,p) = s(p,r) from Sym2.eq_swap]
    cases ho : O.owner s(p,r) with
    | none => simp
    | some a =>
      have hm := O.owner_mem ho
      rcases Sym2.mem_iff.mp hm with rfl | rfl <;> simp [hne,Ne.symm hne]
  · rw [O.light.matrix_off ha,O.assigned.off p r ha,
      O.assigned.off r p (by simpa only [Sym2.eq_swap] using ha),w.matrix_off ha]
    ring

 theorem split_q (p : Sym2 V) (v : V) :
    O.light.q p v + O.assigned.root p v + O.assigned.transpose.root p v = w.q p v := by
  simp only [SquareWeight.q,Channel.root,Channel.transpose_val,← sum_add_distrib]
  exact sum_congr rfl (fun z _ => O.split_matrix p s(v,z))

 theorem decomposition (hoff : ∀ q, q ∉ squares G → w.weight q = 0) :
    O.light.add O.assigned.pack = w := by
  apply SquareWeight.ext
  intro q
  induction q using Sym2.inductionOn with
  | _ p r =>
    by_cases ha : s(p,r) ∈ squares G
    · have h := O.split_matrix p r
      simpa only [SquareWeight.matrix,if_pos ha,SquareWeight.add_weight,
        Channel.pack_weight,add_assoc] using h
    · rw [SquareWeight.add_weight,O.light_off _ ha,O.assigned.pack_off _ ha,hoff _ ha,add_zero]

 theorem light_high_zero {p : Sym2 V} {v : V} (hv : eta < w.q p v) : O.light.q p v = 0 := by
  apply sum_eq_zero; intro z _
  rw [light_matrix]
  have hn : O.owner s(p,s(v,z)) ≠ none := by
    intro h
    exact (O.complete _).mp h ⟨p,s(v,z),rfl,v,Sym2.mem_mk_left _ _,hv⟩
  simp [hn]

 theorem light_q_le (heta : 0 ≤ eta) (p : Sym2 V) (v : V) : O.light.q p v ≤ eta := by
  by_cases hv : eta < w.q p v
  · rw [O.light_high_zero hv]; exact heta
  · exact (w.q_mono O.light_le p v).trans (le_of_not_gt hv)

 def retain (_O : Ownership w eta) (p : Sym2 V) (v z : V) : ℝ :=
  if eta < w.q p z then (if eta < w.q p v then 1/2 else 1) else 0

 theorem retain_nonneg (p : Sym2 V) (v z : V) : 0 ≤ O.retain p v z := by
  unfold retain; split_ifs <;> norm_num
 theorem retain_le_one (p : Sym2 V) (v z : V) : O.retain p v z ≤ 1 := by
  unfold retain; split_ifs <;> norm_num
 theorem retain_high (p : Sym2 V) (v z : V) (hv : eta < w.q p v) : O.retain p v z ≤ 1/2 := by
  unfold retain; split_ifs <;> norm_num

 def c (p : Sym2 V) (v : V) : ℝ := ∑ z, O.assigned.val p s(v,z) * O.retain p v z

 theorem c_nonneg (p : Sym2 V) (v : V) : 0 ≤ O.c p v :=
  sum_nonneg (fun z _ => mul_nonneg (O.assigned.nonneg p s(v,z)) (O.retain_nonneg p v z))

 theorem c_le_own (p : Sym2 V) (v : V) : O.c p v ≤ O.assigned.root p v := by
  apply sum_le_sum; intro z _
  exact mul_le_of_le_one_right (O.assigned.nonneg _ _) (O.retain_le_one _ _ _)

 theorem c_high (p : Sym2 V) (v : V) (hv : eta < w.q p v) :
    O.c p v ≤ O.assigned.root p v / 2 := by
  unfold c Channel.root
  rw [sum_div]
  apply sum_le_sum; intro z _
  calc
    _ ≤ O.assigned.val p s(v,z) * (1/2) :=
      mul_le_mul_of_nonneg_left (O.retain_high p v z hv) (O.assigned.nonneg _ _)
    _ = _ := by ring

 theorem retain_partition (p : Sym2 V) (v z : V) :
    O.assigned.val p s(v,z) * O.retain p v z +
      O.assigned.val p s(v,z) * O.retain p z v = O.assigned.val p s(v,z) := by
  by_cases ha : O.assigned.val p s(v,z) = 0
  · simp [ha]
  · obtain ⟨t,ht,hh⟩ := O.assigned_bad ha
    unfold retain
    rcases Sym2.mem_iff.mp ht with rfl | rfl <;>
      simp only [if_pos hh] <;> split_ifs <;> ring

 theorem c_total (p : Sym2 V) : (∑ v, O.c p v) = O.assigned.row p := by
  have hs : (∑ v, ∑ z, O.assigned.val p s(v,z) * O.retain p z v) = ∑ v, O.c p v := by
    rw [sum_comm]
    unfold c
    apply sum_congr rfl; intro z _
    apply sum_congr rfl; intro v _
    rw [show s(v,z) = s(z,v) from Sym2.eq_swap]
  have ht : (∑ v, O.c p v) + (∑ v, O.c p v) = 2 * O.assigned.row p := by
    conv_lhs => rhs; rw [← hs]
    simp only [c,← sum_add_distrib,O.retain_partition]
    exact O.assigned.total_root p
  linarith

 theorem c_le_A (p : Sym2 V) (v : V) : O.c p v ≤ O.assigned.row p := by
  rw [← O.c_total p]
  exact single_le_sum (fun v _ => O.c_nonneg p v) (mem_univ v)

 theorem c_off {p : Sym2 V} {v : V} (hv : ¬IsWedge G (p,v)) : O.c p v = 0 := by
  have h := O.c_le_own p v
  rw [O.assigned.root_off hv] at h
  exact le_antisymm h (O.c_nonneg _ _)

 theorem A_le_T (p : Sym2 V) : O.assigned.row p ≤ w.demand p := by
  rw [w.demand_eq_row]
  exact sum_le_sum (fun r _ => O.assigned_le p r)

 theorem T_high {p : Sym2 V} (hA : 0 < O.assigned.row p) : eta < w.demand p := by
  obtain ⟨r,_,hr⟩ := (sum_pos_iff_of_nonneg (fun r _ => O.assigned.nonneg p r)).mp hA
  obtain ⟨v,_,hv⟩ := O.assigned_bad (ne_of_gt hr)
  exact hv.trans_le (w.q_le_demand p v)

 theorem light_c_le_q (p : Sym2 V) (v : V) : O.light.q p v + O.c p v ≤ w.q p v := by
  have hs := O.split_q p v
  have hn := O.assigned.transpose.root_nonneg p v
  have hc := O.c_le_own p v
  linarith

 theorem light_c_half (heta : 0 ≤ eta) (p : Sym2 V) (v : V) :
    O.light.q p v + O.c p v ≤ w.q p v / 2 + eta / 2 := by
  by_cases hv : eta < w.q p v
  · rw [O.light_high_zero hv,zero_add]
    have hs := O.split_q p v
    have hl := O.light.q_nonneg p v
    have ho := O.assigned.transpose.root_nonneg p v
    have hc := O.c_high p v hv
    linarith
  · have h := O.light_c_le_q p v
    linarith
end Ownership
end
end Balance713
