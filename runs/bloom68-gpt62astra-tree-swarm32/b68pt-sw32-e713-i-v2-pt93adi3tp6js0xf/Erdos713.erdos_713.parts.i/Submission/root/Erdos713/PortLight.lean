import Mathlib

/-! # Light endpoint estimates for marked random walk cells

A cell may carry arbitrary hidden data. Only its two consecutive port
vertices matter for the following marginal bound. A record label on the
exposed port edge has at least one of the two ports in its neighborhood.
A start which sees this neighborhood with small one-step probability
therefore sees the label with small cell probability, provided that few
states see the neighborhood with large probability.
-/
open Finset
namespace E713.PortLight
variable {V W Ω : Type*} [Fintype V] [DecidableEq V]

/-- The pushed two-port mass, with hidden cell data summed out. -/
noncomputable def pushPort [Fintype Ω] (q : Ω → ℝ) (u x : Ω → V) (i j : V) : ℝ :=
  ∑ z with u z = i ∧ x z = j, q z

lemma pushPort_expect [Fintype Ω] (q : Ω → ℝ) (u x : Ω → V) (f : V → V → ℝ) :
    (∑ z, q z * f (u z) (x z)) = ∑ i, ∑ j, pushPort q u x i j * f i j := by
  classical
  calc
    _ = ∑ z, ∑ i, ∑ j, if u z = i ∧ x z = j then q z * f i j else 0 := by
      apply sum_congr rfl; intro z _; simp [ite_and]
    _ = ∑ i, ∑ j, ∑ z, if u z = i ∧ x z = j then q z * f i j else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = _ := by simp only [pushPort,sum_mul,sum_filter,ite_mul,zero_mul]

/-- `S` followed by `S`, observed with an arbitrary nonnegative port cost. -/
theorem expect_two_ports [Fintype Ω] {q : Ω → ℝ} {u x : Ω → V}
    {S : Matrix V V ℝ} {a : V} {K : ℝ}
    (hport : ∀ i j, pushPort q u x i j ≤ K * S a i * S i j)
    (f : V → V → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ z, q z * f (u z) (x z)) ≤ K * ∑ i, S a i * ∑ j, S i j * f i j := by
  rw [pushPort_expect]
  calc
    _ ≤ ∑ i, ∑ j, K * S a i * S i j * f i j :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hport i j) (hf i j)
    _ = _ := by simp_rw [mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

/-- Mass with one target label in the record. The record itself may also
use hidden data; only its locality at the two ports is assumed. -/
theorem mark_marginal [Fintype Ω] [DecidableEq W] (q : Ω → ℝ) (hq : ∀ z, 0 ≤ q z)
    (u x : Ω → V) (S : Matrix V V ℝ) (hS : S ∈ Matrix.rowStochastic ℝ V)
    (a : V) (K : ℝ) (hport : ∀ i j, pushPort q u x i j ≤ K * S a i * S i j)
    (M : Ω → Finset W) (w : W) (N : Finset V)
    (hloc : ∀ z, w ∈ M z → u z ∈ N ∨ x z ∈ N) :
    (∑ z with w ∈ M z, q z) ≤ K * ((∑ i ∈ N, S a i) + ∑ j ∈ N, (S^2) a j) := by
  classical
  let d (i : V) : ℝ := if i ∈ N then 1 else 0
  have hd (i : V) : 0 ≤ d i := by simp [d]; split <;> norm_num
  have hloc' (z : Ω) : (if w ∈ M z then q z else 0) ≤ q z * (d (u z) + d (x z)) := by
    split_ifs with hw
    · refine le_mul_of_one_le_right (hq z) ?_
      rcases hloc z hw with h|h
      · simp only [d,h,if_true]; split <;> norm_num
      · simp only [d,h,if_true]; split <;> norm_num
    · exact mul_nonneg (hq z) (add_nonneg (hd _) (hd _))
  have hrow (i : V) : (∑ j, S i j * (d i + d j)) = d i + ∑ j, S i j * d j := by
    simp_rw [mul_add,sum_add_distrib,←sum_mul,Matrix.sum_row_of_mem_rowStochastic hS i,one_mul]
  have hcol (T : Matrix V V ℝ) : (∑ i, T a i * d i) = ∑ i ∈ N, T a i := by
    simp [d,mul_ite]
  have hh := expect_two_ports hport (fun i j ↦ d i + d j) (fun i j ↦ add_nonneg (hd _) (hd _))
  rw [sum_filter]
  refine (sum_le_sum (fun z _ ↦ hloc' z)).trans (hh.trans_eq ?_)
  apply congrArg (K * ·)
  simp_rw [hrow,mul_add,sum_add_distrib,hcol S]
  congr 1
  have hsq := congrFun (Matrix.mulVec_mulVec d S S) a
  simpa [sq,Matrix.mulVec,dotProduct,hcol] using hsq

/-- A light one-step port stays light on the second step because the few
heavy states each have probability at most `σ`. -/
theorem two_step_light (S : Matrix V V ℝ) (hS : S ∈ Matrix.rowStochastic ℝ V)
    (N P : Finset V) (a : V) (σ η : ℝ) (hη : 0 ≤ η)
    (hcap : ∀ i, S a i ≤ σ) (hlight : ∀ i, i ∉ P → (∑ j ∈ N, S i j) ≤ η) :
    (∑ j ∈ N, (S^2) a j) ≤ η + P.card * σ := by
  classical
  have hS0 (i j : V) : 0 ≤ S i j := Matrix.nonneg_of_mem_rowStochastic hS
  have hmass (i) : (∑ j ∈ N, S i j) ≤ 1 := by
    rw [←Matrix.sum_row_of_mem_rowStochastic hS i]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ hS0 i j)
  calc
    _ = ∑ i, S a i * ∑ j ∈ N, S i j := by simp_rw [sq,Matrix.mul_apply,mul_sum]; rw [sum_comm]
    _ ≤ ∑ i, (S a i * η + if i ∈ P then σ else 0) := by
      apply sum_le_sum; intro i _; split_ifs with h
      · have hstep := mul_le_mul_of_nonneg_left (hmass i) (hS0 a i)
        simpa using (hstep.trans (by nlinarith only [hcap i, mul_nonneg (hS0 a i) hη]))
      · simpa using mul_le_mul_of_nonneg_left (hlight i h) (hS0 a i)
    _ = _ := by simp [sum_add_distrib,←sum_mul,Matrix.sum_row_of_mem_rowStochastic hS a]

/-! The remaining interface uses substochastic kernels; this permits edge
or cell deletion without renormalization. -/

def push (S : Matrix V V ℝ) (f : V → ℝ) (a : V) : ℝ := ∑ z, S a z * f z

theorem port_cost [Fintype Ω] (q : Ω → ℝ) (hq : ∀ z, 0 ≤ q z) (u x : Ω → V)
    (S : Matrix V V ℝ) (hS0 : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, (∑ j, S i j) ≤ 1)
    (a : V) (K : ℝ) (hK : 0 ≤ K) (hport : ∀ i j, pushPort q u x i j ≤ K * S a i * S i j)
    (cost : Ω → ℝ) (l r : V → ℝ) (hl : ∀ i, 0 ≤ l i) (hr : ∀ j, 0 ≤ r j)
    (hc : ∀ z, cost z ≤ l (u z) + r (x z)) :
    (∑ z, q z * cost z) ≤ K * (push S l a + push (S*S) r a) := by
  refine (sum_le_sum (fun z _ ↦ mul_le_mul_of_nonneg_left (hc z) (hq z))).trans
    ((expect_two_ports hport (fun i j ↦ l i + r j) (fun i j ↦ add_nonneg (hl _) (hr _))).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hK
  have h (i) : (∑ j, S i j * (l i + r j)) ≤ l i + ∑ j, S i j * r j := by
    simp_rw [mul_add,sum_add_distrib,←sum_mul]
    gcongr; exact mul_le_of_le_one_left (hl i) (hrow i)
  calc
    _ ≤ ∑ i, S a i * (l i + ∑ j, S i j * r j) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hS0 a i)
    _ = _ := by
      simp_rw [mul_add,sum_add_distrib]; apply congrArg (push S l a + ·)
      exact congrFun (Matrix.mulVec_mulVec r S S) a

omit [DecidableEq V] in
lemma square_cap (S : Matrix V V ℝ) (hS0 : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, (∑ j, S i j) ≤ 1)
    (σ : ℝ) (hσ : ∀ i j, S i j ≤ σ) (a b : V) : (S*S) a b ≤ σ := by
  calc
    _ = ∑ i, S a i * S i b := Matrix.mul_apply
    _ ≤ ∑ i, S a i * σ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hσ i b) (hS0 a i)
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_of_le_one_left ((hS0 a b).trans (hσ a b)) (hrow a)

omit [DecidableEq V] in
lemma square_subcol (S : Matrix V V ℝ) (hS0 : ∀ i j, 0 ≤ S i j) (hcol : ∀ i, (∑ j, S j i) ≤ 1)
    (b : V) : (∑ a, (S*S) a b) ≤ 1 := by
  calc
    _ = ∑ i, (∑ a, S a i) * S i b := by simp_rw [Matrix.mul_apply,sum_mul]; rw [sum_comm]
    _ ≤ ∑ i, S i b := sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hS0 i b) (hcol i)
    _ ≤ 1 := hcol b

abbrev Triple (V : Type*) := V × V × V
abbrev Config (V : Type*) := V × Triple V
abbrev CellK (V : Type*) := V → V → Triple V → ℝ
abbrev loc (z : Config V) := z.2.1
abbrev alt (z : Config V) := z.2.2.1
abbrev tip (z : Config V) := z.2.2.2
abbrev slice (Q : V → Triple V → ℝ) (z : Config V) := Q z.1 z.2

lemma pushPort_loc (Q : V → Triple V → ℝ) (i j : V) :
    pushPort (slice Q) loc tip i j = ∑ b, ∑ v, Q b (i,v,j) := by
  classical
  simp [pushPort,sum_filter,Fintype.sum_prod_type,ite_and,loc,tip,slice,sum_ite_irrel]

lemma pushPort_alt (Q : V → Triple V → ℝ) (i j : V) :
    pushPort (slice Q) alt tip i j = ∑ b, ∑ u, Q b (u,i,j) := by
  classical
  simp [pushPort,sum_filter,Fintype.sum_prod_type,ite_and,alt,tip,slice,sum_ite_irrel]

/-- A predicate as a real-valued indicator. -/
noncomputable def mark (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

lemma mark_nonneg (p : Prop) [Decidable p] : 0 ≤ mark p := by rw [mark]; split <;> norm_num

lemma mark_mono_or (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (h : p → q ∨ r) :
    mark p ≤ mark q + mark r := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all [mark]

lemma mark_or_le (p q : Prop) [Decidable p] [Decidable q] : mark (p ∨ q) ≤ mark p + mark q :=
  mark_mono_or _ _ _ id

/-- A row of `Q` after summing its logical partner and three gate vertices. -/
noncomputable def sliceCost (Q : V → Triple V → ℝ) (cost : Config V → ℝ) : ℝ :=
  ∑ b, ∑ r, Q b r * cost (b,r)

omit [DecidableEq V] in
lemma sliceCost_eq (Q : V → Triple V → ℝ) (cost : Config V → ℝ) :
    sliceCost Q cost = ∑ z, slice Q z * cost z := by simp [sliceCost,Fintype.sum_prod_type,slice]

omit [DecidableEq V] in
lemma sliceCost_mono {Q : V → Triple V → ℝ} (hq : ∀ b r, 0 ≤ Q b r) {f g : Config V → ℝ}
    (h : ∀ z, f z ≤ g z) : sliceCost Q f ≤ sliceCost Q g := by
  rw [sliceCost_eq,sliceCost_eq]; exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (h z) (hq _ _)

omit [DecidableEq V] in
@[simp] lemma sliceCost_add (Q : V → Triple V → ℝ) (f g : Config V → ℝ) :
    sliceCost Q (fun z ↦ f z + g z) = sliceCost Q f + sliceCost Q g := by
  simp [sliceCost,mul_add,sum_add_distrib]

/-- The two-port inequalities needed by one slice (both choices of tester). -/
structure HasPorts (Q : V → Triple V → ℝ) (S : Matrix V V ℝ) (a : V) (K : ℝ) : Prop where
  loc : ∀ i j, (∑ b, ∑ v, Q b (i,v,j)) ≤ K * S a i * S i j
  alt : ∀ i j, (∑ b, ∑ u, Q b (u,i,j)) ≤ K * S a i * S i j

/-- The indicator that a label belongs to either tester's marked set. -/
noncomputable def gate [DecidableEq W] (raw : V → V → Finset W) (w : W) (r : Triple V) : ℝ :=
  mark (w ∈ raw r.2.2 r.1 ∪ raw r.2.2 r.2.1)

/-- The union of the two tester records costs just the sum of the two port marginals. -/
theorem gate_slice [DecidableEq W] (Q : V → Triple V → ℝ) (hq : ∀ b r, 0 ≤ Q b r)
    (S : Matrix V V ℝ) (hS0 : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, (∑ j, S i j) ≤ 1)
    (a : V) (K : ℝ) (hK : 0 ≤ K) (hp : HasPorts Q S a K) (raw : V → V → Finset W)
    (w : W) (N : V → Prop) [DecidablePred N] (hloc : ∀ x u, w ∈ raw x u → N x ∨ N u) :
    sliceCost Q (fun z ↦ gate raw w z.2) ≤
      2*K*(push S (fun i ↦ mark (N i)) a + push (S*S) (fun i ↦ mark (N i)) a) := by
  let f (u : Config V → V) (z : Config V) := mark (w ∈ raw (tip z) (u z))
  let L (i : V) := mark (N i)
  have hh (u : Config V → V) (h : ∀ i j, pushPort (slice Q) u tip i j ≤ K*S a i*S i j) :
      sliceCost Q (f u) ≤ K*(push S L a + push (S*S) L a) := by
    rw [sliceCost_eq]; exact port_cost (slice Q) (fun z ↦ hq _ _) u tip S hS0 hrow a K hK h
      (f u) L L (fun i ↦ mark_nonneg _) (fun i ↦ mark_nonneg _)
      (fun z ↦ mark_mono_or _ _ _ (fun hz ↦ (hloc _ _ hz).symm))
  have h1 := hh loc (by intro i j; rw [pushPort_loc]; apply hp.loc)
  have h2 := hh alt (by intro i j; rw [pushPort_alt]; apply hp.alt)
  calc
    _ ≤ sliceCost Q (fun z ↦ f loc z + f alt z) := sliceCost_mono hq
      (fun _ ↦ mark_mono_or _ _ _ mem_union.mp)
    _ = _ := sliceCost_add ..
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by dsimp [L]; ring

/-- Three testers' core positions in the slice, without the logical output. -/
noncomputable def internal (y : V) (r : Triple V) := mark (r.1 = y ∨ r.2.1 = y ∨ r.2.2 = y)

/-- Include the logical output as the fourth tested core position. -/
noncomputable def core (y b : V) (r : Triple V) := mark (b = y ∨ r.1 = y ∨ r.2.1 = y ∨ r.2.2 = y)

/-- Each of the two locations and the tip has an atom bound `K*σ`. -/
theorem internal_slice (Q : V → Triple V → ℝ) (hq : ∀ b r, 0 ≤ Q b r)
    (S : Matrix V V ℝ) (hS0 : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, (∑ j, S i j) ≤ 1)
    (a : V) (K : ℝ) (hK : 0 ≤ K) (hp : HasPorts Q S a K)
    (σ : ℝ) (hσ : ∀ i j, S i j ≤ σ) (y : V) :
    sliceCost Q (fun z ↦ internal y z.2) ≤ 3*K*σ := by
  let atom (i : V) := mark (i=y)
  have hA (T : Matrix V V ℝ) : push T atom a = T a y := by simp [push,atom,mark,mul_ite]
  have h0 (T : Matrix V V ℝ) : push T (fun _ ↦ 0) a = 0 := by simp [push]
  have hl (u : Config V → V) (h : ∀ i j, pushPort (slice Q) u tip i j ≤ K*S a i*S i j) :
      sliceCost Q (fun z ↦ atom (u z)) ≤ K*σ := by
    rw [sliceCost_eq]; refine (port_cost (slice Q) (fun z ↦ hq _ _) u tip S hS0 hrow a K hK h
      (fun z ↦ atom (u z)) atom (fun _ ↦ 0) (fun _ ↦ mark_nonneg _) (by simp)
      (by simp)).trans ?_; rw [h0,hA,add_zero]; exact mul_le_mul_of_nonneg_left (hσ a y) hK
  have hu := hl loc (by intro i j; rw [pushPort_loc]; apply hp.loc)
  have hv := hl alt (by intro i j; rw [pushPort_alt]; apply hp.alt)
  have hx : sliceCost Q (fun z ↦ atom (tip z)) ≤ K*σ := by
    rw [sliceCost_eq]; refine (port_cost (slice Q) (fun z ↦ hq _ _) loc tip S hS0 hrow a K hK
      (by intro i j; rw [pushPort_loc]; apply hp.loc) (fun z ↦ atom (tip z)) (fun _ ↦ 0) atom
      (by simp) (fun _ ↦ mark_nonneg _) (by simp)).trans ?_
    rw [h0,hA,zero_add]; exact mul_le_mul_of_nonneg_left (square_cap S hS0 hrow σ hσ a y) hK
  calc
    _ ≤ sliceCost Q (fun z ↦ atom (loc z) + (atom (alt z) + atom (tip z))) :=
      sliceCost_mono hq (fun z ↦ (mark_or_le ..).trans <| add_le_add (le_refl _) (mark_or_le ..))
    _ = _ := by simp only [sliceCost_add]
    _ ≤ K*σ + (K*σ + K*σ) := add_le_add hu (add_le_add hv hx)
    _ = _ := by ring

/-- Kernel mass after forgetting the triple record; `CellK` is just
`V → V → (V × V × V) → ℝ`. -/
noncomputable def mass (C : CellK V) : Matrix V V ℝ := fun a b ↦ ∑ r, C a b r
noncomputable def rsum (M : Matrix V V ℝ) (a : V) := ∑ b, M a b
noncomputable def csum (M : Matrix V V ℝ) (b : V) := ∑ a, M a b

/-- Forward marked-record marginal from one cell at start `a`. -/
theorem gate_row [DecidableEq W] (C : CellK V) (hC : ∀ a b r, 0 ≤ C a b r)
    (S : Matrix V V ℝ) (hS0 : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, (∑ j, S i j) ≤ 1)
    (a : V) (K : ℝ) (hK : 0 ≤ K) (hp : HasPorts (C a) S a K)
    (raw : V → V → Finset W) (w : W) (N : V → Prop) [DecidablePred N]
    (hloc : ∀ x u, w ∈ raw x u → N x ∨ N u) :
    rsum (mass (C * (fun _ _ r ↦ gate raw w r))) a ≤
      2*K*(push S (fun i ↦ mark (N i)) a + push (S*S) (fun i ↦ mark (N i)) a) :=
  gate_slice (C a) (hC a) S hS0 hrow a K hK hp raw w N hloc

/-- Backward marked-record marginal. Same formula, using reverse-port bounds. -/
theorem gate_col [DecidableEq W] (C : CellK V) (hC : ∀ a b r, 0 ≤ C a b r)
    (S : Matrix V V ℝ) (hS0 : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, (∑ j, S i j) ≤ 1)
    (b : V) (K : ℝ) (hK : 0 ≤ K) (hp : HasPorts (fun a r ↦ C a b r) S b K)
    (raw : V → V → Finset W) (w : W) (N : V → Prop) [DecidablePred N]
    (hloc : ∀ x u, w ∈ raw x u → N x ∨ N u) :
    csum (mass (C * (fun _ _ r ↦ gate raw w r))) b ≤
      2*K*(push S (fun i ↦ mark (N i)) b + push (S*S) (fun i ↦ mark (N i)) b) :=
  gate_slice (fun a r ↦ C a b r) (fun _ _ ↦ hC _ _ _) S hS0 hrow b K hK hp raw w N hloc

/-- Forward core-hit bound, including the logical partner `b`. -/
theorem core_row (C : CellK V) (hC : ∀ a b r, 0 ≤ C a b r) (S : Matrix V V ℝ)
    (hS0 : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, (∑ j, S i j) ≤ 1)
    (a : V) (K : ℝ) (hK : 0 ≤ K) (hp : HasPorts (C a) S a K)
    (σ : ℝ) (hσ : ∀ i j, S i j ≤ σ) (hM : ∀ b, mass C a b ≤ (S*S) a b) (y : V) :
    rsum (mass (C * (fun _ b r ↦ core y b r))) a ≤ (1 + 3*K)*σ := by
  have hb : sliceCost (C a) (fun z ↦ mark (z.1 = y)) ≤ σ := by
    simpa [sliceCost,mass,mark,mul_ite,sum_ite_irrel] using (hM y).trans (square_cap S hS0 hrow σ hσ a y)
  have hi := internal_slice (C a) (hC a) S hS0 hrow a K hK hp σ hσ y
  change sliceCost (C a) (fun z ↦ core y z.1 z.2) ≤ _
  calc
    _ ≤ sliceCost (C a) (fun z ↦ mark (z.1=y) + internal y z.2) :=
      sliceCost_mono (hC a) (fun z ↦ mark_or_le ..)
    _ = _ := sliceCost_add ..
    _ ≤ _ := add_le_add hb hi
    _ = _ := by ring

/-- In a backward core marginal, the logical output is fixed, so it
contributes the indicator `b = y` instead of an atom capped by `σ`. -/
theorem core_col (C : CellK V) (hC : ∀ a b r, 0 ≤ C a b r) (S : Matrix V V ℝ)
    (hS0 : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, (∑ j, S i j) ≤ 1) (hcol : ∀ j, (∑ i, S i j) ≤ 1)
    (b : V) (K : ℝ) (hK : 0 ≤ K) (hp : HasPorts (fun a r ↦ C a b r) S b K)
    (σ : ℝ) (hσ : ∀ i j, S i j ≤ σ) (hM : ∀ a, mass C a b ≤ (S*S) a b) (y : V) :
    csum (mass (C * (fun _ p r ↦ core y p r))) b ≤ 3*K*σ + mark (b=y) := by
  let Q a r := C a b r
  have ht := (sum_le_sum (fun i (_ : i ∈ univ) ↦ hM i)).trans (square_subcol S hS0 hcol b)
  have hb : sliceCost Q (fun _ ↦ mark (b=y)) ≤ mark (b=y) := by
    simpa [Q,sliceCost,←sum_mul,mass] using mul_le_of_le_one_left (mark_nonneg (b=y)) ht
  have hi := internal_slice Q (fun _ _ ↦ hC _ _ _) S hS0 hrow b K hK hp σ hσ y
  change sliceCost Q (fun z ↦ core y b z.2) ≤ _
  calc
    _ ≤ sliceCost Q (fun z ↦ mark (b=y) + internal y z.2) :=
      sliceCost_mono (fun _ _ ↦ hC _ _ _) (fun z ↦ mark_or_le ..)
    _ = _ := sliceCost_add ..
    _ ≤ _ := add_le_add hb hi
    _ = _ := add_comm ..

end E713.PortLight
