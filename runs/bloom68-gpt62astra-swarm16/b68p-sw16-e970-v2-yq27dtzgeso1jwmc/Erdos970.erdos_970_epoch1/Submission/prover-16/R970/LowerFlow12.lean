import Mathlib

/-! # Finite tilted lower flow on ordered edge histories

`S` can be the subtype of regular states and `C := ℕ × ℕ`. Only `children x`
are ever followed; the value of `next x a` off that finite set is irrelevant.
The probability kernel is derived, not a stochastic normalization assumption.
The output of a policy is a finset of lists, not a sum over complete trajectories.
-/
namespace LowerFlow12
open Finset Real
open scoped Classical
noncomputable section
variable {S C : Type*}

structure Flow (S C : Type*) where
  children : S → Finset C
  next : S → C → S
  wt : C → ℝ
  Y : S → ℝ
  t : S → ℝ
  phi : S → ℝ
  wt_nn : ∀ a, 0 ≤ wt a
  Y_pos : ∀ x, 0 < Y x
  t_pos : ∀ x, 0 < t x
  phi_pos : ∀ x, 0 < phi x
  phi_cap : ∀ x, phi x ≤ (Y x)^2 / t x
  subflow : ∀ x, phi x ≤ ∑ a ∈ children x, wt a * phi (next x a)
  advance : ∀ x, ∀ a ∈ children x, Y x + 1 ≤ Y (next x a)
  triple : ∀ x, ∀ a ∈ children x, Y (next x a) ≤ 3 * Y x
  inc : ∀ x, ∀ a ∈ children x, Y (next x a) - Y x ≤ 2 * t (next x a)
  mono_t : ∀ x, ∀ a ∈ children x, t x ≤ t (next x a)

variable (D : Flow S C)
namespace Flow

def K (x : S) := ∑ a ∈ D.children x, D.wt a * D.phi (D.next x a)
def edge (x : S) (a : C) := D.wt a * D.phi (D.next x a) / D.K x
lemma K_pos (x : S) : 0 < D.K x := (D.phi_pos x).trans_le (D.subflow x)
lemma edge_nn (x : S) (a : C) : 0 ≤ D.edge x a :=
  div_nonneg (mul_nonneg (D.wt_nn _) (D.phi_pos _).le) (D.K_pos _).le
lemma sum_edge (x : S) : ∑ a ∈ D.children x, D.edge x a = 1 := by
  simp only [edge, ← sum_div]; exact div_self (D.K_pos _).ne'
lemma edge_dom (x : S) (a : C) : D.edge x a * D.phi x ≤ D.wt a * D.phi (D.next x a) := by
  calc _ ≤ D.edge x a * D.K x := mul_le_mul_of_nonneg_left (D.subflow x) (D.edge_nn ..)
       _ = _ := div_mul_cancel₀ _ (D.K_pos _).ne'

def last (D : Flow S C) (x : S) : List C → S
  | [] => x
  | a :: w => D.last (D.next x a) w

def Valid (D : Flow S C) (x : S) : List C → Prop
  | [] => True
  | a :: w => a ∈ D.children x ∧ D.Valid (D.next x a) w

lemma last_append (x : S) (u v : List C) : D.last x (u ++ v) = D.last (D.last x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih _

lemma valid_append (x : S) (u v : List C) : D.Valid x (u ++ v) ↔ D.Valid x u ∧ D.Valid (D.last x u) v := by
  induction u generalizing x with
  | nil => simp [Valid,last]
  | cons a u ih => simp [Valid,last,ih,and_assoc]

def raw (D : Flow S C) : List C → ℝ
  | [] => 1
  | a :: w => D.wt a * D.raw w

def prob (D : Flow S C) (x : S) : List C → ℝ
  | [] => 1
  | a :: w => D.edge x a * D.prob (D.next x a) w

lemma raw_eq_prod (w : List C) : D.raw w = (w.map D.wt).prod := by
  induction w with | nil => rfl | cons _ _ ih => simp [raw,ih]
lemma prob_nn (x : S) (w : List C) : 0 ≤ D.prob x w := by
  induction w generalizing x with | nil => exact zero_le_one | cons a w ih => exact mul_nonneg (D.edge_nn ..) (ih _)

/-- The lower tilt dominates the normalized path cost at every length. -/
theorem prob_dom (x : S) (w : List C) : D.prob x w * D.phi x ≤ D.raw w * D.phi (D.last x w) := by
  induction w generalizing x with
  | nil => simp [prob,raw,last]
  | cons a w ih =>
    simp only [prob,raw,last]
    calc _ = (D.edge x a * D.phi x) * D.prob (D.next x a) w := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (D.edge_dom ..) (D.prob_nn ..)
         _ = D.wt a * (D.prob (D.next x a) w * D.phi (D.next x a)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (ih _) (D.wt_nn _)
         _ = _ := by ring

end Flow

/-- Prefix each family with its distinct first decision. No cardinality or product multiplicity loss. -/
def consUnion (s : Finset C) (f : C → Finset (List C)) := s.biUnion fun a => (f a).image (a :: ·)
@[simp] lemma nil_not_consUnion (s : Finset C) (f : C → Finset (List C)) : [] ∉ consUnion s f := by
  simp [consUnion]
@[simp] lemma cons_mem_consUnion (s : Finset C) (f : C → Finset (List C)) (a : C) (w : List C) :
    a :: w ∈ consUnion s f ↔ a ∈ s ∧ w ∈ f a := by simp [consUnion]
lemma sum_consUnion (s : Finset C) (f : C → Finset (List C)) (g : List C → ℝ) :
    ∑ w ∈ consUnion s f, g w = ∑ a ∈ s, ∑ w ∈ f a, g (a::w) := by
  rw [consUnion, sum_biUnion]; swap
  · intro a _ b _ hab; apply disjoint_left.mpr; rintro _ ha hb
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    obtain ⟨u,_,h⟩ := mem_image.mp hb
    exact hab (List.cons.inj h).1.symm
  exact sum_congr rfl fun a _ => sum_image List.cons_injective.injOn

namespace Flow

def words (D : Flow S C) : ℕ → S → Finset (List C)
  | 0,_ => {[]}
  | n+1,x => consUnion (D.children x) (fun a => D.words n (D.next x a))
lemma mem_words (n : ℕ) (x : S) (w : List C) : w ∈ D.words n x ↔ w.length = n ∧ D.Valid x w := by
  induction n generalizing x w with
  | zero => cases w <;> simp [words,Valid]
  | succ n ih => cases w <;> simp [words,Valid,ih]; tauto

/-- Finite expectation on the actual m-step kernel. -/
def E (n : ℕ) (x : S) (f : List C → ℝ) := ∑ w ∈ D.words n x, D.prob x w * f w
lemma E_succ (n : ℕ) (x : S) (f : List C → ℝ) :
    D.E (n+1) x f = ∑ a ∈ D.children x, D.edge x a * D.E n (D.next x a) (fun w => f (a::w)) := by
  simp only [E,words,sum_consUnion,prob,mul_sum,mul_assoc]
lemma E_const (n : ℕ) (x : S) (v : ℝ) : D.E n x (fun _ => v) = v := by
  induction n generalizing x with
  | zero => simp [E,words,prob]
  | succ n ih => simp only [E_succ,ih,←sum_mul,D.sum_edge,one_mul]
lemma E_mono (n : ℕ) (x : S) {f g : List C → ℝ} (h : ∀ w ∈ D.words n x, f w ≤ g w) :
    D.E n x f ≤ D.E n x g := sum_le_sum (fun _w hw => mul_le_mul_of_nonneg_left (h _ hw) (D.prob_nn ..))
lemma E_mul (n : ℕ) (x : S) (f : List C → ℝ) (d : ℝ) :
    D.E n x f * d = D.E n x (fun w => f w * d) := by simp only [E,sum_mul,mul_assoc]
lemma E_compl (n : ℕ) (x : S) (f : List C → ℝ) :
    D.E n x (fun w => 1-f w) = 1-D.E n x f := by
  have h := D.E_const n x 1
  simp only [E,mul_one] at h; simp only [E,mul_sub,mul_one,sum_sub_distrib,h]
lemma E_nonneg (n : ℕ) (x : S) {f : List C → ℝ} (h : ∀ w ∈ D.words n x, 0 ≤ f w) : 0 ≤ D.E n x f := by
  simpa only [E_const] using D.E_mono n x (f:=fun _ => 0) h

/-- `q` uses *all* children at every step; filtering only defines the success event. -/
def q (m : ℕ) (mark : S → List C → Prop) (x : S) := D.E m x fun w => if mark x w then 1 else 0
lemma q_eq_sum (m : ℕ) (mark : S → List C → Prop) (x : S) :
    D.q m mark x = ∑ w ∈ (D.words m x).filter (mark x), D.prob x w := by
  simp only [q,E,sum_filter]; apply sum_congr rfl; intro w _; split_ifs <;> ring

end Flow

/-- A policy. Evaluation descends only along the finite `children` of the current state.
`pay` flags one reward at THIS node, including at intermediate nodes and stop nodes. -/
inductive Tree (C : Type*) where
  | stop (pay : Bool)
  | fork (pay : Bool) (go : C → Tree C)

namespace Flow

def codes (D : Flow S C) (x : S) : Tree C → Finset (List C)
  | .stop b => if b then {[]} else ∅
  | .fork b go => (if b then {[]} else ∅) ∪ consUnion (D.children x) (fun a => D.codes (D.next x a) (go a))

def gain (D : Flow S C) (x : S) : Tree C → ℝ
  | .stop b => if b then (D.phi x)⁻¹ else 0
  | .fork b go => (if b then (D.phi x)⁻¹ else 0) + ∑ a ∈ D.children x, D.edge x a * D.gain (D.next x a) (go a)

lemma gain_nn (T : Tree C) (x : S) : 0 ≤ D.gain x T := by
  induction T generalizing x with
  | stop b => cases b <;> simp [gain,(D.phi_pos _).le]
  | fork b go ih =>
    have h := sum_nonneg (s:=D.children x) (f:=fun a => D.edge x a * D.gain (D.next x a) (go a))
      (fun a _ => mul_nonneg (D.edge_nn ..) (ih a _))
    cases b <;> simp [gain] <;> first | exact h | exact add_nonneg (inv_nonneg.mpr (D.phi_pos _).le) h

lemma valid_of_codes (T : Tree C) (x : S) {w : List C} (h : w ∈ D.codes x T) : D.Valid x w := by
  induction T generalizing x w with
  | stop b => cases b <;> simp_all [codes,Valid]
  | fork b go ih =>
    cases w with
    | nil => trivial
    | cons a w =>
      have hw : a ∈ D.children x ∧ w ∈ D.codes (D.next x a) (go a) := by cases b <;> simpa [codes] using h
      exact ⟨hw.1,ih _ _ hw.2⟩

/-- Marginal-prefix bridge: normalized expected accumulated reward is paid exactly once per
ordered prefix, regardless of how many possible continuations it has. -/
theorem gain_eq_codes (T : Tree C) (x : S) :
    D.gain x T = ∑ w ∈ D.codes x T, D.prob x w * (D.phi (D.last x w))⁻¹ := by
  induction T generalizing x with
  | stop b => cases b <;> simp [gain,codes,prob,last]
  | fork b go ih =>
    cases b <;> simp [gain,codes,sum_insert,nil_not_consUnion,sum_consUnion,prob,last,ih,mul_sum,mul_assoc]

/-- Distinct prefix mass, without a loss growing with the length. -/
theorem prefix_bridge (T : Tree C) (x : S) :
    D.phi x * D.gain x T ≤ ∑ w ∈ D.codes x T, D.raw w := by
  rw [D.gain_eq_codes,mul_sum]; apply sum_le_sum; intro w _
  have h := (div_le_iff₀ (D.phi_pos (D.last x w))).2 (D.prob_dom x w)
  simpa only [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using h

/-- Complete `n` actual edges then evaluate `k` on the *chronological* decisions. -/
def block (D : Flow S C) : ℕ → S → ((z : S) → List C → Tree C) → Tree C
  | 0,x,k => k x []
  | n+1,x,k => .fork false fun a => D.block n (D.next x a) (fun z w => k z (a :: w))
lemma gain_block (n : ℕ) (x : S) (k : S → List C → Tree C) :
    D.gain x (D.block n x k) = D.E n x (fun w => D.gain (D.last x w) (k (D.last x w) w)) := by
  induction n generalizing x k with
  | zero => simp [block,E,words,prob,last]
  | succ n ih => simp only [block,gain,Bool.false_eq_true,if_false,zero_add,E_succ,last,ih]
lemma mem_codes_block (n : ℕ) (x : S) (k : S → List C → Tree C) {w : List C}
    (h : w ∈ D.codes x (D.block n x k)) :
    ∃ u ∈ D.words n x, ∃ v ∈ D.codes (D.last x u) (k (D.last x u) u), w = u ++ v := by
  induction n generalizing x k w with
  | zero => exact ⟨[],by simp [words],w,h,rfl⟩
  | succ n ih =>
    cases w with
    | nil => simp [block,codes] at h
    | cons a w =>
      simp only [block,codes,Bool.false_eq_true,if_false,empty_union,cons_mem_consUnion] at h
      obtain ⟨u,hu,v,hv,he⟩ := ih _ _ h.2
      exact ⟨a::u,by simp [words,h.1,hu],v,hv,by simp [he]⟩

end Flow
end
end LowerFlow12
