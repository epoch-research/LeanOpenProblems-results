import Submission.ESDefs

/-!
# The squarefree generating-function model

A coefficient vector is a function on finite subsets of the host vertices. Multiplication
by a vertex variable acts by erasing that vertex from the index (or giving zero if it
was absent). These operators commute, so the subsemiring that they generate is
commutative. Geometric series in their sums are finite because every erasure lowers
cardinality. All operators and coefficient readouts here are over `ℕ`.
-/

namespace Erdos548.ES

open scoped BigOperators
noncomputable section

namespace Squarefree

abbrev Coeff (W : Type) := Finset W → ℕ
abbrev Op (W : Type) := Module.End ℕ (Coeff W)

variable {W : Type} [DecidableEq W]

/-- The action of a squarefree variable on coefficient vectors. -/
def deletion (a : W) : Op W where
  toFun f s := if a ∈ s then f (s.erase a) else 0
  map_add' f g := by
    funext s
    by_cases h : a ∈ s <;> simp [h]
  map_smul' n f := by
    funext s
    by_cases h : a ∈ s <;> simp [h]

lemma deletion_apply (a : W) (f : Coeff W) (s : Finset W) :
    deletion a f s = if a ∈ s then f (s.erase a) else 0 := rfl

lemma deletion_comm (a b : W) : deletion a * deletion b = deletion b * deletion a := by
  apply LinearMap.ext
  intro f
  funext s
  by_cases hab : a = b
  · subst b; rfl
  have herase : (s.erase a).erase b = (s.erase b).erase a := by
    ext i
    simp only [Finset.mem_erase]
    tauto
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
    simp [Module.End.mul_apply, deletion_apply, Finset.mem_erase, ha, hb, hab, Ne.symm hab, herase]

def generated (W : Type) [DecidableEq W] : Subsemiring (Op W) :=
  Subsemiring.closure (Set.range (deletion (W := W)))

abbrev R (W : Type) [DecidableEq W] := ↥(generated W)

open scoped IsMulCommutative in
instance : CommSemiring (R W) := by
  letI : IsMulCommutative (generated W) := Subsemiring.isMulCommutative_closure (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact deletion_comm a b)
  infer_instance

/-- The generator corresponding to one vertex. -/
def X (a : W) : R W := ⟨deletion a, Subsemiring.subset_closure ⟨a, rfl⟩⟩

def act (A : R W) (f : Coeff W) : Coeff W := A.val f

def read (f : Coeff W) (s : Finset W) : R W →+ ℕ where
  toFun A := act A f s
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ext {A B : R W} (h : ∀ f s, act A f s = act B f s) : A = B :=
  Subtype.ext (LinearMap.ext fun f => funext (h f))

lemma act_zero (f : Coeff W) (s : Finset W) : act (0 : R W) f s = 0 := rfl
lemma act_one (f : Coeff W) (s : Finset W) : act (1 : R W) f s = f s := rfl
lemma act_add (A B : R W) (f : Coeff W) (s : Finset W) :
    act (A + B) f s = act A f s + act B f s := rfl
lemma act_mul (A B : R W) (f : Coeff W) : act (A * B) f = act A (act B f) := rfl
lemma act_X (a : W) (f : Coeff W) (s : Finset W) :
    act (X a) f s = if a ∈ s then f (s.erase a) else 0 := rfl
lemma act_sum {ι : Type} (t : Finset ι) (A : ι → R W) (f : Coeff W) (s : Finset W) :
    act (∑ i ∈ t, A i) f s = ∑ i ∈ t, act (A i) f s := map_sum (read f s) _ _

lemma sq_zero (a : W) : X a * X a = 0 := by
  apply ext
  intro f s
  simp only [act_mul, act_X, act_zero]
  split_ifs <;> simp_all

/-- Sum of the variables in an allowed set of vertices. -/
def U (t : Finset W) : R W := ∑ a ∈ t, X a

lemma act_U (t : Finset W) (f : Coeff W) (s : Finset W) :
    act (U t) f s = ∑ a ∈ t, if a ∈ s then f (s.erase a) else 0 := by
  simp only [U, act_sum, act_X]

lemma pow_U_vanish (t : Finset W) (k : ℕ) (f : Coeff W) (s : Finset W) (hs : s.card < k) :
    act (U t ^ k) f s = 0 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', act_mul, act_U]
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with ha
    · apply ih
      have := Finset.card_erase_lt_of_mem ha
      omega
    · rfl

variable [Fintype W]

lemma pow_U_nil (t : Finset W) : U t ^ (Fintype.card W + 1) = 0 := by
  apply ext
  intro f s
  exact pow_U_vanish _ _ _ _ (Nat.lt_succ_of_le (Finset.card_le_univ s))

/-- Finite geometric series on the allowed variables. -/
def series (t : Finset W) : R W := ∑ j ∈ Finset.range (Fintype.card W + 1), U t ^ j

lemma series_eq (t : Finset W) : series t = 1 + U t * series t := by
  calc
    series t = ∑ j ∈ Finset.range ((Fintype.card W + 1) + 1), U t ^ j := by
      rw [Finset.sum_range_succ, pow_U_nil, add_zero, series]
    _ = 1 + U t * series t := geom_sum_succ.trans (add_comm _ _)

def D : R W := series Finset.univ

def nonNeighbors (G : SimpleGraph W) (a : W) : Finset W := by
  classical exact Finset.univ.filter (fun b => ¬G.Adj a b)

def C (G : SimpleGraph W) (a : W) : R W := series (nonNeighbors G a)

lemma U_split (G : SimpleGraph W) (a : W) :
    U Finset.univ = U (nonNeighbors G a) + N G X a := by
  classical
  rw [U, U, nonNeighbors, Finset.sum_filter, N, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : G.Adj a b <;> simp [h]

lemma D_eq : D (W := W) = 1 + U Finset.univ * D := series_eq _

omit [Fintype W] in
/-- Cancellation is valid here because all operator values are natural numbers. -/
private lemma cancel {A B E : R W} (h : A + E = B + E) : A = B :=
  ext fun f s => Nat.add_right_cancel (congrArg (fun T => act T f s) h)

lemma laws (G : SimpleGraph W) : Laws G X (C G) D := by
  refine ⟨D_eq, fun a => ?_⟩
  let V := U (nonNeighbors G a)
  have hc : C G a = 1 + V * C G a := series_eq _
  have hd : D = 1 + (V + N G X a) * D := by rw [← U_split]; exact D_eq
  apply cancel (E := D * C G a * V)
  calc
    D + D * C G a * V = D * (1 + V * C G a) := by ring
    _ = D * C G a := congrArg (D * ·) hc.symm
    _ = (1 + (V + N G X a) * D) * C G a := congrArg (· * C G a) hd
    _ = C G a + D * C G a * N G X a + D * C G a * V := by ring

/-- Reading the resolvent identity at a subset gives a recurrence on proper subsets. -/
lemma act_D (f : Coeff W) (s : Finset W) :
    act D f s = f s + ∑ a ∈ s, act D f (s.erase a) := by
  have h := congrArg (fun A => act A f s) (D_eq (W := W))
  simpa only [act_add, act_one, act_mul, act_U, Finset.sum_ite_mem, Finset.univ_inter] using h

/-- The coefficient vector of the empty monomial. -/
def delta (s : Finset W) : ℕ := if s = ∅ then 1 else 0

lemma D_delta (s : Finset W) : act D delta s = s.card.factorial := by
  induction s using Finset.eraseInduction with
  | H s ih =>
    rw [act_D]
    have hs : (∑ a ∈ s, act D delta (s.erase a)) = s.card * (s.card - 1).factorial :=
      Finset.sum_const_nat fun a ha => by rw [ih a ha, Finset.card_erase_of_mem ha]
    rw [hs]
    by_cases h : s = ∅
    · subst s; simp [delta]
    · simp [delta, h, Nat.mul_factorial_pred (Finset.card_eq_zero.not.mpr h)]

lemma D_sq_delta (s : Finset W) : act (D ^ 2) delta s = (s.card + 1).factorial := by
  induction s using Finset.eraseInduction with
  | H s ih =>
    have h : act (D ^ 2) delta s = act D delta s + ∑ a ∈ s, act (D ^ 2) delta (s.erase a) := by
      simpa only [pow_two, act_mul] using act_D (act D delta) s
    have hs : (∑ a ∈ s, act (D ^ 2) delta (s.erase a)) = s.card * s.card.factorial :=
      Finset.sum_const_nat fun a ha => by rw [ih a ha, Finset.card_erase_add_one ha]
    rw [h, hs, D_delta, Nat.factorial_succ]
    ring

/-- Coefficient of the full vertex set after acting on the empty monomial. -/
def top : R W →+ ℕ := read delta Finset.univ

lemma top_D : top (D (W := W)) = (Fintype.card W).factorial := by
  change act D delta (Finset.univ : Finset W) = _
  rw [D_delta, Finset.card_univ]

lemma top_pair (a b : W) (hab : a ≠ b) :
    top (D ^ 2 * (X a * X b)) = (Fintype.card W - 1).factorial := by
  change act (D ^ 2 * (X a * X b)) delta Finset.univ = _
  rw [mul_comm (D ^ 2)]
  have hb : b ∈ (Finset.univ : Finset W).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  simp only [act_mul, act_X, Finset.mem_univ, if_true, hb, D_sq_delta,
    Finset.card_erase_add_one hb, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

lemma top_edge (G : SimpleGraph W) :
    top (D ^ 2 * edgePoly G X) = 2 * G.edgeSet.ncard * (Fintype.card W - 1).factorial := by
  classical
  have row (a : W) : top (D ^ 2 * (X a * N G X a)) =
      G.degree a * (Fintype.card W - 1).factorial := by
    calc
      _ = ∑ b, if G.Adj a b then (Fintype.card W - 1).factorial else 0 := by
        simp only [N, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : G.Adj a b
        · simp only [if_pos h, top_pair a b h.ne]
        · simp [h]
      _ = _ := by
        rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, G.card_neighborFinset_eq_degree]
  simp only [edgePoly, Finset.mul_sum, map_sum, row, ← Finset.sum_mul,
    G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card, Set.fintypeCard_eq_ncard]

end Squarefree

/-- The squarefree model over the naturals, for an arbitrary finite host graph. -/
noncomputable def buildModel {W : Type} [Fintype W] (G : SimpleGraph W) : Model G := by
  classical
  exact {
    R := Squarefree.R W
    X := Squarefree.X
    C := Squarefree.C G
    D := Squarefree.D
    laws := Squarefree.laws G
    sq_zero := Squarefree.sq_zero
    top := Squarefree.top
    top_D := Squarefree.top_D
    top_edge := Squarefree.top_edge G
  }

end
end Erdos548.ES
