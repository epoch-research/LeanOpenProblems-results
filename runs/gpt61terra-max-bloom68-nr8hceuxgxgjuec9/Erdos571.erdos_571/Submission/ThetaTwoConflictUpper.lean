import Submission.EdgeConflict
import Submission.ThetaFamilyTwo
import Submission.SquareUpper

/-!
# Edge-conflict-robust upper bound for two-edge theta graphs

For arbitrary symmetric locally bounded relations on physical host edges,
we prove the sharp exponent `3/2` for every fixed number of branches.  The
proof counts clean two-walks and uses a bounded-degree independent-set
selection on the common neighbors of each endpoint pair.  In particular,
no global bound on the number of edges conflicting with a fixed edge is
assumed.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped BigOperators Classical

namespace E571ThetaTwoConflict

open E571EdgeConflict E571CompleteBipartiteUpper

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (R : Sym2 V → Sym2 V → Prop)

/-- The two edges of the branch with endpoints `a,b` and center `z`. -/
def endpoint (a b : V) (i : Bool) : V := if i then b else a

def armEdge (a b z : V) (i : Bool) : Sym2 V := s(endpoint a b i, z)

@[simp] theorem armEdge_false (a b z : V) : armEdge a b z false = s(a,z) := rfl
@[simp] theorem armEdge_true (a b z : V) : armEdge a b z true = s(b,z) := rfl

/-- Simple and internally edge-clean 2-paths with the given endpoints. -/
noncomputable def cleanCenters (a b : V) : Finset V :=
  ((G.neighborFinset a) ∩ (G.neighborFinset b)).filter fun z =>
    a ≠ b ∧ ¬ R s(a,z) s(b,z)

@[simp] theorem mem_cleanCenters {a b z : V} :
    z ∈ cleanCenters G R a b ↔
      G.Adj a z ∧ G.Adj b z ∧ a ≠ b ∧ ¬ R s(a,z) s(b,z) := by
  simp [cleanCenters, and_assoc]

/-- Two candidate arms interfere if any of their four edge pairs conflicts. -/
def armConflict (a b z w : V) : Prop :=
  ∃ i j : Bool, R (armEdge a b z i) (armEdge a b w j)

theorem armConflict_symm (hsym : Std.Symm R) (a b : V) :
    Std.Symm (armConflict R a b) :=
  ⟨fun _ _ ⟨i,j,h⟩ => ⟨j,i,hsym.symm _ _ h⟩⟩

/-- For a fixed clean arm, at most `4q` other common-neighbor arms can
conflict with it.  This uses the local bound at *each endpoint*; the
relation need not be globally bounded. -/
theorem card_conflicting_centers_le (q : ℕ) (hlocal : LocallyBounded G R q)
    (a b z : V) (hz : z ∈ cleanCenters G R a b) :
    ((cleanCenters G R a b).filter (armConflict R a b z)).card ≤ 4*q := by
  classical
  let W := cleanCenters G R a b
  let B (ij : Bool × Bool) : Finset V :=
    (G.neighborFinset (endpoint a b ij.2)).filter fun w =>
      R (armEdge a b z ij.1) s(endpoint a b ij.2,w)
  have hedge (i : Bool) : armEdge a b z i ∈ G.edgeSet := by
    have hz' := (mem_cleanCenters G R).mp hz
    cases i
    · simpa [armEdge, endpoint] using ((G.mem_edgeSet).mpr hz'.1)
    · simpa [armEdge, endpoint] using ((G.mem_edgeSet).mpr hz'.2.1)
  have hB (ij : Bool × Bool) : (B ij).card ≤ q := by
    exact hlocal (armEdge a b z ij.1) (hedge ij.1) (endpoint a b ij.2)
  have hsub : W.filter (armConflict R a b z) ⊆ (univ : Finset (Bool × Bool)).biUnion B := by
    intro w hw
    obtain ⟨hwW, i, j, hij⟩ := Finset.mem_filter.mp hw
    have hw' := (mem_cleanCenters G R).mp hwW
    refine Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · apply (G.mem_neighborFinset _ _).mpr
      cases j
      · simpa [endpoint] using hw'.1
      · simpa [endpoint] using hw'.2.1
    · exact hij
  calc
    _ ≤ ((univ : Finset (Bool × Bool)).biUnion B).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Bool × Bool)).card * q :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun ij _ => hB ij)
    _ = 4*q := by simp [Fintype.card_prod]

/-- A clean collection of arms gives a clean non-induced copy of `K_{2,p}`.
All edge comparisons, including the two edges within one arm, are checked. -/
theorem clean_K_of_arms (p : ℕ) (a b : V) (z : Fin p → V)
    (hab : a ≠ b) (hinj : Function.Injective z)
    (hz : ∀ i, z i ∈ cleanCenters G R a b)
    (hsym : Std.Symm R)
    (hinter : ∀ i j, i ≠ j → ¬ armConflict R a b (z i) (z j)) :
    CleanCopy (K 2 p) G R := by
  classical
  let root : Fin 2 → V := ![a,b]
  let f : Fin 2 ⊕ Fin p → V := Sum.elim root z
  have hroot : Function.Injective root := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [root]
  have hdisj : ∀ i j, root i ≠ z j := by
    intro i j
    have h := (mem_cleanCenters G R).mp (hz j)
    fin_cases i <;> simp_all [root, h.1.ne, h.2.1.ne]
  have hf_inj : Function.Injective f := Sum.elim_injective.mpr ⟨hroot, hinj, hdisj⟩
  have hf_adj : ∀ x y, (K 2 p).Adj x y → G.Adj (f x) (f y) := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [K] at hxy
      | inr j =>
        have h := (mem_cleanCenters G R).mp (hz j)
        fin_cases i <;> simp_all [f, root]
    | inr i =>
      cases y with
      | inl j =>
        have h := (mem_cleanCenters G R).mp (hz i)
        fin_cases j <;> simp_all [f, root, G.adj_comm]
      | inr j => simp [K] at hxy
  let copy : SimpleGraph.Copy (K 2 p) G := ⟨⟨f, fun {x y} h => hf_adj x y h⟩, hf_inj⟩
  have hshape {x y : Fin 2 ⊕ Fin p} (hxy : (K 2 p).Adj x y) :
      ∃ i : Fin p, ∃ j : Bool, s(f x, f y) = armEdge a b (z i) j := by
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [K] at hxy
      | inr j =>
        fin_cases i
        · exact ⟨j, false, rfl⟩
        · exact ⟨j, true, rfl⟩
    | inr i =>
      cases y with
      | inl j =>
        fin_cases j
        · exact ⟨i, false, Sym2.eq_swap⟩
        · exact ⟨i, true, Sym2.eq_swap⟩
      | inr j => simp [K] at hxy
  refine ⟨copy, ?_⟩
  intro x y u v hxy huv hne
  change s(f x, f y) ≠ s(f u, f v) at hne
  change ¬ R s(f x, f y) s(f u, f v)
  obtain ⟨i,j,he⟩ := hshape hxy
  obtain ⟨i',j',he'⟩ := hshape huv
  rw [he, he'] at hne ⊢
  by_cases hii : i = i'
  · subst i'
    have hgood := (mem_cleanCenters G R).mp (hz i)
    cases j <;> cases j'
    · exact (hne rfl).elim
    · simpa using hgood.2.2.2
    · intro h
      exact hgood.2.2.2 (hsym.symm _ _ h)
    · exact (hne rfl).elim
  · intro h
    exact hinter i i' hii ⟨j,j',h⟩

/-- More than `(p-1)(4q+1)` internally clean arms with the same distinct
endpoints force an actual clean theta copy. -/
theorem theta_of_many_clean_centers (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hlocal : LocallyBounded G R q) (a b : V)
    (hlarge : (p-1)*(4*q+1) < (cleanCenters G R a b).card) :
    CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G R := by
  classical
  let W := cleanCenters G R a b
  have hlocalW : ∀ z ∈ W, (W.filter (armConflict R a b z)).card ≤ 4*q := by
    intro z hz
    exact card_conflicting_centers_le G R q hlocal a b z hz
  obtain ⟨S, hSW, hScard, hSfree⟩ :=
    exists_independent_subset W (armConflict R a b) (4*q) p
      (armConflict_symm R hsym a b) hlocalW hp hlarge
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  let e : Fin p ≃ ↥T := (Finset.equivFinOfCardEq hTcard).symm
  let z : Fin p → V := fun i => (e i).val
  have hzinj : Function.Injective z := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hzT (i : Fin p) : z i ∈ T := (e i).property
  have hzW (i : Fin p) : z i ∈ W := hSW (hTS (hzT i))
  have hab : a ≠ b := by
    obtain ⟨i⟩ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
    exact ((mem_cleanCenters G R).mp (hzW i)).2.2.1
  have hinter : ∀ i j, i ≠ j → ¬ armConflict R a b (z i) (z j) := by
    intro i j hij
    exact hSfree (z i) (hTS (hzT i)) (z j) (hTS (hzT j))
      (fun h => hij (hzinj h))
  have hK := clean_K_of_arms G R p a b z hab hzinj hzW hsym hinter
  exact cleanCopy_of_copy (E571ThetaFamily.thetaTwoIso p).toCopy hK

/-- A clean-theta-free host has bounded numbers of individually clean
2-paths between every ordered pair of endpoints. -/
theorem card_cleanCenters_le (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hlocal : LocallyBounded G R q)
    (hfree : ¬ CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G R) (a b : V) :
    (cleanCenters G R a b).card ≤ (p-1)*(4*q+1) := by
  by_contra h
  exact hfree (theta_of_many_clean_centers G R p q hp hsym hlocal a b (by omega))

/-- Ordered, non-returning and internally edge-clean two-walks through `w`. -/
noncomputable def cleanPairs (w : V) : Finset (V × V) :=
  univ.filter fun ab =>
    G.Adj ab.1 w ∧ G.Adj ab.2 w ∧ ab.1 ≠ ab.2 ∧ ¬ R s(ab.1,w) s(ab.2,w)

/-- The admissible second endpoints after fixing the center and first endpoint. -/
noncomputable def secondChoices (w a : V) : Finset V :=
  (G.neighborFinset w).filter fun b => a ≠ b ∧ ¬ R s(a,w) s(b,w)

/-- At most `q` choices create an internal edge conflict, and at most one
returns to the first endpoint. -/
theorem degree_le_choices_add (q : ℕ) (hlocal : LocallyBounded G R q)
    (w a : V) (ha : a ∈ G.neighborFinset w) :
    G.degree w ≤ (secondChoices G R w a).card + (q+1) := by
  classical
  let N := G.neighborFinset w
  let Bad : Finset V := N.filter fun b => R s(a,w) s(w,b)
  have haw : G.Adj a w := ((G.mem_neighborFinset w a).mp ha).symm
  have hBad : Bad.card ≤ q := hlocal s(a,w) ((G.mem_edgeSet).mpr haw) w
  let P : V → Prop := fun b => a ≠ b ∧ ¬ R s(a,w) s(b,w)
  have hsub : N.filter (fun b => ¬ P b) ⊆ insert a Bad := by
    intro b hb
    obtain ⟨hbN, hbnot⟩ := Finset.mem_filter.mp hb
    by_cases hab : a = b
    · subst b
      exact Finset.mem_insert_self _ _
    · have hR : R s(a,w) s(b,w) := by
        by_contra hn
        exact hbnot ⟨hab, hn⟩
      apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨hbN, ?_⟩
      rw [show s(w,b) = s(b,w) from Sym2.eq_swap]
      exact hR
  have hnot : (N.filter (fun b => ¬ P b)).card ≤ q+1 := by
    calc
      _ ≤ (insert a Bad).card := Finset.card_le_card hsub
      _ ≤ Bad.card+1 := Finset.card_insert_le _ _
      _ ≤ q+1 := Nat.add_le_add_right hBad 1
  have hpart := Finset.card_filter_add_card_filter_not (s := N) P
  have hN : N.card = G.degree w := G.card_neighborFinset_eq_degree w
  change (secondChoices G R w a).card + (N.filter fun b => ¬ P b).card = N.card at hpart
  omega

/-- Counting clean ordered pairs through their first endpoint. -/
theorem card_cleanPairs_eq_sum (w : V) :
    (cleanPairs G R w).card =
      ∑ a ∈ G.neighborFinset w, (secondChoices G R w a).card := by
  classical
  simp only [cleanPairs, Finset.card_filter, Fintype.sum_prod_type]
  rw [G.neighborFinset_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : G.Adj w a
  · simp only [ha, if_true, secondChoices, Finset.card_filter, G.neighborFinset_eq_filter,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : G.Adj w b
    · simp [G.adj_comm, ha, hb]
    · simp [G.adj_comm, hb]
  · simp only [ha, if_false]
    apply Finset.sum_eq_zero
    intro b _
    simp [G.adj_comm, ha]

/-- The two-walk loss at each center is at most `(q+1) degree`. -/
theorem degree_sq_le_cleanPairs_add (q : ℕ) (hlocal : LocallyBounded G R q) (w : V) :
    (G.degree w)^2 ≤ (cleanPairs G R w).card + (q+1)*G.degree w := by
  classical
  have hsum : (∑ a ∈ G.neighborFinset w, G.degree w) ≤
      ∑ a ∈ G.neighborFinset w, ((secondChoices G R w a).card + (q+1)) := by
    exact Finset.sum_le_sum (fun a ha => degree_le_choices_add G R q hlocal w a ha)
  calc
    (G.degree w)^2 = ∑ a ∈ G.neighborFinset w, G.degree w := by simp [pow_two]
    _ ≤ ∑ a ∈ G.neighborFinset w, ((secondChoices G R w a).card + (q+1)) := hsum
    _ = (cleanPairs G R w).card + (q+1)*G.degree w := by
      simp [Finset.sum_add_distrib, ← card_cleanPairs_eq_sum, Nat.mul_comm]

/-- Double-count all clean ordered 2-paths by their center and by their
ordered endpoints. -/
theorem sum_cleanPairs_eq_sum_cleanCenters :
    (∑ w : V, (cleanPairs G R w).card) =
      ∑ ab : V × V, (cleanCenters G R ab.1 ab.2).card := by
  classical
  let P (w : V) (ab : V × V) : Prop :=
    G.Adj ab.1 w ∧ G.Adj ab.2 w ∧ ab.1 ≠ ab.2 ∧ ¬ R s(ab.1,w) s(ab.2,w)
  calc
    _ = ∑ w : V, ∑ ab : V × V, if P w ab then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      change ((univ : Finset (V × V)).filter (P w)).card = _
      exact Finset.card_filter _ _
    _ = ∑ ab : V × V, ∑ w : V, if P w ab then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ab _
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [P, cleanCenters, and_assoc]

/-- All clean two-walks together are bounded by the number of ordered
endpoint pairs times the packing threshold. -/
theorem sum_cleanPairs_le (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hlocal : LocallyBounded G R q)
    (hfree : ¬ CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G R) :
    (∑ w : V, (cleanPairs G R w).card) ≤
      (p-1)*(4*q+1) * (Fintype.card V)^2 := by
  classical
  rw [sum_cleanPairs_eq_sum_cleanCenters]
  calc
    _ ≤ ∑ _ab : V × V, (p-1)*(4*q+1) := by
      exact Finset.sum_le_sum (fun ab _ => card_cleanCenters_le G R p q hp hsym hlocal hfree ab.1 ab.2)
    _ = _ := by simp [Fintype.card_prod, pow_two, Nat.mul_comm]

/-- An explicit coefficient valid for every finite host, including small
orders. -/
def edgeConstant (p q : ℕ) : ℕ := (p-1)*(4*q+1) + (q+1)

/-- The degree-square bound underlying the robust extremal estimate. -/
theorem sum_degree_sq_le (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hlocal : LocallyBounded G R q)
    (hfree : ¬ CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G R) :
    (∑ w : V, (G.degree w)^2) ≤ edgeConstant p q * (Fintype.card V)^2 := by
  classical
  have hpoint : (∑ w : V, (G.degree w)^2) ≤
      (∑ w : V, (cleanPairs G R w).card) +
        (q+1) * (∑ w : V, G.degree w) := by
    calc
      _ ≤ ∑ w : V, ((cleanPairs G R w).card + (q+1)*G.degree w) :=
        Finset.sum_le_sum (fun w _ => degree_sq_le_cleanPairs_add G R q hlocal w)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hclean := sum_cleanPairs_le G R p q hp hsym hlocal hfree
  have hdegree : (∑ w : V, G.degree w) ≤ (Fintype.card V)^2 := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact E571SquareUpper.two_mul_edges_le_card_sq G
  calc
    _ ≤ (∑ w : V, (cleanPairs G R w).card) + (q+1)*(∑ w : V, G.degree w) := hpoint
    _ ≤ (p-1)*(4*q+1)*(Fintype.card V)^2 + (q+1)*(Fintype.card V)^2 :=
      Nat.add_le_add hclean (Nat.mul_le_mul_left _ hdegree)
    _ = _ := by simp only [edgeConstant]; ring

/-- Explicit integral bound for edge-conflict-free avoidance.  The exponent
is the sharp uncolored exponent; the proof does not invoke the uncolored
extremal upper theorem. -/
theorem four_edges_sq_le (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hlocal : LocallyBounded G R q)
    (hfree : ¬ CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G R) :
    4 * G.edgeFinset.card^2 ≤ edgeConstant p q * (Fintype.card V)^3 := by
  classical
  have hcauchy : (∑ w : V, G.degree w)^2 ≤
      Fintype.card V * ∑ w : V, (G.degree w)^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V))
      (f := fun w : V => G.degree w))
  rw [G.sum_degrees_eq_twice_card_edges] at hcauchy
  calc
    4 * G.edgeFinset.card^2 = (2*G.edgeFinset.card)^2 := by ring
    _ ≤ Fintype.card V * ∑ w : V, (G.degree w)^2 := hcauchy
    _ ≤ Fintype.card V * (edgeConstant p q * (Fintype.card V)^2) :=
      Nat.mul_le_mul_left _ (sum_degree_sq_le G R p q hp hsym hlocal hfree)
    _ = edgeConstant p q * (Fintype.card V)^3 := by ring

/-- Every finite graph with a symmetric locally `q`-bounded edge relation
and no edge-conflict-free `θ_{2,p}` has `O_{p,q}(n^(3/2))` edges.  The
constant is explicit and the conclusion holds at every order. -/
theorem edges_le_rpow (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hlocal : LocallyBounded G R q)
    (hfree : ¬ CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G R) :
    (G.edgeFinset.card : ℝ) ≤ (edgeConstant p q : ℝ) *
      (Fintype.card V : ℝ)^(1 + 1/(2 : ℝ)) := by
  have hfour := four_edges_sq_le G R p q hp hsym hlocal hfree
  have hsq : G.edgeFinset.card^2 ≤ edgeConstant p q * (Fintype.card V)^3 := by
    nlinarith
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    G.edgeFinset.card (Fintype.card V) 2 3 (edgeConstant p q) (by omega) hsq
  norm_num at h ⊢
  exact h

/-- Density formulation: any graph above the displayed bound contains a
non-induced theta copy with no conflicting pair of used edges. -/
theorem exists_clean_theta_of_edges_gt (p q : ℕ) (hp : 0 < p)
    (hsym : Std.Symm R) (hlocal : LocallyBounded G R q)
    (hdense : (edgeConstant p q : ℝ) * (Fintype.card V : ℝ)^(1 + 1/(2 : ℝ)) <
      (G.edgeFinset.card : ℝ)) :
    CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G R := by
  by_contra hfree
  exact (not_lt_of_ge (edges_le_rpow G R p q hp hsym hlocal hfree)) hdense

end E571ThetaTwoConflict
