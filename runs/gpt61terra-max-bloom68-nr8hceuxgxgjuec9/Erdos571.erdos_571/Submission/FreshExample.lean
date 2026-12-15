import Submission.FreshUniversal
import Submission.RootedPowerFamily

/-!
A concrete seven-vertex strictly balanced leaf-rooted cyclic example.  The
nonroots form a C4 and three roots are leaves.  This is not a candidate for
a sharp upper exponent: the C4 already forces exponent at least 3/2.
-/

open Finset Filter Asymptotics SimpleGraph

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace E571FreshExample

/-- Directed list of the seven undirected edges. -/
def rel (x y : Fin 7) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨
  (x = 3 ∧ y = 0) ∨ (x = 1 ∧ y = 4) ∨ (x = 2 ∧ y = 5) ∨
  (x = 3 ∧ y = 6)

instance : DecidableRel rel := by
  intro x y
  unfold rel
  infer_instance

def pattern : SimpleGraph (Fin 7) := SimpleGraph.fromRel rel

instance : DecidableRel pattern.Adj := by
  unfold pattern
  infer_instance

def U : Finset (Fin 7) := {0,1,2,3}

def edges : Finset (Sym2 (Fin 7)) :=
  {s((0 : Fin 7), (1 : Fin 7)), s((1 : Fin 7), (2 : Fin 7)),
   s((2 : Fin 7), (3 : Fin 7)), s((3 : Fin 7), (0 : Fin 7)),
   s((1 : Fin 7), (4 : Fin 7)), s((2 : Fin 7), (5 : Fin 7)),
   s((3 : Fin 7), (6 : Fin 7))}

def explicitIncident (S : Finset (Fin 7)) : Finset (Sym2 (Fin 7)) :=
  edges.filter fun e => e ∉ Sᶜ.sym2

theorem edges_card : edges.card = 7 := by decide

theorem U_card : U.card = 4 := by decide

theorem finite_strict :
    ∀ S ∈ U.powerset, S ≠ ∅ → S ≠ U →
      7 * S.card < 4 * (explicitIncident S).card := by
  decide

theorem finite_full_incident : (explicitIncident U).card = 7 := by decide

theorem explicit_edges : pattern.edgeFinset = edges := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  refine Sym2.inductionOn e ?_
  intro x y
  simp only [SimpleGraph.mem_edgeSet]
  fin_cases x <;> fin_cases y <;> decide

theorem explicit_edges_any (inst : Fintype pattern.edgeSet) :
    @SimpleGraph.edgeFinset (Fin 7) pattern inst = edges := by
  ext e
  simpa only [SimpleGraph.mem_edgeFinset] using (Finset.ext_iff.mp explicit_edges e)

theorem incident_eq (S : Finset (Fin 7)) :
    E571Greedy.incidentEdges pattern S = explicitIncident S := by
  classical
  unfold E571Greedy.incidentEdges explicitIncident
  rw [explicit_edges_any]

theorem strict_density (S : Finset (Fin 7)) (hS : S ⊆ U)
    (hnonempty : S ≠ ∅) (hproper : S ≠ U) :
    7 * S.card < 4 * (E571Greedy.incidentEdges pattern S).card := by
  rw [incident_eq]
  exact finite_strict S (Finset.mem_powerset.mpr hS) hnonempty hproper

theorem balanced : E571Greedy.BalancedDensity pattern U := by
  intro S hS
  rw [explicit_edges_any, edges_card, U_card]
  by_cases he : S = ∅
  · simp [he]
  by_cases hf : S = U
  · subst S
    rw [incident_eq, finite_full_incident, U_card]
  · exact (strict_density S hS he hf).le

def colour (x : Fin 7) : Fin 2 :=
  if x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 then 0 else 1

theorem colour_valid : ∀ x y, pattern.Adj x y → colour x ≠ colour y := by decide

theorem bipartite : pattern.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk colour ?_⟩
  intro x y h
  exact colour_valid x y h

theorem roots_are_leaves :
    ∀ r ∈ Uᶜ, ∃ w, pattern.Adj r w ∧ ∀ z, pattern.Adj r z → z = w := by decide

theorem roots_independent :
    ∀ x ∈ Uᶜ, ∀ y ∈ Uᶜ, ¬ pattern.Adj x y := by decide

theorem root_count : Uᶜ.card = 3 := by decide

theorem no_isolated : ∀ x, ∃ y, pattern.Adj x y := by decide

theorem connected : pattern.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  intro v
  have h01 : pattern.Adj 0 1 := by decide
  have h12 : pattern.Adj 1 2 := by decide
  have h03 : pattern.Adj 0 3 := by decide
  have h14 : pattern.Adj 1 4 := by decide
  have h25 : pattern.Adj 2 5 := by decide
  have h36 : pattern.Adj 3 6 := by decide
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h03.reachable
  · exact h01.reachable.trans h14.reachable
  · exact (h01.reachable.trans h12.reachable).trans h25.reachable
  · exact h03.reachable.trans h36.reachable

theorem power_bipartite (p : ℕ) :
    (E571RootedPower.graph pattern U p).IsBipartite :=
  E571RootedPower.graph_bipartite pattern U p bipartite

def cycleMap (i : Fin 4) : Fin 7 := ⟨i.val, by omega⟩

theorem cycle_adj : ∀ x y, (cycleGraph 4).Adj x y →
    pattern.Adj (cycleMap x) (cycleMap y) := by decide

theorem square_contained : (cycleGraph 4).IsContained pattern := by
  refine ⟨⟨⟨cycleMap, ?_⟩, ?_⟩⟩
  · intro x y h
    exact cycle_adj x y h
  · intro x y h
    change cycleMap x = cycleMap y at h
    apply Fin.ext
    have hv : (cycleMap x).val = (cycleMap y).val :=
      congrArg (fun i : Fin 7 => i.val) h
    simpa [cycleMap] using hv

theorem power_lower_three_halves (p : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ)/2)) =O[atTop]
      (fun n : ℕ => (extremalNumber n (E571RootedPower.graph pattern U p) : ℝ)) := by
  apply E571SquareLower.rpow_three_halves_isBigO.trans
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [] with n
  have hle : (extremalNumber n (cycleGraph 4) : ℝ) ≤
      (extremalNumber n (E571RootedPower.graph pattern U p) : ℝ) := by
    exact_mod_cast E571FreshUniversal.square_extremal_le_power pattern U p hp square_contained n
  have h₁ : (0 : ℝ) ≤ extremalNumber n (cycleGraph 4) := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ extremalNumber n (E571RootedPower.graph pattern U p) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂, one_mul] using hle

theorem no_nominal_upper (p : ℕ) (hp : 0 < p) :
    ¬ ((fun n : ℕ => (extremalNumber n (E571RootedPower.graph pattern U p) : ℝ))
       =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((10 : ℝ)/7))) := by
  exact E571FreshUniversal.square_power_not_bigO pattern U p hp square_contained _ (by norm_num)

theorem no_nominal_theta (p : ℕ) (hp : 0 < p) :
    ¬ ((fun n : ℕ => (extremalNumber n (E571RootedPower.graph pattern U p) : ℝ))
       =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((10 : ℝ)/7))) := by
  intro h
  exact no_nominal_upper p hp h.isBigO

/-- An isomorphic representative on `Fin m` meets the exact type convention of
`erdos_571`, but provably cannot be the nominal `10/7` witness. -/
theorem packed_counterexample (p : ℕ) (hp : 0 < p) :
    (E571RootedPower.packed pattern U p hp).2.IsBipartite ∧
    ¬ ((fun n : ℕ =>
      (extremalNumber n (E571RootedPower.packed pattern U p hp).2 : ℝ))
       =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((10 : ℝ)/7))) := by
  refine ⟨E571RootedPower.packed_bipartite pattern U p hp bipartite, ?_⟩
  intro h
  apply no_nominal_theta p hp
  simpa only [← E571RootedPower.extremalNumber_power_eq_packed pattern U p _ hp] using h

#print axioms strict_density
#print axioms balanced
#print axioms bipartite
#print axioms roots_are_leaves
#print axioms connected
#print axioms square_contained
#print axioms power_lower_three_halves
#print axioms no_nominal_upper
#print axioms packed_counterexample

end E571FreshExample
