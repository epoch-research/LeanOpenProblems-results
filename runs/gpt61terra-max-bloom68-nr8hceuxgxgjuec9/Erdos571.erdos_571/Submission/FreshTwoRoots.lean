import Submission.FreshUniversal
import Submission.RootedPowerFamily
import Submission.WengerLower

/-!
# A kernel-checked two-leaf-root obstruction

The nonroot core is a six-cycle, with two opposite vertices carrying one
rooted leaf each.  The nominal rooted exponent is 5/4, but every positive
power contains an actual six-cycle and has the 4/3 lower bound.  In addition,
a finite certificate bounds the 2-density of the nonroot core by 5/4; this
file does not formalize the general 2-density inheritance lemma.
-/

open Finset Filter Asymptotics SimpleGraph

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace E571FreshTwoRoots

def rel (x y : Fin 8) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨
  (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 0) ∨
  (x = 2 ∧ y = 6) ∨ (x = 5 ∧ y = 7)

instance : DecidableRel rel := by
  intro x y
  unfold rel
  infer_instance

def pattern : SimpleGraph (Fin 8) := SimpleGraph.fromRel rel

instance : DecidableRel pattern.Adj := by
  unfold pattern
  infer_instance

def U : Finset (Fin 8) := {0,1,2,3,4,5}

def edges : Finset (Sym2 (Fin 8)) :=
  {s((0 : Fin 8), (1 : Fin 8)), s((1 : Fin 8), (2 : Fin 8)),
   s((2 : Fin 8), (3 : Fin 8)), s((3 : Fin 8), (4 : Fin 8)),
   s((4 : Fin 8), (5 : Fin 8)), s((5 : Fin 8), (0 : Fin 8)),
   s((2 : Fin 8), (6 : Fin 8)), s((5 : Fin 8), (7 : Fin 8))}

def explicitIncident (S : Finset (Fin 8)) : Finset (Sym2 (Fin 8)) :=
  edges.filter fun e => e ∉ Sᶜ.sym2

def explicitInduced (S : Finset (Fin 8)) : Finset (Sym2 (Fin 8)) :=
  edges.filter fun e => e ∈ S.sym2

theorem edges_card : edges.card = 8 := by decide

theorem U_card : U.card = 6 := by decide

theorem finite_strict :
    ∀ S ∈ U.powerset, S ≠ ∅ → S ≠ U →
      4 * S.card < 3 * (explicitIncident S).card := by
  decide

theorem finite_full_incident : (explicitIncident U).card = 8 := by decide

theorem finite_core_edges : (explicitInduced U).card = 6 := by decide

/-- Every induced nonroot subgraph of order at least three has
`4(e-1) ≤ 5(v-2)`; therefore the core's 2-density is at most 5/4.
For smaller edge counts the inequality remains harmless. -/
theorem finite_core_density :
    ∀ S ∈ U.powerset, 3 ≤ S.card →
      4 * (explicitInduced S).card ≤ 5 * (S.card-2) + 4 := by
  decide

theorem explicit_edges : pattern.edgeFinset = edges := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  refine Sym2.inductionOn e ?_
  intro x y
  simp only [SimpleGraph.mem_edgeSet]
  fin_cases x <;> fin_cases y <;> decide

theorem explicit_edges_any (inst : Fintype pattern.edgeSet) :
    @SimpleGraph.edgeFinset (Fin 8) pattern inst = edges := by
  ext e
  simpa only [SimpleGraph.mem_edgeFinset] using (Finset.ext_iff.mp explicit_edges e)

theorem incident_eq (S : Finset (Fin 8)) :
    E571Greedy.incidentEdges pattern S = explicitIncident S := by
  classical
  unfold E571Greedy.incidentEdges explicitIncident
  rw [explicit_edges_any]

theorem strict_density (S : Finset (Fin 8)) (hS : S ⊆ U)
    (hnonempty : S ≠ ∅) (hproper : S ≠ U) :
    4 * S.card < 3 * (E571Greedy.incidentEdges pattern S).card := by
  rw [incident_eq]
  exact finite_strict S (Finset.mem_powerset.mpr hS) hnonempty hproper

theorem core_density_bound (S : Finset (Fin 8)) (hS : S ⊆ U) (hcard : 3 ≤ S.card) :
    4 * (pattern.edgeFinset ∩ S.sym2).card ≤ 5 * (S.card-2) + 4 := by
  have h := finite_core_density S (Finset.mem_powerset.mpr hS) hcard
  simpa only [explicitInduced, Finset.filter_mem_eq_inter, explicit_edges_any] using h

/-- The core bound is attained by the six-cycle itself. -/
theorem core_edges : (pattern.edgeFinset ∩ U.sym2).card = 6 := by
  simpa only [explicitInduced, Finset.filter_mem_eq_inter, explicit_edges_any] using
    finite_core_edges

theorem balanced : E571Greedy.BalancedDensity pattern U := by
  intro S hS
  rw [explicit_edges_any, edges_card, U_card]
  by_cases he : S = ∅
  · simp [he]
  by_cases hf : S = U
  · subst S
    rw [incident_eq, finite_full_incident, U_card]
  · have h := strict_density S hS he hf
    omega

def colour (x : Fin 8) : Fin 2 :=
  if x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 7 then 0 else 1

theorem colour_valid : ∀ x y, pattern.Adj x y → colour x ≠ colour y := by decide

theorem bipartite : pattern.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk colour ?_⟩
  intro x y h
  exact colour_valid x y h

theorem roots_are_leaves :
    ∀ r ∈ Uᶜ, ∃ w, pattern.Adj r w ∧ ∀ z, pattern.Adj r z → z = w := by decide

theorem roots_independent :
    ∀ x ∈ Uᶜ, ∀ y ∈ Uᶜ, ¬ pattern.Adj x y := by decide

theorem root_count : Uᶜ.card = 2 := by decide

theorem no_isolated : ∀ x, ∃ y, pattern.Adj x y := by decide

theorem connected : pattern.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  intro v
  have h01 : pattern.Adj 0 1 := by decide
  have h12 : pattern.Adj 1 2 := by decide
  have h23 : pattern.Adj 2 3 := by decide
  have h34 : pattern.Adj 3 4 := by decide
  have h05 : pattern.Adj 0 5 := by decide
  have h26 : pattern.Adj 2 6 := by decide
  have h57 : pattern.Adj 5 7 := by decide
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  · exact h05.reachable
  · exact (h01.reachable.trans h12.reachable).trans h26.reachable
  · exact h05.reachable.trans h57.reachable

def cycleMap (i : Fin 6) : Fin 8 := ⟨i.val, by omega⟩

theorem cycle_adj : ∀ x y, (cycleGraph 6).Adj x y →
    pattern.Adj (cycleMap x) (cycleMap y) := by decide

theorem six_contained : (cycleGraph 6).IsContained pattern := by
  refine ⟨⟨⟨cycleMap, ?_⟩, ?_⟩⟩
  · intro x y h
    exact cycle_adj x y h
  · intro x y h
    change cycleMap x = cycleMap y at h
    apply Fin.ext
    have hv : (cycleMap x).val = (cycleMap y).val :=
      congrArg (fun i : Fin 8 => i.val) h
    simpa [cycleMap] using hv

theorem power_lower_four_thirds (p : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ)/3)) =O[atTop]
      (fun n : ℕ => (extremalNumber n (E571RootedPower.graph pattern U p) : ℝ)) := by
  apply E571WengerLower.rpow_four_thirds_isBigO.trans
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [] with n
  have hcontained : (cycleGraph 6).IsContained (E571RootedPower.graph pattern U p) :=
    six_contained.trans ⟨E571RootedPower.canonicalCopy pattern U p ⟨0,hp⟩⟩
  have hle : (extremalNumber n (cycleGraph 6) : ℝ) ≤
      (extremalNumber n (E571RootedPower.graph pattern U p) : ℝ) := by
    exact_mod_cast hcontained.extremalNumber_le (n := n)
  have h₁ : (0 : ℝ) ≤ extremalNumber n (cycleGraph 6) := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ extremalNumber n (E571RootedPower.graph pattern U p) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂, one_mul] using hle

theorem no_nominal_upper (p : ℕ) (hp : 0 < p) :
    ¬ ((fun n : ℕ => (extremalNumber n (E571RootedPower.graph pattern U p) : ℝ))
       =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ)/4))) := by
  intro hwrong
  have hlarge := (power_lower_four_thirds p hp).trans hwrong
  have hsmall := E571DensificationBoundary.nat_rpow_isLittleO
    (show (5 : ℝ)/4 < (4 : ℝ)/3 by norm_num)
  have hnonzero : ∃ᶠ n : ℕ in atTop, (n : ℝ)^((5 : ℝ)/4) ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (Real.rpow_pos_of_pos hnpos _).ne'
  exact (hsmall.not_isBigO hnonzero) hlarge

theorem no_nominal_theta (p : ℕ) (hp : 0 < p) :
    ¬ ((fun n : ℕ => (extremalNumber n (E571RootedPower.graph pattern U p) : ℝ))
       =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ)/4))) := by
  intro h
  exact no_nominal_upper p hp h.isBigO

theorem packed_lower_four_thirds (p : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ)/3)) =O[atTop]
      (fun n : ℕ => (extremalNumber n (E571RootedPower.packed pattern U p hp).2 : ℝ)) := by
  simpa only [← E571RootedPower.extremalNumber_power_eq_packed pattern U p _ hp] using
    power_lower_four_thirds p hp

theorem packed_no_nominal_upper (p : ℕ) (hp : 0 < p) :
    ¬ ((fun n : ℕ => (extremalNumber n (E571RootedPower.packed pattern U p hp).2 : ℝ))
       =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ)/4))) := by
  intro h
  apply no_nominal_upper p hp
  simpa only [← E571RootedPower.extremalNumber_power_eq_packed pattern U p _ hp] using h

theorem packed_counterexample (p : ℕ) (hp : 0 < p) :
    (E571RootedPower.packed pattern U p hp).2.IsBipartite ∧
    ¬ ((fun n : ℕ =>
      (extremalNumber n (E571RootedPower.packed pattern U p hp).2 : ℝ))
       =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ)/4))) := by
  refine ⟨E571RootedPower.packed_bipartite pattern U p hp bipartite, ?_⟩
  intro h
  exact packed_no_nominal_upper p hp h.isBigO

#print axioms strict_density
#print axioms core_density_bound
#print axioms core_edges
#print axioms balanced
#print axioms bipartite
#print axioms roots_are_leaves
#print axioms connected
#print axioms six_contained
#print axioms power_lower_four_thirds
#print axioms no_nominal_upper
#print axioms packed_lower_four_thirds
#print axioms packed_no_nominal_upper
#print axioms packed_counterexample

end E571FreshTwoRoots
