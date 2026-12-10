import FormalConjecturesUtil

/-! Common data for extracting a paired blowup from a near-extremal graph. -/

namespace Erdos713.Twins
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def cn (G : SimpleGraph V) (u v : V) : Finset V :=
  univ.filter (fun w ↦ G.Adj u w ∧ G.Adj v w)
@[simp] theorem mem_cn {G : SimpleGraph V} {u v w : V} : w ∈ cn G u v ↔ G.Adj u w ∧ G.Adj v w := by simp [cn]
theorem cn_comm (G : SimpleGraph V) (u v : V) : cn G u v = cn G v u := by ext; simp [and_comm]
def cg (G : SimpleGraph V) (u v : V) : ℕ := #(cn G u v)
theorem cg_comm (G : SimpleGraph V) (u v : V) : cg G u v = cg G v u := congrArg card (cn_comm G u v)

def excess (G : SimpleGraph V) (s : ℕ) : ℕ :=
  ∑ p : V × V, if p.1 ≠ p.2 then cg G p.1 p.2 - s else 0

def heavyMass (G : SimpleGraph V) (s : ℕ) : ℕ :=
  ∑ p : V × V, if p.1 ≠ p.2 ∧ s < cg G p.1 p.2 then cg G p.1 p.2 else 0

/-- Pairs having exactly two joins that agree on at least `t` neighbors. -/
def goodPairs (G : SimpleGraph V) (t : ℕ) : Finset (V × V) := univ.filter fun p ↦
  p.1 ≠ p.2 ∧ cg G p.1 p.2 = 2 ∧
    ∀ u ∈ cn G p.1 p.2, ∀ v ∈ cn G p.1 p.2, u ≠ v → t ≤ cg G u v

def fixedPoints (f : V → V) : Finset V := univ.filter fun x ↦ f x = x

def flags (G : SimpleGraph V) : Finset (V × V) := univ.filter (fun p ↦ G.Adj p.1 p.2)

@[simp] theorem mem_flags {G : SimpleGraph V} {x y : V} : (x,y) ∈ flags G ↔ G.Adj x y := by simp [flags]

theorem heavyMass_le_excess_mul (G : SimpleGraph V) (s : ℕ) :
    heavyMass G s ≤ (s+1)*excess G s := by
  classical
  rw [heavyMass, excess, Finset.mul_sum]
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  simp only
  split_ifs with hp hxy hxy
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ cg G x y from hp.2)
    rw [hd, show s+1+d-s = 1+d by omega]; nlinarith [Nat.zero_le (s*d)]
  · exact (hxy hp.1).elim
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem card_flags_eq_twice_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(flags G) = 2 * #G.edgeFinset := by
  classical
  have he : #(flags G) = ∑ v, G.degree v := by
    rw [flags, Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    have eq : univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
    rw [← card_neighborFinset_eq_degree, ← eq, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro w _; by_cases h : G.Adj v w <;> simp [h]
  exact he.trans G.sum_degrees_eq_twice_card_edges

end
end Erdos713.Twins
