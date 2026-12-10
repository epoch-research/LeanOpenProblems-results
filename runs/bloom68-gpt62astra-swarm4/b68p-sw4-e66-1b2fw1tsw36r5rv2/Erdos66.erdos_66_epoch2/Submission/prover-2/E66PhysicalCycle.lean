import Submission.E66PhysicalChart

/-! One homogeneous alternating cycle at its actual row addresses. Eliminating the old
and reflected new y-digits gives precisely the system counted by `E66Cycle`. Both shifts
occur in the constant term. No bound on a field solution set is an input. -/
noncomputable section
namespace E66PhysicalGraph.Comparison
open E66Layout

variable {G : Comparison}
structure Cycle (G : Comparison) where
  len : ℕ
  x : Fin len → G.V
  y : Fin len → G.V
  σ : Equiv.Perm (Fin len)

namespace Cycle
variable (C : G.Cycle)

abbrev left (i : Fin C.len) := G.edge (C.x i) (C.y i)
abbrev right (j : Fin C.len) := G.edge (C.x j) (C.y (C.σ.symm j))
def A (i : Fin C.len) : G.K := G.old.slope G.P (C.left i)
def B (i : Fin C.len) : G.K := G.new.slope G.P (C.right i)

structure Good : Prop where
  orbit : C.σ.IsCycleOn Set.univ
  det : (∏ i, C.B i) ≠ (-1 : G.K)^C.len * ∏ i, C.A i
  leftMem : ∀ i, C.left i ∈ G.kept
  rightMem : ∀ i, C.right i ∈ G.right
  leftUnit : ∀ i, C.A i ≠ 0
  rightUnit : ∀ i, C.B i ≠ 0

def loOff (i : Fin C.len) : G.K := G.old.off G.P (C.left i)
def hiOff (i : Fin C.len) : G.K := G.new.off G.P (C.right i)

def X (c : G.Chart) (i : Fin C.len) : G.K := target G.P (G.slot (C.x i)) G.n (c.2 (C.x i))
def Y (c : G.Chart) (i : Fin C.len) : G.K := (target G.P (G.slot (C.y i)) G.n (c.2 (C.y i)) : G.K) -
  C.loOff i - C.hiOff (C.σ i)
def obs (a : ℕ) (i : Fin C.len) : G.K := digit G.P (G.pair (C.x i) a).1

theorem old_y (g : C.Good) {a : ℕ} (ha : G.Pass a) (i : Fin C.len) :
    digit G.P (G.pair (C.y i) a).1 = C.obs a i ^ 2 / C.A i + C.loOff i :=
  G.old.equation G.P (g.leftUnit i) (ha.oldPass _ (g.leftMem i))

theorem equation (g : C.Good) {c : G.Chart} {a : ℕ} (ha : a ∈ G.fiber c) (i : Fin C.len) :
    C.obs a i ^ 2 / C.A i + (C.X c (C.σ i) - C.obs a (C.σ i)) ^ 2 / C.B (C.σ i) = C.Y c i := by
  have hn := G.new.equation G.P (g.rightUnit (C.σ i))
    (ha.1.newTests G _ (g.rightMem (C.σ i)))
  change digit G.P (G.pair (C.y (C.σ.symm (C.σ i))) a).2 =
    digit G.P (G.pair (C.x (C.σ i)) a).2 ^ 2 / C.B (C.σ i) + C.hiOff (C.σ i) at hn
  rw [Equiv.symm_apply_apply] at hn
  have hx : digit G.P (G.pair (C.x (C.σ i)) a).2 = C.X c (C.σ i) - C.obs a (C.σ i) :=
    eq_sub_of_add_eq' (fiber_field ha _)
  rw [hx] at hn
  have hy := fiber_field ha (C.y i)
  unfold Y
  rw [C.old_y g ha.1, hn] at hy
  linear_combination hy

/-- At fixed carry/borrow values, count actual possible native readings on a field cycle. -/
theorem count (g : C.Good) (c : G.Chart) : (C.obs '' G.fiber c).ncard ≤ 2^C.len := by
  simpa only [Fintype.card_fin] using E66Cycle.ncard_le_of_cycle (C.obs '' G.fiber c) C.σ C.A C.B
    (C.X c) (C.Y c) g.orbit (by simpa only [Fintype.card_fin] using g.det)
    (by rintro _ ⟨a,ha,rfl⟩; exact C.equation g ha)

/-- The observations counted above recover both x and y *physical* readings of the first
summand on the chart; no hidden `p`-sized freedom in a y digit. -/
theorem recover (g : C.Good) {c : G.Chart} {a b : ℕ} (ha : a ∈ G.fiber c) (hb : b ∈ G.fiber c)
    (he : C.obs a = C.obs b) (i : Fin C.len) :
    (G.pair (C.x i) a).1 = (G.pair (C.x i) b).1 ∧ (G.pair (C.y i) a).1 = (G.pair (C.y i) b).1 := by
  have hw (v : G.V) := (fiber_wrapper ha v).trans (fiber_wrapper hb v).symm
  exact ⟨raw_ext G.P (congrFun he i) (hw _), raw_ext G.P (by rw [C.old_y g ha.1, C.old_y g hb.1, he]) (hw _)⟩

end Cycle
end E66PhysicalGraph.Comparison
