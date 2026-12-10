import Submission.EarDefs

/-! Lists of routed ear rings and paid singletons, with composable cost and endpoint budgets. -/
namespace EG
universe u w
variable {V : Type u} {C : Type w}

/-- Route each ring's gaps then pay for its circuit; singletons have already been priced. -/
structure EarPlan (V : Type u) (C : Type w) where
  rings : List (EarRing V C)
  paid : List (List V)

namespace EarPlan

def empty : EarPlan V C := ⟨[], []⟩
def append (p q : EarPlan V C) : EarPlan V C := ⟨p.rings ++ q.rings, p.paid ++ q.paid⟩
def edges (p : EarPlan V C) : Multiset (Sym2 V) :=
  (p.rings.map EarRing.edges).sum + (↑(p.paid.flatMap links) : Multiset (Sym2 V))
def cost (p : EarPlan V C) : ℕ := 2 * p.rings.length + p.paid.length
def jobs (p : EarPlan V C) : ℕ := (p.rings.map EarRing.n).sum
def load [DecidableEq V] (p : EarPlan V C) (x : V) : ℕ :=
  (p.rings.map fun r => ∑ i : Fin r.n, ((if (r.ears i).dst = x then 1 else 0) +
       (if (r.ears (r.succ i)).src = x then 1 else 0))).sum
structure OK (K : C → Finset V) (R : ℕ) (p : EarPlan V C) : Prop where
  good : ∀ r ∈ p.rings, r.Good K
  small : ∀ r ∈ p.rings, r.n ≤ R
  legal : ∀ l ∈ p.paid, Legal l

@[simp] theorem edges_empty : (empty : EarPlan V C).edges = 0 := by simp [edges, empty]
@[simp] theorem cost_empty : (empty : EarPlan V C).cost = 0 := rfl
@[simp] theorem jobs_empty : (empty : EarPlan V C).jobs = 0 := rfl
@[simp] theorem load_empty [DecidableEq V] (x : V) : (empty : EarPlan V C).load x = 0 := rfl
@[simp] theorem edges_append (p q : EarPlan V C) : (append p q).edges = p.edges + q.edges := by
  simp [edges, append, ← Multiset.coe_add]; abel
@[simp] theorem cost_append (p q : EarPlan V C) : (append p q).cost = p.cost + q.cost := by
  simp [cost, append]; omega
@[simp] theorem jobs_append (p q : EarPlan V C) : (append p q).jobs = p.jobs + q.jobs := by
  simp [jobs, append]
@[simp] theorem load_append [DecidableEq V] (p q : EarPlan V C) (x : V) :
    (append p q).load x = p.load x + q.load x := by simp [load, append]
theorem ok_empty (K : C → Finset V) (R : ℕ) : OK K R empty := by constructor <;> simp [empty]
theorem OK.append {K : C → Finset V} {R : ℕ} {p q : EarPlan V C} (hp : OK K R p) (hq : OK K R q) :
    OK K R (p.append q) := by
  constructor
  · intro r hr; exact (List.mem_append.mp hr).elim (hp.good r) (hq.good r)
  · intro r hr; exact (List.mem_append.mp hr).elim (hp.small r) (hq.small r)
  · intro l hl; exact (List.mem_append.mp hl).elim (hp.legal l) (hq.legal l)
end EarPlan
end EG
