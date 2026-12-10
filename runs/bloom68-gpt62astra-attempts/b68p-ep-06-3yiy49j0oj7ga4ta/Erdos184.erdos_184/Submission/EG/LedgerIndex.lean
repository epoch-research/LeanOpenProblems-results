import Submission.EG.Tasks

/-! # Incidence accounting for a partial assignment of connectors

A key records a *position* in a task, not the value of the request at that
position. The assignment is only inspected on the finite set of routed keys.
-/
namespace EG.Ledger

abbrev Key := (t : Task) × Fin t.req.length
abbrev Paths := Key → List ℕ

def jobs (D : Finset Task) : Finset Key := D.sigma fun _ => Finset.univ

abbrev ask (j : Key) : Ask := j.1.req.get j.2

@[simp] theorem mem_jobs {D : Finset Task} {j : Key} : j ∈ jobs D ↔ j.1 ∈ D := by
  simp [jobs, Finset.mem_sigma]

@[simp] theorem card_jobs (D : Finset Task) : (jobs D).card = calls D := by
  simp [jobs, calls, Finset.card_sigma]

/-- This set is fixed before any of the requests of `t` are routed. -/
def ends (t : Task) : Finset ℕ :=
  (Finset.univ.image fun i => (t.req.get i).src) ∪ (Finset.univ.image fun i => (t.req.get i).dst)

theorem src_mem_ends (j : Key) : (ask j).src ∈ ends j.1 :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j.2))

theorem dst_mem_ends (j : Key) : (ask j).dst ∈ ends j.1 :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j.2))

theorem card_ends (t : Task) : (ends t).card ≤ 2 * t.req.length := by
  unfold ends
  calc
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by simp [two_mul]

def inner (j : Key) (l : List ℕ) : Finset ℕ :=
  l.toFinset.filter fun x => x ≠ (ask j).src ∧ x ≠ (ask j).dst

@[simp] theorem mem_inner {j : Key} {l : List ℕ} {x : ℕ} :
    x ∈ inner j l ↔ x ∈ l ∧ x ≠ (ask j).src ∧ x ≠ (ask j).dst := by
  simp [inner]

theorem card_inner (j : Key) (l : List ℕ) : (inner j l).card ≤ l.length :=
  (Finset.card_filter_le ..).trans l.toFinset_card_le

def fiber (S : Finset Key) (t : Task) := S.filter fun j => j.1 = t

theorem card_fiber (S : Finset Key) (t : Task) : (fiber S t).card ≤ t.req.length := by
  have h : fiber S t ⊆ jobs {t} := fun j hj => mem_jobs.mpr (Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2)
  simpa [calls] using Finset.card_le_card h

/-- Old interiors in the task currently being extended. -/
def old (S : Finset Key) (p : Paths) (t : Task) : Finset ℕ :=
  (fiber S t).biUnion fun j => inner j (p j)

def spent (S : Finset Key) (p : Paths) : Edges ℕ := S.biUnion fun j => pathEdges (p j)

def uses (S : Finset Key) (p : Paths) (x : ℕ) : ℕ :=
  ∑ j ∈ S, if x ∈ inner j (p j) then 1 else 0

def hits (S : Finset Key) (x : ℕ) : ℕ :=
  ∑ j ∈ S, if (ask j).src = x ∨ (ask j).dst = x then 1 else 0

private theorem count_positions {α : Type*} (P : α → Prop) [DecidablePred P] {n : ℕ} (f : Fin n → α) :
    (∑ i, if P (f i) then 1 else 0) = ((List.ofFn f).filter (fun a => decide (P a))).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
    by_cases h : P (f 0) <;> simp [h, ih, Nat.add_comm]

theorem hits_le_load {D : Finset Task} {S : Finset Key} (hS : S ⊆ jobs D) (x : ℕ) :
    hits S x ≤ load D x := by
  calc
    hits S x ≤ hits (jobs D) x := Finset.sum_le_sum_of_subset hS
    _ = load D x := by
      unfold hits jobs load
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      simpa only [List.ofFn_get, Task.load, ask] using count_positions (fun a : Ask => a.src = x ∨ a.dst = x) t.req.get

def saturated (U : Finset ℕ) (C : ℕ) (S : Finset Key) (p : Paths) : Finset ℕ :=
  U.filter fun x => C ≤ uses S p x

/-- Charge the threshold once for every saturated vertex, and sum the same
incidences by key instead. No factor involving the size of `U` is needed. -/
theorem sat_weight (U : Finset ℕ) (C : ℕ) (S : Finset Key) (p : Paths) :
    (saturated U C S p).card * C ≤ ∑ j ∈ S, (inner j (p j)).card := by
  let T := saturated U C S p
  calc
    T.card * C = ∑ _x ∈ T, C := by simp
    _ ≤ ∑ x ∈ T, uses S p x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ = ∑ j ∈ S, ∑ x ∈ T, if x ∈ inner j (p j) then 1 else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.card_filter]
      exact Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2

end EG.Ledger
