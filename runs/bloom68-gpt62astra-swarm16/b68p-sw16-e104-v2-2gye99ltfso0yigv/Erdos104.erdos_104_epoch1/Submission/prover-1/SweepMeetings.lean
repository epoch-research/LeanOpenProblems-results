import Submission.SweepSample
set_option autoImplicit false
noncomputable section
namespace Erdos104.RankSweep.Sample
attribute [local instance low] Classical.propDecidable
variable {α : Type*} {n k : ℕ}
structure Meetings (P : Sample α n k) (μ : Type*) where
  marks : Finset μ
  time : μ → ℕ
  left : μ → α
  right : μ → α
  time_lt : ∀ e ∈ marks, time e < n
  left_active : ∀ e ∈ marks, left e ∈ P.active (time e)
  right_active : ∀ e ∈ marks, right e ∈ P.active (time e)
  distinct : ∀ e ∈ marks, left e ≠ right e
  height_eq : ∀ e ∈ marks, P.h (left e) (P.x (time e)) = P.h (right e) (P.x (time e))
  height_inj : ∀ t, Set.InjOn (fun e => P.h (left e) (P.x t)) {e | e ∈ marks ∧ time e = t}
namespace Meetings
variable {μ : Type*} {P : Sample α n k} (g : Meetings P μ)
def marksAt (t : ℕ) : Finset μ := g.marks.filter fun e => g.time e = t
@[simp] theorem mem_marksAt {t : ℕ} {e : μ} : e ∈ g.marksAt t ↔ e ∈ g.marks ∧ g.time e = t :=
  Finset.mem_filter
def tieOrder (t : ℕ) : TieOrder (P.active t) (fun i => P.h i (P.x t)) (g.marksAt t) g.left g.right := by
  apply TieOrder.build
  · intro e he
    obtain ⟨hm, rfl⟩ := g.mem_marksAt.mp he
    exact g.left_active e hm
  · intro e he
    obtain ⟨hm, rfl⟩ := g.mem_marksAt.mp he
    exact g.right_active e hm
  · exact fun e he => g.distinct e (g.mem_marksAt.mp he).1
  · intro e he
    obtain ⟨hm, rfl⟩ := g.mem_marksAt.mp he
    exact g.height_eq e hm
  · exact fun _ he _ hf hh => g.height_inj t (g.mem_marksAt.mp he) (g.mem_marksAt.mp hf) hh
def rows : Rows P where
  u t := (g.tieOrder t).u
  nodup t _ := (g.tieOrder t).nodup
  mem_iff t _ _ := (g.tieOrder t).mem_iff
  order t _ _ hi _ hj hij := (g.tieOrder t).height_le_of_idxOf_lt
    ((g.tieOrder t).mem_iff.mp hi) ((g.tieOrder t).mem_iff.mp hj) hij
variable (cap : ℕ) (hcap : ∀ t < n, (P.active t).card ≤ cap)
def trace : Trace α n cap := g.rows.trace cap hcap
def marksOut : Marks (g.trace cap hcap) μ where
  all := g.marks
  time := g.time
  rank e := (g.rows.u (g.time e)).idxOf (g.left e)
  valid e he := ⟨g.time_lt e he, (g.tieOrder (g.time e)).marked_valid (g.mem_marksAt.mpr ⟨he, rfl⟩)⟩
theorem marked_getElem? {e : μ} (he : e ∈ g.marks) :
    let D := g.trace cap hcap
    let M := g.marksOut cap hcap
    (D.row (M.time e))[M.rank e]? = some (g.left e) ∧
      (D.row (M.time e))[M.rank e + 1]? = some (g.right e) :=
  (g.tieOrder (g.time e)).marked_getElem? (g.mem_marksAt.mpr ⟨he, rfl⟩)
theorem rankCap : (g.marksOut cap hcap).RankCap 1 := by
  intro t r
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨he, hte, hre⟩ := Finset.mem_filter.mp he
  obtain ⟨hf, htf, hrf⟩ := Finset.mem_filter.mp hf
  have le := (g.marked_getElem? cap hcap he).1
  have lf := (g.marked_getElem? cap hcap hf).1
  rw [hte, hre] at le
  rw [htf, hrf] at lf
  exact g.height_inj t ⟨he, hte⟩ ⟨hf, htf⟩
    (congrArg (fun i => P.h i (P.x t)) (Option.some.inj (le.symm.trans lf)))
theorem trace_bounds :
    (g.trace cap hcap).S ≤ 2 * k * P.ids.card ^ 2 ∧ (g.trace cap hcap).C ≤ 2 * P.ids.card :=
  g.rows.trace_bounds hcap
end Meetings
end Erdos104.RankSweep.Sample
