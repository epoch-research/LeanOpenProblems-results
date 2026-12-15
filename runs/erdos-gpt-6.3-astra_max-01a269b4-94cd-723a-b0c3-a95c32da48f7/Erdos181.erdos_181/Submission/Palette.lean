import Submission.Schedule

/-!
# A protocol for matching from nearly uniform lists

Each label chooses an independent random stage. At its stage it offers
itself to at most one active row in whose list it occurs. A row is active
until the end of the first stage in which it gets an offer. In the absence of
overloads, the per-contender chance of an offer from a label in stage `s`
is a predetermined number `q s`.
-/

noncomputable section
namespace Erdos181
open Law Finset

namespace Law
variable {I : Type} [Fintype I]

def optionalLaw (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) : Law (Option I) where
  mass := fun o ↦ match o with | none => 1 - ∑ i, p i | some i => p i
  nonneg := by rintro (_|i); exact sub_nonneg.mpr hs; exact hp i
  total := by rw [Fintype.sum_option]; simp only; ring

lemma P_skip (p : Law (Option I)) (D : Finset I) :
    p.P (fun u ↦ ∀ i ∈ D, u ≠ some i) = 1 - ∑ i ∈ D, p.mass (some i) := by
  classical
  rw [show (fun u ↦ ∀ i ∈ D, u ≠ some i) = fun u ↦ ¬ ∃ i ∈ D, u = some i by
    funext u; simp, P_not]
  congr 1
  simp_rw [← P_eq p]
  unfold P
  rw [← E_sum p D (fun i u ↦ ind (u = some i))]
  apply E_congr
  rintro (_ | i)
  · simp
  · simpa using ind_eq_sum D i

end Law

structure Palette (K : ℕ) where
  stage : Law (Fin K)
  q : Fin K → ℝ
  nonneg : ∀ s, 0 ≤ q s
  le_one : ∀ s, q s ≤ 1

namespace Palette
variable {K M : ℕ} (p : Palette K) {I J : Type}

/-- Single-ticket chance of an offer at a given stage. -/
def hit (s : Fin K) : ℝ := p.stage.mass s * p.q s

lemma hit_nonneg (s : Fin K) : 0 ≤ p.hit s :=
  mul_nonneg (p.stage.nonneg _) (p.nonneg _)

lemma sum_hit : ∑ s, p.hit s ≤ 1 := by
  calc
    _ ≤ ∑ s, p.stage.mass s := sum_le_sum fun s _ ↦
      mul_le_of_le_one_right (p.stage.nonneg _) (p.le_one _)
    _ = 1 := p.stage.total

def ticket : Law (Option (Fin K)) := Law.optionalLaw p.hit p.hit_nonneg p.sum_hit

lemma ticket_some (s : Fin K) : p.ticket.mass (some s) = p.hit s := rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def safe (s : Fin K) (u : Finset I) := (#u : ℝ) * p.q s ≤ 1

instance (s : Fin K) (u : Finset I) : Decidable (p.safe s u) :=
  inferInstanceAs (Decidable ((#u : ℝ) * p.q s ≤ 1))

def draw (s : Fin K) (u : Finset I) : Law (Option I) :=
  if h : p.safe s u then Law.optionalLaw (fun i ↦ if i ∈ u then p.q s else 0)
    (by intro i; split; exact p.nonneg _; exact le_rfl)
    (by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]; exact h)
  else Law.optionalLaw (fun _ ↦ 0) (fun _ ↦ le_rfl) (by simp)

lemma draw_mass (s : Fin K) (u : Finset I) (i : I) :
    (p.draw s u).mass (some i) = if p.safe s u ∧ i ∈ u then p.q s else 0 := by
  by_cases h : p.safe s u <;> simp [draw, Law.optionalLaw, h]

lemma draw_skip (s : Fin K) (u v : Finset I) (hv : v ⊆ u) (hs : p.safe s u) :
    (p.draw s u).P (fun o ↦ ∀ i ∈ v, o ≠ some i) = 1 - (#v:ℝ) * p.q s := by
  rw [P_skip, sum_congr (s₁ := v) (s₂ := v) (g := fun _ ↦ p.q s) rfl
    (fun i hi ↦ (p.draw_mass s u i).trans (if_pos ⟨hs,hv hi⟩)), sum_const, nsmul_eq_mul]

abbrev Table (K : ℕ) (I : Type) := Fin K × Finset I → Option I
abbrev Seeds (K : ℕ) (I J : Type) := (J → Fin K) × (J → Table K I)

def table (I : Type) [Fintype I] [DecidableEq I] : Law (Table K I) :=
  pi fun a ↦ p.draw a.1 a.2

def law (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Law (Seeds K I J) :=
  (Law.pi fun _ ↦ p.stage).pair (Law.pi fun _ ↦ p.table I)

variable (l : I → Fin M ↪ J)

def pool (y : J) (x : J → Option I) : Finset I :=
  {i | y ∈ univ.map (l i) ∧ ∀ a, x (l i a) ≠ some i}

def step (y : J) (s : Fin K) (x : J → Option I) (t : Table K I) :=
  t (s,pool l y x)

def offers (w : Seeds K I J) : ℕ → J → Option I :=
  (Schedule.vary none (step l) w.1).run (fun y ↦ (w.1 y).val) w.2

def prev (w : Seeds K I J) (y : J) : Finset I :=
  pool l y (offers l w (w.1 y).val)

def ok (w : Seeds K I J) (y : J) := p.safe (w.1 y) (prev l w y)

omit [Fintype J] in
lemma offer_at (w : Seeds K I J) (y : J) (s : ℕ) :
    offers l w s y = if (w.1 y).val < s then offers l w K y else none := by
  unfold offers
  split
  · next h => rw [Schedule.run_after _ (fun j ↦ (w.1 j).val) w.2 (i := y) h,
      Schedule.run_after _ (fun j ↦ (w.1 j).val) w.2 (i := y) (w.1 y).isLt]
  · next h => exact Schedule.run_before _ _ _ (le_of_not_gt h)

/-- Test each label against its stage, its contenders and its offer. -/
lemma test (e : J → Fin K → Finset I → Option I → Prop) (cost : J → Fin K → ℝ)
    (he : ∀ y s u, (p.draw s u).P (e y s u) ≤ cost y s) :
    (p.law I J).P (fun w ↦ ∀ y, e y (w.1 y) (prev l w y) (offers l w K y)) ≤
      ∏ y, p.stage.E (cost y) := by
  refine Schedule.tests_random none (step l) (fun _ ↦ p.stage) (fun _ s ↦ s.val)
    (fun _ ↦ p.table I) (fun y s x ↦ e y s (pool l y x)) cost
    (fun y s ↦ (P_nonneg _ _).trans (he y s ∅)) ?_ K (fun _ s ↦ s.isLt)
  intro y s x
  unfold step table
  rw [P_eval]
  exact he _ _ _

end Palette
end Erdos181
