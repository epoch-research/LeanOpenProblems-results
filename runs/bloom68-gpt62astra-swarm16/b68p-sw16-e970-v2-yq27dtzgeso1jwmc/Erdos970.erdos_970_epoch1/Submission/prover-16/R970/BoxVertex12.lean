import Submission.R970.BoxPass12
import Submission.R970.BoxPattern12

/-! # Independent small coordinates and the terminal prime interval
The lower floor defining the radial interval is computed once per tag;
changing the terminal prime has no small-mesh cost. -/
namespace MarkedBox12
open Finset Real Forced12 PhysicalRosser
open scoped Classical
noncomputable section

lemma key_close {η : ℝ} (hη : 0<η) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : idx η p=idx η q) : |b q-b p| ≤ η := by
  obtain ⟨hp1,hp2⟩ := idx_bounds hη hp; obtain ⟨hq1,hq2⟩ := idx_bounds hη hq
  rw [h] at hp1 hp2; change _ ≤ b p at hp1; change b p < _ at hp2
  change _ ≤ b q at hq1; change b q < _ at hq2; rw [abs_le]; constructor <;> linarith

lemma grid_drift {η : ℝ} (hη : 0<η) {j u v : List ℕ} (hu : u∈grid η j) (hv : v∈grid η j) : Drift η j.length u v := by
  induction j generalizing u v with
  | nil => simp only [grid,mem_singleton] at hu hv; subst u; subst v; exact .nil
  | cons k j ih =>
    cases u with | nil => simp [grid] at hu | cons p u =>
    cases v with | nil => simp [grid] at hv | cons q v =>
    obtain ⟨hp,hu⟩ := (LowerFlow12.cons_mem_consUnion ..).mp hu
    obtain ⟨hq,hv⟩ := (LowerFlow12.cons_mem_consUnion ..).mp hv
    obtain ⟨hpp,hpk⟩ := (mem_cell hη).mp hp; obtain ⟨hqq,hqk⟩ := (mem_cell hη).mp hq
    exact .move (key_close hη hpp hqq (hpk.trans hqk.symm)) (ih hu hv)

def keyFloor (η : ℝ) (j : List ℕ) := (j.map (left η)).sum
lemma cell_envelope {η : ℝ} (hη : 0<η) {j u : List ℕ} (hu : u∈grid η j) :
    keyFloor η j ≤ ell u ∧ ell u ≤ keyFloor η j + (j.length:ℝ)*η := by
  induction j generalizing u with
  | nil => simp only [grid,mem_singleton] at hu; subst u; simp [keyFloor]
  | cons k j ih => cases u with
    | nil => simp [grid] at hu
    | cons p u =>
      obtain ⟨hp,ht⟩ := (LowerFlow12.cons_mem_consUnion ..).mp hu
      obtain ⟨hpp,hpk⟩ := (mem_cell hη).mp hp
      obtain ⟨hl,hr⟩ := idx_bounds hη hpp; rw [hpk] at hl hr
      change _ ≤ b p at hl; change b p < _ at hr
      obtain ⟨ht1,ht2⟩ := ih ht
      change left η k+keyFloor η j ≤ b p+ell u ∧ _
      simp only [ell_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      change _ ∧ _ ≤ left η k+keyFloor η j+_; constructor <;> linarith only [hl,hr,ht1,ht2]

def Tag.Tmin (T : Tag) (η : ℝ) := exp (ell T.pre + ell T.post + keyFloor η T.axes)
def Tag.R (T : Tag) (η X : ℝ) := X/T.Tmin η

/-- All primes on `[1.1R,1.8R]`, endpoints included. No statistical property is built in. -/
def interval (R : ℝ) : Finset ℕ := (⌊(18/10)*R⌋₊).primesLE.filter fun (P : ℕ) => (11/10)*R ≤ (P:ℝ)
lemma mem_interval {R : ℝ} (hR : 0<R) {P : ℕ} :
    P∈interval R ↔ P.Prime ∧ (11/10)*R ≤ (P:ℝ) ∧ (P:ℝ) ≤ (18/10)*R := by
  simp only [interval,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (show 0 ≤ (18/10)*R by positivity)]; tauto
lemma Tag.R_pos (T : Tag) (η : ℝ) {X : ℝ} (hX : 0<X) : 0<T.R η X := div_pos hX (exp_pos _)

/-- Sharp prefix product envelope, using the LEFT endpoints of ALL small cells. -/
theorem Tag.range {η : ℝ} (hη : 0<η) (T : Tag) {u : List ℕ} (hu : u∈grid η T.axes)
    (hp : ∀ p∈T.lower u, p.Prime) : T.Tmin η ≤ ((T.lower u).prod:ℝ) ∧
    ((T.lower u).prod:ℝ) ≤ T.Tmin η * exp ((T.axes.length:ℝ)*η) := by
  have he : exp (ell (T.lower u)) = ((T.lower u).prod:ℝ) := by
    rw [ell_prod (fun p h => (hp p h).pos),b,exp_log (Nat.cast_pos.mpr (List.prod_pos (fun p h => (hp p h).pos)))]
  rw [← he,Tag.Tmin,← exp_add,exp_le_exp,exp_le_exp,Tag.lower,ell_append,ell_append]
  obtain ⟨h1,h2⟩ := cell_envelope hη hu; constructor <;> linarith only [h1,h2]

theorem Tag.dyad {η X : ℝ} (hη : 0<η) (hX : 0<X) (T : Tag) {u : List ℕ} (hu : u∈grid η T.axes)
    (hp : ∀p∈T.lower u, p.Prime) (hsp : (18/10)*exp ((T.axes.length:ℝ)*η)<2)
    {P : ℕ} (hP : P∈interval (T.R η X)) : (11/10)*X ≤ (T.parent P u : ℝ) ∧ (T.parent P u : ℝ) < 2*X := by
  obtain ⟨_,h₁,h₂⟩ := (mem_interval (T.R_pos η hX)).mp hP
  obtain ⟨hl,hr⟩ := T.range hη hu hp
  rw [← T.prod_word,List.prod_append,List.prod_singleton,Nat.cast_mul]
  have hprod : T.Tmin η * (T.R η X) = X := by exact mul_div_cancel₀ X (show T.Tmin η ≠ 0 from (exp_pos _).ne')
  constructor
  · calc (11/10)*X = T.Tmin η * ((11/10)*T.R η X) := by linear_combination (11/10) * (hprod.symm)
         _ ≤ _ := mul_le_mul hl h₁ (by have := T.R_pos η hX; positivity) (by positivity)
  · calc _ ≤ (T.Tmin η * exp ((T.axes.length:ℝ)*η))*((18/10)*T.R η X) := mul_le_mul hr h₂ (by positivity) (by dsimp [Tag.Tmin]; positivity)
         _ = ((18/10)*exp ((T.axes.length:ℝ)*η))*X := by linear_combination ((18/10)*exp ((T.axes.length:ℝ)*η))*hprod
         _ < 2*X := mul_lt_mul_of_pos_right hsp hX

/-- The frozen words need only be internally ordered, not separated into individual
mesh cells. Distinct IDs at the two variable boundaries give strict order. -/
theorem Tag.order {s η lo hi} (hη : 0<η) (T : Tag) (hS : Shape s η lo hi (ids η T.pre) T.axes (ids η T.post))
    {u₀ u : List ℕ} (h0 : (T.lower u₀).Pairwise (· < ·)) (hprime : ∀p∈T.post, p.Prime)
    (hu : u∈grid η T.axes) : (T.lower u).Pairwise (· < ·) := by
  obtain ⟨hp,hi⟩ := (mem_grid hη).mp hu
  obtain ⟨ha,hrest,hcross⟩ := List.pairwise_append.mp h0
  have hc := (List.pairwise_append.mp hrest).2.1
  have hi' : (ids η u).Pairwise (· < ·) := hi ▸ hS.ordered
  have hs := (List.pairwise_map.mp hi').imp_of_mem (fun _ hq h => prime_lt_of_key_lt hη (hp _ hq) h)
  apply List.pairwise_append.mpr; refine ⟨ha,List.pairwise_append.mpr ⟨hs,hc,?_⟩,?_⟩
  · intro p h q hq; apply prime_lt_of_key_lt hη (hprime q hq)
    exact hS.later _ (hi ▸ List.mem_map_of_mem h) _ (List.mem_map_of_mem hq)
  · intro p h q hq; rcases List.mem_append.mp hq with hu|hc
    · apply prime_lt_of_key_lt hη (hp q hu); exact hS.prior _ (List.mem_map_of_mem h) _ (hi ▸ List.mem_map_of_mem hu)
    · exact hcross p h q (List.mem_append_right _ hc)

end
end MarkedBox12
