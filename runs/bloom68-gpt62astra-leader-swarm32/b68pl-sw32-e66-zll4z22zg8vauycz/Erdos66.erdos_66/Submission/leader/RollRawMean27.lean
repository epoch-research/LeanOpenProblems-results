import Submission.RawMean27
import Submission.RollTape10

/-! Unbuffered means and fixed-label upper bounds in the actual rolling model. -/
namespace Erdos66.Roll.Raw27
open Finset
variable (M : Model)
local instance factp (c : ℕ) : Fact (M.p c).Prime := ⟨M.prime_p c⟩
private theorem Upos (u : ℕ) : 0 < M.U u := by
  induction u with
  | zero => exact M.seed_pos
  | succ n ih => exact Nat.mul_pos ih (pow_pos (Nat.mul_pos (M.b_pos _) (M.prime_p _).pos) _)
local instance U_nezero (u : ℕ) : NeZero (M.U u) := ⟨(Upos M u).ne'⟩

/-- The active indices of one wall, restricted to the coordinate product. -/
def active (u d t : ℕ) : Finset (Fin d) := univ.filter fun c ↦ u + c.val ∈ M.wall t

def shared (u d t s : ℕ) := active M u d t ∩ active M u d s

/-- Free mass on one-sided and unused coordinates. -/
def freeMass (u d t s : ℕ) : ℕ := ∏ c ∈ univ \ shared M u d t s,
  if c ∈ active M u d t ∪ active M u d s then M.p (u+c.val) else (M.p (u+c.val))^2

/-- Number of solutions in the common fields for one pair of slope labels, i.e.
conditioned on the `ZMod (M.U u)` prefix and its forced complement. -/
noncomputable def singleCorr {u d : ℕ} (t s : ℕ) (z : WallGrid M u d) (i j : ℕ) : ℕ :=
  ∏ c ∈ shared M u d t s, Construction.parabCount
    (M.slope (u+c.val) i : ZMod (M.p (u+c.val))) (M.slope (u+c.val) j) (z.2 c).1 (z.2 c).2

theorem singleCorr_le_two_pow {u d : ℕ} (t s : ℕ) (z : WallGrid M u d) (i j : ℕ)
    (hchar : ∀ c ∈ shared M u d t s, ringChar (ZMod (M.p (u+c.val))) ≠ 2)
    (hA : ∀ c ∈ shared M u d t s, (M.slope (u+c.val) i : ZMod (M.p (u+c.val))) ≠ 0)
    (hB : ∀ c ∈ shared M u d t s, (M.slope (u+c.val) j : ZMod (M.p (u+c.val))) ≠ 0)
    (hAB : ∀ c ∈ shared M u d t s,
       (M.slope (u+c.val) i + M.slope (u+c.val) j : ZMod (M.p (u+c.val))) ≠ 0) :
    singleCorr M t s z i j ≤ 2^(shared M u d t s).card := by
  apply prod_le_pow_card; intro c hc
  exact Construction.parabCount_le_two (hchar c hc) (hA c hc) (hB c hc) (hAB c hc)

private def factor {u d : ℕ} (t i : ℕ) (c : Fin d) (x : ZMod (M.p (u+c.val)) × ZMod (M.p (u+c.val))) : ℝ :=
  RawMean.graph (if c ∈ active M u d t then some (M.slope (u+c.val) i : ZMod (M.p (u+c.val))) else none) x

open scoped Classical in
private theorem raw_indicator {u d t : ℕ} (a : WallGrid M u d)
    (hA : ∀ c ∈ active M u d t, (M.slope (u+c.val) (M.gridLabel t a) : ZMod (M.p (u+c.val))) ≠ 0) :
    (∏ c : Fin d, factor M t (M.gridLabel t a) c (a.2 c)) = (if M.gridRaw u d t a then (1:ℝ) else 0) := by
  classical
  split_ifs with h
  · refine prod_eq_one fun c _ ↦ ?_
    by_cases hc : c ∈ active M u d t
    · have he := h c ((mem_filter.mp hc).2)
      simp only [factor, hc, if_true, RawMean.graph, ite_eq_left_iff]; intro hne
      exact False.elim <| hne ((eq_div_iff (hA c hc)).2 he)
    · simp [factor, hc, RawMean.graph]
  · change ¬(∀ c : Fin d, u+c.val ∈ M.wall t → _) at h
    push_neg at h
    obtain ⟨c,hc,hc'⟩ := h
    have hin : c ∈ active M u d t := mem_filter.mpr ⟨mem_univ _, hc⟩
    exact prod_eq_zero (mem_univ c) (by simp [factor, hin, RawMean.graph, eq_div_iff (hA c hin), hc'])

private theorem fiber_formula {u d : ℕ} (t s : ℕ) (z : WallGrid M u d) (i j : ℕ) :
   (∑ x : (c : Fin d) → ZMod (M.p (u+c.val)) × ZMod (M.p (u+c.val)),
     (∏ c, factor M t i c (x c)) * ∏ c, factor M s j c (z.2 c - x c)) =
     (freeMass M u d t s : ℝ) * singleCorr M t s z i j := by
  classical
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun c x ↦ factor M t i c x * factor M s j c (z.2 c - x))]
  simp_rw [factor, RawMean.chart_pair]
  rw [← prod_sdiff (s₁ := shared M u d t s) (s₂ := univ) (subset_univ _)]
  simp only [freeMass, singleCorr, Nat.cast_prod, Nat.cast_ite, Nat.cast_pow]
  congr 1
  · refine prod_congr rfl fun c hc ↦ ?_
    have hn := (mem_sdiff.mp hc).2
    by_cases ha : c ∈ active M u d t <;> by_cases hb : c ∈ active M u d s <;> simp [shared,ha,hb] at hn ⊢
  · refine prod_congr rfl fun c hc ↦ ?_
    rcases mem_inter.mp hc with ⟨ha,hb⟩; simp [ha,hb]

/-- Exact unbuffered factorization for any filter on the pair of slope labels. -/
theorem sum_gridWeight_eq {u d : ℕ} (t s : ℕ) (z : WallGrid M u d) (B : ℕ → ℕ → Prop)
    [DecidableRel B]
    (hA : ∀ c ∈ active M u d t, ∀ i < M.k t, (M.slope (u+c.val) i : ZMod (M.p (u+c.val))) ≠ 0)
    (hB : ∀ c ∈ active M u d s, ∀ j < M.k s, (M.slope (u+c.val) j : ZMod (M.p (u+c.val))) ≠ 0) :
    (∑ a : WallGrid M u d, M.gridWeight u d t s B a (z-a)) =
     (freeMass M u d t s : ℤ) * ∑ r : ZMod (M.U u),
       if B (r.val % M.k t) ((z.1-r).val % M.k s) then
         (singleCorr M t s z (r.val % M.k t) ((z.1-r).val % M.k s) : ℤ) else 0 := by
  classical
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hb : B (r.val % M.k t) ((z.1-r).val % M.k s)
  · simp only [hb, if_true]
    rw [← fiber_formula]
    refine sum_congr rfl fun x _ ↦ ?_
    let a : WallGrid M u d := (r,x)
    have h1 := raw_indicator M (u:=u) (d:=d) (t:=t) a (fun c hc ↦ hA c hc _ (Nat.mod_lt _ (M.k_pos _)))
    have h2 := raw_indicator M (u:=u) (d:=d) (t:=s) (z-a) (fun c hc ↦ hB c hc _ (Nat.mod_lt _ (M.k_pos _)))
    change ((M.gridWeight u d t s B a (z-a) : ℤ) : ℝ) = (∏ c, factor M t (M.gridLabel t a) c (a.2 c)) * ∏ c, factor M s (M.gridLabel s (z-a)) c ((z-a).2 c)
    rw [h1,h2]
    have hh : B (M.gridLabel t a) (M.gridLabel s (z-a)) := hb
    simp only [Model.gridWeight,hh,and_true]
    split_ifs <;> simp_all
  · simp only [hb, if_false, mul_zero]; refine sum_eq_zero fun x _ ↦ ?_
    have hh : ¬B (M.gridLabel t ((r,x) : WallGrid M u d)) (M.gridLabel s (z-(r,x))) := hb
    simp [Model.gridWeight,hh]

end Erdos66.Roll.Raw27
#print axioms Erdos66.Roll.Raw27.sum_gridWeight_eq
