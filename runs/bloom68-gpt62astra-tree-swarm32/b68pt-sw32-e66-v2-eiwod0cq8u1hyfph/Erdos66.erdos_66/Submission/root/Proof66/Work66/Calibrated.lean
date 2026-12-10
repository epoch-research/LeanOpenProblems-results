import Submission.Proof66.Work66.WordMean

/-! Calibration of the transfer mass by the two field-mask densities. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Erdos66.SlotGuard
open scoped Classical
namespace E66.Radix.WordQuery
variable (q : WordQuery) (L : Layout)

/-- Number of free digit degrees in a slot. -/
def free (k : ℕ) : ℕ := (if q.leftOn (q.base+k) then 1 else (q.slotAt L k).p) *
  (if q.rightOn (q.base+k) then 1 else (q.slotAt L k).p)
/-- Field calibration contributed by both operands in a slot. -/
def used (k : ℕ) : ℕ := (if q.leftOn (q.base+k) then (q.slotAt L k).p else 1) *
  (if q.rightOn (q.base+k) then (q.slotAt L k).p else 1)

def rootRatio (k : ℕ) (j : Fin q.J) (cx cy : Bit) : ℝ :=
  (q.raw L k j cx cy : ℝ) / q.free L k

def rankAverage (cx cy : Fin q.depth → Bit) : ℝ :=
  (∑ j : q.keep, ∏ k : Fin q.depth, q.rootRatio L k j.val (cx k) (cy k)) / q.J

def guardLow : ℝ := ∏ k : Fin q.depth, (1-1/((q.slotAt L k).S:ℝ))
def guardHigh : ℝ := ∏ k : Fin q.depth, (1+1/((q.slotAt L k).S:ℝ))

def value : ℝ := q.total L * (∏ k : Fin q.depth, (q.used L k:ℝ)) / L.M (q.base+q.depth)

lemma free_pos (k : ℕ) : 0 < q.free L k := by
  have hp : 0 < (q.slotAt L k).p := Nat.zero_lt_one.trans (q.slotAt L k).hp
  unfold free; split <;> split <;> positivity

lemma used_pos (k : ℕ) : 0 < q.used L k := by
  have hp : 0 < (q.slotAt L k).p := Nat.zero_lt_one.trans (q.slotAt L k).hp
  unfold used; split <;> split <;> positivity

lemma sumFlat_eq (hJ : 0 < q.J) (cx cy : Fin q.depth → Bit) :
    q.sumFlat L cx cy = q.rankAverage L cx cy * q.J * ∏ k : Fin q.depth, (q.free L k:ℝ) := by
  have hJR : (q.J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  unfold sumFlat rankAverage
  rw [div_mul_cancel₀ _ hJR, sum_mul]
  apply sum_congr rfl; intro j _
  rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _
  simp [rootRatio, (show (q.free L i : ℝ)≠0 by exact_mod_cast (q.free_pos L i).ne')]

lemma volume : (L.M (q.base+q.depth):ℝ) =
    (L.M q.base:ℝ)*(∏ k : Fin q.depth, ((q.slotAt L k).S:ℝ))^2*
      (∏ k : Fin q.depth, (q.free L k:ℝ)) * ∏ k : Fin q.depth, (q.used L k:ℝ) := by
  have hun (k : Fin q.depth) : ((q.slotAt L k).size:ℝ) =
      ((q.slotAt L k).S:ℝ)^2 * q.free L k * q.used L k := by
    unfold Slot.size free used; split <;> split <;> push_cast <;> ring
  have hM (w : ℕ) : L.M (q.base+w) = L.M q.base * ∏ k : Fin w, (L.slot (q.base+k.val)).size := by
    induction w with
    | zero => simp
    | succ w ih => rw [show q.base+(w+1)=q.base+w+1 by omega,succSize, ih, Fin.prod_univ_castSucc];simp [Nat.mul_assoc]
  rw [hM]; push_cast; simp_rw [show (fun k : Fin q.depth => ((L.slot (q.base+k.val)).size:ℝ)) = _ from funext hun]
  simp only [prod_mul_distrib,prod_pow]; ring

lemma guardLow_mul_prodS : q.guardLow L * (∏ k : Fin q.depth, ((q.slotAt L k).S:ℝ)) =
      ∏ k : Fin q.depth, (((q.slotAt L k).S:ℝ)-1) := by
  rw [guardLow, ← prod_mul_distrib]; apply prod_congr rfl; intro k hk
  have h : ((q.slotAt L k).S:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans (q.slotAt L k).hS).ne'
  field_simp

lemma guardHigh_mul_prodS : q.guardHigh L * (∏ k : Fin q.depth, ((q.slotAt L k).S:ℝ)) =
      ∏ k : Fin q.depth, (((q.slotAt L k).S:ℝ)+1) := by
  rw [guardHigh, ← prod_mul_distrib]; apply prod_congr rfl; intro k hk
  have h : ((q.slotAt L k).S:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans (q.slotAt L k).hS).ne'
  field_simp

/-- Normalized estimate: root-averages per target carry vector are all that remains of the
    constrained field calculation, even if the word has many guard digits. -/
lemma value_bounds (hJ : 0<q.J) {u v : ℝ} (hu : 0≤u)
    (hlo : ∀ ex ey, u ≤ q.rankAverage L ex ey) (hhi : ∀ ex ey, q.rankAverage L ex ey ≤ v) :
    (1-2*q.J/L.M q.base)*q.guardLow L^2*u ≤ q.value L ∧
    q.value L ≤ (1+2*q.J/L.M q.base)*q.guardHigh L^2*v := by
  let pf := ∏ k : Fin q.depth, (q.free L k:ℝ)
  let pu := ∏ k : Fin q.depth, (q.used L k:ℝ)
  let ps := ∏ k : Fin q.depth, ((q.slotAt L k).S:ℝ)
  have pf0 : 0 < pf := prod_pos fun k _ => by exact_mod_cast q.free_pos L k
  have pu0 : 0 < pu := prod_pos fun k _ => by exact_mod_cast q.used_pos L k
  have ps0 : 0 < ps := prod_pos fun k _ => by exact_mod_cast (Nat.zero_lt_one.trans (q.slotAt L k).hS)
  have hm := q.volume L; change (L.M (q.base+q.depth):ℝ) = (L.M q.base:ℝ)*ps^2*pf*pu at hm
  have jr : 0 < (q.J:ℝ) := by exact_mod_cast hJ
  have md : 0 < (L.M q.base:ℝ) := by exact_mod_cast L.M_pos q.base
  have mx : 0 < (L.M (q.base+q.depth):ℝ) := by exact_mod_cast L.M_pos _
  have H := q.total_bounds L (U:=u*q.J*pf) (V:=v*q.J*pf) (by positivity)
    (fun ex ey => by rw [q.sumFlat_eq L hJ]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlo ex ey) jr.le) pf0.le)
    (fun ex ey => by rw [q.sumFlat_eq L hJ]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hhi ex ey) jr.le) pf0.le)
  rw [← q.guardLow_mul_prodS L, ← q.guardHigh_mul_prodS L] at H
  change (((L.M q.base:ℝ)/q.J-2) * (q.guardLow L*ps)^2 * (u*q.J*pf) ≤ (q.total L:ℝ)) ∧
    (q.total L:ℝ) ≤ (((L.M q.base:ℝ)/q.J+2) * (q.guardHigh L*ps)^2 * (v*q.J*pf)) at H
  unfold value; change _ ≤ (q.total L:ℝ)*pu/(L.M (q.base+q.depth)) ∧ _ ≤ _
  constructor
  · apply (le_div_iff₀ mx).mpr; rw [hm]
    convert mul_le_mul_of_nonneg_right H.1 pu0.le using 1 <;> field_simp [jr.ne',md.ne'] <;> ring
  · apply (div_le_iff₀ mx).mpr; rw [hm]
    convert mul_le_mul_of_nonneg_right H.2 pu0.le using 1 <;> field_simp [jr.ne',md.ne'] <;> ring

end E66.Radix.WordQuery
