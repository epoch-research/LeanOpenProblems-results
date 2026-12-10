import Submission.R970.PhysicalRosserParityBridge

/-! # A converse support bridge and stability of the alternating cube tests
No hypothesis on a perturbed path being admissible is used. Only the source path
is tested, in its ascending order. The final prime is not a small-mesh coordinate.
-/
namespace MarkedBox12
open PhysicalRosser Erdos970.Rosser Real
open scoped Classical
noncomputable section

lemma ell_append (a c : List ℕ) : ell (a++c) = ell a+ell c := by simp [ell]

/-- Zero-based odd ascending indices are precisely the checked `q`'s in pairs `(p,q)`. -/
def Asc (Y : ℝ) (v : List ℕ) : Prop := ∀ i (hi : i<v.length), Odd i →
  2*b v[i] ≤ Y + ell (v.take i)

/-- At most `k` coordinates are paid for. Frozen parts have zero cost regardless of length. -/
inductive Drift (η : ℝ) : ℕ → List ℕ → List ℕ → Prop
  | nil : Drift η 0 [] []
  | keep {k v v'} (p : ℕ) : Drift η k v v' → Drift η k (p::v) (p::v')
  | move {k v v' p q} : |b q-b p| ≤ η → Drift η k v v' → Drift η (k+1) (p::v) (q::v')

namespace Drift
variable {η : ℝ} {k : ℕ} {v v' : List ℕ}
lemma refl (v : List ℕ) : Drift η 0 v v := by induction v with | nil => exact .nil | cons p _ ih => exact .keep p ih
lemma front (h : Drift η k v v') (a : List ℕ) : Drift η k (a++v) (a++v') := by
  induction a with | nil => exact h | cons p _ ih => exact .keep p ih
lemma back (h : Drift η k v v') (c : List ℕ) : Drift η k (v++c) (v'++c) := by
  induction h with | nil => exact refl c | keep p _ ih => exact .keep p ih | move h _ ih => exact .move h ih
lemma length_eq (h : Drift η k v v') : v.length = v'.length := by induction h <;> simp_all
lemma take_loss (h : Drift η k v v') (hη : 0 ≤ η) (i : ℕ) :
    ell (v.take i) ≤ ell (v'.take i) + (k:ℝ)*η := by
  induction h generalizing i with
  | nil => simp
  | @keep k v v' p hh ih => cases i with
    | zero => simp; positivity
    | succ i => simp only [List.take_succ_cons,ell_cons]; linarith only [ih i]
  | @move k v v' p q he hh ih => cases i with
    | zero => simp; positivity
    | succ i => simp only [List.take_succ_cons,ell_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]; linarith only [ih i,(abs_le.mp he).1]
lemma at_bound (h : Drift η k v v') (hη : 0 ≤ η) (i : ℕ) (hi : i < v'.length) :
    b v'[i] ≤ b (v[i]'(h.length_eq.symm ▸ hi)) + η := by
  induction h generalizing i with
  | nil => simp at hi
  | keep p hh ih => cases i with
    | zero => simpa using hη
    | succ i => exact ih i (by simpa using hi)
  | move he hh ih => cases i with
    | zero => simpa only [List.getElem_cons_zero] using (sub_le_iff_le_add'.mp (abs_le.mp he).2)
    | succ i => exact ih i (by simpa using hi)

/-- All alternating constraints survive a total allowance `(k+2)η`, uniformly in
where on the original complete path the mark occurred. -/
theorem asc (h : Drift η k v v') (hη : 0 ≤ η) {Y : ℝ} (ha : Asc Y v) :
    Asc (Y+((k:ℝ)+2)*η) v' := by
  intro i hi ho
  have h1 := ha i (h.length_eq.symm ▸ hi) ho
  have h2 := h.at_bound hη i hi
  have h3 := h.take_loss hη i
  linarith only [h1,h2,h3]
end Drift

lemma Asc.terminal {Y : ℝ} {v : List ℕ} (h : Asc Y v) (he : Even v.length) (P : ℕ) : Asc Y (v++[P]) := by
  intro i hi ho
  have hi' : i < v.length := by
    rw [Nat.even_iff] at he; rw [Nat.odd_iff] at ho; simp at hi; omega
  simpa only [List.getElem_append_left hi',List.take_append_of_le_length hi'.le] using h i hi' ho

/-- Strict genuine descending tests, including the final position if checked.
The log of the completed product, not the log of its original prefix, pays the budget. -/
theorem strict_tests {D Y : ℝ} {l : List ℕ} (hd : 0<D) (hp : ∀p∈l, 0<p)
    (ho : Odd l.length) (h : Asc Y l) (hsl : ell l+Y < log D) :
    ∀ (a : List ℕ) (p : ℕ) (t : List ℕ), l.reverse = a++p::t → Even (a.length+1) → (a.prod:ℝ)*(p:ℝ)^3 < D := by
  intro a p t he hpar
  have e : l = t.reverse ++ p :: a.reverse := by simpa [List.reverse_cons,List.append_assoc] using congrArg List.reverse he
  have hl : l.length = t.length+1+a.length := by simp [e]; omega
  have ht : Odd t.length := by rw [Nat.odd_iff] at ho ⊢; rw [Nat.even_iff] at hpar; omega
  have hi : t.reverse.length < l.length := by simp only [List.length_reverse,hl]; omega
  have htest := h t.reverse.length hi (by simpa using ht)
  simp only [e,List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero,List.take_left,ell_rev] at htest
  rw [e,ell_append,ell_cons,ell_rev,ell_rev] at hsl
  have hpq : 0<p := hp p (by simp [e])
  have hpa : ∀ q∈a, 0<q := fun q hq => hp q (by simp [e,hq])
  have hP : (0:ℝ) < p := Nat.cast_pos.mpr hpq
  have hA : (0:ℝ) < a.prod := Nat.cast_pos.mpr (List.prod_pos hpa)
  apply (Real.log_lt_log_iff (mul_pos hA (pow_pos hP _)) hd).mp
  rw [Real.log_mul hA.ne' (pow_ne_zero _ hP.ne'),Real.log_pow]
  rw [ell_prod hpa] at hsl
  change b a.prod + (3:ℝ)*b p < _
  linarith only [htest,hsl]

/-- Ordinary dyadic slack `Y₀=log(D/(4X))`, independent of the size of the terminal interval. -/
theorem dyadic_slack {D X η : ℝ} {k : ℕ} {l : List ℕ} (hD : 0<D) (hX : 0<X)
    (hp : ∀p∈l, 0<p) (hsize : (l.prod:ℝ) ≤ 2*X) (he : ((k:ℝ)+2)*η < log 2) :
    ell l + (log (D/(4*X)) + ((k:ℝ)+2)*η) < log D := by
  have hh := log_le_log (Nat.cast_pos.mpr (List.prod_pos hp)) hsize
  rw [log_mul (by norm_num) hX.ne'] at hh
  rw [ell_prod hp, b,log_div hD.ne' (by positivity),log_mul (by norm_num) hX.ne']
  have h4 : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  linarith only [hh,h4,he]

/-- Converse to trace soundness: all and only the required even takes need pass.
Skipped primes impose no tests. The source list can be ANY descending prime pool. -/
private theorem sublist_take {D : ℕ} {u ps : List ℕ} (hu : u.Sublist ps) (a : List ℕ)
    (h : Legal (D:ℝ) (a++u)) : a.prod*u.prod ∈ moduli (cubeCut D) ps a.prod (decide (Odd a.length)) := by
  induction hu generalizing a with
  | slnil => simp [moduli]
  | cons p _ ih => cases hb : decide (Odd a.length) <;> simp only [moduli,List.mem_append]; all_goals exact Or.inl (by simpa only [hb] using ih a h)
  | @cons_cons u ps p hu ih =>
    have hl : Legal (D:ℝ) ((a++[p])++u) := by simpa [List.append_assoc] using h
    have hh := ih (a++[p]) hl
    have hg : decide (Odd (a++[p]).length) = !decide (Odd a.length) := by
      simp only [List.length_append,List.length_singleton,← decide_not]; congr 1; apply propext
      rw [Nat.odd_iff,Nat.odd_iff]; omega
    simp only [List.prod_append,List.prod_singleton,hg] at hh
    cases hb : decide (Odd a.length) with
    | false => exact List.mem_append_right _ (by simpa [hb,mul_assoc] using hh)
    | true =>
      have ho := of_decide_eq_true hb
      have he : Even (a.length+1) := by rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
      have hp := h a p u rfl he
      have hcut : cubeCut D a.prod p = true := decide_eq_true (by exact_mod_cast hp)
      simp only [moduli,hcut,if_true,List.mem_append]; exact Or.inr (by simpa [hb,mul_assoc] using hh)

theorem mem_cubeCut_of_legal {D : ℕ} {u ps : List ℕ} (hu : u.Sublist ps) (h : Legal (D:ℝ) u) :
    u.prod ∈ moduli (cubeCut D) ps 1 false := by simpa using sublist_take hu [] (by simpa using h)

end
end MarkedBox12
