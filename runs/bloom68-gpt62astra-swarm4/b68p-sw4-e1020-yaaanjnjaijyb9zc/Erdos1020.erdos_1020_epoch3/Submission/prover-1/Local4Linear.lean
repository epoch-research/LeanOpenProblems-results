import Submission.Packed

/-! # Exact affine dual checking on rational orbit averages

Unlike the integer leaf checker, this checker never rounds an objective. A positive
integer multiple of the *exact* objective is obtained, with all columns (including
auxiliary eight-set columns) accounted for. Packing is injective by `Packed`'s proved
no-carry bound. There are no assumptions on the rational vector in this checker.
-/
namespace Erdos1020.Local4.Linear
open Finset Packed
variable {n : ℕ}

def dot (ts : Terms n) (z : Fin n → ℚ) := (ts.map fun t ↦ (t.2 : ℚ) * z t.1).sum
@[simp] theorem dot_nil (z : Fin n → ℚ) : dot [] z = 0 := rfl
@[simp] theorem dot_cons (t : Fin n × ℕ) (ts : Terms n) (z : Fin n → ℚ) :
    dot (t :: ts) z = t.2 * z t.1 + dot ts z := by simp [dot]
@[simp] theorem dot_append (s t : Terms n) (z : Fin n → ℚ) : dot (s++t) z = dot s z + dot t z := by simp [dot]
@[simp] theorem dot_scale (w : ℕ) (s : Terms n) (z : Fin n → ℚ) : dot (scale w s) z = w * dot s z := by
  simp [scale,dot,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]

theorem dot_eq_sum (s : Terms n) (z : Fin n → ℚ) : dot s z = ∑ i, (coeff s i : ℚ) * z i := by
  induction s with
  | nil => simp [coeff]
  | cons t s ih =>
    simp only [dot_cons,coeff,eval_cons,Nat.cast_add,add_mul,sum_add_distrib, mul_ite,mul_one,mul_zero,
      Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at *
    rw [ih]

def Good (z : Fin n → ℚ) (r : Row n) : Prop := dot r.pos z ≤ dot r.neg z + r.bound

theorem good_nil (z : Fin n → ℚ) : Good z (nilRow n) := by simp [Good,nilRow]
theorem good_plus {z : Fin n → ℚ} {r q : Row n} (hr : Good z r) (hq : Good z q) : Good z (plus r q) := by
  simp only [Good,plus,dot_append,Int.cast_add] at *; linarith
theorem good_scaled {z : Fin n → ℚ} {r : Row n} (w : ℕ) (hr : Good z r) : Good z (scaled w r) := by
  simpa only [Good,scaled,dot_scale,Int.cast_mul,Int.cast_natCast,mul_add] using
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℚ) w)

/-- A discovered list gives only nonnegative integer multipliers and source rows. -/
def combo (l : List (ℕ × Row n)) : Row n :=
  l.foldr (fun (w,r) t ↦ plus (scaled w r) t) (nilRow n)

theorem combo_cons {z : Fin n → ℚ} (w : ℕ) {r : Row n} {l : List (ℕ × Row n)}
    (hr : Good z r) (hl : Good z (combo l)) : Good z (combo ((w,r)::l)) := good_plus (good_scaled w hr) hl

theorem good_combination {z : Fin n → ℚ} {rows : Array (Row n)}
    (hr : ∀ r ∈ rows, Good z r) (ys : List (ℕ × ℕ)) : Good z (Packed.combination rows ys) := by
  induction ys with
  | nil => exact good_nil z
  | cons t l ih =>
    apply good_plus _ ih; apply good_scaled
    by_cases hi : t.1 < rows.size
    · simpa [hi] using hr rows[t.1] (Array.getElem_mem hi)
    · simpa [hi] using good_nil (n:=n) z

def exactCheck (obj c : Row n) (d bits : ℕ) : Bool :=
  let p := scale d obj.pos ++ c.neg
  let q := scale d obj.neg ++ c.pos
  0 < d && mass p < 2^bits && mass q < 2^bits && encode p bits == encode q bits &&
    c.bound ≤ (d : ℤ) * obj.bound

theorem close {z : Fin n → ℚ} {obj c : Row n} (d bits : ℕ) (hc : Good z c)
    (h : exactCheck obj c d bits) : Good z obj := by
  simp only [exactCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd,hp⟩,hq⟩,hk⟩,hb⟩ := h
  have he (i : Fin n) := eval_eq_of_check _ _ bits hp hq hk (fun j ↦ if i=j then 1 else 0)
  change ∀ i, coeff _ i = coeff _ i at he
  have hq : dot (scale d obj.pos ++ c.neg) z = dot (scale d obj.neg ++ c.pos) z := by
    rw [dot_eq_sum,dot_eq_sum]; simp_rw [he]
  simp only [dot_append,dot_scale] at hq
  have hb' : (c.bound : ℚ) ≤ (d : ℚ) * obj.bound := by exact_mod_cast hb
  apply le_of_mul_le_mul_left (a:=(d : ℚ)) _ (by exact_mod_cast hd)
  unfold Good at *; rw [mul_add]; linarith

end Erdos1020.Local4.Linear
