import Submission.PC.Chart
import Submission.PC.Geometry

namespace PC

/-- On a fitting radix progression, digit energy has a common positive quadratic
coefficient on all fibers of the hash, even after relabelling the hash values. -/
theorem radix_isRow {k t B R a d : ℕ} {H : Type*} [DecidableEq H]
    (hR : R = 4 * k ^ 2 + 1) (hRB : R < B) (hB : 0 < B) (ht : 0 < t) (hd : 0 < d)
    (fit : a + (k - 1) * d < B ^ t) (w : Fin k → H) (v : Fin k → Fin (t * B ^ 2 + 1))
    (hlo : ∀ x y : Fin k, w x = w y ↔ hash B R t (a + x.val * d) = hash B R t (a + y.val * d))
    (hv : ∀ j : Fin k, (v j).val = energy B t (a + j.val * d)) :
    ∃ M : Fin (t * B ^ 2 + 1), 0 < M.val ∧ IsRow w v M.val := by
  have hterm (j : ℕ) (hj : j < k) : a + j * d < B ^ t := lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_pred_of_lt hj)) a) fit
  refine geometry_of_chords digit_expansion digit_of_sum hB ht hd (fun j => hterm j.val j.isLt)
    w v hlo hv ?_
  intro x y x' y' hxy hx'y'
  exact common_digit_velocity hR hRB (carry B a d)
    (fun i j _ => carry_le hB a d i j) (fun j _ => carry_zero B a d j)
    (fun j hj => hash_add_mul_full hB (hterm j hj)) (fun j _ i _ => digit_add_mul hB a d i j)
    x y x' y' ((hlo x y).mp hxy) ((hlo x' y').mp hx'y')

end PC
