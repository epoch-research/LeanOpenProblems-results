import Submission.Shape9

/-! # A long affine time row, after modular and final corrections, has both colors -/

namespace Erdos138.Q

open Erdos138.Quantized

theorem long_row12 {I : Type*} {k R L h C H G : ℕ}
    (p : I → ℕ) (b : I → Bool) (g : (i : I) → ZMod (p i) → Fin H) (f : I → Fin R → Fin G)
    {w : Fin k → I} {e : Fin k → Fin R} (model : Shape9.Model w e h C) (hh : 0<h) (hC : 0<C)
    (r : I) {x s : ℕ} (hs : 0<s) (u : Fin L → Fin k) (hu : ∀ j, w (u j) = r)
    (hv : ∀ j, (u j).val = x + j.val*s)
    (hf : f r ∈ goodIntRows L (fun v : Fin R ↦ b r ^^ ((g r (v.val : ZMod (p r))).val == 0)))
    (c : Bool) : ∃ t, ((b (w t) ^^ ((g (w t) ((e t).val : ZMod (p (w t)))).val == 0)) ^^
      ((f (w t) (e t)).val == 0)) = c := by
  classical
  let pre (v : Fin R) := b r ^^ ((g r (v.val : ZMod (p r))).val == 0)
  have hz := (mem_goodIntRows pre (f r)).mp hf (e ∘ u) (model.quad_int hh hC hs r u hu hv) (!c)
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  use u j
  let F (i : I) (v : Fin R) := ((b i ^^ ((g i (v.val : ZMod (p i))).val == 0)) ^^ ((f i v).val == 0))
  change F (w (u j)) (e (u j)) = c
  rw [hu j]
  have hbc : ∀ x y : Bool, x ≠ !y → x = y := by decide
  have he := hbc _ _ hj
  simpa only [repairBit,pre,F,Function.comp_apply,Bool.beq_eq_decide_eq] using he

end Erdos138.Q
