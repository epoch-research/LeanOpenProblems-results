import Submission.BarGraphSym
import Submission.BarGraphCert

/-!
# Four unit neighbors at every polygon index

A single cartesian bar gives a unit distance after a half-turn at its far endpoint.
Apply the common reflection and rotation, then use the certified full-sector offset
at the far end. Reversing a bar negates the relative offset. The four output indices
are distinguished by signed site and offset residue, not by any assumption on coordinates.
-/

namespace E97Core
noncomputable section
open EdgeCert

/-- A sign mismatch is permitted only at the axial site, where the imaginary part vanishes. -/
private theorem atom_label (z : Row → ℝ) {b : Row} {v : Vertex} {s : ℤ}
    (hv : baseVert b = v) (hs : signI b = s ∨ v = 0) :
    atom z b = rot (sector v) * symm s (site z v) := by
  rw [atom, hv]
  rcases hs with h | rfl
  · rw [h]
  · congr 1
    apply Complex.ext <;> simp [symm, site, height]

/-- Negating the second endpoint converts `barF`'s sum into the metric difference. -/
private theorem bar_dist (z : Row → ℝ) (e : Row) (h : barF z e = 0) :
    dist (site z (ei e)) (rot (-ek e - (N : ℤ)) * symm (es e) (site z (ej e))) = 1 := by
  have hsq := sub_eq_zero.mp h
  rw [sub_eq_add_neg, rot_add, rot_neg_N, mul_neg_one, neg_mul, dist_eq_norm,
    sub_neg_eq_add, Complex.norm_def, hsq, Real.sqrt_one]

/-- Transport a forward bar at once to any rotation index, using only its certified
endpoint/phase information and the exact bar equation. -/
private theorem forward_dist (z : Row → ℝ) {b c e : Row} {a d : ℤ}
    (he : barF z e = 0) (ha : a = 1 ∨ a = -1) (hf : Forward b c e a d) (r : ZMod N) :
    dist (point z (b,r)) (point z (c,r+(d : ZMod N))) = 1 := by
  obtain ⟨hb, hbs, hc, hcs, hphase⟩ := hf
  rw [point_add, point_intCast]
  change dist (rotZ r * atom z b) (rotZ r * _) = 1
  rw [dist_rotZ, atom_label z hb hbs, atom_label z hc hcs,
    ← mul_assoc (rot (2*d)), ← rot_add, hphase, rot_add, mul_assoc,
    ← symm_comp a (es e), ← symm_rot_mul ha, dist_rot, dist_symm ha]
  exact bar_dist z e he

/-- An oriented certificate entry is valid at every sector. -/
private theorem link_dist (z : Row → ℝ) (hz : ∀ e, barF z e = 0) (b : Row)
    (w : Link) (hw : w.Valid b) (r : ZMod N) :
    dist (point z (b,r)) (point z (w.target,r+(w.offset : ZMod N))) = 1 := by
  cases h : w.reversed with
  | false =>
    exact forward_dist z (hz w.bar) w.sign_cases (by simpa only [Link.Valid, h, Bool.false_eq_true,
      if_false] using hw) r
  | true =>
    rw [dist_comm]
    have hf : Forward w.target b w.bar w.sign (-w.offset) := by
      simpa only [Link.Valid, h, if_true] using hw
    simpa only [Int.cast_neg, add_neg_cancel_right] using
      forward_dist z (hz w.bar) w.sign_cases hf (r + (w.offset : ZMod N))

/-- Four explicit neighbor indices; no choice of coordinates or root is needed for this map. -/
def neighborIdx (p : Idx) (t : Fin 4) : Idx :=
  ((lookup p.1 t).target, p.2 + ((lookup p.1 t).offset : ZMod N))

theorem neighborIdx_injective (p : Idx) : Function.Injective (neighborIdx p) := by
  intro t u h
  by_contra htu
  apply separated p.1 t u htu
  have hb : (lookup p.1 t).target = (lookup p.1 u).target := congrArg Prod.fst h
  have hd : ((lookup p.1 t).offset : ZMod N) = ((lookup p.1 u).offset : ZMod N) :=
    add_left_cancel (show p.2 + _ = p.2 + _ from congrArg Prod.snd h)
  exact Prod.ext (congrArg baseVert hb)
    (Prod.ext (congrArg signI hb) ((ZMod.intCast_eq_intCast_iff' _ _ N).mp hd))

/-- Every index has four distinct unit-distance labels whenever the site coordinates solve the bars. -/
theorem fourLabels {z : Row → ℝ} (hbar : ∀ e, barF z e = 0) (p : Idx) :
    ∃ f : Fin 4 → Idx, Function.Injective f ∧ ∀ i, dist (point z p) (point z (f i)) = 1 :=
  ⟨neighborIdx p, neighborIdx_injective p,
   fun i => link_dist z hbar p.1 (lookup p.1 i) (valid_lookup p.1 i) p.2⟩

end
end E97Core
