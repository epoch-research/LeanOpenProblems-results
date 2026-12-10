import Submission.CoreGraphLabels
import Submission.CoreGraphSym

/-!
# Every polygon index has four distinct unit-neighbor labels

The half-turn negates the far endpoint of a bar, converting `barF`'s sum to a metric
difference. Common reflection and rotation preserve distances. Each record supplies
the integer angular offset that realizes the other endpoint; changing orientation only
negates this offset. The four distinct labels are packaged as a finset without any
point-injectivity assumption or enumeration of the cyclic sectors.
-/

namespace E97Core
noncomputable section
namespace Graph
open GraphSym GraphCert

/-- A sign mismatch can only arise at site zero, whose imaginary part vanishes. -/
private theorem atom_label (z : Row → ℝ) {b : Row} {v : Vertex} {s : ℤ}
    (hv : baseVert b = v) (hs : signI b = s ∨ v = 0) :
    atom z b = rot (sector v) * symm s (site z v) := by
  rw [atom, hv]
  rcases hs with h | rfl
  · rw [h]
  · congr 1
    apply Complex.ext <;> simp [symm, site, height]

private theorem bar_dist (z : Row → ℝ) (e : Row) (h : barF z e = 0) :
    dist (site z (ei e)) (rot (-ek e - (N : ℤ)) * symm (es e) (site z (ej e))) = 1 := by
  have hsq := sub_eq_zero.mp h
  rw [sub_eq_add_neg, rot_add, rot_neg_N, mul_neg_one, neg_mul, dist_eq_norm,
    sub_neg_eq_add, Complex.norm_def, hsq, Real.sqrt_one]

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

/-- Every valid record produces an exact unit distance at every rotation index. -/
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

theorem neighborIdx_dist (x : Row → ℝ) (hbar : ∀ e, barF x e = 0) (a : Idx) (i : Fin 4) :
    dist (point x a) (point x (neighborIdx a i)) = 1 :=
  link_dist x hbar a.1 (lookup a.1 i) (valid_lookup a.1 i) a.2

end Graph

/-- Every index has four distinct other indices at unit distance. This requires only the
bar equations, not a root-box bound or injectivity of the point assignment. -/
theorem point_neighbors (x : Row → ℝ) (hbar : ∀ e, barF x e = 0) (a : Idx) :
    ∃ T : Finset Idx, T.card = 4 ∧ ∀ b ∈ T, dist (point x a) (point x b) = 1 := by
  let f : Fin 4 ↪ Idx := ⟨Graph.neighborIdx a, Graph.neighborIdx_injective a⟩
  refine ⟨Finset.univ.map f, by simp, ?_⟩
  intro b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
  exact Graph.neighborIdx_dist x hbar a i

end
end E97Core
