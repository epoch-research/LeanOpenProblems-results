import Submission.BGadget
import Submission.BWords
import Submission.BBox

/-! Verification of the register incidences and strict local separation. -/
namespace Back97

private theorem sq_pt (e x y : ℝ) : ‖pt e x y‖^2 = 1+e^2*LS (e^2) x y := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [pt, LS]; ring
private theorem sq_load (e x y X Y : ℝ) : ‖pt e X Y + 9 * pt e x y‖^2 = 100+e^2*LB (e^2) x y X Y := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [pt, LB, Complex.mul_re, Complex.mul_im]; ring

private theorem good_poly {s} (p : Packet s) (d : Fin 4) :
    LB s (p.X (goodInsert d)) (p.Y (goodInsert d)) (p.X 0) (p.Y 0) = LB s (p.X 3) (p.Y 3) (p.X 0) (p.Y 0) := by
  fin_cases d
  · rfl
  · change LB s p.f (-1/2) 0 0 = LB s p.f (1/2) 0 0
    unfold LB; ring
  · exact p.uins
  · convert p.uins using 1 <;> try rfl
    change LB s p.u (-p.y) 0 0 = LB s p.u p.y 0 0
    unfold LB; ring

private theorem bad_poly {s} (p : Packet s) (d : Fin 9) (h₁ : d ≠ 0) (h₂ : d.val < 3) :
    LB s (p.X (badInsert d)) (p.Y (badInsert d)) (p.X d) (p.Y d) = 100 * LS s (p.X d) (p.Y d) := by
  have hd : d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl
  · exact p.tbad
  · convert p.tbad using 1
    · change LB s p.t (1/1000) p.v (-1) = LB s p.t (-1/1000) p.v 1
      unfold LB; ring
    · change 100*LS s p.v (-1) = 100*LS s p.v 1
      unfold LS; ring

private theorem del_poly {s} (p : Packet s) (d : Fin 9) (h : 3 ≤ d.val) :
    LB s (p.X d) (p.Y d) (p.X (owner d)) (p.Y (owner d)) = 100 * LS s (p.X d) (p.Y d) := by
  fin_cases d <;> norm_num at h
  · exact p.fnat
  · convert p.fnat using 1
    · change LB s p.f (-1/2) 0 0 = LB s p.f (1/2) 0 0
      unfold LB; ring
    · change 100*LS s p.f (-1/2) = 100*LS s p.f (1/2)
      unfold LS; ring
  · exact p.unat
  · convert p.unat using 1
    · change LB s p.u (-p.y) p.v (-1) = LB s p.u p.y p.v 1
      unfold LB; ring
    · change 100*LS s p.u (-p.y) = 100*LS s p.u p.y
      unfold LS; ring
  · exact p.tnat
  · convert p.tnat using 1
    · change LB s p.t (1/1000) 0 0 = LB s p.t (-1/1000) 0 0
      unfold LB; ring
    · change 100*LS s p.t (1/1000) = 100*LS s p.t (-1/1000)
      unfold LS; ring

noncomputable def packetFactor (e : Fin 7 → ℝ) (p : ∀ i, Packet ((e i)^2)) : Factors := fun i d => pt (e i) ((p i).X d) ((p i).Y d)

theorem packet_stars (e : Fin 7 → ℝ) (p : ∀ i, Packet ((e i)^2)) : StarLaws (packetFactor e p) := by
  constructor
  · intro i d; apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [packetFactor, sq_load, good_poly (p i) d]
  · intro i d h₁ h₂; apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    simp only [packetFactor, sq_load, mul_pow, sq_pt, bad_poly (p i) d h₁ h₂]; ring
  · intro i d hd; apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    simp only [packetFactor, sq_load, mul_pow, sq_pt, del_poly (p i) d hd]; ring

end Back97
namespace Back97

theorem packet_inBox {s : ℝ} (p : Packet s)
    (hv : -0.5502 ≤ p.v ∧ p.v ≤ -0.5500) (hf : -0.238 ≤ p.f ∧ p.f ≤ -0.237)
    (hu : -0.319 ≤ p.u ∧ p.u ≤ -0.317) (ht : -0.00000096 ≤ p.t ∧ p.t ≤ -0.00000094)
    (hy : 0.655 ≤ p.y ∧ p.y ≤ 0.656) :
    (∀ j, Enclose.In (Enclose.bx j) (p.X j)) ∧ (∀ j, Enclose.In (Enclose.by' j) (p.Y j)) := by
  constructor
  · intro j; fin_cases j <;> norm_num [Enclose.In, Enclose.bx, Packet.X] at * <;> assumption
  · intro j; fin_cases j <;> norm_num [Enclose.In, Enclose.by', Packet.Y] at * <;> first | exact hy | exact hy.symm

end Back97

namespace Back97

private theorem packet_enclosed {s : ℝ} (p : Packet s) :
    (∀ j, Enclose.In (Enclose.bx j) (p.X j)) ∧ (∀ j, Enclose.In (Enclose.by' j) (p.Y j)) := by
  apply packet_inBox
  · have := abs_le.mp p.bvok
    norm_num [bv] at this ⊢; constructor <;> linarith
  · have := abs_le.mp p.bfok
    norm_num [bf] at this ⊢; constructor <;> linarith
  · have := abs_le.mp p.buok
    norm_num [bu] at this ⊢; constructor <;> linarith
  · have := abs_le.mp p.btok
    norm_num [bt] at this ⊢; constructor <;> linarith
  · have := abs_le.mp p.byok
    norm_num [byu] at this ⊢; constructor <;> linarith

theorem gadget_stars : StarLaws gadget := packet_stars eps pack

private theorem gadget_support (i : Fin 7) :
    (∀ j, ‖gadget i j - 1‖ < 2*eps i) ∧
    (∀ j k, j ≠ k → (eps i)^2 / 10^9 < (star (gadget i j) * (gadget i j-gadget i k)).re) := by
  have hs : Enclose.In ⟨0,1/100000000⟩ (eps i^2) := by
    norm_num [Enclose.In]
    exact ⟨sq_nonneg _, by linarith only [eps_sq_bound i]⟩
  obtain ⟨hx,hy⟩ := packet_enclosed (pack i)
  exact Enclose.local_support (eps_bounds i).1 hs hx hy Enclose.boxes_gap Enclose.boxes_width

theorem gadget_global : (∀ u v : Word, u ≠ v → (star (prod gadget u) * prod gadget v).re <
    (star (prod gadget u) * prod gadget u).re) ∧
    ∀ u v : Word, 0 < (star (prod gadget u) * prod gadget v).re :=
  product_support gadget (fun i => (gadget_support i).1) (fun i => (gadget_support i).2)

end Back97
