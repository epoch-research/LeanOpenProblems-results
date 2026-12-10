import Submission.Geometry.Targets

/-! # Directions and closed binary traces in a switch flower -/

namespace Erdos508.Geometry.Flower
open Set Filter Topology

noncomputable section

/-- Direction and position of petal `i`. -/
def dir (u : Circle) (i : Fin 6) := u * hex i
def foot (x : ℂ) (u : Circle) (i : Fin 6) := x + (dir u i : ℂ)

abbrev Hit (C : Cover) (x : ℂ) (v : Circle) (a : Fin 5) := a ∈ C.L (x + (v : ℂ))

theorem dir_add (u : Circle) (i j : Fin 6) : dir u (i+j) = dir u i * hex j := by
  simp only [dir, hex_add, mul_assoc]

theorem foot_next (x : ℂ) (u : Circle) (i : Fin 6) :
    foot x u i + (dir u (i+2) : ℂ) = foot x u (i+1) := by
  simp only [foot, dir, Circle.coe_mul, ← hex_next_sub i]
  ring

theorem foot_prev (x : ℂ) (u : Circle) (i : Fin 6) :
    foot x u i + (dir u (i+4) : ℂ) = foot x u (i+5) := by
  simp only [foot, dir, Circle.coe_mul, ← hex_prev_sub i]
  ring

theorem foot_sum (x : ℂ) (u : Circle) (i : Fin 6) :
    x + (dir u (i+5) : ℂ) + (dir u (i+1) : ℂ) = foot x u i := by
  simp only [foot, dir, Circle.coe_mul, add_assoc, ← mul_add, hex_neighbor_sum]

theorem omega_im : ((hex 2 : Circle) : ℂ).im ≠ 0 := by
  rw [hex_two, Complex.sub_im, Complex.one_im, sub_zero, sixth_im]; positivity

theorem trans_neighbors (u : Circle) (i : Fin 6) :
    (star (dir u (i+5) : ℂ) * (dir u (i+1) : ℂ)).im ≠ 0 := by
  rw [show i+1 = (i+5)+2 by rw [add_assoc]; rfl, dir_add u (i+5) 2,
    Circle.coe_mul, ← mul_assoc, star_coe_mul_self, one_mul]
  exact omega_im

variable {C : Cover} {x : ℂ} {a b : Fin 5}

/-- Two sixth-turn exchanges preserve *closed* membership, including at a switch. -/
theorem period (hb : C.BinaryLaw) (hab : a ≠ b) (hp : C.PairAt a b x) (v : Circle) :
    Hit C x v a ↔ Hit C x (v * hex 2) a := by
  change _ ↔ Hit C x (v * sixth ^ 2) a
  rw [pow_two, ← mul_assoc]
  exact (hb.flip hab hp v).trans (hb.flip hab.symm hp.symm (v * sixth))

/-- A closed switch gives both names at the entire hexagon. -/
theorem both_hex (hb : C.BinaryLaw) (hab : a ≠ b) (hp : C.PairAt a b x) {u : Circle}
    (h : Hit C x u a ∧ Hit C x u b) (i : Fin 6) :
    Hit C x (dir u i) a ∧ Hit C x (dir u i) b := by
  suffices aux : ∀ n : ℕ, Hit C x (u * sixth ^ n) a ∧ Hit C x (u * sixth ^ n) b from aux i.val
  intro n
  induction n with
  | zero => simpa only [pow_zero, mul_one] using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact ⟨(hb.flip hab.symm hp.symm _).mp ih.2, (hb.flip hab hp _).mp ih.1⟩

theorem arc_of_missing (hp : C.PairAt a b x) {v : Circle} (hm : ¬ Hit C x v b) :
    C.Arc x (v : ℂ) a := by
  have hc : Continuous (fun s : Circle => x + (s : ℂ) * (v : ℂ)) := by fun_prop
  have hu : ∀ᶠ s : Circle in 𝓝 1, C.L (x + (s : ℂ) * (v : ℂ)) ⊆ C.L (x + (v : ℂ)) := by
    simpa only [Circle.coe_one, one_mul] using (hc.tendsto 1).eventually (C.upper _)
  exact hu.mono fun s hs => (hp (s * v)).resolve_right fun hb => hm (hs hb)

theorem exterior_pair {T : Mask} (h : T.card = 3) :
    ∃ a b : Fin 5, a ≠ b ∧ Tᶜ = {a,b} := by
  apply Finset.card_eq_two.mp
  rw [Finset.card_compl, Fintype.card_fin, h]

end
end Erdos508.Geometry.Flower
