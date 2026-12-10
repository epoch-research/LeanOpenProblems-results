import Submission.Geometry.Targets

/-! # One-sided switches on a pair-covered rim

Start at an exclusive occurrence of `b`. A sixth turn later `b` is
absent. The last occurrence of `b` on this closed interval is a switch
with an entire interval free of `b` on its right, irrespective of the
structure of the trace on its left.
-/

namespace Erdos508.Geometry.PairFinite
open Set Filter Topology

/-- Both names at the endpoint, but only `a` from the pair just after it. -/
structure RightEdge (C : Cover) (x : ℂ) (a b : Fin 5) (s : Circle) : Prop where
  leftName : a ∈ C.L (x + (s : ℂ))
  rightName : b ∈ C.L (x + (s : ℂ))
  gap : ∃ d : ℝ, 0 < d ∧ ∀ θ ∈ Ioo 0 d, b ∉ C.L (x + ((s * Circle.exp θ : Circle) : ℂ))

variable {C : Cover} {x : ℂ} {a b : Fin 5} {s : Circle}

theorem exists_rightEdge (hb : C.BinaryLaw) (hab : a ≠ b) (hp : C.PairAt a b x) :
    ∃ s, RightEdge C x a b s := by
  obtain ⟨w, hw⟩ : ∃ w : Circle, b ∈ C.L (x + (w : ℂ)) := by
    rcases hp 1 with h | h
    · exact ⟨1 * sixth, (hb.flip hab hp 1).mp h⟩
    · exact ⟨1, h⟩
  obtain ⟨v, _, hva, _⟩ :=
    (hb.approx hab.symm hp.symm w hw (fun _ => True) (.of_forall fun _ => trivial)).exists
  have hvb := (hp v).resolve_left hva
  have hend : b ∉ C.L (x + ((v * sixth : Circle) : ℂ)) := (hb.flip hab hp v).not.mp hva
  let f (q : ℝ) := v * Circle.exp q
  let E := Icc 0 (Real.pi / 3) ∩ (fun q => x + (f q : ℂ)) ⁻¹' C.F b
  have hcont : Continuous (fun q => x + (f q : ℂ)) := by dsimp [f]; fun_prop
  have hK : IsCompact E := isCompact_Icc.inter_right (isClosed_closure.preimage hcont)
  have hE : E.Nonempty := ⟨0, ⟨le_rfl, by positivity⟩, by simpa [f] using C.mem_L.mp hvb⟩
  obtain ⟨m, hm, hmax⟩ := hK.exists_isGreatest hE
  have hmb : b ∈ C.L (x + (f m : ℂ)) := C.mem_L.mpr hm.2
  have hlt : m < Real.pi / 3 := lt_of_le_of_ne hm.1.2 (by
    rintro rfl
    exact hend hmb)
  have hgap : ∀ θ ∈ Ioo 0 (Real.pi / 3 - m),
      b ∉ C.L (x + ((f m * Circle.exp θ : Circle) : ℂ)) := by
    intro θ hθ h
    have hmul : f m * Circle.exp θ = f (m + θ) := by simp only [f, Circle.exp_add, mul_assoc]
    rw [hmul] at h
    have hle := hmax (show m + θ ∈ E from
      ⟨⟨by linarith [hm.1.1, hθ.1], by linarith [hθ.2]⟩, C.mem_L.mp h⟩)
    linarith [hθ.1]
  refine ⟨f m, ?_, hmb, _, sub_pos.mpr hlt, hgap⟩
  have hc : Continuous (fun θ : ℝ => x + ((f m * Circle.exp θ : Circle) : ℂ)) := by fun_prop
  have hupper := (hc.tendsto 0).eventually (C.upper _)
  have hright : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo 0 (Real.pi / 3 - m) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hlt)
  obtain ⟨θ, hθ, hsub⟩ := (hright.and (hupper.filter_mono nhdsWithin_le_nhds)).exists
  simpa only [Circle.exp_zero, mul_one] using hsub ((hp _).resolve_right (hgap θ hθ))

/-- Transport both the incidence and the open one-sided gap, not merely
an almost-everywhere binary reading. -/
theorem RightEdge.turn (he : RightEdge C x a b s) (hb : C.BinaryLaw) (hab : a ≠ b)
    (hp : C.PairAt a b x) : RightEdge C x b a (s * sixth) := by
  refine ⟨(hb.flip hab hp s).mp he.leftName, (hb.flip hab.symm hp.symm s).mp he.rightName, ?_⟩
  obtain ⟨d, hd, hgap⟩ := he.gap
  refine ⟨d, hd, fun θ hθ => ?_⟩
  rw [mul_right_comm s sixth (Circle.exp θ)]
  exact (hb.flip hab.symm hp.symm (s * Circle.exp θ)).not.mp (hgap θ hθ)

theorem RightEdge.two_turns (he : RightEdge C x a b s) (hb : C.BinaryLaw) (hab : a ≠ b)
    (hp : C.PairAt a b x) : RightEdge C x a b (s * sixth ^ 2) := by
  simpa only [pow_two, mul_assoc] using (he.turn hb hab hp).turn hb hab.symm hp.symm

theorem RightEdge.antipode (he : RightEdge C x a b s) (hb : C.BinaryLaw) (hab : a ≠ b)
    (hp : C.PairAt a b x) : RightEdge C x b a (-s) := by
  have h : s * sixth ^ 2 * sixth = -s := by
    apply Circle.ext
    rw [mul_assoc, ← pow_succ, Circle.coe_mul, Circle.coe_pow, sixth_cube, Circle.coe_neg]
    ring
  rw [← h]
  exact (he.two_turns hb hab hp).turn hb hab hp

end Erdos508.Geometry.PairFinite
