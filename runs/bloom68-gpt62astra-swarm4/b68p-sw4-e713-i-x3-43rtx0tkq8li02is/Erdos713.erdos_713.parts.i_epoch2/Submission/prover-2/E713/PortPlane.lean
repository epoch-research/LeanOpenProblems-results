import Submission.E713.PortJFree
import Submission.E713.PlaneOrder

/-! Transfer pencil support-order rigidity to the four-fold port blowup. -/

namespace E713.Port

/-- Positions in the label list of `Pencil.Broken`: eight hubs, then seven roots. -/
private def roleIndex : Hub ⊕ Root → Fin 15
  | .inl .H => 0 | .inl .V => 1 | .inl .S => 2 | .inl .T => 3
  | .inl .A => 4 | .inl .B => 5 | .inl .C => 6 | .inl .D => 7
  | .inr .l => 8 | .inr .r1 => 9 | .inr .r2 => 10 | .inr .c1 => 11
  | .inr .c2 => 12 | .inr .u => 13 | .inr .v => 14

private theorem roleIndex_injective : Function.Injective roleIndex := by
  have h : ∀ x y, roleIndex x = roleIndex y → x = y := by decide
  exact fun {x y} => h x y

/-- The fifteen distinct ordinary graph vertices of a broken pencil box are
exactly the reference labels of a `JLayout`; its pencil incidences are the flags. -/
def brokenToJLayout {V : Type*} {G : SimpleGraph V} (B : Pencil.Broken G) : JLayout G := by
  let labels := [B.H,B.Vv,B.S,B.T,B.a,B.b,B.c,B.d,B.l,B.r1,B.r2,B.c1,B.c2,B.u,B.v]
  refine ⟨fun k => labels.get (roleIndex k), B.inj.injective_get.comp roleIndex_injective, ?_⟩
  obtain ⟨hlH, hlV, hlS, hlT⟩ := B.at_l
  obtain ⟨hr1H, hr1A, hr1B⟩ := B.at_r1
  obtain ⟨hr2H, hr2C, hr2D⟩ := B.at_r2
  obtain ⟨hc1V, hc1A, hc1C⟩ := B.at_c1
  obtain ⟨hc2V, hc2B, hc2D⟩ := B.at_c2
  obtain ⟨huS, huA, huD⟩ := B.at_u
  obtain ⟨hvT, hvB, hvC⟩ := B.at_v
  intro h r hf
  cases h <;> cases r <;> simp only [IsFlag, flagBool, Bool.false_eq_true] at hf <;> assumption

open Filter SimpleGraph
open scoped Topology

/-- The order of a near-extremal linear support with `F`-free four-fold blowup
is asymptotic to a power of four. The capped trim keeps the same vertex type. -/
theorem supportOrderOfJFree {m : ℕ → ℕ} (U : ∀ j, SimpleGraph (Fin (m j)))
    (hm : Tendsto m atTop atTop)
    (hdense : Tendsto (fun j => (Darts (U j) : ℝ) / (m j * Real.sqrt (m j))) atTop (𝓝 1))
    (hlin : ∀ j, ∀ a b : Fin (m j), a ≠ b → C (U j) a b ≤ 1)
    (hfree : ∀ j, F.Free (Blow4 (U j))) :
    ∃ k : ℕ → ℕ, Tendsto (fun j => (m j : ℝ) / (4 : ℝ) ^ (k j)) atTop (𝓝 1) := by
  classical
  obtain ⟨T, hsub, hcap, hden, hJ⟩ := exists_trim_jfree U hm hdense hlin hfree
  have hlinear (j) : Pencil.Linear (T j) :=
    Pencil.linear_of_card_inter_le_one (T j) fun a b hab =>
      (ready_C_mono (hsub j) a b).trans (hlin j a b hab)
  exact Pencil.supportOrder T hm hlinear hden hcap fun j =>
    ⟨fun B => (hJ j).false (brokenToJLayout B)⟩

end E713.Port
