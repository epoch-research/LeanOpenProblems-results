import Submission.Proof.CrossPowerIso

/-! # Labeled tripartite templates and physical placements
Labels are types, not storage on an ambient plane with unspecified values
off the lists. Thus equality of all labeled readings is equality of frames.
No pin of one role has to avoid an unrelated pin of another role. -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical
abbrev Role := Fin 3
variable {V : Role → Type} {E : Type}

/-- One ordered triple per edge label; any two roles determine the edge. -/
structure Template (V : Role → Type) (E : Type) where
  vertex : (r : Role) → E → V r
  pair : ∀ a b, a ≠ b → Function.Injective (fun e ↦ (vertex a e, vertex b e))

abbrev Label (V : Role → Type) (E : Type) := (Sigma V) ⊕ E
abbrev Frame (V : Role → Type) (E : Type) := Label V E → ℂ
abbrev pinLabel (r : Role) (v : V r) : Label V E := Sum.inl ⟨r,v⟩
abbrev siteLabel (e : E) : Label V E := Sum.inr e
abbrev pin (w : Frame V E) (r : Role) (v : V r) := w (pinLabel r v)
abbrev site (w : Frame V E) (e : E) := w (siteLabel e)

namespace Template
variable (T : Template V E)

structure Proper (w : Frame V E) : Prop where
  pins : ∀ r, Function.Injective (pin w r)
  sites : Function.Injective (site w)
  distinct : ∀ e, Function.Injective (fun r ↦ pin w r (T.vertex r e))
  unit : ∀ e r, dist (pin w r (T.vertex r e)) (site w e) = 1

def fiber (c : Role) (p : V c → ℂ) : Set (Frame V E) := {w | T.Proper w ∧ pin w c = p}

/-- Upper bound on **each** role size. -/
abbrev Width [∀ r, Fintype (V r)] (n : ℕ) := ∀ r, Fintype.card (V r) ≤ n

def star (S : Finset E) (r : Role) (v : V r) := S.filter fun e ↦ T.vertex r e = v

/-- Only unfixed vertices need positive degree. In particular an unused
free label cannot create spurious infinitely many completions. -/
def MinOff [Fintype E] (c : Role) (q : ℝ) := ∀ r, r ≠ c → ∀ v, q ≤ ((T.star univ r v).card : ℝ)

include T in
theorem labels_le [Fintype E] [∀ r, Fintype (V r)] {n : ℕ} (width : Width (V := V) n) :
    Fintype.card (Label V E) ≤ 3*n+n^2 := by
  have he := Fintype.card_le_of_injective _ (T.pair 0 1 (by decide))
  rw [Fintype.card_prod] at he
  have he' : Fintype.card E ≤ n^2 := he.trans (by rw [sq]; exact Nat.mul_le_mul (width 0) (width 1))
  rw [Fintype.card_sum,Fintype.card_sigma,Fin.sum_univ_three]
  have h0 := width 0; have h1 := width 1; have h2 := width 2
  omega

end Template
end
end Audit104.FiberPacket
