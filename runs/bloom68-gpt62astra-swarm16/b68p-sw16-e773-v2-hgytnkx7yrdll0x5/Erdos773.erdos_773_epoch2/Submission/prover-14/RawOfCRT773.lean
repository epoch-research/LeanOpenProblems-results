import Submission.MatchBudgetLaw773
import Submission.MiddleF118773

/-! # Exact bounded-word flat-CRT premise → root-word raw data

The `C₀` in the point-atom bound may be different from the geometric scale
budget `K`. No uniformity of the mass restricted to a surviving subset is
asserted or needed.
-/
namespace Erdos773.MatchBudgetLaw
open Finset MiddleInput TriCRT
noncomputable section

def boundedExt {N : ℕ} (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 1) : BoundedWord N :=
  ⟨extWord f,(disk_extWord hf).2,(disk_extWord hf).1⟩

theorem of_retained {N M H : ℕ} (C₀ r : ℝ) {f : Fin N → ℝ} {other tgt : BoundedWord N}
    (htgt : tgt.val = extWord f) (R : Finset Triple) (p freq : Triple → ℝ)
    (hb : ∀ x ∈ R, InBox M H x) (hg : ∀ x ∈ R, Good x ∧ a x ≠ 0)
    (hm : 1/r^3 ≤ ∑ x ∈ R, p x) (hw : ∀ x∈R, p x ≤ C₀^2/N)
    (raw : Raw R N N other.val tgt.val (1/r^160) freq) : RawAt M H N C₀ r f :=
  ⟨R,other.val,p,freq,⟨other.off,other.bound⟩,fun x hx => ⟨hb x hx,hg x hx⟩,hm,hw,htgt ▸ raw⟩

/-- The surviving ordinary peaks are in the SECOND and THIRD positions of the
saturated f253 flat count. Applied in f377's order `[w₁,w₀,w₂]`, the target
is physical `w₂`. There is no frequency-grid choice left to make. -/
theorem of_actual_crt {M H N : ℕ} [NeZero N] (rows : Finset Triple) (p : Triple → ℝ)
    (elim minus plus : BoundedWord N) (word : Fin N → ℝ) (htgt : plus.val = extWord word)
    (C₀ D K A r ρ : ℝ) (bx : ∀ x ∈ rows, InBox M H x) (hg : ∀ x∈rows, Good x ∧ a x≠0)
    (cap : ∀ x∈rows, p x≤C₀^2/N)
    (hK : 1 ≤ K) (hD : 0 ≤ D) (hN : (K*D)^2 ≤ N)
    (hd : ∀ x ∈ rows, ∀ d ∈ ({(originalFrame x).row.a,(originalFrame x).row.b,(originalFrame x).row.c}:Finset ℕ),
      D ≤ K*d ∧ (d:ℝ) ≤ K*D)
    (hA : (27*K^4)^3 ≤ A) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 10*A ≤ r*ρ)
    (hp : ∀ x ∈ rows, 0 ≤ p x) (hsub : ∑ x ∈ rows, p x ≤ 1)
    (hcount : ρ ≤ ∑ x ∈ rows, p x*‖(originalFrame x).flatCount N D (a x) elim minus plus‖)
    (tails : let X := fun x => (originalFrame x).data N K (a x) elim minus plus
      let τ := 1/r^160; let E := A*(τ+1/r^140)
      ∀ s : (x : Triple) → ZMod (X x).B,
        (∑ x ∈ rows,p x*((X x).T₁ τ (s x))^2) ≤ E ∧ (∑ x ∈ rows,p x*((X x).T₂ τ (s x))^2) ≤ E ∧
        (∑ x ∈ rows,p x*((X x).T₃ τ (s x))^2) ≤ E) : RawAt M H N C₀ r word := by
  have hn : (N:ℝ) ≤ K*N := le_mul_of_one_le_left (Nat.cast_nonneg _) hK
  obtain ⟨R,hR,hm,_,s,j,raw⟩ := bounded_original_f118 rows originalFrame p N elim minus plus D K A r ρ
    (fun x hx => (hg x hx).1.parity) (fun x hx => originalFrame_coords (hg x hx).1) hn hK hD hN
    hd hA hρ hρ' hR hp hsub hcount tails
  exact of_retained C₀ r (other:=minus) htgt R p _ (fun x hx => bx x (hR hx))
    (fun x hx => hg x (hR hx)) hm (fun x hx => cap x (hR hx)) raw

end
end Erdos773.MatchBudgetLaw
