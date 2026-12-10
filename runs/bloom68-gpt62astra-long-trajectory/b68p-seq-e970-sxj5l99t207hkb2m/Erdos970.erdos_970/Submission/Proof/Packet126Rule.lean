import Submission.Proof.Packet126Catalogue

/-! # Literal CRT-digit coefficient for the Common (11) decoder

A public jointly masked gridded weight can be multiplied by the phase at
`n` computed from the *stored digits*, with no knowledge of `p`, `r_(pm)`
or the true digit at `q`. Other bounded coefficient rules need not use CRT.
-/
namespace Erdos970.Research.Packet126
open Finset
noncomputable section

def moduli {r V : ℕ} (u : Row r V) (i : Fin r) := (u i).1.val

def CoprimeRow {r V : ℕ} (u : Row r V) := Pairwise fun i l => (moduli u i).Coprime (moduli u l)

/-- Canonical element of the product residue ring, including the empty CRT. -/
def joined {r V : ℕ} (u : Row r V) (cp : CoprimeRow u) : ZMod (product u) :=
  (ZMod.prodEquivPi (moduli u) cp).symm (fun i => ((u i).2.val : ZMod (moduli u i)))

theorem joined_digit {r V : ℕ} (u : Row r V) (cp : CoprimeRow u) (i : Fin r) :
    ZMod.castHom (dvd_prod_of_mem (moduli u) (mem_univ i)) (ZMod (moduli u i)) (joined u cp) =
      ((u i).2.val : ZMod (moduli u i)) := by
  exact (ZMod.prodEquivPi_apply (moduli u) cp (joined u cp) i).symm.trans
    (congrFun ((ZMod.prodEquivPi (moduli u) cp).apply_symm_apply _) i)

theorem joined_eq_iff {r V : ℕ} (u : Row r V) (cp : CoprimeRow u) (z : ZMod (product u)) :
    z = joined u cp ↔ ∀ i, ZMod.castHom (dvd_prod_of_mem (moduli u) (mem_univ i))
      (ZMod (moduli u i)) z = ((u i).2.val : ZMod (moduli u i)) := by
  constructor
  · rintro rfl; exact joined_digit u cp
  · intro h
    apply (ZMod.prodEquivPi (moduli u) cp).injective
    ext1 i
    exact (ZMod.prodEquivPi_apply (moduli u) cp z i).trans ((h i).trans
      (congrFun ((ZMod.prodEquivPi (moduli u) cp).apply_symm_apply (fun l => ((u l).2.val : ZMod (moduli u l)))) i).symm)

/-- One shared coefficient evaluation: weight at the grid label and tuple,
times `e_n(h w_n inv(q))`, where `w_n` is decoded only from the record.
In particular, this rule does not even offer the weight the stored digits. -/
def crtRule {r G V : ℕ} (h : ℤ) (weight : Fin G → ℕ → (Fin r → ℕ) → ℂ) : Rule r G V := by
  classical
  exact fun b q u => if cp : CoprimeRow u then weight b q (moduli u) * phase (product u) h (joined u cp) q else 0

theorem crtRule_bound {r G V : ℕ} (h : ℤ) {weight : Fin G → ℕ → (Fin r → ℕ) → ℂ}
    (b : Fin G) (q : ℕ) (u : Row r V) (hw : ‖weight b q (moduli u)‖ ≤ 1) :
    ‖crtRule h weight b q u‖ ≤ 1 := by
  classical
  unfold crtRule; split_ifs
  · rw [norm_mul]; exact mul_le_one₀ hw (norm_nonneg _) (norm_phase_le ..)
  · simp

/-- A fully concrete input interface after gridding: the honest integrand is
the masked numerical weight times the two specified local phases, with any
actual joint `z` satisfying the genuine component equations. -/
theorem masked_crtRule {r G V m q : ℕ} {b : Fin G} (h : ℤ) (weight : Fin G → ℕ → (Fin r → ℕ) → ℂ)
    {u : Row r V} (cp : CoprimeRow u) (z : ZMod (product u)) (digits : ∀ i,
      ZMod.castHom (dvd_prod_of_mem (moduli u) (mem_univ i)) (ZMod (moduli u i)) z = ((u i).2.val : ZMod (moduli u i)))
    (mb : ¬ q ∣ m) (hp : ∀ i, (u i).1.val.Prime) (hu : (product u : ZMod q) ≠ 0) :
    masked (crtRule h weight) m b q u = weight b q (moduli u) * phase (product u) h z q := by
  classical
  rw [(joined_eq_iff u cp z).mpr digits]
  simp [masked, crtRule, cp, mb, hp, hu]

end
end Erdos970.Research.Packet126
