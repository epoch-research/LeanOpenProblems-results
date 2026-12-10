import Submission.ChordPrep14

/-! # Applying the prepared finite hue to an oriented family of parabolic collisions

The field at the main prime is used only in the section and coarse-chord identities. The
auxiliary finite field receives a label and a scalar parameter at each embedding. -/

namespace Erdos66.ChordHue
open Erdos66.BasisHue
noncomputable section

variable {R A : Type*} [CommRing R] {ell p m r Q : ℕ} [Fact ell.Prime] [Fact p.Prime]
  {b : Module.Basis (Fin r) ℤ R} {a : A → R} {L : ZMod p → R} {coarse : ZMod p → Fin Q}

/-- The complete normalized hue at an auxiliary `ell` chosen larger than 2. Takes the
slope in the auxiliary field and the normalized first-coordinate tangent in the main field. -/
def Ready.hue [NeZero (2:GaloisField ell 2)] (P : Ready ell p m b a L coarse)
    (u : GaloisField ell 2) (z : ZMod p) : Fin P.toData.size :=
  P.toData.finTag (normBlock _ ell m) u z

/-- Directly use a family of oriented pairs. `hsec, hchord` come from a canonical lift;
`pdelta` is the constant reduced scaled difference (for instance `D*g`). The reduction
and slope algebra are table identities for this choice of family; no digit/chord proofs
are required of the caller. -/
theorem Ready.card_oriented [NeZero (2:GaloisField ell 2)] (P : Ready ell p m b a L coarse)
    (πp : R →+* ZMod p) (hsec : ∀ z, πp (L z) = z)
    (hchord : ∀ (i j : A) (x y v t : ZMod p), coarse x = coarse y → coarse v = coarse t →
      x+y = v+t → πp (a i)*(x-y) = πp (a j)*(v-t) →
      L x + L y = L v + L t ∧ a i*(L x-L y) = a j*(L v-L t))
    {T : Type*} [Fintype T] (t0 : T) (e : T → A)
    (w : ZMod p) (z : T → ZMod p) (hbase : w+z t0 ≠ w-z t0)
    (pdelta : ZMod p) (hdelta : ∀ t, πp (a (e t))*((w+z t)-(w-z t)) = pdelta)
    (u : T → GaloisField ell 2) (hu : Function.Injective u)
    (lam : Fin r → T → GaloisField ell 2) (s c d : GaloisField ell 2)
    (hs : s ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hnz : ∀ j t, lam j t ≠ 0)
    (hscalar : ∀ j t, P.red j (a (e t)) = d/lam j t)
    (heq : ∀ j t, u t*(1+c*(lam j t)^2) = s)
    (hcol : ∀ t, P.hue (u t) (w+z t) = P.hue (u t) (w-z t)) : Fintype.card T ≤ 4*m.sqrt+3 := by
  have hbase' : L (w+z t0) ≠ L (w-z t0) := fun h ↦ hbase (by simpa only [hsec] using congrArg πp h)
  exact P.toData.card_slope_collisions ell P.base_lt.le P.sep t0 (fun t ↦ w+z t) (fun t ↦ w-z t) hbase'
    u hu (a ∘ e) lam s c d hs hc hd hnz hscalar heq (fun t v ↦ P.small (e t0) (e t) v)
    (fun t hb ht ↦ hchord (e t0) (e t) _ _ _ _ hb ht (by ring) ((hdelta _).trans (hdelta _).symm))
    (fun t ↦ congrArg (fun f : Fin P.toData.size ↦ f.val) (hcol t))

end
end Erdos66.ChordHue
