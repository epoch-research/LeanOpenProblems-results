import Submission.DigitBridge
import Submission.BlockNorm
import Submission.SlopeCollision

/-! # A rare-collision coloring from a two-prime lattice frame -/

namespace Erdos66.RadicalColor

open RadicalLattice

private theorem two_ne_zero_of_lt {n : ℕ} (hn : 2 < n) : (2 : ZMod n) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hn ((ZMod.natCast_eq_zero_iff 2 n).mp h)

/-- A digit frame for reduction modulo `p`, together with a small-kernel reduction
modulo `q`, gives a coloring with at most `2 * d - 1` colliding offsets in `X.image φp`. -/
theorem color_of_frame
    {R : Type*} [CommRing R] {p q l m d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (b : Module.Basis (Fin l) ℤ R) (X : Finset R)
    (φp : R →+* ZMod p) (φq : R →+* ZMod q) (D : Bridge.DigitData (ZMod p) l m)
    (hPi : D.pi = coordRed b φp)
    (hP : 2 < p) (hQ : 2 < q) (hm : m ≤ d ^ 2)
    (hKQ : ∀ v : Fin l → ℤ, coordRed b φq v = 0 → (∀ j, |v j| ≤ D.S) → v = 0)
    (hOp : ∀ x ∈ X, D.SmallOp ((basisMul b x).toAddMonoidHom))
    (hvp : ∀ x ∈ X, φp x ≠ 0) (hvq : ∀ x ∈ X, φq x ≠ 0) (hinj : Set.InjOn φq X) :
    ∃ H : ZMod p → Fin (2 ^ l * (D.K * 2) ^ (l * m) * q),
      SlopeCollision.Rare H (X.image φp) (2 * d - 1) := by
  classical
  obtain ⟨lineColor, hline⟩ := BlockNorm.exists_lineColor q hQ d m hm
  let π := coordRed b φq
  let encode : D.Palette (ZMod q) ≃ Fin (2 ^ l * (D.K * 2) ^ (l * m) * q) :=
    Fintype.equivFinOfCardEq (by rw [D.card_palette, ZMod.card, Nat.mul_assoc])
  refine ⟨fun z => encode (D.color π lineColor z), ?_⟩
  intro c e he
  have hbad := D.card_collisions (H := lineColor) (lim := 2 * d - 1)
    (two_ne_zero_of_lt hP) (two_ne_zero_of_lt hQ) π hKQ (fun C E hE => by
      convert hline C E hE using 1
      congr 1
      ext t
      simp only [Finset.mem_filter])
    X φp φq (fun x => (basisMul b x).toAddMonoidHom) hvp hvq hinj hOp
    (fun x _ v => by rw [hPi]; exact coordRed_basisMul b φp x v)
    (fun x _ v => coordRed_basisMul b φq x v) c e he
  -- An offset in the image may have several representatives in `X`; count it only once.
  simp only [Finset.filter_image]
  refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans hbad)
  intro x hx
  simpa only [Finset.mem_filter, encode.apply_eq_iff_eq, mul_comm e] using hx

end Erdos66.RadicalColor
