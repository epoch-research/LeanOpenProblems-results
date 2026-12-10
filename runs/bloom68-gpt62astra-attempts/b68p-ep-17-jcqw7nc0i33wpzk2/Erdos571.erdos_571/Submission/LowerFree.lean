import Submission.LowerChart
import Submission.LowerGrid

/-! Apply the incidence relation with `br+1` copies, `b` coordinates per vertex
and `a` interpolation systems. The resulting multiplicity is uniform in the
extension degree. -/

namespace E571.Lower
open MvPolynomial

abbrev Tail (T : Shape) := Fin (Fintype.card T.E - Fintype.card T.U)

private theorem dimension {a b r p : ℕ} (hp : 0 < p) :
    (r + (b*r+1)*a)*b + a*((p-1)*((b*r+1)*b)) <
      (b*r+1) + a*(p*((b*r+1)*b)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp only [Nat.succ_sub_one]
  nlinarith only [show b*r < b*r + 1 from Nat.lt_succ_self _]

theorem good_functions (T : Shape) (hu : 0 < Fintype.card T.U)
    (hue : Fintype.card T.U ≤ Fintype.card T.E) :
    ∃ p : ℕ, p.Prime ∧ ∃ t : ℕ, 0 < t ∧ ∃ q₀ : ℕ,
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
        q₀ < Fintype.card F → ∃ g : (Inp T.U (Tail T) → F) → T.U → F, ¬ T.Copy t (host g) := by
  classical
  let a := Fintype.card T.U
  let b := Fintype.card T.E
  let r := Fintype.card T.R
  let s := b*r + 1
  let V := T.Vert s × Ax T.U (Tail T)
  let l := Fintype.card (Fin s × T.E)
  let m := Fintype.card (Inp T.U (Tail T))
  have hax : Fintype.card (Ax T.U (Tail T)) = b := by simp [Ax,Tail,b,Nat.add_sub_of_le hue]
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (l*l*m+1)
  let : Fact p.Prime := ⟨hprime⟩
  let K := ZMod p
  have big : l*l*m < Fintype.card K := by simpa [K, ZMod.card] using hp
  have dim : Fintype.card V + Fintype.card T.U * ((Fintype.card K - 1)*l) <
      Fintype.card (Fin s) + Fintype.card T.U * (Fintype.card K*l) := by
    simpa only [V, Shape.Vert, s, l, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hax,
      K, ZMod.card, a,b,r] using dimension (a := a) (b := b) (r := r) hprime.pos
  obtain ⟨P,hP,hrel⟩ := incidence_relation big dim
  obtain ⟨d,q₀,hspec⟩ := specialize_relation P hP
  refine ⟨p,hprime,s*(2*d^Fintype.card (Ax T.U (Tail T))+1), by dsimp [s]; positivity, q₀, ?_⟩
  intro F _ _ _ hbig
  obtain ⟨c,hgrid⟩ := hspec F hbig
  let inp := Fintype.equivFin (Inp T.U (Tail T))
  let ed := Fintype.equivFin (Fin s × T.E)
  let g (z : Inp T.U (Tail T) → F) (i : T.U) := value c i (z ∘ inp.symm)
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hu
  refine ⟨g, grid_forbids T w g (fun y => aeval (Sum.elim y c) P = 0) hgrid ?_⟩
  intro f hf coord
  obtain ⟨z, head, hz, hhead⟩ := layout g f hf
  let z' (i : Fin l) (j : Fin m) := z (ed.symm i) (inp.symm j)
  have hz' : Function.Injective (fun i => label f ∘ z' i) := by
    intro i j hij
    apply ed.symm.injective
    apply hz
    funext u
    simpa only [Function.comp_apply, z', Equiv.symm_apply_apply] using congrFun hij (inp u)
  exact hrel F (label f) c z' (fun i => head (ed.symm i)) (fun i => (.inr (i,w),coord i))
    hz' (fun i a => hhead (ed.symm i) a)

end E571.Lower
