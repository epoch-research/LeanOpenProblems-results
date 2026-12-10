import Submission.Proof.PacketCurveRead
import Submission.Proof.PacketPlanePhysical

/-! # The branch fingerprint on affine and reciprocal decoration graphs
No normalization of the sampled points or assumption about their signs is
made. The shifted isotropic coordinates need not themselves be real. -/
namespace Audit104.PacketCurve
noncomputable section
open IntermediateField ChordDivisor PacketPlane RectangleIncidence Set Finset
open scoped Classical
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {P Z : IntermediateField k Ω}

private theorem scaled {F : Type*} [Field F] {m d v : F} (mn : m≠0) (dn : d≠0) (eq : m*v = -4) :
    (4-m*d)/(m*d)*d^2 = -(d*(d+v)) := by field_simp; linear_combination eq

private theorem rep {a b l e r : P} {t w : Z} (B : Branch k a b l e) (ht : Transcendental k t) (ind : PairFree P Z)
    {m : ↥(P⊔Z)} (mn : m≠0) (de : distance a r t w=m*(factor t a*factor t b))
    (sc : m*((1-left P Z l)*left P Z b*right P Z t+left P Z e) = -4) : Represents B t (chord a r t w) := by
  let d := factor t a * factor t b
  have dn := mul_ne_zero (factor_ne t ht ind a) (factor_ne t ht ind b)
  rw [Represents,B.product,chord,de,mul_assoc (factor t a * factor t b)]
  rw [show factor t B.u * factor t B.v = d+((1-left P Z l)*left P Z b*right P Z t+left P Z e) from by
    exact (B.numerator (left P Z).toRingHom (right P Z t)).trans (add_assoc ..)]
  exact scaled mn dn sc

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed P] [IsAlgClosed Z]

omit [IsAlgClosed Ω] [IsAlgClosed Z] in
private theorem line_branch {s r : P} {t : Z} (m n : k) (mn : m≠0) (sr : AlgebraicIndependent k ![s,r])
    (ht : Transcendental k t) (ind : PairFree P Z) :
    let b := (r-algebraMap k P n)/algebraMap k P m
    ∃ B : Branch k s b 1 (algebraMap k P (-4/m)), Represents B t (chord s r t (algebraMap k Z m*t+algebraMap k Z n)) := by
  let b := (r-algebraMap k P n)/algebraMap k P m
  have mP := (map_ne_zero (algebraMap k P)).mpr mn
  have re : r=algebraMap k P m*b+algebraMap k P n := by dsimp [b]; field_simp; ring
  let F := acl k (range ![b,s])
  have hi : AlgebraicIndependent k ![b,s] := independent_of_acl sr (by intro i; fin_cases i
                                                                       · exact subset_acl _ ⟨1,rfl⟩
                                                                       · change r∈F; rw [re]; exact F.add_mem (F.mul_mem (F.algebraMap_mem _) (subset_acl _ ⟨0,rfl⟩)) (F.algebraMap_mem _))
  obtain ⟨B⟩ := branch (hi.transcendental 0) (second_free hi) 1 (-4/m) (.inl ⟨rfl,div_ne_zero (by norm_num) mn⟩)
  rw [map_one] at B; refine ⟨B,?_⟩
  let A := algebraMap k ↥(P⊔Z)
  apply rep B ht ind (m := A m) ((map_ne_zero A).mpr mn)
  · unfold distance factor; rw [show left P Z r=A m*left P Z b+A n by conv_lhs => rw [re,map_add,map_mul,AlgHom.commutes,AlgHom.commutes]]
    simp only [map_add,map_mul,AlgHom.commutes]; dsimp [A]; ring
  · simp only [map_one,sub_self,zero_mul,zero_add,AlgHom.commutes,map_div₀,map_neg,map_ofNat]
    exact mul_div_cancel₀ _ ((map_ne_zero A).mpr mn)

theorem line_fingerprint {s r x y : P} {t w : Z} {m n : k} (mn : m≠0) (hw : w=algebraMap k Z m*t+algebraMap k Z n)
    (sr : AlgebraicIndependent k ![s,r]) (xy : AlgebraicIndependent k ![x,y]) (ht : Transcendental k t) (ind : PairFree P Z)
    (sq : IsSquare (chord s r t w/chord x y t w)) : x=s ∨ x=(r-algebraMap k P n)/algebraMap k P m := by
  subst w; obtain ⟨B,hB⟩ := line_branch m n mn sr ht ind; obtain ⟨C,hC⟩ := line_branch m n mn xy ht ind
  exact line_read (read_quartic B C ht ind hB hC sq)

omit [IsAlgClosed Ω] [IsAlgClosed Z] in
private theorem circle_branch {s r : P} {t : Z} (R : k) (rn : R≠0) (sr : AlgebraicIndependent k ![s,r])
    (ht : Transcendental k t) (ind : PairFree P Z) :
    let b := algebraMap k P R/r; let l := algebraMap k P (1-4/R)
    ∃ B : Branch k s b l 0, Represents B t (chord s r t (algebraMap k Z R/t)) ∧
      b≠0 ∧ s+b+(s+l*b)≠0 := by
  let b := algebraMap k P R/r; let l := 1-4/R
  have r0 : r≠0 := fun e ↦ sr.transcendental 1 (show IsAlgebraic k r from e ▸ isAlgebraic_zero)
  have R0 := (map_ne_zero (algebraMap k P)).mpr rn
  have bn : b≠0 := div_ne_zero R0 r0
  have re : r=algebraMap k P R/b := by dsimp [b]; field_simp
  let F := acl k (range ![b,s])
  have hi : AlgebraicIndependent k ![b,s] := independent_of_acl sr (by intro i; fin_cases i
                                                                       · exact subset_acl _ ⟨1,rfl⟩
                                                                       · change r∈F; rw [re]; exact F.div_mem (F.algebraMap_mem _) (subset_acl _ ⟨0,rfl⟩))
  have ln : l≠1 := by dsimp [l]; intro e; exact div_ne_zero (show (4:k)≠0 by norm_num) rn (by linear_combination -e)
  obtain ⟨B⟩ := branch (hi.transcendental 0) (second_free hi) l 0 (.inr ⟨ln,rfl⟩); rw [map_zero] at B
  change Branch k s b (algebraMap k P l) 0 at B
  refine ⟨B,?_,bn,?_⟩
  · let T := right P Z t; let H := left P Z r; let V := algebraMap k ↥(P⊔Z) R
    have vn : V≠0 := (map_ne_zero (algebraMap k ↥(P⊔Z))).mpr rn
    have tn : T≠0 := (map_ne_zero (right P Z)).mpr (fun e ↦ ht (e ▸ isAlgebraic_zero))
    have hn : H≠0 := (map_ne_zero (left P Z)).mpr r0
    have hb : left P Z b=V/H := by dsimp [b,V,H]; rw [map_div₀,AlgHom.commutes]
    apply rep B ht ind (m := -H/T) (div_ne_zero (neg_ne_zero.mpr hn) tn)
    · unfold distance factor; rw [map_div₀,AlgHom.commutes,hb]
      change (_-T)*(H-V/T)= -H/T*((T-_)*(T-V/H)); field_simp; ring
    · rw [map_zero,add_zero,hb,AlgHom.commutes,show algebraMap k ↥(P⊔Z) l=1-4/V by simp only [l,V,map_sub,map_div₀,map_one,map_ofNat]]
      change -H/T*((1-(1-4/V))*(V/H)*T)= -4; field_simp [vn]; ring
  · intro h; let K := k⟮b⟯; let B' := AdjoinSimple.gen k b
    let v := -((1+algebraMap k K l)*B')/2
    apply second_free hi; have e : s=algebraMap K P v := by change s= -((1+algebraMap k P l)*b)/2; linear_combination h/2
    exact e ▸ isAlgebraic_algebraMap v

theorem circle_fingerprint {s r x y : P} {t w : Z} {R : k} (rn : R≠0) (hw : w=algebraMap k Z R/t)
    (sr : AlgebraicIndependent k ![s,r]) (xy : AlgebraicIndependent k ![x,y]) (ht : Transcendental k t) (ind : PairFree P Z)
    (sq : IsSquare (chord s r t w/chord x y t w)) : x=s := by
  subst w; obtain ⟨B,hB,bn,free⟩ := circle_branch R rn sr ht ind; obtain ⟨C,hC,_,_⟩ := circle_branch R rn xy ht ind
  have ln : algebraMap k P (1-4/R) ≠ 1 := by
    rw [← map_one (algebraMap k P)]; apply (algebraMap k P).injective.ne; intro e; exact div_ne_zero (show (4:k)≠0 by norm_num) rn (by linear_combination -e)
  exact circle_read ln bn free (read_quartic B C ht ind hB hC sq)

end
end Audit104.PacketCurve
