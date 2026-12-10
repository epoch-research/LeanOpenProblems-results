import Submission.Proof.PacketPlanePhysical
import Submission.Proof.ChordDivisorGenuine

/-! # Three copies of the same real branch
A plane-generic center can be dilated by any positive integer in its rational
function field. Only the rationally decoded decoration and three actual
sites are transported. Reality of the transported center follows from its
three distinct physical pins, not from an order on a function field. -/
namespace Audit104.PacketPlane
noncomputable section
open ChordDivisor IntermediateField RectangleIncidence Set
open scoped ComplexConjugate
variable {k : Subfield ℂ} [IsAlgClosed k]

theorem center_plane {P Q : IntermediateField k ℂ} (ind : PairFree P Q) (stab : ∀ z∈k, conj z∈k)
    {a : Pin P} {b : Pin Q} (ap : a.Plane) (bp : b.Plane) (na : a.Nonconstant) (nb : b.Nonconstant)
    {z : ℂ} (az : ‖a.pt-z‖=1) (bz : ‖b.pt-z‖=1) : AlgebraicIndependent k ![z,conj z] := by
  have left := pair_indep (a.trans na) (show Transcendental k⟮a.p⟯ a.q from fun e ↦ ap (mem_acl.mpr e))
  have right := pair_indep (b.trans nb) (show Transcendental k⟮b.p⟯ b.q from fun e ↦ bp (mem_acl.mpr e))
  let I := Fin 2 ⊕ Fin 2
  let out : I → ℂ := Sum.elim (Q.val ∘ ![b.p,b.q]) (P.val ∘ ![a.p,a.q])
  have hi : AlgebraicIndependent k out := left.sumElim_comp (PairFree.indep P Q ind right)
  have no (small : conj z∈curveField k z) : False := by
    let ins : I → ℂ := Sum.elim ![z,a.pt] ![b.pt,z]
    let F := acl k (range ins)
    have mem (i : I) : ins i∈F := subset_acl _ ⟨i,rfl⟩
    have Hz : Holds F.toSubfield z := ⟨mem (.inl 0),acl_le (singleton_subset_iff.mpr (mem (.inl 0))) small⟩
    have all : ∀ i, out i ∈ acl k (range ins) := by
      rintro (i|i) <;> fin_cases i
      · exact mem (.inr 0)
      · change (b.q:ℂ)∈F; rw [b.dual]; exact (dual_closed Hz (mem (.inr 0)) bz).2
      · exact mem (.inl 1)
      · change (a.q:ℂ)∈F; rw [a.dual]; exact (dual_closed Hz (mem (.inl 1)) az).2
    exact Sum.inl_ne_inr ((independent_of_acl hi all).injective (a₁ := .inl 0) (a₂ := .inr 1) rfl)
  have nz : z∉k := fun e ↦ no ((curveField k z).algebraMap_mem (⟨_,stab _ e⟩ : k))
  exact pair_indep (trans_of_nonconstant fun c h ↦ nz (h ▸ c.2)) (fun h ↦ no (mem_acl.mpr h))

omit [IsAlgClosed k] in
private theorem rescale {v : Fin 2 → ℂ} (hi : AlgebraicIndependent k v) (N : ℕ) (hn : N≠0) :
    let F := adjoin k (range v)
    ∃ f : F →ₐ[k] ℂ, ∀ i, f ⟨v i,subset_adjoin _ _ ⟨i,rfl⟩⟩ = (N:ℂ)*v i := by
  let w := fun i ↦ (N:ℂ)*v i
  have hw : AlgebraicIndependent k w := independent_of_acl hi fun i ↦ by
    have eq : v i=(N:ℂ)⁻¹*w i := by dsimp [w]; rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]
    exact eq ▸ (acl k (range w)).mul_mem ((acl k (range w)).inv_mem ((acl k (range w)).natCast_mem N)) (subset_acl _ ⟨i,rfl⟩)
  let e := hi.aevalEquivField.symm.trans hw.aevalEquivField
  let X (i : Fin 2) := algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) (MvPolynomial.X i)
  refine ⟨(adjoin k (range w)).val.comp e.toAlgHom,fun i ↦ ?_⟩
  have vv : hi.aevalEquivField (X i) = ⟨v i,subset_adjoin _ _ ⟨i,rfl⟩⟩ := Subtype.ext (by simp [X])
  rw [← vv]; change (hw.aevalEquivField (hi.aevalEquivField.symm (hi.aevalEquivField _)) : ℂ) = _
  simp [X,w]

/-- `u i` is either the generic physical scalar or its conjugate. No claim
that a general complex embedding commutes with conjugation is required. -/
theorem three_copies (stab : ∀ z∈k, conj z∈k) {z c : ℂ} (hi : AlgebraicIndependent k ![z,conj z])
    (u : Fin 3 → ℂ) (choice : ∀ i, u i=z ∨ u i=conj z) (m n : Fin 3 → k) (h : Fin 3 → ℂ)
    (form : ∀ i, h i=(m i:ℂ)*u i+n i) (inj : Function.Injective h) (units : ∀ i, ‖h i-c‖=1) : h 0-c∈k := by
  let v := ![z,conj z]; let F := adjoin k (range v)
  have z0 : z∈F := subset_adjoin _ _ ⟨0,rfl⟩; have z1 : conj z∈F := subset_adjoin _ _ ⟨1,rfl⟩
  have um (i) : Holds F.toSubfield (u i) := by rcases choice i with e|e <;> rw [e]; exact ⟨z0,z1⟩; exact ⟨z1,by simpa using z0⟩
  let l (i : Fin 3) := (m i:ℂ)*u i
  have hm (i) : Holds F.toSubfield (h i) := by
    rw [form]; refine ⟨F.add_mem (F.mul_mem (F.algebraMap_mem _) (um i).1) (F.algebraMap_mem _),?_⟩
    rw [map_add,map_mul]; exact F.add_mem (F.mul_mem (F.algebraMap_mem (⟨_,stab _ (m i).2⟩ : k)) (um i).2) (F.algebraMap_mem (⟨_,stab _ (n i).2⟩ : k))
  have hc := decode_closed (hm 0) (hm 1) (hm 2) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (units 0) (units 1) (units 2)
  have bounded (N : ℕ) (hn : N≠0) : ‖(N:ℂ)*(l 0-l 1)‖ ≤ 2+‖(n 0:ℂ)-n 1‖ := by
    obtain ⟨f,hf⟩ := rescale hi N hn
    have lift {x : ℂ} (e : x=z ∨ x=conj z) (mem : x∈F) : f ⟨x,mem⟩=(N:ℂ)*x := by rcases e with rfl|rfl; exact hf 0; exact hf 1
    have vk (a:k) : algebraMap k ℂ a=(a:ℂ) := rfl
    let H (i) : ℂ := f ⟨h i,(hm i).1⟩
    have Hform (i) : H i=(N:ℂ)*l i+n i := by
      have eq : (⟨h i,(hm i).1⟩ : F)=algebraMap k F (m i)*(⟨_,(um i).1⟩ : F)+algebraMap k F (n i) := Subtype.ext (form i)
      dsimp [H,l]; rw [eq,map_add,map_mul,f.commutes,f.commutes,lift (choice i),vk,vk]; ring
    have dual (i) : f ⟨conj (h i),(hm i).2⟩=conj (H i) := by
      let M : k := ⟨_,stab _ (m i).2⟩; let B : k := ⟨_,stab _ (n i).2⟩
      have eq : (⟨conj (h i),(hm i).2⟩ : F)=algebraMap k F M*⟨_,(um i).2⟩+algebraMap k F B := Subtype.ext (by change conj (h i) = (M:ℂ)*conj (u i)+B; rw [form,map_add,map_mul])
      have ch : conj (u i)=z ∨ conj (u i)=conj z := by rcases choice i with e|e <;> simp [e]
      rw [eq,map_add,map_mul,f.commutes,f.commutes,lift ch,Hform,map_add,map_mul,map_natCast]; rw [vk,vk]; dsimp [l,M,B]; rw [map_mul]; ring
    let C := f ⟨c,hc.1⟩; let c' := f ⟨conj c,hc.2⟩
    have circ (i) : (H i-C)*(conj (H i)-c')=1 := by
      have e : ((⟨h i,(hm i).1⟩ : F)-⟨c,hc.1⟩)*((⟨conj (h i),(hm i).2⟩ : F)-⟨conj c,hc.2⟩)=1 := Subtype.ext (dual_unit (units i))
      simpa only [map_mul,map_sub,map_one,dual,H,C,c'] using congrArg f e
    have hinj : Function.Injective H := fun _ _ eq ↦ inj (Subtype.mk.inj (f.injective eq))
    have real := conjugate_center_of_three (hinj.ne (show (0:Fin 3)≠1 by decide)) (hinj.ne (by decide : (0:Fin 3)≠2))
      (hinj.ne (by decide : (1:Fin 3)≠2)) (circ 0) (circ 1) (circ 2)
    have unit (i) : ‖H i-C‖=1 := by
      have eq := circ i; rw [real,← map_sub (starRingEnd ℂ),Complex.mul_conj,Complex.normSq_eq_norm_sq,show (1:ℂ) = ((1:ℝ):ℂ) from rfl,Complex.ofReal_inj] at eq
      nlinarith [norm_nonneg (H i-C)]
    have dd := dist_triangle_right (H 0) (H 1) C; simp only [dist_eq_norm,unit] at dd
    rw [show (N:ℂ)*(l 0-l 1)=(H 0-H 1)-((n 0:ℂ)-n 1) by rw [Hform,Hform]; ring]
    exact (norm_sub_le ..).trans (by linarith)
  have same : l 0=l 1 := by
    by_contra ne; have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    obtain ⟨N,hN⟩ := exists_nat_gt ((2+‖(n 0:ℂ)-n 1‖)/‖l 0-l 1‖)
    have nh : N≠0 := by intro e; rw [e,Nat.cast_zero] at hN; linarith [div_nonneg (by positivity : 0 ≤ 2+‖(n 0:ℂ)-n 1‖) pos.le]
    have H := bounded N nh; rw [Complex.norm_mul,Complex.norm_natCast] at H; exact (not_lt.mpr H) ((div_lt_iff₀ pos).mp hN)
  let d := h 1-h 0
  have ed : d=(n 1:ℂ)-n 0 := by change h 1-h 0=_; rw [form,form]; change l 1+_- (l 0+_) = _; rw [same]; ring
  have D : Holds k d := ⟨ed ▸ k.sub_mem (n 1).2 (n 0).2,stab _ (ed ▸ k.sub_mem (n 1).2 (n 0).2)⟩
  have ne : (0:ℂ)≠d := Ne.symm (sub_ne_zero.mpr (inj.ne (by decide : (1:Fin 3)≠0)))
  have H := closed_chord k (h := c-h 0) (by simp [Holds]) D ne (by simpa using units 0) (by simpa [d] using units 1)
  exact (neg_sub c (h 0)) ▸ k.neg_mem H.1

end
end Audit104.PacketPlane
