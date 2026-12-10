import Submission.Proof.PacketCurveAxis
import Submission.Proof.PacketCurveModels
import Submission.Proof.PacketCurveSheets
import Submission.Proof.PacketCurveSpokes

/-! # A curve decoration identifies a plane pin up to its line reflection
If two distinct pins match, rational descent in the first projection and
conjugation in the reverse projection force a generator of `k(T)`. The
numerator and denominator degree bound is therefore one, not an assumed
bound on the degree of the carrier. -/
namespace Audit104.PacketCurve
noncomputable section
open ChordDivisor PacketPlane IntermediateField RectangleIncidence Set
open scoped ComplexConjugate

private theorem reverse_field {k : Subfield ℂ} {Z : IntermediateField k ℂ} (c : Pin Z)
    (stab : ∀ z∈k, conj z∈k) (h : c.q∈k⟮c.p⟯) : c.p∈k⟮c.q⟯ := by
  have f := (map_mem_map k⟮c.p⟯ Z.val).mpr h
  rw [adjoin_map,image_singleton] at f
  have e := conj_adjoin_public stab (show (c.q:ℂ)∈k⟮c.pt⟯ from f)
  rw [c.dual,RCLike.conj_conj,← c.dual] at e
  apply (map_mem_map k⟮c.q⟯ Z.val).mp; rw [adjoin_map,image_singleton]; exact e

private theorem normal_form {k L : Type*} [Field k] [Field L] [Algebra k L] {t w : L}
    (ht : Transcendental k t) (hw : Transcendental k w) (fw : w∈k⟮t⟯) (bw : t∈k⟮w⟯) :
    (∃ m n : k, m≠0 ∧ w=algebraMap k L m*t+algebraMap k L n) ∨
    ∃ h v R : k, R≠0 ∧ w-algebraMap k L v=algebraMap k L R/(t-algebraMap k L h) := by
  let E := RatFunc.algEquivOfTranscendental t ht
  let g := E.symm ⟨w,fw⟩
  have eq : w=ratAt ht g := by change w=(E (E.symm ⟨w,fw⟩):L); rw [E.apply_symm_apply]
  obtain ⟨a,b,c,d,_,he,_⟩ := generator_fraction ht ht g eq eq bw
  let m := algebraMap k L
  rcases eq_or_ne c 0 with rfl|cn
  · have line : w=m (a/d)*t+m (b/d) := by rw [he]; simp [frac,m,div_eq_mul_inv]; ring
    exact .inl ⟨_,_,fun z ↦ hw (by rw [line,z,map_zero,zero_mul,zero_add]; exact isAlgebraic_algebraMap _),line⟩
  · have mc := (map_ne_zero m).mpr cn
    have nz : m c*t+m d≠0 := by
      intro bad; apply ht; have e : t=m (-d/c) := by rw [map_div₀,map_neg]; apply (eq_div_iff mc).mpr; linear_combination bad
      exact e ▸ isAlgebraic_algebraMap _
    have shift : t-m (-d/c)≠0 := fun z ↦ ht (sub_eq_zero.mp z ▸ isAlgebraic_algebraMap _)
    have ve : w-m (a/c)=m ((b*c-a*d)/c^2)/(t-m (-d/c)) := by
      rw [he]; change (m a*t+m b)/(m c*t+m d)-m (a/c)=_
      apply (eq_div_iff shift).mpr
      have id : t-m (-d/c)=(m c*t+m d)/m c := by rw [map_div₀,map_neg]; field_simp; ring
      rw [id,sub_mul,div_mul_div_cancel₀ nz]
      simp only [map_div₀,map_pow,map_sub,map_mul]; field_simp; ring
    exact .inr ⟨_,_,_,fun z ↦ hw (by rw [z,map_zero,zero_div,sub_eq_zero] at ve; rw [ve]; exact isAlgebraic_algebraMap _),ve⟩

private theorem shifted {k L : Type*} [Field k] [Field L] [Algebra k L] {s r : L} (sr : AlgebraicIndependent k ![s,r])
    (a b : k) : AlgebraicIndependent k ![s-algebraMap k L a,r-algebraMap k L b] := by
  let F := acl k (range ![s-algebraMap k L a,r-algebraMap k L b])
  have h {x : L} (c : k) (e : x-algebraMap k L c∈F) : x∈F := (sub_add_cancel x (algebraMap k L c)) ▸ F.add_mem e (F.algebraMap_mem c)
  exact independent_of_acl sr (fun i ↦ by fin_cases i; exact h a (subset_acl _ ⟨0,rfl⟩); exact h b (subset_acl _ ⟨1,rfl⟩))

variable {k : Subfield ℂ} [IsAlgClosed k] {P Q Z : IntermediateField k ℂ}

theorem plane_indep (stab : ∀ z∈k, conj z∈k) (a : Pin P) (h : a.Plane) : AlgebraicIndependent k ![a.p,a.q] :=
  pair_indep (a.trans (a.nonconstant_of_plane stab h)) (fun alg ↦ h (mem_acl.mpr alg))

/-- Local all-covers fingerprint. No independence between `a` and `x`: only
both plane ranks and independence of their full marginal from the decoration. -/
private theorem fingerprint_closed [IsAlgClosed P] [IsAlgClosed Z] (ind : PairFree P Z) (stab : ∀ z∈k, conj z∈k) (a x : Pin P) (c : Pin Z)
    (ap : a.Plane) (xp : x.Plane) (nc : c.Nonconstant) (curve : ¬c.Plane)
    (sq : IsSquare (chord a.p a.q c.p c.q / chord x.p x.q c.p c.q)) :
    x.pt=a.pt ∨ ∃ A : Axis k c.pt, x.pt=A.mirror a.pt := by
  by_cases same : x.p=a.p; exact .inl (congrArg Subtype.val same)
  have aa := plane_indep stab a ap; have xx := plane_indep stab x xp
  have ht := c.trans nc
  have fw := rational_of_distinct (aa.transcendental 0) ht (xx.transcendental 0) ind ap xp same (not_not.mp curve) sq
  rcases normal_form ht (c.trans_dual stab nc) fw (reverse_field c stab fw) with ⟨m,n,mn,eq⟩|⟨u,v,R,rn,eq⟩
  · have ax : conj c.pt=(m:ℂ)*c.pt+n := c.dual.symm.trans (congrArg Subtype.val eq)
    let A : Axis k c.pt := ⟨m,n,mn,ax⟩
    have e := (line_fingerprint mn eq aa xx ht ind sq).resolve_left same
    refine .inr ⟨A,?_⟩; change x.pt=(conj a.pt-(n:ℂ))/(m:ℂ); rw [← a.dual]; exact congrArg Subtype.val e
  · have sub := circle_fingerprint rn eq (shifted aa u v) (shifted xx u v) (trans_sub_const ht u) ind (by rwa [chord_translate,chord_translate])
    exact (same (sub_left_inj.mp sub)).elim

/-- Fingerprint on the supplied marginals. Taking their separate closures
preserves independence and transports the actual ratio, with no restriction
on their dimensions or on the degree of an algebraic coordinate cover. -/
theorem fingerprint (ind : PairFree P Z) (stab : ∀ z∈k, conj z∈k) (a x : Pin P) (c : Pin Z)
    (ap : a.Plane) (xp : x.Plane) (nc : c.Nonconstant) (curve : ¬c.Plane)
    (sq : IsSquare (chord a.p a.q c.p c.q / chord x.p x.q c.p c.q)) :
    x.pt=a.pt ∨ ∃ A : Axis k c.pt, x.pt=A.mirror a.pt := by
  have : IsAlgClosed (saturated P) := (algebraicClosure.isAlgClosure (adjoin k (P : Set ℂ)) ℂ).isAlgClosed
  have : IsAlgClosed (saturated Z) := (algebraicClosure.isAlgClosure (adjoin k (Z : Set ℂ)) ℂ).isAlgClosed
  apply fingerprint_closed (PairFree.saturated ind) stab a.enlarge x.enlarge c.enlarge (a.enlarge_plane.mpr ap)
    (x.enlarge_plane.mpr xp) nc (fun cp ↦ curve (c.enlarge_plane.mp cp))
  obtain ⟨u,hu⟩ := sq
  have inc : P⊔Z ≤ saturated P ⊔ saturated Z := sup_le_sup (subset_acl _) (subset_acl _)
  refine ⟨IntermediateField.inclusion inc u,(saturated P ⊔ saturated Z).val.injective ?_⟩
  have h := congrArg (P⊔Z).val hu; simp only [map_div₀,chord_value,map_mul] at h ⊢; exact h

/-- The fingerprint for two positions of the original pair-full packet. -/
theorem positions (D : PacketPlane.Array P Q Z) (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant)
    (curve : ¬D.c.Plane) {i j} (ai : (D.a i).Plane) (aj : (D.a j).Plane) :
    (D.a j).pt=(D.a i).pt ∨ ∃ A : Axis k D.c.pt, (D.a j).pt=A.mirror (D.a i).pt :=
  fingerprint D.xc stab _ _ _ ai aj nc curve (side_classes D stab nc curve ai aj)

end
end Audit104.PacketCurve
