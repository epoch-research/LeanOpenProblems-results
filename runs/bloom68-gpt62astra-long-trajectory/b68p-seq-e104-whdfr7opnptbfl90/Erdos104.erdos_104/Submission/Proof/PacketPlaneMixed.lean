import Submission.Proof.PacketPlaneArray

/-! # The nonsplit case without a plane–plane position
Rather than distinguish three kinds of private divisors, freeze an independent
curve end of the comparator. Then its selected root lies on the right alone.
The tested left curve remains generic. -/
namespace Audit104.PacketPlane.Array
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
open ChordDivisor IntermediateField RectangleIncidence Finset
open scoped Classical ComplexConjugate
variable {k : Subfield ℂ} [IsAlgClosed k] {P Q Z : IntermediateField k ℂ} (D : Array P Q Z)

omit [IsAlgClosed k] in
private theorem sliced_square (ii : Complex.I∈k) {i j} (S : Slice (D.a i).p (D.b i).p)
    (j0 : Holds S.F.toSubfield (D.a j).pt) (nj : D.h j∉D.K) (ratio : D.rt i/D.rt j ∈ D.K) :
    IsSquare (chord (S.l (D.a i).p) (S.l (D.a i).q) (S.rgt (D.b i).p) (S.rgt (D.b i).q)) := by
  have : IsAlgClosed S.R := curveField_closed _
  let B := S.R.toSubfield
  have a : Holds B (D.a j).pt := ⟨S.R.algebraMap_mem (⟨_,j0.1⟩ : S.F),S.R.algebraMap_mem (⟨_,j0.2⟩ : S.F)⟩
  have b : Holds B (D.b j).pt := ⟨S.right (D.b j).p.2,S.right (D.b j).holds.2⟩
  have H := closed_chord B a b (D.proper.ab j) (D.proper.au j) (D.proper.bu j)
  have ri := (root_mem_iff (z := D.h j) (S.R.algebraMap_mem (⟨_,S.F.algebraMap_mem (⟨_,ii⟩ : k)⟩ : S.F) : Complex.I∈B) a.1 b.1 (D.proper.ab j)).mpr H.1
  have nz : D.rt j ≠ 0 := fun e ↦ nj ((root_mem_iff (z := D.h j) (K := D.K) ((P⊔Q).algebraMap_mem (⟨_,ii⟩ : k)) (D.pins j).1.1 (D.pins j).2.1 (D.proper.ab j)).mp (show D.rt j∈D.K by rw [e]; exact D.K.zero_mem))
  have mem := (S.L⊔S.R).mul_mem (S.joint_le ratio) ((le_sup_right : S.R≤S.L⊔S.R) ri)
  rw [div_mul_cancel₀ _ nz] at mem
  let V : ↥(S.L⊔S.R) := ⟨_,mem⟩
  refine ⟨V,(S.L⊔S.R).val.injective ?_⟩
  change (S.L⊔S.R).val (chord _ _ _ _) = (S.L⊔S.R).val (V*V)
  rw [chord_value,map_mul]
  have ve := D.value_sq i; change _ = (P⊔Q).val (chord _ _ _ _) at ve; rw [chord_value,sq] at ve
  exact ve.symm

theorem exclude_curve_pair (stab : ∀ z∈k, conj z∈k) (ii : Complex.I∈k) {i j : Fin 7} (ne : i≠j)
    (cp : D.c.Plane) (tc : Transcendental k D.c.p) (na : (D.a i).Nonconstant) (nb : (D.b i).Nonconstant)
    (A : ¬(D.a i).Plane) (B : ¬(D.a j).Plane) (ni : D.h i∉D.K) (nj : D.h j∉D.K) (ratio : D.rt i/D.rt j∈D.K) : False := by
  obtain ⟨V,jv,hV⟩ := spare_one ((D.a i).trans na) (D.curve_pair_free cp tc ne A B)
  have spare : ∃ W : Set Q, IsTranscendenceBasis k (fun o : Option W ↦ o.elim (D.b i).p Subtype.val) ∧ ((D.b i).Plane → (D.b i).q∈W) := by
    by_cases h : (D.b i).Plane
    · obtain ⟨W,jw,hW⟩ := spare_one ((D.b i).trans nb) (show Transcendental k⟮(D.b i).p⟯ (D.b i).q from fun e ↦ h (mem_acl.mpr e))
      exact ⟨W,hW,fun _ ↦ jw⟩
    · obtain ⟨W,hW⟩ := spare_empty ((D.b i).trans nb); exact ⟨W,hW,fun m ↦ (h m).elim⟩
  obtain ⟨W,hW,jw⟩ := spare
  obtain ⟨S,left,right⟩ := slice hV hW D.xy
  have := S.closed
  have jp := left (⟨_,jv⟩ : V)
  have jq := unary_le_of_mem S.F jp (unary_val.mpr (not_not.mp B))
  have sq := D.sliced_square ii S ⟨jp,(D.a j).dual ▸ jq⟩ nj ratio
  have trans_a := fun he ↦ (D.a i).trans_dual stab na ((isAlgebraic_algHom_iff P.val P.val.injective).mp he)
  by_cases h : (D.b i).Plane
  · exact S.nonsquare_frozen trans_a (not_not.mp A) (right (⟨_,jw h⟩ : W)) sq
  · have unit := S.shared_of_square trans_a (fun he ↦ (D.b i).trans_dual stab nb ((isAlgebraic_algHom_iff Q.val Q.val.injective).mp he)) (not_not.mp A) (not_not.mp h) sq
    exact ni ((D.split_iff ii i).mp (square_of_sharedUnit unit))

omit [IsAlgClosed k] in
theorem swap_root (i) : D.swap.rt i = -D.rt i := by
  change Complex.I*((2*D.h i-(D.b i).pt-(D.a i).pt)/((D.b i).pt-(D.a i).pt)) = -D.rt i
  rw [show 2*D.h i-(D.b i).pt-(D.a i).pt = 2*D.h i-(D.a i).pt-(D.b i).pt by ring,
    show (D.b i).pt-(D.a i).pt = -((D.a i).pt-(D.b i).pt) by abel,div_neg,mul_neg]; rfl

theorem all_split_of_no_planes (stab : ∀ z∈k, conj z∈k) (ii : Complex.I∈k)
    (na : ∀ i, (D.a i).Nonconstant) (nb : ∀ i, (D.b i).Nonconstant)
    (cp : D.c.Plane) (tc : Transcendental k D.c.p) (no : ∀ i, ¬((D.a i).Plane ∧ (D.b i).Plane)) :
    Holds D.K D.c.pt ∧ ∀ i, Holds D.K (D.h i) := by
  rcases D.budget ii with done|⟨five,rat⟩; exact done
  let H := univ.filter (fun i ↦ D.h i∉D.K)
  have non {i} (h : i∈H) := (mem_filter.mp h).2
  have a : (H.filter fun i ↦ ¬(D.a i).Plane).card ≤ 1 := by
    by_contra! many; obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
    obtain ⟨hi,ai⟩ := mem_filter.mp hi; obtain ⟨hj,aj⟩ := mem_filter.mp hj
    exact D.exclude_curve_pair stab ii ne cp tc (na i) (nb i) (fun h ↦ h ai) (fun h ↦ h aj) (non hi) (non hj) (rat i j (non hi) (non hj))
  have eq : D.swap.K = D.K := by change (Q⊔P).toSubfield = _; rw [sup_comm]
  have b : (H.filter fun i ↦ (D.a i).Plane).card ≤ 1 := by
    by_contra! many; obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
    obtain ⟨hi,ai⟩ := mem_filter.mp hi; obtain ⟨hj,aj⟩ := mem_filter.mp hj
    apply D.swap.exclude_curve_pair stab ii ne cp tc (nb i) (na i) (fun e ↦ no i ⟨ai,e⟩) (fun e ↦ no j ⟨aj,e⟩)
      (eq ▸ non hi) (eq ▸ non hj)
    rw [eq,swap_root,swap_root,neg_div_neg_eq]; exact rat i j (non hi) (non hj)
  have sum := card_filter_add_card_filter_not (s := H) (fun i ↦ (D.a i).Plane)
  change 5 ≤ H.card at five; omega

end
end Audit104.PacketPlane.Array
