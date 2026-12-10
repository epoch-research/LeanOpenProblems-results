import Submission.E713.PPRPairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Lower bound on the indexed pairs by the second moment of the letter fibers. -/
namespace Erdos713Partial.Prism.PPR
variable {V I : Type} {G : SimpleGraph V} (s : Entries G I) [Fintype I]
  {h A B C : ℕ} (cap : EntryCap s h A B C)
include cap

private theorem same_lower : Nat.card I ^ 2 ≤ h * num (fun p : I × I ↦ s.z p.1 = s.z p.2) := by
  classical
  let Z := Set.range s.z
  let tag (i : I) : Z := ⟨s.z i, i, rfl⟩
  let F (u : Z) := {i // tag i = u}
  let m (u : Z) := Nat.card (F u)
  have hsum : ∑ u, m u = Nat.card I := by
    rw [← Nat.card_sigma]; exact Nat.card_congr (Equiv.sigmaFiberEquiv tag)
  let eqv : {p : I × I // s.z p.1 = s.z p.2} ≃ Σ u : Z, F u × F u :=
    { toFun := fun p ↦ ⟨tag p.1.1, ⟨p.1.1,rfl⟩, ⟨p.1.2,Subtype.ext p.2.symm⟩⟩
      invFun := fun a ↦ ⟨(a.2.1.1,a.2.2.1), congrArg Subtype.val (a.2.1.2.trans a.2.2.2.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨u,⟨i,hi⟩,⟨j,hj⟩⟩; subst u; rfl }
  have hsq : ∑ u, m u ^ 2 = num (fun p : I × I ↦ s.z p.1 = s.z p.2) := by
    simpa only [Nat.card_sigma, Nat.card_prod, m, sq, num] using (Nat.card_congr eqv).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Z ↦ (1:ℕ)) m
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, hsum, hsq] at hcs
  exact hcs.trans (Nat.mul_le_mul_right _ cap.hz)

/-- Once the first index and hence the letter are known, reject at most two
spoke fibers and the four prescribed resources of that first index. -/
private theorem bad_one (i : I) :
    num (fun j ↦ s.z i = s.z j ∧ BadPair s (i,j)) ≤ 2*A+4*C := by
  classical
  let P (j : I) := s.x j = s.x i ∧ s.z j = s.z i
  let Q (j : I) := s.y j = s.y i ∧ s.z j = s.z i
  let R (j : I) := Touch s j i ∧ s.z j = s.z i
  have hu : num (fun j ↦ s.z i = s.z j ∧ BadPair s (i,j)) ≤ num P + (num Q + num R) := by
    refine (num_mono (q := fun j ↦ P j ∨ Q j ∨ R j) ?_).trans
      (num_or.trans (Nat.add_le_add_left num_or _))
    rintro j ⟨hz, hx | hy | hr⟩
    · exact Or.inl ⟨hx.symm,hz.symm⟩
    · exact Or.inr (Or.inl ⟨hy.symm,hz.symm⟩)
    · exact Or.inr (Or.inr ⟨hr,hz.symm⟩)
  have hr : num R ≤ 4*C := by
    let res (t : Bool × Bool) (j : I) := Has s j (s.pal i t.1 t.2) ∧ s.z j = s.z i
    have hc (t) : num (res t) ≤ C := by
      apply (num_mono ?_).trans (cap.res (s.pal i t.1 t.2) (s.z i))
      intro j hj; exact ⟨hj.1,Or.inr (Or.inr hj.2)⟩
    have hh := num_cover (p := R) res (by rintro j ⟨⟨b,e,h⟩,hz⟩; exact ⟨(b,e),h,hz⟩) hc
    simpa [Nat.card_eq_fintype_card] using hh
  have hp : num P ≤ A := cap.xz _ _
  have hq : num Q ≤ A := cap.yz _ _
  omega

theorem count_lower : Nat.card I ^ 2 ≤ h * (Nat.card (Arc s) + (2*A+4*C)*Nat.card I) := by
  classical
  let bad (p : I × I) := s.z p.1 = s.z p.2 ∧ BadPair s p
  have split : num (fun p : I × I ↦ s.z p.1 = s.z p.2) ≤ Nat.card (Pair s) + num bad := by
    apply (num_mono (q := fun p ↦ Good s p ∨ bad p) ?_).trans num_or
    intro p hp; by_cases hb : BadPair s p
    · exact Or.inr ⟨hp,hb⟩
    · exact Or.inl ⟨hp,hb⟩
  have hbad : num bad ≤ Nat.card I * (2*A+4*C) :=
    (Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun i j ↦ bad (i,j)))).le.trans
      (sigma_bound _ (bad_one s cap))
  have hp : Nat.card (Pair s) ≤ Nat.card (Arc s) :=
    Nat.card_le_card_of_injective (fun p ↦ (false,p)) (fun _ _ e ↦ congrArg Prod.snd e)
  exact (same_lower s cap).trans (Nat.mul_le_mul_left _ (split.trans (Nat.add_le_add hp
    (hbad.trans_eq (Nat.mul_comm ..)))))

theorem node_bound : Nat.card (Node s) ≤ 2*h^2 := by
  classical
  rw [Nat.card_sigma, Fintype.sum_bool]
  simp only [Nat.card_fun, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  change Nat.card (Set.range s.y) ^ 2 + Nat.card (Set.range s.x) ^ 2 ≤ _
  have := Nat.add_le_add (Nat.pow_le_pow_left cap.hy 2) (Nat.pow_le_pow_left cap.hx 2)
  omega

end Erdos713Partial.Prism.PPR
