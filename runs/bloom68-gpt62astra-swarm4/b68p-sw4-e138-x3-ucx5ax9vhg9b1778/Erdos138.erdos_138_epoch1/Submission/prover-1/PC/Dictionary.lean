import Submission.PC.Rows
import Submission.PC.Sampling

/-! Private prime selection and the entropy bound for the residual exact-norm tests. -/
namespace PC
open Finset
variable {H : Type*} [DecidableEq H] {k K : ℕ}

def badKeys (w : Fin k → H) (q : H → ℕ) (M : ℕ) :=
  (univ.image w).filter (fun h => q h ∣ M)

/-- Only the number of distinct singular labels is bounded, not their total weight. -/
theorem choosePrivate [Fintype H] (D : Finset ((Fin k → H) × Fin (K+1)))
    (Q : Finset ℕ) (hne : Q.Nonempty) (b r : ℕ)
    (hdiv : ∀ e ∈ D, (Q.filter (fun p => p ∣ e.2.val)).card ≤ b)
    (budget : D.card*(k*b)^r < Q.card^r) :
    ∃ q : H → ℕ, (∀ h, q h ∈ Q) ∧ ∀ e ∈ D, (badKeys e.1 q e.2).card ≤ r := by
  classical
  rcases le_total r (Fintype.card H) with hr|hr
  · let lab (e : D) := univ.image e.val.1
    let bad (e : D) := univ.filter (fun p : Q => p.val ∣ e.val.2.val)
    have hb (e : D) : (bad e).card ≤ b := by
      apply le_trans _ (hdiv e.1 e.2)
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro x hx
      exact mem_filter.mpr ⟨x.2,(mem_filter.mp hx).2⟩
    have hcount : (∑ e : D, (lab e).card.choose r * (bad e).card^r *
        (Fintype.card Q)^(Fintype.card H-r)) < (Fintype.card Q)^(Fintype.card H) := by
      simp only [Fintype.card_coe]
      calc
        _ ≤ ∑ _e : D, (k*b)^r*Q.card^(Fintype.card H-r) := by
          apply sum_le_sum;intro e _
          have hl : (lab e).card ≤ k := (card_image_le).trans_eq (by simp)
          rw [mul_pow];gcongr
          exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hl _)
          exact hb e
        _ = D.card*(k*b)^r*Q.card^(Fintype.card H-r) := by simp [mul_assoc]
        _ < Q.card^r*Q.card^(Fintype.card H-r) :=
          Nat.mul_lt_mul_of_pos_right budget (pow_pos (card_pos.mpr hne) _)
        _ = _ := by rw [←pow_add,Nat.add_sub_of_le hr]
    obtain ⟨q,hq⟩ := PrivateSampling138.private_key_assignment lab bad r hcount
    refine ⟨fun h => (q h).val,fun h => (q h).2,fun e he => ?_⟩
    simpa [badKeys,lab,bad] using (hq ⟨e,he⟩).le
  · obtain ⟨v,hv⟩ := hne
    exact ⟨fun _ => v,fun _ => hv,fun _ _ => card_le_univ _ |>.trans hr⟩

/-- The true repair keys on a single physical AP, intersected with its singular labels. -/
def repairSet (w : Fin k → H) (v : Fin k → Fin (K+1)) (q : H → ℕ) (M : ℕ) :=
  (badSites w q M).image (fun j => (w j,v j))

private noncomputable def localRepairs (w : Fin k → H) (q : H → ℕ) (M K : ℕ) :
    Finset (Finset (H × Fin (K+1))) := by
  classical
  let J := badKeys w q M
  let dict := univ.filter fun (f : ∀ h : J, Fin (idxs w h.val).card → Fin (K+1)) =>
    ∀ h, PrivateCurvature138.IsQuad (fun r => ((f h r).val : ℤ))
  exact dict.image (fun f => univ.biUnion (fun h : J => univ.image (fun r => (h.val,f h r))))

private theorem localRepairs_card (w : Fin k → H) (q : H → ℕ) (M K : ℕ) :
    (localRepairs w q M K).card ≤ (K+1)^(3*(badKeys w q M).card) := by
  classical
  unfold localRepairs
  apply card_image_le.trans
  simpa using PrivateCurvature138.restricted_dictionary (ι := badKeys w q M)
    (fun h => (idxs w h.val).card) K _ (fun _ hv => (mem_filter.mp hv).2)

private theorem mem_localRepairs {w : Fin k → H} {v : Fin k → Fin (K+1)} (q : H → ℕ)
    {M : ℕ} (row : IsRow w v M) : repairSet w v q M ∈ localRepairs w q M K := by
  classical
  let J := badKeys w q M
  let f (h : J) (r : Fin (idxs w h.val).card) := v ((idxs w h.val).orderEmbOfFin rfl r)
  apply mem_image.mpr
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro h
    obtain ⟨b,c,hh⟩ := row h.val
    exact ⟨M,b,c,hh⟩
  · ext ⟨h,y⟩
    constructor
    · intro hz
      obtain ⟨l,_,hr⟩ := mem_biUnion.mp hz
      obtain ⟨r,_,he⟩ := mem_image.mp hr
      let j := (idxs w l.val).orderEmbOfFin rfl r
      have hj : w j=l.val := (mem_filter.mp ((idxs w l.val).orderEmbOfFin_mem rfl r)).2
      have hb := (mem_filter.mp l.2).2
      exact mem_image.mpr ⟨j,mem_badSites.mpr (hj ▸ hb),by simpa only [hj,f,j] using he⟩
    · intro hz
      obtain ⟨j,hj,he⟩ := mem_image.mp hz
      have hl : w j ∈ J := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_badSites.mp hj⟩
      let l : J := ⟨w j,hl⟩
      have hj' : j ∈ idxs w l.val := mem_filter.mpr ⟨mem_univ _,rfl⟩
      obtain ⟨r,hr⟩ := (Set.ext_iff.mp ((idxs w l.val).range_orderEmbOfFin rfl) j).2 hj'
      refine mem_biUnion.mpr ⟨l,mem_univ _,mem_image.mpr ⟨r,mem_univ _,?_⟩⟩
      change (w j,v ((idxs w l.val).orderEmbOfFin rfl r)) = (h,y)
      rwa [hr]

/-- An entire dictionary of distinct residual tests. Its cardinal exponent is paid per
bad label, not per time or coordinate of a digit. -/
theorem repair_dictionary (D : Finset ((Fin k → H) × Fin (K+1))) (q : H → ℕ)
    {r : ℕ} (hr : ∀ e ∈ D, (badKeys e.1 q e.2).card ≤ r) :
    ∃ T : Finset (Finset (H × Fin (K+1))), T.card ≤ D.card*(K+1)^(3*r) ∧
      ∀ e ∈ D, ∀ v : Fin k → Fin (K+1), IsRow e.1 v e.2 → repairSet e.1 v q e.2 ∈ T := by
  classical
  let T (e : (Fin k → H) × Fin (K+1)) := localRepairs e.1 q e.2 K
  refine ⟨D.biUnion T,?_,fun e he _ hv => mem_biUnion.mpr ⟨e,he,mem_localRepairs q hv⟩⟩
  calc
    _ ≤ ∑ e ∈ D, (T e).card := card_biUnion_le
    _ ≤ ∑ _ ∈ D, (K+1)^(3*r) := by
      apply sum_le_sum;intro e he
      apply (localRepairs_card ..).trans
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 3 (hr e he))
    _ = _ := by simp
end PC
