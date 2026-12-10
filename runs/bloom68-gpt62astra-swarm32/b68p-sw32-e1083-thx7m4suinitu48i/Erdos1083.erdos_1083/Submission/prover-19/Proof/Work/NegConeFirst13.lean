import Submission.Proof.Work.NegConeRows13
import Submission.Proof.Work.NegListPull13
import Submission.Proof.Work.ZoneFree10
import Submission.Proof.Plan20.WittChart

/-! # Original first pass through the nonpositive witnesses

The optional producer for `NegConeRows13`: use #20's existing full grade chart for
blue sites, #22's signed model for red vectors, #10's actual zone-free cut on original
edge occurrences and the unchanged original-label router. A consumer already holding a
`Pack` needs only the lighter `Work.NegConeRows13`. -/

noncomputable section
namespace Erdos1083.NegConeFirst13
open NegConeRows13 NegRoute13 PolarClaims5 NonmixedClaim22 WittChart20 Finset
open QuadraticMap (associated)
open scoped Classical

set_option maxHeartbeats 900000
variable {A B : ℕ} (i : Parent A B)

abbrev H (A B : ℕ) := A+B-1
abbrev Pair (i : Parent A B) := (Family A B).Pair i
private theorem symmetric : LinearMap.BilinForm.IsSymm (associated i.A.Q) := ⟨QuadraticMap.associated_isSymm ℝ i.A.Q⟩

variable {G : QuadricCore.Good (associated i.A.Q)}
  (c : WittChart20.Chart G (H A B)) (j : i.A.V ≃ₗ[ℝ] Model A B)
  (x : i.X → i.A.V) (y : i.Y → i.A.V)


def site (v : Space i.A.V) : Pt (H A B + 1) := c.gradeRead (symmetric i) (total y v)


private def sites {α β : Type} (Y : Finset α) (p : α → β) :=
  @Finset.image α β (fun a b ↦ Classical.propDecidable (a = b)) p Y


def vertex (z : Pt (H A B + 1)) : Model A B →ₗ[ℝ] ℝ := (associated i.A.Q (c.gradeLift z)).comp j.symm.toLinearMap



structure Output (hA : 2 ≤ A) (hAB : A ≤ B) (hj : ∀ v, i.A.Q v = MixedWitt10.g (j v))
    (L U C S₀ t : ℕ) (S : Finset (Pair i)) where
  T : Finset (Pt (H A B+1))
  tests : T.card ≤ t
  proper : ∀ z ∈ T, vertex i c j z ≠ 0
  lists : Finset (Finset (sites i.Y (site i c y)))
  nlists : lists.card ≤ C*U^(H A B)
  short : ∀ k : lists, U*(decode i.Y (site i c y) k.val).card ≤ i.Y.card
  P : Pack i.X i.Y S (fun z : T ↦ vertex i c j z) MixedWitt10.g (fun u ↦ j (total x u)) Annihilates
    (fun k : lists ↦ decode i.Y (site i c y) k.val) L S₀
  R : Routing (PlaneKey T) i.A.Q hA hAB (negMask P) (fun z ↦ total x z.1) (fun z ↦ total y z.2)
  frames : R.D = (palette (by omega) hAB (fun z : T ↦ vertex i c j z)).frame (by omega) hAB j hj
  align : ∀ z, (R.group z).1 = rowKey (palette (by omega) hAB (fun z : T ↦ vertex i c j z)) P z.val.1
  count : R.keys.card ≤ fanout A t

namespace Output
variable {i c j x y} {hA hAB hj} {L U C S₀ t : ℕ} {S : Finset (Pair i)}
  (o : Output (G := G) i c j x y hA hAB hj L U C S₀ t S)














theorem account (hS : S ⊆ (Family A B).flags i) : (L-1)*S.card ≤ S₀ + L *
    ((∑ z : o.T, (onRows S (o.P.rows (.wall z))).card) + (∑ k ∈ o.R.keys, (o.R.piece k).card) +
      ∑ n : o.lists, (onRows S (o.P.rows (.mixed n))).card) := by
  exact retain_keys o.P (hS.trans ((Family A B).flags_sub i)) o.R
end Output



theorem menu (A B L : ℕ) (hA : 2 ≤ A) (hAB : A ≤ B) (hL : 1 ≤ L) :
    ∃ C : ℕ, ∀ U : ℕ, 1 ≤ U → ∃ S₀ t : ℕ, ∀ (i : Parent A B)
      {G : QuadricCore.Good (associated i.A.Q)} {x : i.X → i.A.V} {y : i.Y → i.A.V},
      NegGradeOne i.A.Q G x y → ∀ (c : WittChart20.Chart G (H A B))
      (j : i.A.V ≃ₗ[ℝ] Model A B) (hj : ∀ v, i.A.Q v = MixedWitt10.g (j v)),
      ∀ S ⊆ (Family A B).flags i, Nonempty (Output i c j x y hA hAB hj L U C S₀ t S) := by
  classical
  obtain ⟨C,cut⟩ := ZoneFree10.zone_free.{0} (A-1) B (H A B+1) L (by omega) hL
  refine ⟨C,fun U hU ↦ ?_⟩
  obtain ⟨S₀,t,run⟩ := cut U hU
  refine ⟨S₀,t,?_⟩
  intro i G x y grade c j hj S hS
  let q (u : Space (Dual i.A.V)) := j (total x u)
  let p := site i c y
  let f := vertex i c j
  have arg (z : Pt (H A B+1)) (v : i.A.V) : f z (j v) = associated i.A.Q v (c.gradeLift z) := by
    change associated i.A.Q (c.gradeLift z) (j.symm (j v)) = _
    rw [j.symm_apply_apply]; exact (symmetric i).eq ..
  have proper (z) : f z ≠ 0 := by
    intro he
    have h := arg z G.e
    rw [he, LinearMap.zero_apply, c.e_gradeLift] at h
    exact zero_ne_one h
  have sub := hS.trans ((Family A B).flags_sub i)
  have ends (e : S) := mem_product.mp (sub e.property)
  obtain ⟨T,ht,ht',F,hF,hshort,loss⟩ := run S (sites i.Y p) (fun e ↦ q e.val.1)
    (fun e ↦ c.row (total x e.val.1)) f (fun e z ↦ (arg z _).symm) proper (fun e ↦ by
      change MixedWitt10.g (j (total x e.val.1)) < 0
      rw [← hj, total, dif_pos (ends e).1]; exact grade.red_neg _)
  have hflag (u) (hu : u ∈ i.X) (v) (hv : v ∈ i.Y) (h : Annihilates u v) : f (p v) (q u) = 0 := by
    rw [show q u = j (total x u) from rfl, arg]
    change associated i.A.Q (total x u) (c.gradeLift (c.gradeRead (symmetric i) (total y v))) = 0
    rw [total, dif_pos hu, total, dif_pos hv, c.gradeLift_gradeRead _ (grade.blue_grade ⟨v,hv⟩)]
    exact (grade.annihilates_iff ⟨u,hu⟩ ⟨v,hv⟩).mp h
  obtain ⟨P⟩ := decode_select i.X i.Y S sub q p (fun z w ↦ f z w) MixedWitt10.g Annihilates hflag
    L S₀ T F loss
  let _ : Fintype F := Finset.Subtype.fintype F
  let _ : Fintype T := Finset.Subtype.fintype T
  obtain ⟨R,hD,align⟩ := bindTerm (τ := ↑T) (κ := ↑F) i P hA hAB grade j hj (fun u ↦ by simp [q]) hS
  have inj : Set.InjOn p i.Y := by
    intro v hv w hw he
    change c.gradeRead _ (total y v) = c.gradeRead _ (total y w) at he
    have lift (v : i.Y) : c.gradeLift (c.gradeRead (symmetric i) (total y v.val)) = y v := by
      rw [total_mem]; exact c.gradeLift_gradeRead _ (grade.blue_grade v)
    exact congrArg Subtype.val (grade.blue_injective ((lift ⟨v,hv⟩).symm.trans
      ((congrArg c.gradeLift he).trans (lift ⟨w,hw⟩))))
  refine ⟨⟨T,ht,ht',F,?_,fun k ↦ ?_,P,R,hD,align,card_keys_le (by simpa only [Fintype.card_coe] using ht) R⟩⟩
  · simpa only [H, show A-1+B = A+B-1 by omega] using hF
  · let _ : DecidableEq (Pt (H A B+1)) := fun a b ↦ Classical.propDecidable (a = b)
    exact (Nat.mul_le_mul_left U (decode_card _ _ inj _)).trans ((hshort k k.property).trans (card_image_le))




theorem from_parent (A B L : ℕ) (hA : 2 ≤ A) (hAB : A ≤ B) (hL : 1 ≤ L) :
    ∃ C : ℕ, ∀ U : ℕ, 1 ≤ U → ∃ S₀ t : ℕ, ∀ (i : Parent A B),
      ∃ (G : QuadricCore.Good (associated i.A.Q)) (x : i.X → i.A.V) (y : i.Y → i.A.V),
      NegGradeOne i.A.Q G x y ∧ ∃ (c : WittChart20.Chart G (H A B)) (j : i.A.V ≃ₗ[ℝ] Model A B)
        (hj : ∀ v, i.A.Q v = MixedWitt10.g (j v)), ∀ S ⊆ (Family A B).flags i,
        Nonempty (Output i c j x y hA hAB hj L U C S₀ t S) := by
  obtain ⟨C,cut⟩ := menu A B L hA hAB hL
  refine ⟨C,fun U hU ↦ ?_⟩
  obtain ⟨S₀,t,run⟩ := cut U hU
  refine ⟨S₀,t,fun i ↦ ?_⟩
  obtain ⟨G,x,y,grade⟩ := exists_neg_grade_one i.hdim (by omega) hAB i.hX i.hY i.hadm
  let c := WittChart20.chart G (symmetric i) (h := H A B) (by have hd := i.hdim; unfold H; omega)
  obtain ⟨j,hj⟩ := exists_model i (by omega)
  exact ⟨G,x,y,grade,c,j,hj,run i grade c j hj⟩

end Erdos1083.NegConeFirst13
