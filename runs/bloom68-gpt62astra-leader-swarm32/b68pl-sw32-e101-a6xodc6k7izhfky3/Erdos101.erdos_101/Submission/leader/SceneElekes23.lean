import Submission.SceneTransfer23
import Submission.SceneBase4
import Submission.Elekes14

/-! The scalar affine theorem implies the scene rich-homothety input in every
real vector space. -/
open Finset
open Erdos101.Group14
noncomputable section
namespace Scene23

private def ScalarInput (K : ℕ) : Prop := ∃ C N : ℕ, ∀ {n : ℕ}, N ≤ n →
  ∀ (A B : Finset ℝ) (F : Finset Aff), A.card ≤ n → B.card ≤ n → F.card ≤ n →
  n ≤ K*F.card → (∀ f∈F, n ≤ K*(Aff.hits A B f).card) →
  (∃ r : ℝ, n ≤ C*(F.filter (fun f => f.slope=r)).card) ∨
  ∃ x y : ℝ, n ≤ C*(F.filter (fun f => f.act x=y)).card

private lemma scalar_law {K : ℕ} (h : ScalarInput K) : ∃ C N, ScalarLaw K C N := by
  classical
  obtain ⟨C,N,h⟩ := h
  refine ⟨C,N,?_⟩
  intro n hn A B F hA hB hF hsize hhit
  let pack : (↑F : Type) → Aff := fun v => ⟨v.val.1,v.val.2,(hhit _ v.property).1⟩
  let F' := F.attach.image pack
  have hi : Function.Injective pack := by
    intro a b he
    exact Subtype.ext (Prod.ext (congrArg Aff.slope he) (congrArg Aff.shift he))
  have hc : F'.card=F.card := by simp [F',card_image_of_injective _ hi]
  have half := h hn A B F' hA hB (hc ▸ hF) (hc ▸ hsize) ?_
  · let unpack := fun (f : Aff) => (f.slope,f.shift)
    have hu : Function.Injective unpack := fun _ _ he => Aff.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
    have hs : ∀ f∈F', unpack f∈F := by
      intro f hf
      obtain ⟨j,_,rfl⟩ := mem_image.mp hf
      exact j.property
    rcases half with ⟨r,hr⟩|⟨x,y,h'⟩
    · refine Or.inl ⟨r,hr.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn unpack ?_ hu.injOn))⟩
      intro f hf
      exact mem_filter.mpr ⟨hs f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
    · refine Or.inr ⟨x,y,h'.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn unpack ?_ hu.injOn))⟩
      intro f hf
      exact mem_filter.mpr ⟨hs f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
  · intro f hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact (hhit _ j.property).2

/-- The rich homothety dichotomy requested by the scene lemma. -/
theorem richHom_of_scalar (law : ∀ K : ℕ, 0<K → ScalarInput K)
    (W : Type*) [AddCommGroup W] [Module ℝ W] : Scene4.RichHom W := by
  classical
  intro K hK
  obtain ⟨C,N,h1⟩ := scalar_law (law (K*K) (Nat.mul_pos hK hK))
  refine ⟨C+1, N, Nat.zero_lt_succ _,?_⟩
  intro n hn F A B hF hA hB hsize hhit
  obtain ⟨a,ha⟩|⟨t,q,ht⟩ := homothety_transfer hK h1 hn A B F hA hB hF hsize hhit
  · exact Or.inl ⟨a,ha.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  · exact Or.inr ⟨t,q,ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

/-- Elekes' real affine theorem supplies the scalar input. -/
theorem richHom (W : Type*) [AddCommGroup W] [Module ℝ W] : Scene4.RichHom W :=
  richHom_of_scalar Aff.rich_pencil_unconditional W

end Scene23
