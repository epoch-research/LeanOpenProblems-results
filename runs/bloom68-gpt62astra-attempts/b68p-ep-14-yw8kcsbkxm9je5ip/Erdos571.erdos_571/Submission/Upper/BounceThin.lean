import Submission.Upper.BounceCore
import Submission.Upper.BounceLight

/-! # Iterated deletion of two kinds of sparse fiber

The price of a fiber is charged only once. In particular, the estimate
is not the sum of two one-shot filters with incompatible promises.
-/

namespace Erdos571.Local.Bounce
open Finset Batch

variable {I X Y : Type*}

open Classical in
noncomputable def fee (key : I → X) (u : ℕ) (A : Finset I) := (A.image key).card * u

lemma fee_eq (key : I → X) (u : ℕ) (A : Finset I) [d : DecidableEq X] :
    fee key u A = (A.image key).card * u := by
  unfold fee
  rw [Subsingleton.elim (fun a b : X ↦ Classical.propDecidable (a = b)) d]

lemma fee_mono (key : I → X) (u : ℕ) {B A : Finset I} (sub : B ⊆ A) : fee key u B ≤ fee key u A := by
  classical exact Nat.mul_le_mul_right u (card_le_card (image_mono key sub))

/-- A used key with a small fiber can be completely removed. The eliminated
key releases enough of the fee to pay for all its rows. -/
private lemma peel {A : Finset I} (key : I → X) {u : ℕ} {p : I} (hp : p ∈ A)
    (small : (binAt A key (key p)).card < u) :
    ∃ B ⊆ A, B.card < A.card ∧ A.card + fee key u B ≤ B.card + fee key u A := by
  classical
  let B := A.filter fun q ↦ ¬ key q = key p
  have sub : B ⊆ A := filter_subset ..
  have miss : p ∉ B := by simp [B]
  have cost := card_filter_add_card_filter_not (s := A) (p := fun q ↦ key q = key p)
  change (binAt A key (key p)).card + B.card = A.card at cost
  have erased : B.image key ⊆ (A.image key).erase (key p) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp hq).2,mem_image_of_mem _ (sub hq)⟩
  have hc₁ := card_le_card erased
  have hc₂ := card_erase_add_one (mem_image_of_mem key hp)
  have hd := Nat.mul_le_mul_right u (show (B.image key).card + 1 ≤ (A.image key).card by omega)
  simp only [Nat.add_mul,one_mul] at hd
  refine ⟨B,sub,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun he ↦ miss (he ▸ hp)⟩),?_⟩
  dsimp only [fee]; omega

/-- Keep peeling either kind of fiber until both lower bounds hold on all
used keys. This stronger accounting statement retains the unused fees. -/
theorem thin_two (A : Finset I) (f : I → X) (g : I → Y) (u v : ℕ) :
    ∃ P ⊆ A, A.card + fee f u P + fee g v P ≤ P.card + fee f u A + fee g v A ∧
      (∀ p ∈ P, u ≤ (binAt P f (f p)).card) ∧ (∀ p ∈ P, v ≤ (binAt P g (g p)).card) := by
  classical
  generalize he : A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hf : ∀ p ∈ A, u ≤ (binAt A f (f p)).card
    · by_cases hg : ∀ p ∈ A, v ≤ (binAt A g (g p)).card
      · exact ⟨A,Subset.rfl,by rw [he],hf,hg⟩
      · push Not at hg
        obtain ⟨p,hp,small⟩ := hg
        obtain ⟨B,sub,dec,pay⟩ := peel g hp small
        obtain ⟨P,inc,loss,h₁,h₂⟩ := ih B.card (by omega) B rfl
        have mon := fee_mono f u sub
        exact ⟨P,inc.trans sub,by omega,h₁,h₂⟩
    · push Not at hf
      obtain ⟨p,hp,small⟩ := hf
      obtain ⟨B,sub,dec,pay⟩ := peel f hp small
      obtain ⟨P,inc,loss,h₁,h₂⟩ := ih B.card (by omega) B rfl
      have mon := fee_mono g v sub
      exact ⟨P,inc.trans sub,by omega,h₁,h₂⟩

/-- Enough rows at a pair to extract `S` disjoint retained witnesses. -/
def pairMin (j L S : ℕ) := (j*S)*(j*(L*L))+1

/-- Specialization of the two-fiber deletion to proper-light segments. -/
theorem thin_core {V : Type} {G : SimpleGraph V} {m S L u : ℕ} {cut : ℕ → ℕ}
    (A : Finset (Segment G (m+1))) (light : ∀ p ∈ A, LightTo cut m p)
    (bound : Counts cut m L) (su : S ≤ u) :
    ∃ P ⊆ A, Core P S ∧ A.card ≤ P.card + fee initial u A + fee ends (pairMin (m+1) L S) A := by
  classical
  obtain ⟨P,sub,loss,pre,pair⟩ := thin_two A initial ends u (pairMin (m+1) L S)
  refine ⟨P,sub,⟨fun p hp ↦ su.trans (pre p hp),?_⟩,by omega⟩
  intro p hp
  let F := binAt P ends (ends p)
  have memF {q} : q ∈ F ↔ q ∈ P ∧ ends q = ends p := by simp only [F,binAt,mem_filter]
  have bd : Counts cut (m+1-1) L := by rw [Nat.add_sub_cancel]; exact @bound
  obtain ⟨f,hm,sep⟩ := pack_proper bd F
    (x := p.get 0) (y := p.get (m+1)) (fun _ hq ↦ (memF.mp hq).2)
    (fun q hq ↦ (light q (sub (memF.mp hq).1)).mono (by omega)) (pair p hp)
  exact ⟨f,fun t ↦ memF.mp (hm t),sep⟩

end Erdos571.Local.Bounce
