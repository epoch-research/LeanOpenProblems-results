import Submission.Proof.PacketBlockMatching

/-! # Turn a collection of synchronized matchings into a simple packet graph -/
namespace PacketBlock.Seven
noncomputable section
open Audit104.VelocityReflect Audit104 Finset
open scoped Classical
variable {I : Type*} [Fintype I]

theorem synchronized (M : Table) {N : ℕ} (cap : PacketCap M N) (t : I → Fin 7 → ℂ)
    (hm : ∀ i j, t i j ∈ M.sites) (global : Function.Injective (fun p : I × Fin 7 => t p.1 p.2))
    (hp : ∀ i j, M.pivot (t i j)=M.pivot (t i 0))
    (matchL : ∀ i, Function.Injective (M.left ∘ t i)) (matchR : ∀ i, Function.Injective (M.right ∘ t i))
    (oneL : ∀ i j, M.left (t i 0)=M.left (t j 0) → M.left ∘ t i=M.left ∘ t j)
    (oneR : ∀ i j, M.right (t i 0)=M.right (t j 0) → M.right ∘ t i=M.right ∘ t j) :
    Fintype.card I ≤ 2*N := by
  let tuple (i : I) : Edge := (M.left ∘ t i,M.right ∘ t i)
  let E := univ.image tuple
  choose rep hrep' hrep using fun e : E => mem_image.mp e.property
  have vertices (f : Edge → Tuple) (g : ℂ → ℂ) (hfg : ∀ i, f (tuple i)=g ∘ t i) (hpin : ∀ i, g (t i 0) ∈ M.pins)
      (one : ∀ i j, g (t i 0)=g (t j 0) → g ∘ t i=g ∘ t j) : (E.image f).card ≤ M.pins.card := by
    apply card_le_card_of_injOn (fun x => x 0)
    · intro a ha; obtain ⟨e,he,rfl⟩ := mem_image.mp ha; obtain ⟨i,_,rfl⟩ := mem_image.mp he
      rw [hfg]; exact hpin i
    · intro a ha b hb h; obtain ⟨e,he,rfl⟩ := mem_image.mp ha; obtain ⟨e',he',rfl⟩ := mem_image.mp hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp he; obtain ⟨j,_,rfl⟩ := mem_image.mp he'; simp only [hfg] at h ⊢; exact one _ _ h
  have hE : E.card ≤ N := cap E (vertices _ _ (fun _ => rfl) (fun i => (M.labels _ (hm i 0)).2.1) oneL)
    (vertices _ _ (fun _ => rfl) (fun i => (M.labels _ (hm i 0)).2.2) oneR) (fun e => t (rep e))
    (fun a b hh => by
      have eq := global (a₁ := (rep a.1,a.2)) (a₂ := (rep b.1,b.2)) hh
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext ((hrep _).symm.trans ((congrArg tuple h₁).trans (hrep _)))) h₂)
    (fun e => by rw [← hrep e]; exact ⟨matchL _,matchR _⟩) (fun e j => by rw [← hrep e]; exact ⟨hm ..,rfl,rfl,hp ..⟩)
  have hle : (univ : Finset I).card ≤ 2*E.card := by
    apply card_le_mul_card_image; intro e _
    by_cases proper : e.1 0 = e.2 0
    · have he : (univ.filter fun i => tuple i=e) = ∅ := eq_empty_iff_forall_notMem.mpr (fun i h => by
        have hh := (mem_filter.mp h).2; rw [← hh] at proper; exact (M.distinct _ (hm i 0)).2.2 proper)
      simp [he]
    · refine (card_le_card_of_injOn (fun i => t i 0) (t := PairRoots.choices (e.1 0) (e.2 0)) ?_ ?_).trans (PairRoots.card_choices_le ..)
      · intro i hi; obtain ⟨_,h⟩ := mem_filter.mp hi; rw [← h] at proper ⊢
        exact PairRoots.mem_choices_of_unit proper (M.bars _ (hm i 0)).2.1.1 (M.bars _ (hm i 0)).2.2.1
      · intro i _ j _ h; exact congrArg Prod.fst (global (a₁ := (i,0)) (a₂ := (j,0)) h)
  exact (by simpa only [card_univ] using hle : Fintype.card I ≤ 2*E.card).trans (Nat.mul_le_mul_left _ hE)

end
end PacketBlock.Seven
