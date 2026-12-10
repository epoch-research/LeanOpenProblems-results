import Submission.KernelLift
import Submission.KernelDensity

/-! Count a layer of matched middles using its simple virtual graph. -/
namespace EG184.Kernel
open Finset

theorem count_layer (Y P : Block) (o g : ℕ → ℕ) (E D : ES) (L : ℕ) (hL : 2 ≤ L)
    (hd : ∀ t ∈ Y, t ∉ P)
    (hEnds : ∀ t ∈ Y, o t ∈ P ∧ g t ∈ P ∧ g t ≠ o t)
    (huniq : Set.InjOn (fun t => s(o t,g t)) Y)
    (hreal : ∀ t ∈ Y, s(t,o t) ∈ E ∧ s(t,g t) ∈ E ∧ s(t,o t) ∈ D)
    (hc : ∀ C ⊆ E, Circ C → (C ∩ D).card ≤ L) : Y.card ≤ L*P.card := by
  classical
  let edge (t : ℕ) := s(o t,g t)
  let Q := Y.image edge
  let m := Function.invFunOn edge (Y : Set ℕ)
  let ticket (e : Sym2 ℕ) := s(m e,o (m e))
  have hm {t} (ht : t ∈ Y) : m (edge t) = t := huniq.leftInvOn_invFunOn ht
  have hQ {e} (he : e ∈ Q) : m e ∈ Y ∧ edge (m e) = e := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he; rw [hm ht]; exact ⟨ht,rfl⟩
  have hmi : Set.InjOn m Q := fun e he f hf eq => (hQ he).2.symm.trans ((congrArg edge eq).trans (hQ hf).2)
  have hti : Set.InjOn ticket Q := by
    intro e he f hf eq
    rcases Sym2.eq_iff.mp eq with ⟨h,_⟩ | ⟨h,_⟩
    · exact hmi he hf h
    · exact (hd _ (hQ he).1 (h ▸ (hEnds _ (hQ hf).1).1)).elim
  have hV : verts Q ⊆ P := by
    intro v hv; obtain ⟨e,he,hv⟩ := mem_verts.mp hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he; rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact (hEnds _ ht).1
    · exact (hEnds _ ht).2.1
  have hs : Simple Q := by
    intro e he; obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact fun h => (hEnds _ ht).2.2 (Sym2.mk_isDiag_iff.mp h).symm
  have hshort : Short Q L := by
    apply short_of_subdivision hmi (fun e he => hd _ (hQ he).1) hV hti _ hc
    intro a b hab
    have ht := (hQ hab).1
    have he := (hQ hab).2
    let t := m s(a,b)
    change s(o t,g t) = s(a,b) at he
    change s(a,t) ∈ E ∧ s(t,b) ∈ E ∧ s(t,o t) ∈ D ∧ (s(t,o t) = s(a,t) ∨ s(t,o t) = s(t,b))
    obtain ⟨hr,hg,hD⟩ := hreal t ht
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact ⟨ha ▸ (swap_mem.mp hr), hb ▸ hg, hD, Or.inl (by rw [← ha, Sym2.eq_swap])⟩
    · exact ⟨ha ▸ (swap_mem.mp hg), hb ▸ hr, hD, Or.inr (by rw [hb])⟩
  have hcard : Q.card = Y.card := card_image_of_injOn huniq
  rw [← hcard]; exact density Q P L hs hV hL hshort

end EG184.Kernel
