import Submission.Light.PLRayPartition
import Submission.Light.PLRunSelect

/-! # Exhaustive structural alternatives for every proper extra-pin set -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T}

structure Guard (I : Block T) (P : Pin T) : Prop where
  base : ∀ x∈I.base.vertices, x∈P.val ↔ x.Root
  ends : ∀ r∈I.rays, I.endp r∈P.val
  near : ∀ r∈I.rays, ∀ s, 0< s → s< T.k → I.rp r s∈P.val → s=T.k-1 ∧ 4≤ T.k

private lemma no_direct (l : Link) (k s g : ℕ) : l.atPos k s≠.direct g := by cases l <;> simp [Link.atPos] <;> split_ifs <;> simp

lemma classify_pin (hk : 2≤ T.k) (no : ¬Nonempty (Run P)) : ∃ I : Block T, Guard I P := by
  have hk' : 0< T.k := by omega
  have some : ∃ u∈T.hubs,Pos.hub u∉P.val := by
    by_contra! allPin; obtain ⟨x,hx,hnot⟩ := Finset.exists_of_ssubset (pin_strict P)
    have nr := fun hr => hnot (roots_in P (root_memroots hx hr)); cases x with
    | hub i => exact hnot (allPin i ((has_hub T _).mp hx))
    | direct i | tip i j => exact nr trivial
    | mid l s =>
      obtain ⟨hl,h₁,h₂⟩ := (has_mid ..).mp hx
      apply no; refine boxed_run hl (s := s) ?_ ?_ h₂.le ?_
      · rw [at_zero,first_hub]; exact allPin _ (first_index hl)
      · rw [at_last _ hk']; rcases tip_or_hub hl with ⟨i,hi,e⟩|hr; exacts [e ▸ allPin _ hi,roots_in P hr]
      · simpa [Link.atPos,show s≠0 by omega,h₂.ne] using hnot
  obtain ⟨I,free,hl,hr⟩ := run_of_free P some
  have sub : I.C.hubs⊆T.hubs := Ico_subset_Ico I.lo I.hi
  have zero {i} (hi : i∈I.C.hubs) {l : Link} (hl : l∈T.links) (beg : l.start=.hub i) {s} (hs : 0< s) (ht : s< T.k) (pin : l.atPos T.k s∈P.val) :=
    internal_exception no (sub hi) (free _ hi) (l.atPos T.k) (by rwa [at_zero]) (fun _ _ => no_direct _ _ _ _) (fun _ => page_at_pos hl) (fun _ => linkTouch hl) (fun _ h _ h' => at_inj _ h h') hs ht pin
  refine ⟨I,?_,?_,?_⟩
  · intro x hx; refine ⟨?_,fun h => roots_in P (root_memroots (I.baseSub hx) h)⟩; intro hp
    cases x with
    | hub i => exact (free _ ((has_hub I.base _).mp hx) hp).elim
    | direct i | tip i j => trivial
    | mid l s =>
      obtain ⟨hlink,hs,ht⟩ := (has_mid ..).mp hx; change s< T.k at ht
      cases l with
      | arm i j => simp [Block.base] at hlink
      | spine i =>
        have hb := (has_spine ..).mp hlink; change I.a≤ i ∧ i< I.b-1 at hb
        have hl : Link.spine i∈T.links := (has_spine ..).mpr ⟨I.lo.trans hb.1,by have := I.hi; omega⟩
        have hg : i∈I.C.hubs := mem_Ico.mpr ⟨hb.1,by change i< I.b; omega⟩
        have hg' : i+1∈I.C.hubs := mem_Ico.mpr ⟨by change I.a≤ i+1; omega,by change i+1< I.b; omega⟩
        let l := Link.spine i
        have hp' : l.atPos T.k s∈P.val := by simpa [l,Link.atPos,Nat.ne_of_gt hs,ht.ne] using hp
        have eq := zero hg hl rfl hs ht hp'
        have hrev := internal_exception no (sub hg') (free _ hg') (fun j => l.atPos T.k (T.k-j)) (by simp [l,at_last _ hk'])
          (fun _ _ => no_direct _ _ _ _) (fun _ _ => page_at_pos hl (Nat.sub_le ..)) (by
            intro j hj; simpa only [l,Touch,show T.k-(j+1)+1=T.k-j by omega] using (linkTouch hl (show T.k-(j+1)< T.k by omega)).symm)
          (by intro u hu v hv e; have := at_inj l (Nat.sub_le ..) (Nat.sub_le ..) e; omega)
          (s := T.k-s) (by omega) (by omega) (by simpa only [Nat.sub_sub_self ht.le] using hp')
        omega
  · intro r h; cases r with
    | left => exact hl (I.rLeft.mp h)
    | right => exact hr (I.rRight.mp h)
    | arm i j => exact roots_in P (mem_union_right _ (mem_biUnion.mpr ⟨i,sub ((I.rArm ..).mp h).1,mem_image_of_mem _ (mem_range.mpr ((I.rArm ..).mp h).2)⟩))
  · intro r h s hs ht pin
    obtain ⟨i,hi,e⟩ : ∃ i∈I.C.hubs, I.head r=.hub i := by
      have H := I.baseHead h; cases r <;> exact ⟨_,(has_hub I.base _).mp H,rfl⟩
    have hh := internal_exception no (sub hi) (free _ hi) (I.rp r) ((I.startRay hk' h).trans e) (fun _ _ => no_direct _ _ _ _)
      (fun _ => I.rpV h) (fun _ => I.rayTouch h) (fun _ h _ h' => I.rpInj h h') hs ht pin
    exact ⟨hh.1,hh.2.1⟩

end
end PP.PL
