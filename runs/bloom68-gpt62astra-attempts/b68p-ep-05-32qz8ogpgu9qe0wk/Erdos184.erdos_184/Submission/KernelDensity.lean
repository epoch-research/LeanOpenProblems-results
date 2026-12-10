import Submission.KernelPath

/-! The elementary circumference estimate in the list model: grow a path until
its head cannot escape, close it to any far neighbour, then peel the head. -/
namespace EG184.Kernel
open Finset

private theorem grow (Q : ES) (A : Block) (hA : verts Q ⊆ A) (x : ℕ) (xs : List ℕ)
    (hn : (x::xs).Nodup) (hv : (x::xs).toFinset ⊆ A) (hQ : walkE x xs ⊆ Q) :
    ∃ a l, a ∈ A ∧ (a::l).Nodup ∧ walkE a l ⊆ Q ∧ nb Q a ⊆ (a::l).toFinset := by
  by_cases hall : nb Q x ⊆ (x::xs).toFinset
  · exact ⟨x,xs,hv (by simp),hn,hQ,hall⟩
  · obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hall
    have he := mem_nb.mp hy
    have hyA := hA (right_v he)
    have hn' := List.nodup_cons.mpr ⟨(by simpa using hy' : y ∉ x::xs),hn⟩
    have hv' : (y::x::xs).toFinset ⊆ A := by simpa only [List.toFinset_cons] using insert_subset hyA hv
    have hQ' : walkE y (x::xs) ⊆ Q := by rw [walk_cons]; exact insert_subset (swap_mem.mp he) hQ
    have hsize := card_le_card hv'
    rw [List.toFinset_card_of_nodup hn'] at hsize
    exact grow Q A hA y (x::xs) hn' hv' hQ'
termination_by A.card - xs.length
decreasing_by
  have h := card_le_card hv'; rw [List.toFinset_card_of_nodup hn'] at h
  simp only [List.length_cons] at h ⊢; omega

/-- A circumference barrier, expressed in terms of the number of distinct core
vertices. This form passes directly to a one-subdivision. -/
def Short (Q : ES) (L : ℕ) : Prop := ∀ (a : ℕ) (l : List ℕ), (a::l).Nodup →
  2 ≤ l.length → walkE a (l ++ [a]) ⊆ Q → l.length + 1 ≤ L

private lemma low_head {Q : ES} {L a : ℕ} {l : List ℕ} (hs : Simple Q) (hL : 2 ≤ L)
    (hc : Short Q L) (hn : (a::l).Nodup) (he : walkE a l ⊆ Q) (hmax : nb Q a ⊆ (a::l).toFinset) :
    (nb Q a).card ≤ L := by
  have sub : nb Q a ⊆ (l.take L).toFinset := by
    intro y hy
    have hne : y ≠ a := by rintro rfl; exact hs _ (mem_nb.mp hy) (Sym2.mk_isDiag_iff.mpr rfl)
    have hyl : y ∈ l := (List.mem_cons.mp (List.mem_toFinset.mp (hmax hy))).resolve_left hne
    obtain ⟨p,t,rfl,_⟩ := List.eq_append_cons_of_mem hyl
    by_contra hmiss
    have hfar : L ≤ p.length := by
      by_contra! hh
      rw [List.mem_toFinset, List.take_append] at hmiss
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L-p.length ≠ 0)
      simp [hk] at hmiss
    have hprefix : (a::(p ++ [y])).Nodup := by
      apply List.Nodup.sublist _ hn
      exact (((List.nil_sublist t).cons_cons y).append_left p).cons_cons a
    have hw := (Finset.subset_union_left (s₂ := walkE y t)).trans ((walk_cut a p y t) ▸ he)
    have hclose : walkE a ((p ++ [y]) ++ [a]) ⊆ Q := by
      rw [walk_snoc, finish_snoc]; exact insert_subset (swap_mem.mp (mem_nb.mp hy)) hw
    have := hc a (p ++ [y]) hprefix (by simp; omega) hclose
    simp at this; omega
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (List.length_take_le ..))

theorem density (Q : ES) (A : Block) (L : ℕ) (hs : Simple Q) (hA : verts Q ⊆ A)
    (hL : 2 ≤ L) (hshort : Short Q L) : Q.card ≤ L * A.card := by
  by_cases hn : A.Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨a,l,ha,hl,he,hm⟩ := grow Q A hA v [] (by simp) (by simpa using hv) (by simp)
    have hlow := low_head hs hL hshort hl he hm
    let F := Q.filter (fun e => a ∉ e)
    have hF : F ⊆ Q := filter_subset ..
    have hV : verts F ⊆ A.erase a := by
      intro b hb; obtain ⟨e,hem,hbe⟩ := mem_verts.mp hb
      exact mem_erase.mpr ⟨fun eq => (mem_filter.mp hem).2 (eq ▸ hbe),hA (verts_mono hF hb)⟩
    have hrest := density F (A.erase a) L (hs.mono hF) hV hL
      (fun b t hn hl he => hshort b t hn hl (he.trans hF))
    have hcov : Q \ F ⊆ (nb Q a).image (fun b => s(a,b)) := by
      intro e; induction e using Sym2.ind with | _ u v =>
        intro hem; obtain ⟨hQ,hf⟩ := mem_sdiff.mp hem
        have haa : a ∈ s(u,v) := by by_contra h; exact hf (mem_filter.mpr ⟨hQ,h⟩)
        rcases Sym2.mem_iff.mp haa with rfl | rfl
        · exact mem_image.mpr ⟨v,mem_nb.mpr hQ,rfl⟩
        · exact mem_image.mpr ⟨u,mem_nb.mpr (swap_mem.mp hQ),Sym2.eq_swap⟩
    have hinc := (card_le_card hcov).trans (card_image_le.trans hlow)
    have hpart := card_sdiff_of_subset hF
    have hsizes := card_le_card hF
    have hc := card_erase_add_one ha
    calc
      Q.card = F.card + (Q \ F).card := by omega
      _ ≤ L*(A.erase a).card + L := Nat.add_le_add hrest hinc
      _ = _ := by rw [← hc]; ring
  · have hQ : Q = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro e; induction e using Sym2.ind with | _ u v => exact fun he => hn ⟨u,hA (left_v he)⟩)
    simp [hQ]
termination_by A.card
decreasing_by exact card_erase_lt_of_mem ha

end EG184.Kernel
