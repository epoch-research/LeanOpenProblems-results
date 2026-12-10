import Submission.Interfaces
import Submission.KernelLayers
import Submission.KernelOwners
import Submission.KernelCount

/-! Joint-cover kernel with ordered prices. Colours are the *suffix unions* of
input edge sets; thus overlapping inputs do not require a disjointification.
The two-spoke subdivision is read in the graph after the coloured deletions,
not in the graph remaining after the endpoint closures. -/
namespace EG184
open Finset Kernel

private lemma has_neighbor {F : ES} {t : ℕ} (ht : t ∈ verts F) : (nb F t).Nonempty := by
  obtain ⟨e,he,ht⟩ := mem_verts.mp ht
  revert he ht; induction e using Sym2.ind with | _ x y =>
    intro he ht; rcases Sym2.mem_iff.mp ht with rfl | rfl
    · exact ⟨y,mem_nb.mpr he⟩
    · exact ⟨x,mem_nb.mpr (swap_mem.mp he)⟩

/-- The endpoint path contract suffices for the joint kernel, with absolute
factor six in the remaining support. -/
theorem jointKernel_of_endPaths (endp : EndPaths ℕ) : JointKernel := by
  classical
  refine ⟨6,?_⟩
  intro A l a q H S p hp hmin hsep hdata
  by_cases hl : l = 0
  · subst l; refine ⟨∅,⟨empty_subset _,?_⟩,by simp [verts]⟩
    simpa using (Pay.zero (V := ℕ)).mono (Nat.zero_le (6*(a+1)*A.card))
  let B := a*A.card
  let E := univ.biUnion H
  let P := univ.biUnion S
  have hsimple : Simple E := by
    intro e he; obtain ⟨i,_,he⟩ := mem_biUnion.mp he; exact (hdata i).1 e he
  have hA : verts E ⊆ A := by
    intro x hx; obtain ⟨e,he,hx⟩ := mem_verts.mp hx; obtain ⟨i,_,he⟩ := mem_biUnion.mp he
    exact (hdata i).2.1 (mem_verts.mpr ⟨e,he,hx⟩)
  have hH (i) : (H i).card ≤ B*q i := (hdata i).2.2.2.2.1
  have hS (i) : (S i).card*(q i)^3 ≤ B := (hdata i).2.2.2.2.2
  have hSP (i) : S i ⊆ P := subset_biUnion_of_mem S (mem_univ i)
  have hsupplier {t v : ℕ} (he : s(t,v) ∈ E) (ht : t ∉ P) : ∃ k, s(t,v) ∈ H k ∧ v ∈ S k := by
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
    obtain ⟨w,hw,hwe⟩ := (hdata k).2.2.1 _ hk
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact (ht (hSP _ hw)).elim
    · exact ⟨k,hk,hw⟩
  have hpos (i) : 0 < q i := by have := hmin i; omega
  obtain ⟨F,w,hstrip,hw,hbar⟩ := clean_all univ E (suf H) q (2*B)
    (fun j _ => suf_le j hsep hH) (fun j _ => hpos j)
  have hbill : ∑ i, w i ≤ 4*B := by
    simpa [← Nat.mul_assoc] using sum_inverse univ q w (2*B) 1 hsep hw (fun i _ => hpos i)

  -- Earliest cover for each core vertex; latest such index among the neighbours
  -- of a tail. Break ties by vertex number so every virtual edge is oriented uniquely.
  have first (v) (hv : v ∈ P) : ∃ i, v ∈ S i ∧ ∀ k, v ∈ S k → i ≤ k := by
    let I := univ.filter (fun i => v ∈ S i)
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    have hn : I.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact ⟨I.min' hn,(mem_filter.mp (I.min'_mem hn)).2, fun k hk => I.min'_le k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
  let lev (v : ℕ) := if h : v ∈ P then (first v h).choose else (⟨0,Nat.pos_of_ne_zero hl⟩ : Fin l)
  have hlev {v} (hv : v ∈ P) : v ∈ S (lev v) ∧ ∀ k, v ∈ S k → lev v ≤ k := by
    simpa [lev,hv] using (first v hv).choose_spec
  let key (v : ℕ) := toLex (lev v,v)
  let T := verts F \ P
  have hTA : T ⊆ A := sdiff_subset.trans ((verts_mono hstrip.1).trans hA)
  have hTP : Disjoint T P := Finset.sdiff_disjoint
  have hinc (t v) (he : s(t,v) ∈ F) (ht : t ∉ P) : t ∈ T ∧ v ∈ P := by
    obtain ⟨k,_,hv⟩ := hsupplier (hstrip.1 he) ht
    exact ⟨mem_sdiff.mpr ⟨left_v he,ht⟩,hSP _ hv⟩
  have best (t) (ht : t ∈ T) : ∃ r ∈ nb F t, ∀ v ∈ nb F t, key v ≤ key r :=
    (nb F t).exists_max_image key (has_neighbor (mem_sdiff.mp ht).1)
  let o (t : ℕ) := if h : t ∈ T then (best t h).choose else 0
  have hbest {t} (ht : t ∈ T) : o t ∈ nb F t ∧ ∀ v ∈ nb F t, key v ≤ key (o t) := by
    simpa [o,ht] using (best t ht).choose_spec
  have ho (t) (ht : t ∈ T) : o t ∈ P ∧ s(t,o t) ∈ F := by
    have he := mem_nb.mp (hbest ht).1; exact ⟨(hinc t _ he (mem_sdiff.mp ht).2).2,he⟩
  obtain ⟨Z,g,R,hZT,hg,hslot,hpay,hR⟩ := spend_roots endp F T P o (hsimple.mono hstrip.1) hTP ho hinc
  have hdir {t} (ht : t ∈ Z) : key (g t) < key (o t) := by
    apply lt_of_le_of_ne ((hbest (hZT ht)).2 _ (mem_nb.mpr (hg t ht).2))
    intro eq; exact (mem_erase.mp (hg _ ht).1).1 (congrArg Prod.snd (toLex_inj.mp eq))
  have hinj : Set.InjOn (fun t => s(o t,g t)) Z := by
    intro t ht u hu he; rcases Sym2.eq_iff.mp he with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact hslot _ ht _ hu h h'
    · have hh := hdir ht; rw [h,h'] at hh; exact (lt_asymm hh (hdir hu)).elim

  let Y (i : Fin l) := Z.filter (fun t => lev (o t) = i)
  have hcnt (i) : (Y i).card ≤ (q i)^2 * (pre S i).card := by
    have hpre {v} (hv : v ∈ P) (hi : lev v ≤ i) : v ∈ pre S i :=
      mem_biUnion.mpr ⟨lev v,mem_filter.mpr ⟨mem_univ _,hi⟩,(hlev hv).1⟩
    have hq : 2 ≤ (q i)^2 := by have := hmin i; nlinarith
    apply count_layer (Y i) (pre S i) o g F (suf H i) _ hq
    · intro t ht h; obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp (hZT (mem_filter.mp ht).1)).2 (hSP _ hk)
    · intro t ht; obtain ⟨htZ,heq⟩ := mem_filter.mp ht
      have hle : lev (g t) ≤ lev (o t) := by
        rcases Prod.Lex.toLex_lt_toLex.mp (hdir htZ) with h | ⟨h,_⟩; exacts [h.le,h.le]
      obtain ⟨hne,hgp⟩ := mem_erase.mp (hg _ htZ).1
      exact ⟨hpre (ho _ (hZT htZ)).1 heq.le,hpre hgp (hle.trans heq.le),hne⟩
    · exact hinj.mono (filter_subset ..)
    · intro t ht; obtain ⟨htZ,heq⟩ := mem_filter.mp ht
      have htT := hZT htZ; obtain ⟨hor,he⟩ := ho _ htT
      obtain ⟨k,hk,hks⟩ := hsupplier (hstrip.1 he) (mem_sdiff.mp htT).2
      exact ⟨he,(hg _ htZ).2,mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,heq ▸ (hlev hor).2 k hks⟩,hk⟩⟩
    · exact hbar i (mem_univ _)
  have hprice (i) : (Y i).card*q i ≤ 2*B := calc
    _ ≤ ((q i)^2 * (pre S i).card)*q i := Nat.mul_le_mul_right _ (hcnt i)
    _ = (pre S i).card*(q i)^3 := by ring
    _ ≤ _ := pre_le i hsep hS
  have hZsum : Z.card = ∑ i, (Y i).card := card_eq_sum_card_fiberwise (fun t _ => mem_univ (lev (o t)))
  have hZ : Z.card*p ≤ 2*(2*B) := hZsum ▸ sum_inverse univ q _ (2*B) p hsep (fun i _ => hprice i) (fun i _ => hmin i)
  have hP : P.card*p ≤ 2*B := all_covers_le hp hmin hsep hS
  have htotal := hstrip.trans hpay
  refine ⟨R,⟨htotal.1,htotal.2.mono ?_⟩,?_⟩
  · have ht := card_le_card hTA; dsimp [B] at hbill; nlinarith
  · have hh := Nat.mul_le_mul_right p ((card_le_card hR).trans (card_union_le ..))
    rw [add_mul] at hh; dsimp [B] at hP hZ; nlinarith

end EG184
