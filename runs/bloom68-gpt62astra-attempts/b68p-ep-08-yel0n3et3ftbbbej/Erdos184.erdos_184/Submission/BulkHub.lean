import Submission.BulkBasic
import Submission.BulkHit

/-! Thick layers grow from every root of a block with expanding edge cuts. A single small
hitting set then supports routing even after edges and vertices have been forbidden. -/
namespace EG.Bulk
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {W : Finset V} {E : ES V}

private lemma degree_of_expands {h : ℕ} (ex : Expands W E h) (hw : 2 ≤ W.card) {x : V}
    (hx : x ∈ W) : h ≤ (nb W E x).card := by
  have hcomp : W \ W.erase x = {x} := by
    ext v
    simp only [mem_sdiff, mem_erase, not_and, mem_singleton]
    grind
  have hh := ex (W.erase x) (erase_subset x W)
  have hp : 1 ≤ (W.erase x).card := by rw [card_erase_of_mem hx]; omega
  simp only [cuts, hcomp, card_singleton, min_eq_right hp, mul_one, sum_singleton] at hh
  exact hh.trans (card_le_card fun y hy => mem_nb.mpr
    ⟨(mem_erase.mp (mem_nb.mp hy).1).2,(mem_nb.mp hy).2⟩)

private def gain (W : Finset V) (E : ES V) (t : ℕ) (A : Finset V) :=
  (W \ A).filter (fun v => t ≤ (nb A E v).card)

private lemma growth {h s t : ℕ} (ex : Expands W E h) (hw : 2 ≤ W.card)
    (hst : s+t ≤ h) (hm : 2*t*W.card ≤ h*s) {A : Finset V} (hA : A ⊆ W) (ha : h ≤ A.card) :
    A ∪ gain W E t A = W ∨ t ≤ (gain W E t A).card := by
  classical
  by_cases hsmall : (W \ A).card < s
  · left
    have hfull : gain W E t A = W \ A := by
      refine Subset.antisymm (filter_subset ..) ?_
      intro v hv
      apply mem_filter.mpr ⟨hv, ?_⟩
      have hs : nb W E v ⊆ nb A E v ∪ (W \ A) := by
        intro y hy
        by_cases hyA : y ∈ A
        · exact mem_union_left _ (mem_nb.mpr ⟨hyA,(mem_nb.mp hy).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_nb.mp hy).1,hyA⟩)
      have := (degree_of_expands ex hw (mem_sdiff.mp hv).1).trans
        ((card_le_card hs).trans (card_union_le ..))
      omega
    rw [hfull, union_sdiff_of_subset hA]
  · right
    have hm' : s ≤ min A.card (W \ A).card := le_min (by omega) (by omega)
    have hlo := hm.trans ((Nat.mul_le_mul_left h hm').trans (ex A hA))
    let T := W \ A
    let good (v : V) := t ≤ (nb A E v).card
    have hu := sum_filter_add_sum_filter_not T good (fun v => (nb A E v).card)
    have hi : ∑ v ∈ T.filter good, (nb A E v).card ≤ (T.filter good).card * W.card := by
      exact (T.filter good).sum_le_card_nsmul _ _ fun v _ =>
        (card_filter_le ..).trans (card_le_card hA)
    have hj : ∑ v ∈ T.filter (fun v => ¬good v), (nb A E v).card ≤ W.card * t := by
      refine ((T.filter fun v => ¬good v).sum_le_card_nsmul _ t (fun v hv => ?_)).trans ?_
      · have := (mem_filter.mp hv).2
        dsimp [good] at this
        omega
      · exact Nat.mul_le_mul_right t ((card_filter_le ..).trans (card_le_card sdiff_subset))
    change 2*t*W.card ≤ ∑ v ∈ T, (nb A E v).card at hlo
    change t ≤ (T.filter good).card
    apply Nat.le_of_mul_le_mul_right (c := W.card) _ (by omega)
    nlinarith only [hu,hi,hj,hlo]

private def layer (W : Finset V) (E : ES V) (t : ℕ) (x : V) : ℕ → Finset V
  | 0 => nb W E x
  | j+1 => let A := layer W E t x j; A ∪ gain W E t A

private lemma layer_sub (t : ℕ) (x : V) (j : ℕ) : layer W E t x j ⊆ W := by
  induction j with
  | zero => exact filter_subset ..
  | succ j ih => exact union_subset ih ((filter_subset ..).trans sdiff_subset)

private lemma fill {h s t M : ℕ} (ex : Expands W E h) (hw : 2 ≤ W.card)
    (hst : s+t ≤ h) (hm : 2*t*W.card ≤ h*s) (hM : W.card ≤ M*t) (ht : 0 < t)
    {x : V} (hx : x ∈ W) : layer W E t x M = W := by
  let A := layer W E t x
  have hi : h ≤ (A 0).card := degree_of_expands ex hw hx
  have step (j : ℕ) : A j ⊆ A (j+1) := subset_union_left
  have hi' (j : ℕ) : h ≤ (A j).card := by induction j with
    | zero => exact hi
    | succ j ih => exact ih.trans (card_le_card (step j))
  have grow (j : ℕ) : A j = W ∨ h+j*t ≤ (A j).card := by
    induction j with
    | zero => exact Or.inr (by simpa using hi)
    | succ j ih =>
      rcases ih with he | he
      · exact Or.inl (Subset.antisymm (layer_sub ..) (he ▸ step j))
      rcases growth ex hw hst hm (layer_sub ..) (hi' j) with hh | hh
      · exact Or.inl hh
      · right
        have hd : Disjoint (A j) (gain W E t (A j)) :=
          disjoint_sdiff.mono_right (filter_subset ..)
        change h+(j+1)*t ≤ ((A j) ∪ gain W E t (A j)).card
        rw [card_union_of_disjoint hd, Nat.succ_mul]
        change t ≤ (gain W E t (A j)).card at hh
        omega
  rcases grow M with he | he
  · exact he
  · have := card_le_card (layer_sub (W := W) (E := E) t x M)
    change (A M).card ≤ W.card at this
    omega

/-- Deterministic routing hub in a single expanding block. The parameters are all natural
numbers: `M` layers, at most `n²(M+1)` hit constraints, and `K` hits per constraint. -/
theorem expanding_hub {h s t M a g b K : ℕ} (ex : Expands W E h) (hw : 2 ≤ W.card)
    (hst : s+t ≤ h) (hm : 2*t*W.card ≤ h*s) (hM : W.card ≤ M*t)
    (ha : 0 < a) (hg : 0 < g) (hga : W.card ≤ a*g) (hK : K+g ≤ t)
    (hb : (W.card*W.card)*(M+1) < 2^b) :
    ∃ U ⊆ W, U.card ≤ K*(b*a) ∧ Joins W E U (M+1) K := by
  classical
  let A := layer W E t
  let S : (V × V) × ℕ → Finset V := fun ((x,v),j) => match j with
    | 0 => nb W E v
    | j+1 => nb (A x j) E v
  let all := (W ×ˢ W) ×ˢ range (M+1)
  let F := all.filter (fun i => t ≤ (S i).card)
  have hF : F.card < 2^b := (card_filter_le ..).trans_lt (by simpa [all] using hb)
  have hsub (i) : S i ⊆ W := by
    rcases i with ⟨⟨x,v⟩,j⟩
    cases j with
    | zero => exact filter_subset ..
    | succ j => exact (filter_subset ..).trans (layer_sub ..)
  obtain ⟨U,hUW,hsize,hit⟩ := multi_hit_on W (card_pos.mp (by omega)) F S ha hg hga hF
    (fun i hi => hK.trans (mem_filter.mp hi).2) (fun i _ => hsub i)
  have hits (x v j) (hx : x ∈ W) (hv : v ∈ W) (hj : j ≤ M) (hs : t ≤ (S ((x,v),j)).card) :
      K ≤ ((S ((x,v),j)) ∩ U).card := hit ((x,v),j) (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hv⟩, mem_range.mpr (by omega)⟩, hs⟩)
  refine ⟨U,hUW,hsize,?_⟩
  intro P bad avoid B hB hbudget x hx y hy
  obtain ⟨hxW,hxno⟩ := mem_sdiff.mp hx
  obtain ⟨hyW,hyno⟩ := mem_sdiff.mp hy
  let R := touch U P
  let taboo := (bad ∪ avoid) ∪ nb W R y
  have hby := hB y hyW (fun h => hyno (mem_union_right _ h))
  have htab : taboo.card + B < K := by
    have h1 := card_union_le bad avoid
    have h2 := card_union_le (bad ∪ avoid) (nb W R y)
    change (nb W R y).card ≤ B at hby
    dsimp [taboo]; omega
  have pick {S0 : Finset V} (hs : K ≤ (S0 ∩ U).card) {v : V} (hv : v ∈ W) (hn : v ∉ bad) :
      ∃ w ∈ S0, w ∈ U ∧ w ∉ taboo ∧ w ∉ nb W R v := by
    have hl : (taboo ∪ nb W R v).card < (S0 ∩ U).card :=
      (card_union_le ..).trans_lt ((Nat.add_le_add_left (hB v hv hn) _).trans_lt (htab.trans_le hs))
    obtain ⟨w,hw1,hw2⟩ := exists_mem_notMem_of_card_lt_card hl
    exact ⟨w,(mem_inter.mp hw1).1,(mem_inter.mp hw1).2,
      fun h => hw2 (mem_union_left _ h), fun h => hw2 (mem_union_right _ h)⟩
  have fresh {v w : V} (hwU : w ∈ U) (hed : link E v w) (hno : w ∉ nb W R v) :
      link (E \ P) v w := by
    apply mem_sdiff.mpr ⟨hed, ?_⟩
    intro hp
    apply hno (mem_nb.mpr ⟨hUW hwU, mem_filter.mpr ⟨hp,not_disjoint_iff.mpr
      ⟨w,Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..),hwU⟩⟩⟩)
  have descend (j : ℕ) (hj : j ≤ M) {z : V} (hz : z ∈ A y j) (hzU : z ∈ U) (hzno : z ∉ taboo) :
      ∃ I : List V, I.head? = some z ∧ I.Nodup ∧ I.length ≤ j+1 ∧
        (∀ v ∈ I, v ∈ A y j ∧ v ∈ U ∧ v ∉ taboo) ∧ (I ++ [y]).IsChain (link (E \ P)) := by
    induction j generalizing z with
    | zero =>
      have he : link (E \ P) y z := fresh hzU (mem_nb.mp hz).2 (fun h => hzno (mem_union_right _ h))
      exact ⟨[z],rfl,by simp,by simp,by simpa using And.intro hz (And.intro hzU hzno),by
        simpa [link, Sym2.eq_swap] using he⟩
    | succ j ih =>
      by_cases hzo : z ∈ A y j
      · obtain ⟨I,hI,hn,hl,hvs,hc⟩ := ih (by omega) hzo hzU hzno
        exact ⟨I,hI,hn,by omega,fun v hv => ⟨mem_union_left _ (hvs v hv).1,(hvs v hv).2⟩,hc⟩
      have hgain := mem_filter.mp ((mem_union.mp hz).resolve_left hzo)
      have hits' : K ≤ (nb (A y j) E z ∩ U).card := hits y z (j+1) hyW (hUW hzU) hj hgain.2
      obtain ⟨w,hw,hwU,hwn,hfresh⟩ := pick hits' (hUW hzU) (fun h => hzno (mem_union_left _ (mem_union_left _ h)))
      obtain ⟨I,hI,hn,hl,hvs,hc⟩ := ih (by omega) (mem_nb.mp hw).1 hwU hwn
      obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hI
      have hne : z ∉ w :: l := fun hm => hzo (hvs z hm).1
      refine ⟨z :: w :: l, rfl, List.nodup_cons.mpr ⟨hne,hn⟩, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hl ⊢; omega
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨hz,hzU,hzno⟩
        · exact ⟨mem_union_left _ (hvs v hv).1,(hvs v hv).2⟩
      · exact .cons_cons (fresh hwU (mem_nb.mp hw).2 hfresh) hc
  have hits0 : K ≤ (nb W E x ∩ U).card := hits y x 0 hyW hxW (by omega)
    ((by omega : t ≤ h).trans (degree_of_expands ex hw hxW))
  obtain ⟨z,hz,hzU,hzn,hfresh⟩ := pick hits0 hxW (fun h => hxno (mem_union_right _ h))
  have hfill : A y M = W := fill ex hw hst hm hM (by omega) hyW
  obtain ⟨I,hhead,hn,hlen,hvs,hc⟩ := descend M le_rfl (hfill ▸ hUW hzU) hzU hzn
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hhead
  exact ⟨z :: l,hn,by simp,hlen,fun v hv => ⟨(hvs v hv).2.1,
    fun h => (hvs v hv).2.2 (mem_union_left _ (mem_union_right _ h))⟩,
    .cons_cons (fresh hzU (mem_nb.mp hz).2 hfresh) hc⟩

end EG.Bulk
