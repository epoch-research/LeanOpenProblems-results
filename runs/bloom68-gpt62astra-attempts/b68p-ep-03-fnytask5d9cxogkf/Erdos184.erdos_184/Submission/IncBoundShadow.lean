import Submission.IncBoundPrune

/-! The target shadow of a short-circuit bipartite graph has bounded degeneracy.
No cap on common-neighbour multiplicities is needed. -/
namespace EG.IncTools
open Finset
variable {V : Type*} [DecidableEq V]

private theorem endpoint {l : List V} {e : Sym2 V} {v : V} (he : e ∈ ed l) (hv : v ∈ e) : v ∈ l := by
  induction l with
  | nil => simp [ed,links] at he
  | cons a l ih => cases l with
    | nil => simp [ed,links] at he
    | cons b t =>
      rw [ed_cons_cons,mem_insert] at he
      rcases he with rfl | he
      · simpa using (Sym2.mem_iff.mp hv).imp_right (fun h => List.mem_cons.mpr (.inl h))
      · exact List.mem_cons_of_mem _ (ih he)

private theorem path_card {l : List V} (h : l.Nodup) : (ed l).card = l.length-1 := by
  induction l with
  | nil => simp [ed,links]
  | cons a t ih => cases t with
    | nil => simp [ed,links]
    | cons b t =>
      have hne : s(a,b) ∉ ed (b::t) := fun he => (List.nodup_cons.mp h).1 (endpoint he (Sym2.mem_mk_left ..))
      rw [ed_cons_cons,card_insert_of_notMem hne,ih (List.nodup_cons.mp h).2]; simp

/-- A chord from the end of a simple path reaches only its first `d+1` vertices. -/
theorem chord_near {F : Ed V} {d : ℕ} (hd : 2 ≤ d) (hs : Short F d) {v b : V} {t : List V}
    (hn : (v::t).Nodup) (he : ed (v::t) ⊆ F) (hb : b ∈ t) (hc : s(b,v) ∈ F) :
    b ∈ (v::t).take (d+1) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hb
  let p := v :: l
  change b ∈ (p ++ b :: r).take (d+1)
  by_cases hlt : p.length < d
  · rw [List.take_append,show d+1-p.length = (d-p.length)+1 by omega,List.take_succ_cons]; simp
  exfalso
  have hsub : ed (p++[b]) ⊆ F := (ed_at p b r ▸ (subset_union_left : ed (p++[b]) ⊆ ed (p++[b]) ∪ ed (b::r))).trans he
  have hbn : (p++[b]).Nodup := (List.nodup_append.mp (show ((p++[b])++r).Nodup by simpa [p] using hn)).1
  let H := ed (p ++ [b,v])
  have hsplit : H = ed (p++[b]) ∪ ed [b,v] := ed_at p b [v]
  have hH : H ⊆ F := hsplit ▸ union_subset hsub (by simpa [ed,links] using hc)
  have hcy : Circuit H := ⟨v,l++[b],by simpa [p] using hbn,
    by simp [p] at hlt ⊢; omega,by simp [H,p]⟩
  have hcard := card_le_card (hsplit ▸ (subset_union_left : ed (p++[b]) ⊆ ed (p++[b]) ∪ ed [b,v]))
  rw [path_card hbn] at hcard
  have := hs H hH hcy
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hcard
  omega

variable [Fintype V]

private theorem longest (F : Ed V) {R : Finset V} (hr : R.Nonempty) :
    ∃ x ∈ R, ∃ t : List V, (x :: t).Nodup ∧ ed (x :: t) ⊆ F ∧
      ∀ y ∈ R, ∀ l : List V, (y :: l).Nodup → ed (y :: l) ⊆ F → (y::l).length ≤ (x::t).length := by
  classical
  let P := fun n => ∃ x ∈ R, ∃ t : List V, (x::t).Nodup ∧ ed (x::t) ⊆ F ∧ (x::t).length = n
  obtain ⟨z,hz⟩ := hr
  have h1 : P 1 := ⟨z,hz,[],by simp,by simp [ed,links],rfl⟩
  obtain ⟨x,hx,t,hn,he,hm⟩ := Nat.findGreatest_spec (P := P)
    (show 1 ≤ Fintype.card V from (List.nodup_singleton z).length_le_card) h1
  exact ⟨x,hx,t,hn,he,fun y hy l hl hh => hm ▸ Nat.le_findGreatest hl.length_le_card ⟨y,hy,l,hl,hh,rfl⟩⟩

/-- Ordered pairs, including diagonal pairs (the latter simplify restriction to smaller
sets). Both coordinates must be neighbours of the same row. -/
def shadow (S : Finset V) (N : V → Finset V) : Finset (V × V) :=
  S.biUnion (fun w => N w ×ˢ N w)

omit [Fintype V] in
@[simp] theorem mem_shadow {S : Finset V} {N : V → Finset V} {a b : V} :
    (a,b) ∈ shadow S N ↔ ∃ w ∈ S, a ∈ N w ∧ b ∈ N w := by simp [shadow]

theorem shadow_le (F : Ed V) {K : ℕ} (hK : 2 ≤ K) (hs : Short F K) (S R : Finset V)
    (N : V → Finset V) (hsep : Disjoint S R) (hR : ∀ w ∈ S, N w ⊆ R)
    (hF : ∀ w ∈ S, ∀ y ∈ N w, s(w,y) ∈ F) (hdeg : ∀ w ∈ S, (N w).card ≤ K) :
    (shadow S N).card ≤ 2*(K+1)*(K+1)*R.card := by
  classical
  induction R using Finset.strongInductionOn generalizing N with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | hr
    · have h0 : shadow S N = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; rintro ⟨a,b⟩ hab
        obtain ⟨w,hw,ha,_⟩ := mem_shadow.mp hab
        exact notMem_empty a (hR w hw ha)
      simp [h0]
    obtain ⟨x,hx,t,hn,he,hmax⟩ := longest F hr
    let B := ((x::t).take (K+1)).toFinset
    let Y := B ∪ (B ∩ S).biUnion N
    have hbnd : B.card ≤ K+1 := (List.toFinset_card_le _).trans (List.length_take_le ..)
    have hybnd : Y.card ≤ (K+1)*(K+1) := by
      have h1 : ((B ∩ S).biUnion N).card ≤ (B ∩ S).card*K :=
        card_biUnion_le.trans ((sum_le_sum (fun w hw => hdeg w (mem_inter.mp hw).2)).trans_eq (by simp))
      have h2 := Nat.mul_le_mul_right K ((card_le_card (inter_subset_left (s₂ := S))).trans hbnd)
      have := card_union_le B ((B ∩ S).biUnion N)
      change (B ∪ (B ∩ S).biUnion N).card ≤ _
      rw [Nat.mul_succ]; omega
    have near (w : V) (hw : w ∈ S) (hxw : x ∈ N w) (y : V) (hyw : y ∈ N w) : y ∈ Y := by
      have hwx : w ≠ x := fun e => Finset.disjoint_left.mp hsep hw (e ▸ hx)
      by_cases hwt : w ∈ t
      · have hwB := chord_near hK hs hn he hwt (hF w hw x hxw)
        exact mem_union_right _ (mem_biUnion.mpr ⟨w,mem_inter.mpr ⟨List.mem_toFinset.mpr hwB,hw⟩,hyw⟩)
      have hn' : (w::x::t).Nodup := List.nodup_cons.mpr ⟨by simp [hwx,hwt],hn⟩
      have he' : ed (w::x::t) ⊆ F := by rw [ed_cons_cons]; exact insert_subset (hF w hw x hxw) he
      have hyt : y ∈ x::t := by
        by_contra h
        have hyR := hR w hw hyw
        have hyne : y ≠ w := fun e => Finset.disjoint_left.mp hsep hw (e ▸ hyR)
        have hh := hmax y hyR (w::x::t) (List.nodup_cons.mpr ⟨by simp [hyne,h],hn'⟩)
          (by rw [ed_cons_cons]; exact insert_subset (Sym2.eq_swap ▸ hF w hw y hyw) he')
        simp at hh
      have hyB := chord_near hK hs hn' he' hyt (Sym2.eq_swap ▸ hF w hw y hyw)
      have hyw' : y ≠ w := fun e => Finset.disjoint_left.mp hsep hw (e ▸ hR w hw hyw)
      simp only [List.take_succ_cons,List.mem_cons,hyw',false_or] at hyB
      exact mem_union_left _ (List.mem_toFinset.mpr (List.take_subset_take_left _ (by omega : K ≤ K+1) hyB))
    let N' := fun w => (N w).erase x
    have hrec := ih (R.erase x) (erase_ssubset hx) N' (hsep.mono_right (erase_subset ..))
      (fun w hw => erase_subset_erase x (hR w hw)) (fun w hw y hy => hF w hw y (mem_erase.mp hy).2)
      (fun w hw => (card_le_card (erase_subset ..)).trans (hdeg w hw))
    have hsub : shadow S N ⊆ shadow S N' ∪ (({x} ×ˢ Y) ∪ (Y ×ˢ {x})) := by
      rintro ⟨a,b⟩ hab; obtain ⟨w,hw,ha,hb⟩ := mem_shadow.mp hab
      by_cases hax : a = x
      · subst a; simp [near w hw ha b hb]
      by_cases hbx : b = x
      · subst b; simp [near w hw hb a ha]
      exact mem_union_left _ (mem_shadow.mpr ⟨w,hw,mem_erase.mpr ⟨hax,ha⟩,mem_erase.mpr ⟨hbx,hb⟩⟩)
    have hsz := (card_le_card hsub).trans (card_union_le ..)
    have hpr := card_union_le ({x} ×ˢ Y) (Y ×ˢ {x})
    simp only [card_product,card_singleton,one_mul,mul_one] at hpr
    have hRsz : R.card = (R.erase x).card+1 := by rw [card_erase_of_mem hx]; have := card_pos.mpr hr; omega
    rw [hRsz,Nat.mul_succ]; rw [Nat.mul_assoc 2] at *; omega

end EG.IncTools
