import Submission.RouteSpace
import Submission.RouteCycle

/-! Greedily lift a demand itinerary outside all previously completed
connectors. New connectors must be disjoint from all earlier
ones; the temporary return walk within a single lift need not be simple. -/
namespace EG184.RouteProof.Scheme
open Finset Relation
noncomputable section
open scoped Classical

variable {E : Edges} {U T : Finset ℕ} {k h : ℕ} (N : Scheme E U T k h)

/-- At two active vertices of the same block the two forbidden neighborhoods
together are smaller than the common reservoir. Equality needs no edges. -/
private lemma local_link {p Z} (hp : p ∈ N.M.paths) (hk : 4*(h+k^8) < k^10)
    (hZ : ∀ x ∈ N.B.S, deg Z x ≤ (h+k^8)*2) {x y : ℕ}
    (hx : N.Active p x) (hy : N.Active p y) (heq : N.B.f x = N.B.f y) :
    Reach (N.allowed p \ Z) x y := by
  by_cases hxy : x = y
  · subst y; exact .refl
  have hxs := Active.in_S N hp hx
  have hys := Active.in_S N hp hy
  have hh := N.B.common x hxs y hys hxy heq
  have dx := hZ x hxs; have dy := hZ y hys
  unfold deg at dx dy
  have hc := card_union_le (nb Z x) (nb Z y)
  obtain ⟨a,ha,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show (nb Z x ∪ nb Z y).card < ((N.B.A ∩ nb E x) ∩ nb E y).card by omega)
  obtain ⟨ha',hay⟩ := mem_inter.mp ha
  obtain ⟨ha,hax⟩ := mem_inter.mp ha'
  have edge {v} (hv : N.Active p v) (hva : a ∈ nb E v) (hn : a ∉ nb Z v) :
      s(v,a) ∈ N.allowed p \ Z := by
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨mem_nb.mp hva,v,a,hv,ha,rfl⟩),
      fun he => hn (mem_nb.mpr he)⟩
  have ex := edge hx hax (fun hm => hout (mem_union_left _ hm))
  have ey := edge hy hay (fun hm => hout (mem_union_right _ hm))
  exact (ReflTransGen.single ex).tail (Sym2.eq_swap (a := y) (b := a) ▸ ey)

/-- Traverse the simple label path backwards. The induction invariant reaches
every active port of the current label, starting from the final demand end. -/
private lemma lift_itinerary {p a l b G} (hp : p ∈ N.M.paths) (hword : p = a :: l)
    (hl : p.getLast? = some b) (pool : N.R.Q p ⊆ G)
    (link : ∀ {x y}, N.Active p x → N.Active p y → N.B.f x = N.B.f y → Reach G x y) :
    Reach G b a := by
  subst p
  obtain ⟨t,_,hc,ht⟩ := itinerary N.B.f a l hl
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),Option.some.injEq] at ht
  let prop (i : ℕ) := ∀ x, N.Active (a::l) x → N.B.f x = i → Reach G b x
  have step {i j} (hij : i ≠ j ∧ Witness N.B.f (a::l) i j) (hj : prop j) : prop i := by
    obtain ⟨u,v,he,hu,hv⟩ := N.R.cross _ hp i j hij.1 hij.2
    obtain ⟨hu',hv'⟩ := N.active_edge he
    have hr := hj v hv' hv
    have ed : s(v,u) ∈ G := pool (Sym2.eq_swap (a := u) (b := v) ▸ he)
    intro x hx heq
    exact (hr.tail ed).trans (link hu' hx (hu.trans heq.symm))
  have final : prop (N.B.f b) := fun _ hx heq => link (Or.inl (Or.inr hl)) hx heq.symm
  have start := hc.backwards_cons_induction_head prop t ht (fun {_ _} => step) final
  exact start a (Or.inl (Or.inl rfl)) rfl

/-- Given the previous simple returns, add a simple return disjoint from all
of them. In particular they cannot already have used the new path's pool. -/
lemma add_return {F : Finset (List ℕ)} {H : List ℕ → Edges} (hF : F ⊆ N.M.paths)
    (hH : ∀ q ∈ F, N.Finished q (H q)) {p} (hp : p ∈ N.M.paths) (hn : p ∉ F)
    (hk : 4*(h+k^8) < k^10) : ∃ D, N.Finished p D ∧ Disjoint D (F.biUnion H) := by
  let Z := F.biUnion H
  let G := N.allowed p \ Z
  have pool : N.R.Q p ⊆ G := by
    intro e he
    refine mem_sdiff.mpr ⟨mem_union_left _ he,?_⟩
    intro hz
    obtain ⟨q,hq,hqe⟩ := mem_biUnion.mp hz
    exact disjoint_left.mp (N.pool_disjoint_allowed hp (hF hq) (fun eq => hn (eq ▸ hq))) he ((hH q hq).sub hqe)
  have link {x y} := N.local_link (Z := Z) hp hk (fun _ hx => N.used_degree hF hH hx) (x := x) (y := y)
  obtain ⟨a,m,b,hm⟩ := split_word (N.M.nontriv p hp)
  have ha : p.head? = some a := by rw [hm]; rfl
  have hb : p.getLast? = some b := by rw [hm,← List.cons_append]; exact List.getLast?_concat
  have hr := N.lift_itinerary hp hm hb pool (fun hx hy heq => link hx hy heq)
  have hv (x y : ℕ) (he : s(x,y) ∈ G) (hi : y ∈ N.V.I) : y = a ∨ y = b := by
    have hy := N.active_of_allowed (N.V.subS hi) (Sym2.eq_swap (a := x) (b := y) ▸ (mem_sdiff.mp he).1)
    rcases Active.end_of_mem N hy hi with hh|hh
    · exact Or.inl (Option.some.inj (hh.symm.trans ha))
    · exact Or.inr (Option.some.inj (hh.symm.trans hb))
  have supp (x) (hx : x ∈ a :: (m ++ [b])) : x ∈ N.V.I :=
    N.M.supported p hp (List.mem_toFinset.mpr (hm ▸ hx))
  have nd : s(b,a) ∉ G := fun he => N.no_internal p (supp _ (by simp)) (supp _ (by simp)) (mem_sdiff.mp he).1
  obtain ⟨D,hD,hd,hc⟩ := close_word (hm ▸ N.M.simple p hp) supp hv nd hr
  exact ⟨D,⟨fun _ he => (mem_sdiff.mp (hD he)).1,hd,hm ▸ hc⟩,
    disjoint_left.mpr fun _ he => (mem_sdiff.mp (hD he)).2⟩

/-- Greedy induction over the finite demand family. -/
theorem returns (hk : 4*(h+k^8) < k^10) : ∃ H : List ℕ → Edges,
    (∀ p ∈ N.M.paths, N.Finished p (H p)) ∧ (N.M.paths : Set (List ℕ)).PairwiseDisjoint H := by
  suffices aux : ∀ F ⊆ N.M.paths, ∃ H : List ℕ → Edges,
      (∀ p ∈ F, N.Finished p (H p)) ∧ (F : Set (List ℕ)).PairwiseDisjoint H from aux _ Subset.rfl
  intro F
  induction F using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => ∅,by simp,by simp⟩
  | insert p F hn ih =>
    intro hsub
    obtain ⟨hp,hF⟩ := insert_subset_iff.mp hsub
    obtain ⟨H,hH,hdis⟩ := ih hF
    obtain ⟨D,hD,hd⟩ := N.add_return hF hH hp hn hk
    let J (q : List ℕ) := if q = p then D else H q
    have new' : J p = D := if_pos rfl
    have old {q} (hq : q ∈ F) : J q = H q := if_neg (fun e : q = p => hn (e ▸ hq))
    refine ⟨J,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · rwa [new']
      · rw [old hq]; exact hH q hq
    · rw [coe_insert,Set.pairwiseDisjoint_insert]
      constructor
      · intro q hq r hr hne
        change Disjoint (J q) (J r)
        rw [old hq,old hr]; exact hdis hq hr hne
      · intro q hq _
        rw [new',old hq]; exact (disjoint_biUnion_right ..).mp hd q hq

end
end EG184.RouteProof.Scheme
