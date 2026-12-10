import Submission.Interfaces
import Submission.RouteLift

/-! Route the internal paths of the supplied set `I` through the pool and the
block reservoirs. After taking the resulting cycles, the remaining edges to
be exhausted form a bipartite cut on `U`. -/
namespace EG184.RouteProof
open Finset

private lemma join_family (F : Finset (List ℕ)) (piece : List ℕ → Edges)
    (hs : ∀ p ∈ F, Sol (piece p) 1) (hd : (F : Set (List ℕ)).PairwiseDisjoint piece) :
    Sol (F.biUnion piece) F.card := by
  induction F using Finset.induction_on with
  | empty => simpa using Sol.empty
  | insert p F hn ih =>
    rw [coe_insert,Set.pairwiseDisjoint_insert] at hd
    have hD : Disjoint (piece p) (F.biUnion piece) := (disjoint_biUnion_right ..).mpr
      fun q hq => hd.2 q hq (fun e => hn (e ▸ hq))
    have hF := ih (fun q hq => hs q (mem_insert_of_mem hq)) hd.1
    rw [biUnion_insert,card_insert_of_notMem hn,Nat.add_comm]
    exact Sol.join hD (hs p (mem_insert_self ..)) hF

/-- The packed cycles contain all internal edges of `I` at cost `h * |I|`. -/
lemma Scheme.cycles {E U T k h} (N : Scheme E U T k h) (hk : 4*(h+k^8) < k^10) :
    ∃ C ⊆ E, inside E N.V.I ⊆ C ∧ Sol C (h*N.V.I.card) := by
  obtain ⟨H,hH,hd⟩ := N.returns hk
  let piece (p) := pathEdges p ∪ H p
  have cross {p q} (hp : p ∈ N.M.paths) (hq : q ∈ N.M.paths) : Disjoint (pathEdges p) (H q) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ he hh
    obtain ⟨_,hx,hy⟩ := mem_inside.mp (word_sub N.M hp he)
    exact N.no_internal q hx hy ((hH q hq).sub hh)
  have dis : (N.M.paths : Set (List ℕ)).PairwiseDisjoint piece := by
    intro p hp q hq hn
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨N.M.disj hp hq hn,cross hp hq⟩,
      disjoint_union_right.mpr ⟨(cross hq hp).symm,hd hp hq hn⟩⟩
  refine ⟨N.M.paths.biUnion piece,biUnion_subset.mpr (fun p hp => ?_),?_,
    Sol.mono N.M.card_le (join_family _ _ (fun p hp => (hH p hp).cycle) dis)⟩
  · exact union_subset ((word_sub N.M hp).trans inter_subset_left) ((hH p hp).sub.trans (N.allowed_sub p))
  · intro e he
    have hm : e ∈ N.M.paths.biUnion pathEdges := by rw [N.M.cover]; exact he
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨p,hp,mem_union_left _ he⟩

private lemma room {h k : ℕ} (hk : h+4 ≤ k) : 4*(h+k^8) < k^10 := by
  have hh : h ≤ k^8 := (show h ≤ k by omega).trans (Nat.le_self_pow (by decide) k)
  have hk4 : 4 ≤ k := by omega
  have hs : 8 < k^2 := by have := Nat.pow_le_pow_left hk4 2; omega
  calc
    4*(h+k^8) ≤ 8*k^8 := by omega
    _ < k^2*k^8 := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (by omega))
    _ = k^10 := (pow_add k 2 8).symm

/-- Remove everything already paid for, including any reservoir edges incident
to the two demand ends. What remains of the incidence set is an actual cut. -/
private lemma exhaust {E Z : Edges} {I U : Finset ℕ} {b z : ℕ}
    (hb : ∀ F W, On F W → Bip F W → Sol F (b*W.card))
    (hIU : I ⊆ U) (hnear : ∀ x ∈ I, nb E x ⊆ U) (hloop : ∀ v : ℕ, s(v,v) ∉ E)
    (hZE : Z ⊆ E) (hinner : inside E I ⊆ Z) (hZ : Sol Z z) :
    ∃ D ⊆ E, (∀ x ∈ I, ∀ y, s(x,y) ∈ E → s(x,y) ∈ D) ∧ Sol D (z+b*U.card) := by
  classical
  let F := (E.filter fun e => ∃ x ∈ I, x ∈ e) \ Z
  have sub : F ⊆ E := sdiff_subset.trans (filter_subset ..)
  have cut {x y : ℕ} (he : s(x,y) ∈ F) : (x ∈ I ∨ y ∈ I) ∧ ¬(x ∈ I ∧ y ∈ I) := by
    obtain ⟨he',hn⟩ := mem_sdiff.mp he
    obtain ⟨hE,u,hu,hu'⟩ := mem_filter.mp he'
    refine ⟨?_,fun ⟨hx,hy⟩ => hn (hinner (mem_inside.mpr ⟨hE,hx,hy⟩))⟩
    rcases Sym2.mem_iff.mp hu' with rfl|rfl
    · exact Or.inl hu
    · exact Or.inr hu
  have hOn : On F U := by
    intro x y he
    have hE := sub he
    have hn : x ≠ y := fun eq => hloop _ (eq ▸ hE)
    rcases (cut he).1 with hx|hy
    · exact ⟨hIU hx,hnear _ hx (mem_nb.mpr hE),hn⟩
    · exact ⟨hnear _ hy (mem_nb.mpr (Sym2.eq_swap (a := x) (b := y) ▸ hE)),hIU hy,hn⟩
  have hBip : Bip F U := ⟨I,hIU,fun x y he => by have := cut he; tauto⟩
  refine ⟨Z ∪ F,union_subset hZE sub,?_,Sol.join disjoint_sdiff hZ (hb F U hOn hBip)⟩
  intro x hx y he
  by_cases hm : s(x,y) ∈ Z
  · exact mem_union_left _ hm
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨he,x,hx,Sym2.mem_mk_left ..⟩,hm⟩)

end EG184.RouteProof

namespace EG184
open Finset RouteProof

/-- Exhaust the supplied internal vertex set. The cost is relative to that set,
not to all the vertices of the input graph. -/
theorem route_dense : ∀ (b h : ℕ),
    (∀ (E : Edges) (V : Finset ℕ), On E V → Bip E V → Sol E (b*V.card)) →
    (∀ (E : Edges) (V : Finset ℕ), On E V → Nonempty (PathPack E V h)) →
    ∃ K C : ℕ, ∀ (E : Edges) (U T : Finset ℕ) (k : ℕ), K ≤ k → k^40 ≤ U.card → T ⊆ U →
      (∀ t ∈ T, nb E t ⊆ U) → (∀ v : ℕ, s(v,v) ∉ E) → (B : Blocks E U T k) →
      Supplies E U B.S B.f k h → ∃ (I : Finset ℕ) (D : Edges), I.Nonempty ∧ I ⊆ T ∧ D ⊆ E ∧
        (∀ x ∈ I, ∀ y, s(x,y) ∈ E → s(x,y) ∈ D) ∧ Sol D (C*I.card) := by
  intro b h hb hpath
  refine ⟨h+4,h+1024*b,?_⟩
  intro E U T k hk hpop hTU hnb hloop B V
  have hIT := V.subS.trans B.subT
  have hIU := hIT.trans hTU
  have hOn : On (inside E V.I) V.I := by
    intro x y he
    obtain ⟨hE,hx,hy⟩ := mem_inside.mp he
    exact ⟨hx,hy,fun eq => hloop _ (eq ▸ hE)⟩
  obtain ⟨M⟩ := hpath _ _ hOn
  obtain ⟨R⟩ := reserve V hIU M
  let N : Scheme E U T k h := ⟨B,V,M,R⟩
  obtain ⟨Z,hZE,hinner,hZ⟩ := N.cycles (room hk)
  obtain ⟨D,hDE,hh,hs⟩ := exhaust hb hIU (fun x hx => hnb x (hIT hx)) hloop hZE hinner hZ
  have hpos : 0 < k^40 := Nat.pow_pos (by omega)
  have hlarge := V.large
  refine ⟨V.I,D,card_pos.mp (by omega),hIT,hDE,hh,Sol.mono ?_ hs⟩
  change h*V.I.card + b*U.card ≤ (h+1024*b)*V.I.card
  calc
    _ ≤ h*V.I.card + b*(1024*V.I.card) := Nat.add_le_add_left (Nat.mul_le_mul_left b hlarge) _
    _ = _ := by ring

end EG184
