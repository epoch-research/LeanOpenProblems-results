import FormalConjecturesUtil

/-! # Split graph with an ordered vertex ID and a flag -/
namespace Erdos595Aux.FlagGraph
open Set SimpleGraph
universe u v w a b
variable {I : Type u} [LinearOrder I] {J : Type v} {K : Type w} [LinearOrder K]
variable {A : I → Type a} [∀ i, LinearOrder (A i)] {V : Type b}

def Gap (f g : ∀ i, A i) (t : I) : Prop := (∀ s, s < t → f s = g s) ∧ f t < g t

private theorem gap_uniq {f g : ∀ i, A i} {t s : I} (ht : Gap f g t) (hs : Gap f g s) : t = s := by
  rcases lt_trichotomy t s with h|h|h
  · exact (ht.2.ne (hs.1 _ h)).elim
  · exact h
  · exact (hs.2.ne (ht.1 _ h)).elim

structure At (H : SimpleGraph J) (site : I → J) (clock : I → K) (word : V → ∀ i, A i)
    (flag : V → Set J) (idx : V → K) (x y : V) (t : I) : Prop where
  gap : Gap (word x) (word y) t
  up : idx x < idx y
  ends : idx y = clock t
  seen : site t ∈ flag x
  guard : ∀ s, s < t → site s ∈ flag x → site s ∈ flag y → H.Adj (site s) (site t)

variable (H : SimpleGraph J) (site : I → J) (clock : I → K) (word : V → ∀ i, A i)
    (flag : V → Set J) (idx : V → K)

def graph : SimpleGraph V where
  Adj x y := (∃ t, At H site clock word flag idx x y t) ∨ (∃ t, At H site clock word flag idx y x t)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases (or_self_iff.mp h) with ⟨t,ht⟩; exact ht.up.false⟩

variable {H site clock word flag idx}

theorem At.adj {x y : V} {t : I} (ht : At H site clock word flag idx x y t) :
    (graph H site clock word flag idx).Adj x y := Or.inl ⟨t,ht⟩

private theorem tri {x y z : V} {t u v : I} (ht : At H site clock word flag idx x y t)
    (hu : At H site clock word flag idx y z u) (hv : At H site clock word flag idx x z v) :
    v = u ∧ u < t ∧ H.Adj (site u) (site t) := by
  have hut : u < t := by
    rcases lt_trichotomy u t with e|e|e
    · exact e
    · cases e
      exact (hu.up.ne (ht.ends.trans hu.ends.symm)).elim
    · have hg : Gap (word x) (word z) t := ⟨fun s hs => (ht.gap.1 s hs).trans (hu.gap.1 _ (hs.trans e)), (ht.gap.2).trans_eq (hu.gap.1 _ e)⟩
      have ev := gap_uniq hg hv.gap
      cases ev
      exact (hu.up.ne (ht.ends.trans hv.ends.symm)).elim
  have hg : Gap (word x) (word z) u := ⟨fun s hs => (ht.gap.1 s (hs.trans hut)).trans (hu.gap.1 s hs), (ht.gap.1 _ hut).trans_lt hu.gap.2⟩
  have ev := gap_uniq hv.gap hg
  cases ev
  exact ⟨rfl, hut, ht.guard _ hut hv.seen hu.seen⟩

theorem graph_cliqueFree_four (hH : H.CliqueFree 3) :
    (graph H site clock word flag idx).CliqueFree 4 := by
  classical
  intro s hs
  have id_inj : Function.Injective (fun x : s => idx x.val) := by
    intro x y e
    apply Subtype.ext
    by_contra hxy
    have ha := hs.isClique x.property y.property hxy
    rcases ha with ⟨_,q⟩|⟨_,q⟩
    · exact q.up.ne e
    · exact q.up.ne e.symm
  let _ : LinearOrder s := LinearOrder.lift' _ id_inj
  let emb := Fintype.orderIsoFinOfCardEq s (k:=4) (by simpa using hs.card_eq)
  have fwd (i j : Fin 4) (h : i < j) : ∃ t, At H site clock word flag idx (emb i).val (emb j).val t := by
    have h' : idx (emb i).val < idx (emb j).val := emb.strictMono h
    have ha := hs.isClique (emb i).property (emb j).property (fun e => h'.ne (congrArg idx e))
    rcases ha with h₁|⟨t,ht⟩
    · exact h₁
    · exact (not_lt_of_gt h' ht.up).elim
  obtain ⟨t01,h01⟩ := fwd 0 1 (by decide)
  obtain ⟨t02,h02⟩ := fwd 0 2 (by decide)
  obtain ⟨t03,h03⟩ := fwd 0 3 (by decide)
  obtain ⟨t12,h12⟩ := fwd 1 2 (by decide)
  obtain ⟨t13,h13⟩ := fwd 1 3 (by decide)
  obtain ⟨t23,h23⟩ := fwd 2 3 (by decide)
  obtain ⟨-, -, e12_01⟩ := tri h01 h12 h02
  obtain ⟨rfl, -, e23_12⟩ := tri h12 h23 h13
  obtain ⟨-, -, e23_01⟩ := tri h01 h13 h03
  exact hH _ (is3Clique_triple_iff.mpr ⟨e23_12,e23_01,e12_01⟩)

end Erdos595Aux.FlagGraph
