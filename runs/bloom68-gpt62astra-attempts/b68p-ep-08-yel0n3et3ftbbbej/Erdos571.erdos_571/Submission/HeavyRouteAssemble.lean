import Submission.HeavyRoutePacking

noncomputable section
open scoped Classical
open Function Finset

namespace Erdos571.HeavyRoute

variable {V D E J : Type} {G : SimpleGraph V} {n i h k : ℕ}

/-- Restrict private slots along an injection of link indices. -/
theorem restrictPrivate {f : E → J → V} (hf : Injective (uncurry f))
    (e : D → E) (he : Injective e) : Injective (uncurry fun d => f (e d)) := by
  rintro ⟨d,j⟩ ⟨d',j'⟩ hij
  have h : (e d,j) = (e d',j') := hf hij
  exact Prod.ext (he (Prod.mk_inj.mp h).1) (Prod.mk_inj.mp h).2

/-- Appending two private blocks with disjoint ranges preserves global privacy. -/
theorem appendPrivate {f : E → Fin i → V} {g : E → Fin h → V}
    (hf : Injective (uncurry f)) (hg : Injective (uncurry g))
    (hsep : ∀ e j d l, f e j ≠ g d l) :
    Injective (uncurry fun e => Fin.append (f e) (g e)) := by
  rintro ⟨e,j⟩ ⟨d,l⟩
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) l <;> intro hab
  · obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp (show (e,a) = (d,b) from hf (by simpa [uncurry] using hab))
    rfl
  · exact (hsep e a d b (by simpa [uncurry] using hab)).elim
  · exact (hsep d b e a (by simpa [uncurry] using hab.symm)).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp (show (e,a) = (d,b) from hg (by simpa [uncurry] using hab))
    rfl

theorem appendChain {x y u : V} {f : Fin i → V} {g : Fin h → V}
    (hf : (x :: (List.ofFn f ++ [y])).IsChain G.Adj)
    (hg : (List.ofFn g ++ [u]).IsChain G.Adj)
    (head : ∃ l : List V, List.ofFn g ++ [u] = y :: l) :
    (x :: (List.ofFn (Fin.append f g) ++ [u])).IsChain G.Adj := by
  obtain ⟨l,hl⟩ := head
  rw [List.ofFn_fin_append, List.append_assoc, hl, List.isChain_cons_split]
  exact ⟨hf, hl ▸ hg⟩

/-- Descend the indexed complete bipartite family to the router's vertex-pair links. -/
theorem routerOfBlocks (a b : V) (x u : Fin n ↪ V) (mid : Fin n × Fin n → Fin k → V)
    (hab : a ≠ b) (hsep : Disjoint (points x) (points u))
    (ha : a ∉ points x ∪ points u) (hb : b ∉ points x ∪ points u)
    (hax : ∀ j, G.Adj a (x j)) (hbu : ∀ j, G.Adj b (u j))
    (hinj : Injective (uncurry mid))
    (hout : ∀ e j, mid e j ≠ a ∧ mid e j ≠ b ∧ mid e j ∉ points x ∪ points u)
    (hchain : ∀ e, (x e.1 :: (List.ofFn (mid e) ++ [u e.2])).IsChain G.Adj) :
    ∃ R : Router G k, FullRouter R n := by
  let L := points x ×ˢ points u
  choose ix hix using fun e : {p // p ∈ L} => mem_points.mp (mem_product.mp e.property).1
  choose iu hiu using fun e : {p // p ∈ L} => mem_points.mp (mem_product.mp e.property).2
  let idx (e : {p // p ∈ L}) := (ix e, iu e)
  have hi : Injective idx := by
    intro e d H
    apply Subtype.ext
    apply Prod.ext
    · rw [← hix e, ← hix d]
      exact congrArg x (congrArg Prod.fst H)
    · rw [← hiu e, ← hiu d]
      exact congrArg u (congrArg Prod.snd H)
  let R : Router G k := {
    a := a, b := b, X := points x, Y := points u, links := L
    mid := fun e => mid (idx e)
    hAB := hab, sep := hsep, outA := ha, outB := hb
    onX := by rintro v hv; obtain ⟨j,rfl⟩ := mem_points.mp hv; exact hax j
    onY := by rintro v hv; obtain ⟨j,rfl⟩ := mem_points.mp hv; exact hbu j
    ends := fun _ hp => mem_product.mp hp
    privateMid := restrictPrivate hinj idx hi
    outMid := fun e => hout (idx e)
    chain := by
      intro e
      rw [← hix e, ← hiu e]
      exact hchain (idx e) }
  refine ⟨R, ?_, ?_, rfl⟩
  · change n ≤ (points x).card
    simp [card_points]
  · change n ≤ (points u).card
    simp [card_points]

end Erdos571.HeavyRoute
