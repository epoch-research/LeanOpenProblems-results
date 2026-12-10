import Submission.AnchoredRoutes
import Submission.PrefixPack
import Submission.FanGlue

/-! Transfer pointwise disjoint routes to the bundled copy interface. -/

namespace Erdos571.Tail
open _root_.Erdos571.Seq Function

abbrev RectRoutes {V : Type*} (G : SimpleGraph V) (h t k : ℕ) :=
  AnchoredRoutes G (fun c : Fin h × Fin t ↦ (Sum.inl c.1 : Fin h ⊕ Fin t))
    (fun c ↦ Sum.inr c.2) (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) k

/-- Bundle routes with two sets of branch vertices and disjointness given pointwise. -/
def rectRoutesOfPointwise {X : Type*} {h t k : ℕ} {G : SimpleGraph X}
    (v w : X) (a : Fin h ↪ X) (b : Fin t ↪ X) (hvw : v ≠ w)
    (hab : ∀ r i, a r ≠ b i) (hwa : ∀ r, w ≠ a r) (hvb : ∀ i, v ≠ b i)
    (hat : ∀ r, G.Adj v (a r)) (hbt : ∀ i, G.Adj w (b i))
    (g : Fin h × Fin t → Word X k)
    (hg : ∀ c, Valid G (g c) ∧ fst (g c) = a c.1 ∧ lst (g c) = b c.2)
    (hfree : ∀ c s, 0 < s.val → s.val < k →
      g c s ≠ v ∧ g c s ≠ w ∧ (∀ r, g c s ≠ a r) ∧ (∀ i, g c s ≠ b i))
    (hsep : ∀ c d, c ≠ d → ∀ s s', 0 < s.val → s.val < k →
      0 < s'.val → s'.val < k → g c s ≠ g d s') : RectRoutes G h t k := by
  let A : Bool → X := fun b ↦ if b then w else v
  let B : Fin h ⊕ Fin t → X := Sum.elim a b
  let pad (u : Fin (k-1)) : Fin (k+1) := ⟨u.val+1, by have := u.isLt; omega⟩
  have hpad (u : Fin (k-1)) : 0 < (pad u).val ∧ (pad u).val < k := by
    simp only [pad, Nat.zero_lt_succ, true_and]
    have := u.isLt; omega
  let I (e : (Fin h × Fin t) × Fin (k-1)) : X := g e.1 (pad e.2)
  have hII : Injective I := by
    intro ⟨e,s⟩ ⟨d,u⟩ eq
    change g e (pad s) = g d (pad u) at eq
    by_cases H : e = d
    · subst d
      have hsu := (hg e).1.2 eq
      have := congrArg Fin.val hsu
      have : s = u := Fin.ext (Nat.add_right_cancel this)
      exact Prod.ext rfl this
    · exact False.elim (hsep e d H _ _ (hpad s).1 (hpad s).2 (hpad u).1 (hpad u).2 eq)
  have hAI : Injective A := by rintro (_|_) (_|_) <;> simp [A,hvw,hvw.symm]
  have hBI : Injective B := Sum.elim_injective.mpr ⟨a.injective,b.injective,hab⟩
  have hVI (e : (Fin h × Fin t) × Fin (k-1)) := hfree e.1 (pad e.2) (hpad e.2).1 (hpad e.2).2
  have hAB : ∀ u z, A u ≠ B z := by
    rintro (_|_) (r|i)
    · exact (hat r).ne
    · exact hvb i
    · exact hwa r
    · exact (hbt i).ne
  refine {anchor := A, branch := B, route := g, start := fun e ↦ (hg e).2.1,
          finish := fun e ↦ (hg e).2.2, walk := fun e ↦ (hg e).1.1,
          attach := fun z ↦ ?_, inj := Sum.elim_injective.mpr ⟨hAI, ?_, ?_⟩}
  · rcases z with r|i
    · exact hat r
    · exact hbt i
  · refine Sum.elim_injective.mpr ⟨hBI,hII,?_⟩
    rintro (r|i) e
    · exact ((hVI e).2.2.1 r).symm
    · exact ((hVI e).2.2.2 i).symm
  · rintro v (z|e)
    · exact hAB v z
    · cases v
      · exact (hVI e).1.symm
      · exact (hVI e).2.1.symm


open Finset

variable {V : Type*} [Fintype V] {h t j l D : ℕ}

open scoped Classical in
/-- A popular-prefix graph on the exposed terminals of any previously embedded fan gives
an anchored routed copy. The terminal budget includes earlier fan vertices and branch
points as well as all reserved prefix images. -/
theorem exists_routes_of_popular_fan (G : SimpleGraph V) (bound : ℕ → ℕ)
    (v : V) (a : Fin h ↪ V) (f : Node t h l ↪ V)
    (hfv : ∀ u, f u ≠ v) (haf : ∀ r u, a r ≠ f u)
    (hat : ∀ r, G.Adj v (a r)) (hbt : ∀ i, G.Adj (f .root) (f (.base i)))
    (hfan : ∀ i r (k : Fin l), G.Adj (f (Node.path i r k.castSucc)) (f (Node.path i r k.succ)))
    (hD : ∀ q < j, bound q ≤ D)
    (hM : (1+t+t*h*l+1+h+j*(h*t))*j*D^2 ≤ bound j)
    (hpop : ∀ i r, bound j < (fibers (adm G bound j) (a r) (f (Node.path i r (Fin.last l)))).card)
    :
    Nonempty (RectRoutes G h t (j+l)) := by
  classical
  let F : Finset V := insert v (univ.map a)
  have hF : F.card ≤ 1+h := by simpa [F,Nat.add_comm] using card_insert_le v (univ.map a)
  let W : Finset V := univ.map f ∪ F
  let z (c : Fin h × Fin t) := f (Node.path c.2 c.1 (Fin.last l))
  have hW : W.card ≤ 1+t+t*h*l+1+h := by
    have hsize := card_union_le (univ.map f) F
    simp only [card_map,card_univ,Node.card_node] at hsize
    change (univ.map f ∪ F).card ≤ _; omega
  have hmax : (W.card+j*Fintype.card (Fin h × Fin t))*j*D^2 ≤ bound j := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    apply le_trans _ hM
    gcongr 
  obtain ⟨p,hp,hs⟩ := pack_prefixes G bound (fun c : Fin h × Fin t ↦ a c.1) z W hD hmax (fun e ↦ hpop e.2 e.1)
  have hpW (c s) (lo : 0 < s.val) (hi : s.val < j) (H : p c s ∈ W) : False :=
    disjoint_left.mp (hp c).2.2.2 (mem_innerVertices.mpr ⟨s,lo,hi,rfl⟩) H
  obtain ⟨g,hg,hg',hg''⟩ := exists_glued_routes G v a f hfv haf hfan p
    (fun c ↦ (hp c).1) (fun c ↦ (hp c).2.1) (fun c ↦ (hp c).2.2.1)
    (fun c s lo hi ↦ ⟨fun he ↦ hpW _ _ lo hi (by rw [he]; exact mem_union_right _ (mem_insert_self ..)),
      fun r he ↦ hpW _ _ lo hi (by rw [he]; exact mem_union_right _ (mem_insert_of_mem (mem_map.mpr ⟨_,mem_univ r,rfl⟩))),
      fun u he ↦ hpW _ _ lo hi (by rw [he]; exact mem_union_left _ <| mem_map.mpr ⟨_,mem_univ u,rfl⟩)⟩)
    (fun c d hcd s s' lo hi lo' hi' eq ↦ disjoint_left.mp (hs c d hcd)
      (mem_innerVertices.mpr ⟨s,lo,hi,rfl⟩) (mem_innerVertices.mpr ⟨s',lo',hi',eq.symm⟩))
  let b : Fin t ↪ V := ⟨fun i ↦ f (.base i), fun i i' he ↦ Node.base.inj (f.injective he)⟩
  apply Nonempty.intro (rectRoutesOfPointwise v (f .root) a b (hfv _).symm
    (fun r i ↦ haf r _) (fun r ↦ (haf r _).symm) (fun i ↦ (hfv _).symm)
    hat hbt g hg hg' hg'')

open scoped Classical in
/-- A nonempty bipartite core of sufficiently large minimum degree, whose `S` side is
popular to every left branch point, yields the desired complete anchored subdivision.
The right anchor and branches are chosen in the construction. -/
theorem exists_routes_of_core (G : SimpleGraph V) (bound : ℕ → ℕ) (S Z : Finset V)
    (v : V) (a : Fin h ↪ V) (hat : ∀ r, G.Adj v (a r))
    (hs : S.Nonempty) (hz : Z.Nonempty)
    (hSZ : ∀ x ∈ S, 1+t+t*h*l+1+h ≤ (Z.filter (G.Adj x)).card)
    (hZS : ∀ x ∈ Z, 1+t+t*h*l+1+h ≤ (S.filter (G.Adj x)).card)
    (hD : ∀ q < j, bound q ≤ D)
    (hM : (1+t+t*h*l+1+h+j*(h*t))*j*D^2 ≤ bound j)
    (hpop : ∀ r y, y ∈ S → bound j < (fibers (adm G bound j) (a r) y).card)
    :
    Nonempty (RectRoutes G h t (j+l)) := by
  classical
  let F : Finset V := insert v (univ.map a)
  have hF : F.card ≤ 1+h := by simpa [F,Nat.add_comm] using card_insert_le v (univ.map a)
  have hSZ' : ∀ x ∈ S, 1+t+t*h*l+F.card ≤ (Z.filter (G.Adj x)).card :=
    fun x hx ↦ (show 1+t+t*h*l+F.card ≤ 1+t+t*h*l+1+h by omega).trans (hSZ x hx)
  have hZS' : ∀ x ∈ Z, 1+t+t*h*l+F.card ≤ (S.filter (G.Adj x)).card :=
    fun x hx ↦ (show 1+t+t*h*l+F.card ≤ 1+t+t*h*l+1+h by omega).trans (hZS x hx)
  have hroot : F.card < (if Even l then Z else S).card := by
    split
    · obtain ⟨x,hx⟩ := hs
      have := (hSZ' x hx).trans (card_filter_le Z _); omega
    · obtain ⟨z,hz⟩ := hz
      have := (hZS' z hz).trans (card_filter_le S _); omega
  obtain ⟨w,hw,hwf⟩ := exists_mem_notMem_of_card_lt_card hroot
  obtain ⟨f,hfw,hf,hbt,hfan,hterm⟩ := exists_fan (t:=t) (h:=h) (l:=l) G S Z F hSZ' hZS' w hw hwf
  have haf : ∀ r u, a r ≠ f u := by
    intro r u eq
    apply hf u
    exact mem_insert_of_mem (mem_map.mpr ⟨r,mem_univ _,eq⟩)
  have hfv : ∀ u, f u ≠ v := fun u h' ↦ hf u (h' ▸ mem_insert_self ..)
  exact exists_routes_of_popular_fan G bound v a f hfv haf hat (fun i ↦ hfw ▸ hbt i) hfan hD hM
    (fun i r ↦ hpop _ _ (hterm i r))

end Erdos571.Tail
