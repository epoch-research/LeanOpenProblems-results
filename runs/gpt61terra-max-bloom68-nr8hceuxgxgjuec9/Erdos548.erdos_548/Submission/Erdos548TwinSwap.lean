import Submission.Erdos548TwinHall

/-!
Elementary swaps in a rooted tree core whose leaf image is universal on the
used vertices. These lemmas are independent of the supplied specification.
-/

open SimpleGraph Erdos548TwinHall Erdos548SimultaneousLeaves Erdos548GroupedLeaves
open Erdos548ClosedNeighborhood
open scoped Classical

namespace Erdos548TwinSwap

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

variable {X W : Type*} [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W]

/-- Swap a leaf of an embedded core with another core vertex, provided the
leaf image is universal on the core and the new leaf image sees its parent. -/
theorem swap_core_leaf (R : SimpleGraph X) (G : SimpleGraph W)
    [DecidableRel R.Adj] [DecidableRel G.Adj] (f : R.Copy G)
    (leaf neighbor x : X)
    (hleaf : R.Adj leaf neighbor ∧ ∀ z, R.Adj leaf z → z = neighbor)
    (hx : x ≠ leaf)
    (huniversal : ∀ y, y ≠ leaf → G.Adj (f leaf) (f y))
    (hnew : x = neighbor ∨ G.Adj (f x) (f neighbor)) :
    ∃ g : R.Copy G, g leaf = f x ∧ g x = f leaf ∧
      ∀ z, z ≠ leaf → z ≠ x → g z = f z := by
  classical
  let g : X → W := fun z => Equiv.swap (f leaf) (f x) (f z)
  have hgl : g leaf = f x := by simp [g]
  have hgx : g x = f leaf := by simp [g]
  have hgo (z : X) (hzl : z ≠ leaf) (hzx : z ≠ x) : g z = f z := by
    exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne hzl) (f.injective.ne hzx)
  have hginj : Function.Injective g := (Equiv.swap (f leaf) (f x)).injective.comp f.injective
  have hmap : ∀ a b, R.Adj a b → G.Adj (g a) (g b) := by
    intro a b hab
    by_cases ha : a = leaf
    · subst a
      have hb : b = neighbor := hleaf.2 b hab
      subst b
      rw [hgl]
      by_cases hxn : x = neighbor
      · subst x
        rw [hgx]
        exact (f.toHom.map_rel hleaf.1).symm
      · rw [hgo neighbor hleaf.1.ne' (Ne.symm hxn)]
        exact hnew.resolve_left hxn
    · by_cases hb : b = leaf
      · subst b
        have ha' : a = neighbor := hleaf.2 a hab.symm
        subst a
        rw [hgl]
        by_cases hxn : x = neighbor
        · subst x
          rw [hgx]
          exact f.toHom.map_rel hleaf.1
        · rw [hgo neighbor hleaf.1.ne' (Ne.symm hxn)]
          exact (hnew.resolve_left hxn).symm
      · by_cases hax : a = x
        · subst a
          have hbx : b ≠ x := hab.ne'
          rw [hgx,hgo b hb hbx]
          exact huniversal b hb
        · by_cases hbx : b = x
          · subst b
            rw [hgo a ha hax,hgx]
            exact (huniversal a ha).symm
          · rw [hgo a ha hax,hgo b hb hbx]
            exact f.toHom.map_rel hab
  let copy : R.Copy G := ⟨⟨g,by intro a b h; exact hmap a b h⟩,hginj⟩
  refine ⟨copy,?_,?_,?_⟩
  · change g leaf = f x
    exact hgl
  · change g x = f leaf
    exact hgx
  · intro z hz1 hz2
    change g z = f z
    exact hgo z hz1 hz2

/-- Replace the image of a core leaf by a spare host vertex adjacent to the
image of its unique core neighbor. -/
theorem replace_core_leaf_by_spare (R : SimpleGraph X) (G : SimpleGraph W)
    [DecidableRel R.Adj] [DecidableRel G.Adj] (f : R.Copy G)
    (leaf neighbor : X) (spare : W)
    (hleaf : R.Adj leaf neighbor ∧ ∀ z, R.Adj leaf z → z = neighbor)
    (hspare : ∀ z, f z ≠ spare) (hadj : G.Adj spare (f neighbor)) :
    ∃ g : R.Copy G, g leaf = spare ∧ ∀ z, z ≠ leaf → g z = f z := by
  classical
  let g : X → W := fun z => Equiv.swap (f leaf) spare (f z)
  have hgl : g leaf = spare := by simp [g]
  have hgo (z : X) (hz : z ≠ leaf) : g z = f z := by
    exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne hz) (hspare z)
  have hginj : Function.Injective g := (Equiv.swap (f leaf) spare).injective.comp f.injective
  have hmap : ∀ a b, R.Adj a b → G.Adj (g a) (g b) := by
    intro a b hab
    by_cases ha : a = leaf
    · subst a
      have hb : b = neighbor := hleaf.2 b hab
      subst b
      rw [hgl,hgo neighbor hleaf.1.ne']
      exact hadj
    · by_cases hb : b = leaf
      · subst b
        have ha' : a = neighbor := hleaf.2 a hab.symm
        subst a
        rw [hgo neighbor hleaf.1.ne',hgl]
        exact hadj.symm
      · rw [hgo a ha,hgo b hb]
        exact f.toHom.map_rel hab
  let copy : R.Copy G := ⟨⟨g,by intro a b h; exact hmap a b h⟩,hginj⟩
  refine ⟨copy,?_,?_⟩
  · change g leaf = spare
    exact hgl
  · intro z hz
    change g z = f z
    exact hgo z hz

/-- If every rooted core copy fails Hall, swapping a core leaf forces every
occupied vertex other than the high root to have the same closed neighborhood.
The conclusion is a near-clique obstruction, valid for arbitrary finite cores. -/
theorem rooted_hall_forces_twin_core {I : Type*} [Fintype I] [DecidableEq I]
    (R : SimpleGraph X) (G : SimpleGraph W) [DecidableRel R.Adj] [DecidableRel G.Adj]
    (parent : I → X) (hp : Function.Injective parent) (special leafIndex : I)
    (hls : leafIndex ≠ special) (r : X)
    (hleaf : R.Adj (parent leafIndex) r ∧
      ∀ z, R.Adj (parent leafIndex) z → z = r)
    (hrroot : r ≠ parent special)
    (hX : 0 < Fintype.card X) (hI : 3 ≤ Fintype.card I)
    (hmin : ∀ w, Fintype.card X + Fintype.card I - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card X + Fintype.card I - 1 ≤ G.degree high)
    (hfree : ∀ g : R.Copy G, g (parent special) = high →
      ¬ ∃ e : I → W, Function.Injective e ∧
        ∀ i, e i ∈ (unused g).filter (G.Adj (g (parent i))))
    (f : R.Copy G) (hfroot : f (parent special) = high) :
    ∃ S : Finset W,
      S.card = Fintype.card X + Fintype.card I - 2 ∧ high ∈ S ∧
      Finset.univ.image f ⊆ S ∧
      (∀ x, x ≠ parent special → closedNeighbors G (f x) = S) ∧
      ∀ z ∈ S, z ≠ high → closedNeighbors G z = S := by
  classical
  let root := parent special
  let leaf := parent leafIndex
  have hleafroot : leaf ≠ root := hp.ne hls
  have hrleaf : r ≠ leaf := hleaf.1.ne'
  have hthird : ∃ j : I, j ≠ special ∧ j ≠ leafIndex := by
    let P : Finset I := {special,leafIndex}
    have hPcard : P.card = 2 := by simp [P,Ne.symm hls]
    have hlarge : P.card < (Finset.univ : Finset I).card := by
      rw [hPcard,Finset.card_univ]
      omega
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlarge
    simp only [P,Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    exact ⟨j,hj.1,hj.2⟩
  obtain ⟨j,hjs,hjl⟩ := hthird
  have oracle (g : R.Copy G) (hgroot : g root = high) :
      ∃ a : W, G.degree a = Fintype.card X + Fintype.card I - 3 ∧
        Finset.univ.image g ⊆ closedNeighbors G a ∧
        (∀ i, i ≠ special → closedNeighbors G (g (parent i)) = closedNeighbors G a) ∧
        Fintype.card I - 1 ≤
          (lowTwinClass G (Fintype.card X + Fintype.card I - 3) a).card := by
    have hghigh : Fintype.card X + Fintype.card I - 1 ≤ G.degree (g (parent special)) := by
      change Fintype.card X + Fintype.card I - 1 ≤ G.degree (g root)
      rw [hgroot]
      exact hhigh
    apply hall_failure_forces_common_closed G g g.injective parent hp special hX hI hmin hghigh
    exact hfree g hgroot
  obtain ⟨a,hdeg,himage,hother,_⟩ := oracle f hfroot
  let S : Finset W := closedNeighbors G a
  have hScard : S.card = Fintype.card X + Fintype.card I - 2 := by
    have hh := closedNeighbors_card G a
    change S.card = G.degree a + 1 at hh
    omega
  have hfS (x : X) : f x ∈ S := himage (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have hhighS : high ∈ S := by rw [← hfroot]; exact hfS root
  have hclosedparent (i : I) (hi : i ≠ special) :
      closedNeighbors G (f (parent i)) = S := hother i hi
  have hclosedleaf : closedNeighbors G (f leaf) = S := hclosedparent leafIndex hls
  have huniv : ∀ y, y ≠ leaf → G.Adj (f leaf) (f y) := by
    intro y hy
    have hh := hfS y
    rw [← hclosedleaf] at hh
    have hh' : f y = f leaf ∨ G.Adj (f leaf) (f y) := by simpa [closedNeighbors] using hh
    rcases hh' with he | hadj
    · exact (hy (f.injective he)).elim
    · exact hadj
  have hclosedj : closedNeighbors G (f (parent j)) = S := hclosedparent j hjs
  have hrclosed : closedNeighbors G (f r) = S := by
    by_cases hex : ∃ i : I, i ≠ special ∧ parent i = r
    · obtain ⟨i,hi,hir⟩ := hex
      simpa [hir] using hclosedparent i hi
    · have hjr : parent j ≠ r := by
        intro he
        exact hex ⟨j,hjs,he⟩
      obtain ⟨g,hgleaf,hgr,hgo⟩ := swap_core_leaf R G f leaf r r hleaf hrleaf huniv (Or.inl rfl)
      have hgroot : g root = high := by
        rw [hgo root (Ne.symm hleafroot) (Ne.symm hrroot)]
        exact hfroot
      obtain ⟨a',_,_,hother',_⟩ := oracle g hgroot
      have heq : closedNeighbors G (g leaf) = closedNeighbors G (g (parent j)) := by
        have h1 := hother' leafIndex hls
        have h2 := hother' j hjs
        exact h1.trans h2.symm
      have hgj : g (parent j) = f (parent j) := by
        apply hgo
        · exact hp.ne hjl
        · exact hjr
      rw [hgleaf,hgj,hclosedj] at heq
      exact heq
  have hallcore (x : X) (hxroot : x ≠ root) : closedNeighbors G (f x) = S := by
    by_cases hex : ∃ i : I, i ≠ special ∧ parent i = x
    · obtain ⟨i,hi,hix⟩ := hex
      simpa [hix] using hclosedparent i hi
    · by_cases hxr : x = r
      · simpa [hxr] using hrclosed
      · have hxleaf : x ≠ leaf := by
          intro he
          exact hex ⟨leafIndex,hls,he.symm⟩
        have hjx : parent j ≠ x := by
          intro he
          exact hex ⟨j,hjs,he⟩
        have hfxr : G.Adj (f x) (f r) := by
          have hxS := hfS x
          rw [← hrclosed] at hxS
          have hh : f x = f r ∨ G.Adj (f r) (f x) := by
            simpa [closedNeighbors] using hxS
          rcases hh with he | hadj
          · exact (hxr (f.injective he)).elim
          · exact hadj.symm
        obtain ⟨g,hgleaf,_,hgo⟩ :=
          swap_core_leaf R G f leaf r x hleaf hxleaf huniv (Or.inr hfxr)
        have hgroot : g root = high := by
          rw [hgo root (Ne.symm hleafroot) (Ne.symm hxroot)]
          exact hfroot
        obtain ⟨a',_,_,hother',_⟩ := oracle g hgroot
        have heq : closedNeighbors G (g leaf) = closedNeighbors G (g (parent j)) := by
          have h1 := hother' leafIndex hls
          have h2 := hother' j hjs
          exact h1.trans h2.symm
        have hgj : g (parent j) = f (parent j) := by
          apply hgo
          · exact hp.ne hjl
          · exact hjx
        rw [hgleaf,hgj,hclosedj] at heq
        exact heq
  have hallS (z : W) (hzS : z ∈ S) (hzhigh : z ≠ high) : closedNeighbors G z = S := by
    by_cases hzimage : z ∈ Finset.univ.image f
    · obtain ⟨x,_,hxz⟩ := Finset.mem_image.mp hzimage
      have hxroot : x ≠ root := by
        intro he
        subst x
        exact hzhigh (hxz.symm.trans hfroot)
      rw [← hxz]
      exact hallcore x hxroot
    · have hspare : ∀ x, f x ≠ z := by
        intro x he
        apply hzimage
        exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,he⟩
      have hzr : G.Adj z (f r) := by
        have hh := hzS
        rw [← hrclosed] at hh
        have hh' : z = f r ∨ G.Adj (f r) z := by simpa [closedNeighbors] using hh
        rcases hh' with he | hadj
        · exact (hspare r he.symm).elim
        · exact hadj.symm
      obtain ⟨g,hgleaf,hgo⟩ := replace_core_leaf_by_spare R G f leaf r z hleaf hspare hzr
      have hgroot : g root = high := by
        rw [hgo root (Ne.symm hleafroot)]
        exact hfroot
      obtain ⟨a',_,_,hother',_⟩ := oracle g hgroot
      have heq : closedNeighbors G (g leaf) = closedNeighbors G (g (parent j)) := by
        exact (hother' leafIndex hls).trans (hother' j hjs).symm
      have hgj : g (parent j) = f (parent j) := hgo (parent j) (hp.ne hjl)
      rw [hgleaf,hgj,hclosedj] at heq
      exact heq
  exact ⟨S,hScard,hhighS,himage,hallcore,hallS⟩

#print axioms swap_core_leaf
#print axioms replace_core_leaf_by_spare
#print axioms rooted_hall_forces_twin_core

end Erdos548TwinSwap
