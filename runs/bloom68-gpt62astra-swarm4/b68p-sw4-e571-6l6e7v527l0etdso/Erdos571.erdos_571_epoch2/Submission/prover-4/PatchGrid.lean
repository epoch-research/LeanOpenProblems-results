import Submission.LightDefs

/-!
# Packing a complete grid in a rich patch

Reserve the anchors and both vertex classes for the entire construction. In a
finite induction on the grid edges, additionally forbid all interiors chosen
so far. A boundary vertex then determines its role, and an interior vertex
determines both its route and its position on that route.
-/

namespace Erdos571.Anchor

universe u

variable {V : Type u}

private def Inside {k : ℕ} (i : Fin (k + 2 + 1)) : Prop := 2 ≤ i.val ∧ i.val ≤ k

private noncomputable def footprint {k : ℕ} (p : Seq V (k + 2)) : Finset V := by
  classical
  exact (Finset.univ.filter Inside).image p

private lemma mem_footprint {k : ℕ} {p : Seq V (k + 2)} {x : V} :
    x ∈ footprint p ↔ ∃ i, Inside i ∧ p i = x := by
  classical
  simp [footprint]

private lemma card_footprint {k : ℕ} (hk : 0 < k) (p : Seq V (k + 2)) :
    (footprint p).card ≤ k - 1 := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let I := Finset.univ.filter (Inside (k := l + 1))
  calc
    (footprint p).card ≤ I.card := Finset.card_image_le
    _ ≤ (Finset.range l).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin (l+1+2+1) => i.val - 2)
      · intro i hi
        obtain ⟨h₂, hle⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (show i.val - 2 < l by omega)
      · intro i hi j hj hij
        have h₂ := (Finset.mem_filter.mp hi).2.1
        have h₂' := (Finset.mem_filter.mp hj).2.1
        exact Fin.ext (by dsimp at hij; omega)
    _ = _ := by simp

private lemma outside_cases {k : ℕ} {i : Fin (k + 2 + 1)} (hi : ¬Inside i) :
    i = 0 ∨ i = leftIx k ∨ i = rightIx k ∨ i = Fin.last (k + 2) := by
  simp only [Fin.ext_iff, Fin.val_zero, leftIx, rightIx, Fin.val_last]
  unfold Inside at hi
  omega

/-- The data of one extended route, before accounting for any other routes. -/
private structure GridRoute (G : SimpleGraph V) (k : ℕ) (z w : V) (e : V × V)
    (p : Seq V (k + 2)) : Prop where
  walk : Walking G p
  inj : Function.Injective p
  start : p 0 = z
  finish : p (Fin.last (k + 2)) = w
  left : p (leftIx k) = e.1
  right : p (rightIx k) = e.2

/-- Prepend and append the two anchors. Only the strict interior of the given
clean path is in the footprint of the extended route. -/
private theorem extendClean {G : SimpleGraph V} {k : ℕ} {z w : V} {e : V × V} {T : Finset V}
    (hzw : z ≠ w) (hx : e.1 ≠ w ∧ G.Adj z e.1) (hy : e.2 ≠ z ∧ G.Adj w e.2)
    (hzT : z ∈ T) (hwT : w ∈ T) (hc : Clean G k e.1 e.2 T) :
    ∃ p : Seq V (k + 2), GridRoute G k z w e p ∧ Disjoint (footprint p) T := by
  obtain ⟨q, hwalk, hinj, h0, hl, ha⟩ := hc
  have fresh (i : Fin (k + 1)) : q i ≠ z ∧ q i ≠ w := by
    by_cases hi : i = 0
    · simpa only [hi, h0] using And.intro hx.2.ne' hx.1
    by_cases hi' : i = Fin.last k
    · simpa only [hi', hl] using And.intro hy.1 hy.2.ne'
    exact ⟨fun he => ha i hi hi' (he ▸ hzT), fun he => ha i hi hi' (he ▸ hwT)⟩
  let v : Seq V (k + 1) := Fin.cons z q
  let p : Seq V (k + 2) := Fin.snoc v w
  have middle (i : Fin (k + 1)) : p i.succ.castSucc = q i := by
    simp only [p, v, Fin.snoc_castSucc, Fin.cons_succ]
  have vw : Walking G v := by
    intro j
    induction j using Fin.cases with
    | zero => simpa [v, h0] using hx.2
    | succ i => simpa only [v, Fin.castSucc_succ, Fin.cons_succ] using hwalk i
  have pw : Walking G p := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa [p, v, hl] using hy.2.symm
    | cast i => simpa only [p, Fin.succ_castSucc, Fin.snoc_castSucc] using vw i
  have vi : Function.Injective v := Fin.cons_injective_iff.mpr
    ⟨by rintro ⟨i, hi⟩; exact (fresh i).1 hi, hinj⟩
  have pi : Function.Injective p := by
    apply Fin.snoc_injective_iff.mpr
    refine ⟨vi, ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact hzw hi
    | succ j => exact (fresh j).2 hi
  refine ⟨p, ⟨pw, pi, ?_, ?_, (middle 0).trans h0, (middle (Fin.last k)).trans hl⟩, ?_⟩
  · simp [p, v]
  · simp [p]
  · refine Finset.disjoint_left.mpr ?_
    intro x hmem
    obtain ⟨i, ⟨hi₂, hik⟩, rfl⟩ := mem_footprint.mp hmem
    let j : Fin (k + 1) := ⟨i.val - 1, by omega⟩
    have heq : j.succ.castSucc = i := Fin.ext (by dsimp [j]; omega)
    rw [← heq, middle]
    apply ha
    · intro hj
      have := congrArg Fin.val hj
      dsimp [j] at this
      omega
    · intro hj
      have := congrArg Fin.val hj
      dsimp [j] at this
      omega

/-- Greedy choice of objects with disjoint finite footprints. For a new object
we only need to forbid the union of the footprints of the current choices. -/
private theorem chooseDisjoint {ι β U : Type*} (s : Finset ι) (b₀ : β) (good : ι → β → Prop)
    (foot : β → Finset U) (d : ℕ) (hsz : ∀ b, (foot b).card ≤ d)
    (hchoose : ∀ a ∈ s, ∀ T : Finset U, T.card ≤ s.card * d →
      ∃ b, good a b ∧ Disjoint (foot b) T) :
    ∃ f : ι → β, (∀ a ∈ s, good a (f a)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (foot (f i)) (foot (f j)) := by
  classical
  suffices sub : ∀ t : Finset ι, t ⊆ s → ∃ f : ι → β, (∀ a ∈ t, good a (f a)) ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (foot (f i)) (foot (f j)) from sub s (Finset.Subset.refl _)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => b₀, by simp⟩
  | @insert a t ha ih =>
    intro hsub
    obtain ⟨haS, htS⟩ := Finset.insert_subset_iff.mp hsub
    obtain ⟨f, hf, hfdis⟩ := ih htS
    let T := t.biUnion (fun i => foot (f i))
    have hT : T.card ≤ s.card * d :=
      (Finset.card_biUnion_le_card_mul t _ d (fun i _ => hsz (f i))).trans
        (Nat.mul_le_mul_right d (Finset.card_le_card htS))
    obtain ⟨b, hb, hdis⟩ := hchoose a haS T hT
    let g := Function.update f a b
    have ga : g a = b := Function.update_self ..
    have gold {i} (hi : i ∈ t) : g i = f i :=
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) ..
    have apart {i} (hi : i ∈ t) : Disjoint (foot b) (foot (f i)) :=
      hdis.mono_right (Finset.subset_biUnion_of_mem (fun j => foot (f j)) hi)
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rwa [ga]
      · rw [gold hi]; exact hf _ hi
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hit
      · have hj' := Finset.mem_of_mem_insert_of_ne hj hij.symm
        rw [ga, gold hj']; exact apart hj'
      · rcases Finset.mem_insert.mp hj with rfl | hjt
        · rw [ga, gold hit]; exact (apart hit).symm
        · rw [gold hit, gold hjt]; exact hfdis i hit j hjt hij

private noncomputable def reserve (z w : V) (A B : Finset V) : Finset V := by
  classical
  exact insert z (insert w (A ∪ B))

/-- Choose one extended route per grid edge with all footprints disjoint, both
from the reserve and from each other. The host need not be finite. -/
private theorem selectGrid {G : SimpleGraph V} {k h : ℕ} {z w : V} {A B : Finset V}
    (hk : 0 < k) (hzw : z ≠ w) (hA : A.card = h) (hB : B.card = h)
    (hleft : ∀ x ∈ A, x ≠ w ∧ G.Adj z x) (hright : ∀ y ∈ B, y ≠ z ∧ G.Adj w y)
    (hrich : ∀ x ∈ A, ∀ y ∈ B, Rich G k ((k-1)*h*h + 2*h + 2) x y) :
    ∃ f : V × V → Seq V (k + 2),
      (∀ e ∈ (A ×ˢ B), GridRoute G k z w e (f e) ∧ Disjoint (footprint (f e)) (reserve z w A B)) ∧
      ∀ e ∈ (A ×ˢ B), ∀ e' ∈ (A ×ˢ B), e ≠ e' → Disjoint (footprint (f e)) (footprint (f e')) := by
  classical
  let R := reserve z w A B
  have hR : R.card ≤ 2*h+2 := by
    have hu := Finset.card_union_le A B
    have hw := Finset.card_insert_le w (A ∪ B)
    have hz := Finset.card_insert_le z (insert w (A ∪ B))
    change (insert z (insert w (A ∪ B))).card ≤ 2*h+2
    omega
  refine chooseDisjoint (A ×ˢ B) (fun _ => z)
    (fun e p => GridRoute G k z w e p ∧ Disjoint (footprint p) R) footprint (k-1) (card_footprint hk) ?_
  intro e he T hT
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp he
  have hcard : (A ×ˢ B).card * (k-1) = (k-1)*h*h := by
    rw [Finset.card_product, hA, hB]; ac_rfl
  have bound : (R ∪ T).card ≤ (k-1)*h*h + 2*h + 2 := by
    have := Finset.card_union_le R T
    omega
  obtain ⟨p, hp, hclean⟩ := extendClean hzw (hleft _ hx) (hright _ hy)
    (Finset.mem_union_left T (by simp [R, reserve])) (Finset.mem_union_left T (by simp [R, reserve]))
    (hrich _ hx _ hy _ bound)
  exact ⟨p, ⟨hp, hclean.mono_right Finset.subset_union_left⟩, hclean.mono_right Finset.subset_union_right⟩

/-- Boundary values have a fixed slot on every route. Interior values belong
to one footprint only, where their slot is unique by route injectivity. -/
private theorem packedGrid [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {z w : V} {A B : Finset V}
    (hzw : z ≠ w) (hAB : Disjoint A B)
    (hleft : ∀ x ∈ A, x ≠ w ∧ G.Adj z x) (hright : ∀ y ∈ B, y ≠ z ∧ G.Adj w y)
    (f : V × V → Seq V (k + 2))
    (hf : ∀ e ∈ A ×ˢ B, GridRoute G k z w e (f e) ∧ Disjoint (footprint (f e)) (reserve z w A B))
    (hd : ∀ e ∈ A ×ˢ B, ∀ e' ∈ A ×ˢ B, e ≠ e' → Disjoint (footprint (f e)) (footprint (f e'))) :
    PackedRoutes G k z w ((A ×ˢ B).image f) := by
  let slot (v : V) := if v = z then 0 else if v = w then k+2 else if v ∈ A then 1 else k+1
  have exterior {e} (he : e ∈ A ×ˢ B) {i} (hi : ¬Inside i) :
      f e i ∈ reserve z w A B ∧ slot (f e i) = i.val := by
    have hr := (hf _ he).1
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp he
    obtain ⟨hxw, hzx⟩ := hleft _ hA
    obtain ⟨hyz, hwy⟩ := hright _ hB
    rcases outside_cases hi with rfl | rfl | rfl | rfl
    · simp [reserve, slot, hr.start]
    · rw [hr.left]; simp [reserve, slot, hxw, hzx.ne', hA]
    · rw [hr.right]; simp [reserve, slot, hyz, hwy.ne', hB, Finset.disjoint_right.mp hAB hB]
    · simp [reserve, slot, hr.finish, hzw.symm]
  have hit {e e'} (he : e ∈ A ×ˢ B) (he' : e' ∈ A ×ˢ B) {i j} (hi : Inside i)
      (eq : f e i = f e' j) : e = e' := by
    have hm : f e i ∈ footprint (f e) := mem_footprint.mpr ⟨i, hi, rfl⟩
    by_contra hne
    by_cases hj : Inside j
    · exact Finset.disjoint_left.mp (hd _ he _ he' hne) hm (mem_footprint.mpr ⟨j, hj, eq.symm⟩)
    · exact Finset.disjoint_left.mp (hf _ he).2 hm (eq ▸ (exterior he' hj).1)
  have pair {e} (he : e ∈ A ×ˢ B) : (f e (leftIx k), f e (rightIx k)) = e :=
    Prod.ext (hf _ he).1.left (hf _ he).1.right
  constructor
  · intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact (hf _ he).1.walk
  · intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hf _ he).1.start, (hf _ he).1.finish⟩
  · intro p hp q hq i j hij
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hq
    by_cases hi : Inside i
    · obtain rfl := hit he he' hi hij
      exact (hf _ he).1.inj hij
    by_cases hj : Inside j
    · obtain rfl := hit he' he hj hij.symm
      exact (hf _ he').1.inj hij
    exact Fin.ext ((exterior he hi).2.symm.trans ((congrArg slot hij).trans (exterior he' hj).2))
  · intro i h₂ hk p hp q hq h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hq
    exact congrArg f (hit he he' ⟨h₂, hk⟩ h)
  · intro p hp q hq h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hq
    exact congrArg f ((pair he).symm.trans (h.trans (pair he')))

/-- A rich patch supplies packed representatives of all edges of a complete
`h` by `h` grid, with a forbidden-set budget uniform in the host graph. -/
theorem patch_grid (k h : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∀ {V : Type u} (G : SimpleGraph V), Patch G k h M →
      ∃ (z w : V) (A B : Finset V) (P : Finset (Seq V (k+2))),
        z ≠ w ∧ h = A.card ∧ h = B.card ∧ Disjoint A B ∧
        (∀ x ∈ A, x ≠ w ∧ G.Adj z x) ∧ (∀ y ∈ B, y ≠ z ∧ G.Adj w y) ∧
        PackedRoutes G k z w P ∧
        ∀ x ∈ A, ∀ y ∈ B, ∃ p ∈ P, p (leftIx k) = x ∧ p (rightIx k) = y := by
  refine ⟨(k-1)*h*h + 2*h + 2, ?_⟩
  intro V G H
  classical
  obtain ⟨z, w, X, Y, hzw, hX, hY, hXY, hZ, hW, hrich⟩ := H
  obtain ⟨A, hAX, hA⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨B, hBY, hB⟩ := Finset.exists_subset_card_eq hY
  have hAB := hXY.mono hAX hBY
  have hleft (x) (hx : x ∈ A) := hZ x (hAX hx)
  have hright (y) (hy : y ∈ B) := hW y (hBY hy)
  obtain ⟨f, hgood, hdis⟩ := selectGrid hk hzw hA hB hleft hright
    (fun x hx y hy => hrich x (hAX hx) y (hBY hy))
  refine ⟨z, w, A, B, (A ×ˢ B).image f, hzw, hA.symm, hB.symm, hAB, hleft, hright,
    packedGrid hzw hAB hleft hright f hgood hdis, ?_⟩
  intro x hx y hy
  have he : (x, y) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨hx, hy⟩
  exact ⟨f (x, y), Finset.mem_image_of_mem _ he, (hgood _ he).1.left, (hgood _ he).1.right⟩

end Erdos571.Anchor
