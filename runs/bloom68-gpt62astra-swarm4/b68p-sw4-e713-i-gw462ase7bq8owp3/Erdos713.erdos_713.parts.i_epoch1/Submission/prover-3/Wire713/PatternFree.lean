import Submission.Wire713.Pattern
import Submission.Wire713.PlaneQuad

/-!
# Excluding the expanded pattern from the affine blow-up

The second coordinates of a copy can distinguish at most `s r` labels at one
projected point. Each rooted book forces `r` additional labels to the root's
point. This forces agreement along wires; then the guard and flag bundles
let us recover the forbidden affine projection of the original diagram.
-/

namespace Wire713

open SimpleGraph

section Projection

variable {r : ℕ} {K : Type*} [Field K] (f : (X r).Copy (affineBlow K (s r)))

private abbrev loc (v : XVert r) : K × K := (f v).1
private abbrev midLoc (m : Mid r) := loc f (.old (.mid m))
private abbrev portLoc (v : Port r) := loc f (.old (.port v))
private abbrev tabLoc (v : Tab r) := loc f (.old (.tab v))

private theorem arc_inc {u v : XVert r} (h : XArc r u v) : ib (loc f u) (loc f v) :=
  (show (affineBlow K (s r)).Adj (f u) (f v) from
    f.toHom.map_rel' (show (X r).Adj u v from Or.inl h)).2

private theorem old_inc {u v : SkVert r} (h : SkArc r u v) :
    ib (loc f (.old u)) (loc f (.old v)) := arc_inc f (.old h)

/-- Every family of distinct labels in one bag injects into its sheet indices.
Only the label family, not the ambient field, needs to be finite. -/
private theorem bag_bound {ι : Type*} [Fintype ι] (g : ι → XVert r) (hg : Function.Injective g)
    {z : K × K} (hz : ∀ i, loc f (g i) = z) : Fintype.card ι ≤ s r := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (fun i ↦ (f (g i)).2) (by
      intro i j hij
      exact hg (f.injective (Prod.ext ((hz i).trans (hz j).symm) hij)))

/-- A page and the root-center edge make an incidence quadrilateral, so at
least one of its pairs of opposite corners has the same projection. -/
private theorem page_repeat (m : Mid r) (i : Fin (t r)) :
    loc f (.a m i) = loc f (.center m) ∨ loc f (.b m i) = midLoc f m := by
  by_cases h : loc f (.a m i) = loc f (.center m)
  · exact Or.inl h
  · exact Or.inr (ib_unique_join h (arc_inc f (.page m i)) (ib_symm (arc_inc f (.finish m i)))
        (ib_symm (arc_inc f (.start m i))) (ib_symm (arc_inc f (.root m))))

/-- Besides the root itself, its bag contains `r` distinct B-labels of this book. -/
private theorem book_load (m : Mid r) : ∃ e : Fin r ↪ Fin (t r),
    ∀ i, loc f (.b m (e i)) = midLoc f m := by
  classical
  let P (i : Fin (t r)) := loc f (.a m i) = loc f (.center m)
  let C := Finset.univ.filter P
  let D := Finset.univ.filter fun i ↦ ¬ P i
  let label : Option C → XVert r
    | none => .center m
    | some i => .a m i.val
  have hinj : Function.Injective label := by
    rintro (_ | i) (_ | j) h
    · rfl
    · cases h
    · cases h
    · apply congrArg some
      exact Subtype.ext (Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj h))))
  have hc : C.card + 1 ≤ s r := by
    have h := bag_bound f label hinj (z := loc f (.center m)) (by
      rintro (_ | i)
      · rfl
      · exact (Finset.mem_filter.mp i.prop).2)
    simpa only [Fintype.card_option, Fintype.card_coe] using h
  have ht : C.card + D.card = t r := by
    simp only [C, D, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have ht' : t r = s r + r - 1 := rfl
  have hd : r ≤ D.card := by omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin r) (s := D)
    (by simpa only [Fintype.card_fin] using hd)
  exact ⟨e, fun i ↦ (page_repeat f m (e i)).resolve_left
    ((Finset.mem_filter.mp (he (Set.mem_range_self i))).2)⟩

/-- Distinct port loci would put all `r` middles of this wire at their unique
join, requiring `r * (r + 1)` sheets in a bag of size `r²`. -/
private theorem wire_eq (hr : 10 ≤ r) (w : Wire r) :
    portLoc f (nextPort w) = portLoc f (ref w.1) := by
  by_contra h
  let base : Fin r := ⟨0, by omega⟩
  have same (i : Fin r) : midLoc f (w, i) = midLoc f (w, base) :=
    ib_unique_join h (ib_symm (old_inc f (.wireS (w, i)))) (ib_symm (old_inc f (.wire0 (w, i))))
      (ib_symm (old_inc f (.wireS (w, base)))) (ib_symm (old_inc f (.wire0 (w, base))))
  choose e he using fun i : Fin r ↦ book_load f (w, i)
  let label : Fin r × Option (Fin r) → XVert r
    | (i, none) => .old (.mid (w, i))
    | (i, some k) => .b (w, i) (e i k)
  have hinj : Function.Injective label := by
    rintro ⟨i, _ | k⟩ ⟨j, _ | l⟩ hh
    · obtain rfl : i = j := congrArg Prod.snd (Sum.inr.inj (Sum.inl.inj hh))
      rfl
    · cases hh
    · cases hh
    · obtain rfl : i = j := congrArg (fun q ↦ q.1.2) (Sum.inr.inj hh)
      have hkl : e i k = e i l := Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj hh)))
      rw [(e i).injective hkl]
  have hb := bag_bound f label hinj (z := midLoc f (w, base)) (by
    rintro ⟨i, _ | k⟩
    · exact same i
    · exact (he i k).trans (same i))
  have hsize : r * (r + 1) ≤ r ^ 2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, s] using hb
  nlinarith

private theorem group_eq (hr : 10 ≤ r) (g : Group r) (k : Fin (more r g + 1)) :
    portLoc f ⟨g, k⟩ = portLoc f (ref g) := by
  cases k using Fin.cases with
  | zero => rfl
  | succ k => exact wire_eq f hr ⟨g, k⟩

open scoped Classical in
/-- If each index is represented by `d` distinct sheets at its locus, then
`n + 1` distinct indices at the same locus would use `(n + 1) * d` places in its bag. -/
private theorem fiber_bound {ι : Type*} [Fintype ι] {d n : ℕ} (F : ι → K × K)
    (label : ι × Fin d → XVert r) (hinj : Function.Injective label)
    (hsame : ∀ x, loc f (label x) = F x.1) (hsize : s r < (n + 1) * d) (z : K × K) :
    (Finset.univ.filter (F · = z)).card ≤ n := by
  classical
  let I := Finset.univ.filter (F · = z)
  have hb := bag_bound f (fun x : I × Fin d ↦ label (x.1.val, x.2)) (by
    intro x y h
    have hxy := hinj h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (congrArg (Prod.snd (α := ι)) hxy))
    (z := z) (fun x ↦ (hsame _).trans (Finset.mem_filter.mp x.1.prop).2)
  have hload : I.card * d ≤ s r := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using hb
  change I.card ≤ n
  by_contra! h
  exact hsize.not_ge ((Nat.mul_le_mul_right d h).trans hload)

private theorem port_label_inj {u v : Port r} (h : XVert.old (.port u) = .old (.port v)) : u = v :=
  Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))

open scoped Classical in
/-- Apply the fiber bound to any family of port groups of the same width. -/
private theorem group_bound {ι : Type*} [Fintype ι] {d n : ℕ} (hr : 10 ≤ r)
    (g : ι ↪ Group r) (width : ∀ i, d = more r (g i) + 1) (hsize : s r < (n + 1) * d)
    (z : K × K) : (Finset.univ.filter (fun i ↦ portLoc f (ref (g i)) = z)).card ≤ n := by
  let label (x : ι × Fin d) : XVert r := .old (.port ⟨g x.1, x.2.cast (width x.1)⟩)
  refine fiber_bound f _ label ?_ (fun x ↦ group_eq f hr _ _) hsize z
  intro x y h
  have hxy := port_label_inj h
  exact Prod.ext (g.injective (congrArg Sigma.fst hxy))
    (Fin.ext (congrArg (fun p : Port r ↦ p.2.val) hxy))

private theorem guards_injective (hr : 10 ≤ r) :
    Function.Injective (fun g : Guard r ↦ portLoc f (ref (.inr g))) := by
  classical
  let G (g : Guard r) := portLoc f (ref (.inr g))
  have cap (z : K × K) : (Finset.univ.filter (G · = z)).card ≤ 1 :=
    group_bound f hr (d := hi r) Function.Embedding.inr (fun _ ↦ rfl) (by unfold hi; omega) z
  change Function.Injective G
  intro a b h
  by_contra hn
  exact (cap (G a)).not_gt (Finset.one_lt_card.mpr ⟨a, by simp, b, by simp [h], hn⟩)

private theorem tab_eq (hr : 10 ≤ r) (i : Fin 7) (k : Fin (extra r + 1)) :
    tabLoc f (i, k) = tabLoc f (i, 0) := by
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    let g (c : Fin 2) : Guard r := (i, k, c)
    have hn : portLoc f (ref (.inr (g 0))) ≠ portLoc f (ref (.inr (g 1))) := fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun a : Guard r ↦ a.2.2) (guards_injective f hr h))
    exact ib_unique_join hn (ib_symm (old_inc f (.guardS (g 0)))) (ib_symm (old_inc f (.guardS (g 1))))
      (ib_symm (old_inc f (.guard0 (g 0)))) (ib_symm (old_inc f (.guard0 (g 1))))

/-- The expanded pattern cannot occur in the affine blow-up over a field of
characteristic two, finite or infinite. -/
theorem X_free_affineBlow [CharP K 2] (hr : 10 ≤ r) : (X r).Free (affineBlow K (s r)) := by
  classical
  rintro ⟨f⟩
  let A (i : Fin 7) := tabLoc f (i, 0)
  let B (j : Fin 10) := portLoc f (ref (.inl j))
  have hL : s r < (3 + 1) * L r := by unfold L extra; omega
  apply no_affine_triple_projection A B
  · intro i j hij
    have h : portLoc f (flagPort r i j) = B j := group_eq f hr _ _
    rw [← h]
    exact old_inc f (.flag i j hij)
  · let label (x : Fin 7 × Fin (L r)) : XVert r := .old (.tab x)
    exact fiber_bound f A label (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))
      (fun x ↦ tab_eq f hr x.1 x.2) hL
  · exact group_bound f hr Function.Embedding.inl (fun _ ↦ rfl) hL

end Projection

open scoped Classical in
/-- The flags from row `0` to columns `0` and `1` give distinct edges. -/
theorem two_le_X_edges {r : ℕ} (_hr : 10 ≤ r) : 2 ≤ (X r).edgeFinset.card := by
  classical
  let a : XVert r := .old (.tab (0, 0))
  let b (j : Fin 10) : XVert r := .old (.port (flagPort r 0 j))
  have mem (j : Fin 10) (hj : flag 0 j) : s(a, b j) ∈ (X r).edgeFinset :=
    mem_edgeFinset.mpr (show (X r).Adj a (b j) from Or.inl (.old (.flag 0 j hj)))
  refine Finset.one_lt_card.mpr ⟨_, mem 0 (by decide), _, mem 1 (by decide), ?_⟩
  intro h
  have hp : flagPort r 0 0 = flagPort r 0 1 := port_label_inj (Sym2.congr_right.mp h)
  exact (by decide : (0 : Fin 10) ≠ 1) (Sum.inl.inj (congrArg Sigma.fst hp))

end Wire713
