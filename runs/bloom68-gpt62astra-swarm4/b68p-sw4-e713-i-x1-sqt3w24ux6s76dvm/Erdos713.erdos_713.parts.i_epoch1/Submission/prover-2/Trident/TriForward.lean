import Submission.Trident.TriBundle

/-!
# Projecting a trident copy through a 25-sheet blow-up

Every set of witnesses projected to a single parent has at most 25 labels.
A seed center forces one coincidence, and the cross-fans between seed triples
propagate it. The resulting disjoint blocks of thirteen separate the fifteen
logical objects without requiring the copy to be induced or side-preserving.
-/

namespace Trident
open SimpleGraph TriIndex Function

namespace TriTrace

variable {V : Type*} {Q : SimpleGraph V} (e : Copy tri.graph (blow 25 Q))

abbrev parent (v : tri.Vertex) : V := (e v).1
abbrev P (p : tri.Point) : V := parent e (.inl p)
abbrev R (r : Fin 29) : V := P e (.inl r)
abbrev B (b : Fin 62) : V := P e (.inr b)
abbrev L (l : tri.Line) : V := parent e (.inr l)

theorem edge {p : tri.Point} {l : tri.Line} (h : tri.Inc p l) : Q.Adj (P e p) (L e l) :=
  e.toHom.map_rel (show tri.graph.Adj (.inl p) (.inr l) from h)

theorem low_join (r : Fin 29) (b : Fin 62) {n : ℕ} (h : n ≤ tri.req r b) (u : Fin n) :
    Q.Adj (R e r) (L e (low r b h u)) ∧ Q.Adj (B e b) (L e (low r b h u)) :=
  ⟨edge e (inc_lowR ..), edge e (inc_lowB ..)⟩

/-- Injective labels with one common parent have distinct sheets. -/
theorem fiber_bound {A : Type*} [Fintype A] (u : A → tri.Vertex) (hi : Injective u)
    {x : V} (hx : ∀ t, parent e (u t) = x) : Fintype.card A ≤ 25 := by
  have hi' : Injective (fun t => (e (u t)).2) := fun t t' h =>
    hi (e.injective (Prod.ext ((hx t).trans (hx t').symm) h))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi'

theorem line_bound {A : Type*} [Fintype A] (u : A → tri.Line) (hi : Injective u)
    {x : V} (hx : ∀ t, L e (u t) = x) : Fintype.card A ≤ 25 :=
  fiber_bound e _ (Sum.inr_injective.comp hi) hx

/-- Two disjoint thirteen-label blocks cannot project to the same parent. -/
theorem blocks_injective {I : Type*} (f : I → V) (a : I × Fin 13 → tri.Vertex)
    (hi : Injective a) (ha : ∀ i t, parent e (a (i,t)) = f i) : Injective f := by
  intro i j hij
  by_contra ne
  have step (k : I) : Injective (fun t : Fin 13 => a (k,t)) := fun _ _ h => (Prod.mk.inj (hi h)).2
  let u := Sum.elim (fun t => a (i,t)) (fun t => a (j,t))
  have hu : Injective u := (step i).sumElim (step j) fun _ _ h => ne (Prod.mk.inj (hi h)).1
  have hc := fiber_bound e u hu (x := f i) (by
    rintro (t|t)
    · exact ha i t
    · exact (ha j t).trans hij.symm)
  norm_num at hc

abbrev groupParent (g : Fin 7) : V := R e (seedR g 0)
abbrev lineParent (l : Fin 8) : V := L e (realLine l 12)

variable [Fintype V] (hw : ∀ x y, x ≠ y → w Q x y ≤ 1)
include hw

theorem same_join {x y a b : V} (hne : x ≠ y) (ha : Q.Adj x a ∧ Q.Adj y a)
    (hb : Q.Adj x b ∧ Q.Adj y b) : a = b :=
  ((Finset.card_le_one_iff (s := cn Q x y)).mp (hw x y hne)) (mem_cn.mpr ha) (mem_cn.mpr hb)

/-- Two distinct full fans cannot use the same unordered pair of *different*
point parents, whether their orientations agree or are reversed. -/
theorem double_fan {r s : Fin 29} {b c : Fin 62}
    (h₁ : 13 ≤ tri.req r b) (h₂ : 13 ≤ tri.req s c) (hd : r ≠ s ∨ b ≠ c)
    (hne : R e r ≠ B e b)
    (he : (R e s = R e r ∧ B e c = B e b) ∨ (R e s = B e b ∧ B e c = R e r)) : False := by
  let a := low r b h₁
  let d := low s c h₂
  let x := L e (a 0)
  have hx := low_join e r b h₁ 0
  have ha (u : Fin 13) : L e (a u) = x := same_join hw hne (low_join e r b h₁ u) hx
  have hd' (u : Fin 13) : L e (d u) = x := by
    refine same_join hw hne ?_ hx
    have h := low_join e s c h₂ u
    rcases he with ⟨hs,hc⟩|⟨hs,hc⟩
    · simpa only [hs,hc] using h
    · simpa only [hs,hc] using h.symm
  have hc := line_bound e (Sum.elim a d)
    ((low_inj r b h₁).sumElim (low_inj s c h₂) (low_ne hd))
    (x := x) (by rintro (u|u); exact ha u; exact hd' u)
  norm_num at hc

/-- The 12+13 private witnesses plus the center force an opposite-color coincidence. -/
theorem seed_hit (g : Fin 7) (i : Fin 3) :
    ∃ t, R e (seedR g i) = B e (seedB g i t) := by
  by_contra! no
  let r := seedR g i
  let b := seedB g i 0
  let c := seedB g i 1
  let z : tri.Line := .inl (seedZ g i)
  let a := low r b (req_self₀ g i)
  let d := low r c (req_self₁ g i)
  have hz := edge e (seed_incR g i)
  have ha (u : Fin 12) : L e (a u) = L e z := same_join hw (no 0)
    (low_join e r b (req_self₀ g i) u) ⟨hz,edge e (seed_incB g i 0)⟩
  have hd (u : Fin 13) : L e (d u) = L e z := same_join hw (no 1)
    (low_join e r c (req_self₁ g i) u) ⟨hz,edge e (seed_incB g i 1)⟩
  have hbc : b ≠ c := by
    intro heq
    have := congrArg Fin.val heq
    simp [b,c,seedB] at this
  let wits := Sum.elim (fun _ : Unit => z) (Sum.elim a d)
  have hi : Injective wits := (Function.injective_of_subsingleton _).sumElim
    ((low_inj r b _).sumElim (low_inj r c _) (low_ne (Or.inr hbc))) (by
      rintro _ (u|u) <;> simp [z,a,d,low])
  have hc := line_bound e wits hi (x := L e z) (by
    rintro (_|u|u)
    · rfl
    · exact ha u
    · exact hd u)
  norm_num at hc

/-- Cross-fans to the coincident blues force all three red seeds together. -/
theorem red_red (g : Fin 7) (i j : Fin 3) : R e (seedR g i) = R e (seedR g j) := by
  by_contra ne
  have hij : i ≠ j := fun h => ne (h ▸ rfl)
  obtain ⟨t, ht⟩ := seed_hit e hw g i
  obtain ⟨u, hu⟩ := seed_hit e hw g j
  exact double_fan e hw (req_cross g i j hij u) (req_cross g j i hij.symm t)
    (Or.inl (seedR_ne hij)) (fun heq => ne (heq.trans hu.symm)) (Or.inr ⟨hu,ht.symm⟩)

theorem blue_seed (g : Fin 7) (i : Fin 3) (t : Fin 2) : B e (seedB g i t) = groupParent e g := by
  have two : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide
  obtain ⟨j,k,hj,hk,hjk⟩ := two i
  by_contra ne
  have H := red_red e hw g j 0
  exact double_fan e hw (req_cross g j i hj t) (req_cross g k i hk t) (Or.inl (seedR_ne hjk))
    (fun h => ne (h.symm.trans H)) (Or.inl ⟨red_red e hw g k j,rfl⟩)

theorem red_forced (r : Fin 29) : R e r = groupParent e (redCell r).1 := by
  let g := (redCell r).1
  rcases red_cases r with ⟨i,hi⟩|⟨h₁,h₂⟩
  · exact (congrArg (R e) hi.symm).trans (red_red e hw g i 0)
  · by_contra ne
    have hb := blue_seed e hw g 0 0
    have hc := blue_seed e hw g 1 0
    exact double_fan e hw h₁ h₂ (Or.inr (seedB_ne (by decide : (0 : Fin 3) ≠ 1)))
      (fun h => ne (h.trans hb)) (Or.inl ⟨rfl,hc.trans hb.symm⟩)

theorem blue_forced (b : Fin 62) : B e b = groupParent e (blueCell b).1 := by
  let g := (blueCell b).1
  rcases blue_cases b with ⟨i,t,hi⟩|⟨h₁,h₂⟩
  · exact (congrArg (B e) hi.symm).trans (blue_seed e hw g i t)
  · by_contra ne
    exact double_fan e hw h₁ h₂ (Or.inl (seedR_ne (by decide : (0 : Fin 3) ≠ 1)))
      (Ne.symm ne) (Or.inl ⟨red_red e hw g 1 0,rfl⟩)

theorem point_forced (p : tri.Point) : P e p = groupParent e (cell p).1 := by
  cases p with
  | inl r => exact red_forced e hw r
  | inr b => exact blue_forced e hw b

theorem point_block (g : Fin 7) (t : Fin 13) :
    P e (coords.symm (g,t)) = groupParent e g := by
  have H := point_forced e hw (coords.symm (g,t))
  change _ = groupParent e (coords (coords.symm (g,t))).1 at H
  simpa only [Equiv.apply_symm_apply] using H

theorem group_injective : Injective (groupParent e) :=
  blocks_injective e _ (fun a => .inl (coords.symm a))
    (Sum.inl_injective.comp coords.symm.injective) (point_block e hw)

theorem line_forced (l : Fin 8) (u : Fin 13) : L e (realLine l u) = lineParent e l := by
  have H := real_groups l
  have ne : R e (realR l) ≠ B e (realB l) := by
    rw [red_forced e hw, blue_forced e hw, H.1, H.2.1]
    exact fun h => H.2.2 (group_injective e hw h)
  exact same_join hw ne ⟨edge e (real_endpoints l u).1, edge e (real_endpoints l u).2⟩
    ⟨edge e (real_endpoints l 12).1, edge e (real_endpoints l 12).2⟩

end TriTrace

open TriTrace

/-- Forward cap test, for an arbitrary finite ordinary host with distinct-pair
codegrees at most one. In particular point and line parents cannot collide. -/
theorem tri_cap_forward {V : Type*} [Fintype V] (Q : SimpleGraph V)
    (hw : ∀ x y, x ≠ y → w Q x y ≤ 1) (he : tri.graph ⊑ blow 25 Q) :
    ∃ f : (Fin 7 ⊕ Fin 8) ↪ V, F2Flags Q f := by
  obtain ⟨e⟩ := he
  let f := Sum.elim (groupParent e) (lineParent e)
  have hi : Injective f := blocks_injective e f block block_injective (by
    rintro (g|l) t
    · exact point_block e hw g t
    · exact line_forced e hw l t)
  refine ⟨⟨f,hi⟩, ?_⟩
  intro p l h
  obtain ⟨a,ha,he⟩ := real_flag p l h
  change Q.Adj (groupParent e p) (L e (realLine l 12))
  rw [← ha, ← point_forced e hw a]
  exact edge e he

end Trident
