import Submission.PalettePack9

/-! Restrict packed palettes, orient their books, and count flags on directed edges. -/

/-- Reverse an adjacency proof (short spelling for `hxy.symm`). -/
theorem SimpleGraph.Adj.s {V : Type*} {J : SimpleGraph V} {x y : V} (hxy : J.Adj x y) :
    J.Adj y x := hxy.symm

namespace E713.Packing
open Finset SimpleGraph
open scoped Classical

namespace Books
variable {V : Type*} {G : SimpleGraph V} {s : ℕ} (b : Books G s)

private def flipSlot (s : ℕ) : Fin s × Bool ≃ Fin s × Bool :=
  (Equiv.refl (Fin s)).prodCongr Equiv.boolNot

/-- Reverse both the spine and every length-three page. The page index stays fixed. -/
def reverse : Books G s :=
  ⟨(b.1.1.swap, b.1.2 ∘ flipSlot s), b.2.1.symm, b.2.2.1.comp (flipSlot s).injective,
    fun t ↦ (b.2.2.2.1 (flipSlot s t)).symm,
    fun i ↦ ⟨(b.2.2.2.2 i).2.2.symm, (b.2.2.2.2 i).2.1.symm, (b.2.2.2.2 i).1.symm⟩⟩

@[simp] theorem reverse_roots : b.reverse.1.1 = b.1.1.swap := rfl

@[simp] theorem reverse_slot (t : Fin s × Bool) :
    b.reverse.1.2 t = b.1.2 (t.1, !t.2) := rfl

@[simp] theorem reverse_reverse : b.reverse.reverse = b := by
  apply Subtype.ext
  refine Prod.ext rfl (funext ?_)
  rintro ⟨i, _ | _⟩ <;> rfl

@[simp] theorem footprint_reverse : b.reverse.footprint = b.footprint := by
  classical
  change insert b.1.1.2 (insert b.1.1.1 (univ.image (b.1.2 ∘ flipSlot s))) = _
  rw [← image_image, image_univ_equiv, insert_comm]
  rfl

theorem roots_eq_or_swap {x y : V} (h : b.spine = s(x,y)) :
    b.1.1 = (x,y) ∨ b.1.1 = (y,x) :=
  (Sym2.mk_eq_mk_iff (p := b.1.1) (q := (x,y))).mp h

/-- Present this book with exactly the supplied roots, without relabeling page indices. -/
noncomputable def orientTo {x y : V} (h : b.spine = s(x,y)) : Books G s :=
  ⟨((x,y), if b.1.1 = (x,y) then b.1.2 else b.reverse.1.2), by
    split_ifs with he
    · rw [← he]; exact b.2
    · have hr : b.1.1 = (y,x) := (b.roots_eq_or_swap h).resolve_left he
      have hs : b.reverse.1.1 = (x,y) := congrArg Prod.swap hr
      rw [← hs]; exact b.reverse.2⟩

theorem orientTo_eq {x y : V} (h : b.spine = s(x,y)) :
    b.orientTo h = if b.1.1 = (x,y) then b else b.reverse := by
  split_ifs with he
  · exact Subtype.ext (Prod.ext he.symm (if_pos he))
  · have hr : b.1.1 = (y,x) := (b.roots_eq_or_swap h).resolve_left he
    exact Subtype.ext (Prod.ext (congrArg Prod.swap hr).symm (if_neg he))

@[simp] theorem footprint_orientTo {x y : V} (h : b.spine = s(x,y)) :
    (b.orientTo h).footprint = b.footprint := by rw [orientTo_eq]; split <;> simp

end Books

variable {V : Type*} [Fintype V] {G G' J J₀ : SimpleGraph V} {s B : ℕ}

namespace Palette

/-- Keep the books on the edges of `J`; deleting other spines can only lower the load. -/
def restrict (P : Palette G J₀ s B) (h : J ≤ J₀) : Palette G J s B where
  pal e := P.pal (Set.inclusion (edgeSet_mono h) e)
  spine e := P.spine (Set.inclusion (edgeSet_mono h) e)
  bound z := by
    apply le_trans _ (P.bound z)
    apply card_le_card_of_injOn (Set.inclusion (edgeSet_mono h))
    · exact fun e he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
    · exact (Set.inclusion_injective _).injOn

@[simp] theorem restrict_pal (P : Palette G J₀ s B) (h : J ≤ J₀) (e : J.edgeSet) :
    (P.restrict h).pal e = P.pal ⟨e.1, edgeSet_mono h e.2⟩ := rfl

variable (P : Palette G J s B)

/-- Enlarge the ambient graph, preserving the spine graph, labeled pages, and cap. -/
def ofLE (h : G ≤ G') : Palette G' J s B where
  pal e := (P.pal e).ofLE h
  spine := P.spine
  bound := P.bound

@[simp] theorem ofLE_pal (h : G ≤ G') (e : J.edgeSet) :
    (P.ofLE h).pal e = (P.pal e).ofLE h := rfl

/-- The selected book in the direction `x → y`. Its two roots are definitionally `(x,y)`. -/
noncomputable def orient {x y : V} (hxy : J.Adj x y) : Books G s :=
  (P.pal ⟨s(x,y),hxy⟩).orientTo (P.spine _)

@[simp] theorem orient_roots {x y : V} (hxy : J.Adj x y) :
    (P.orient hxy).1.1 = (x,y) := rfl

@[simp] theorem footprint_orient {x y : V} (hxy : J.Adj x y) :
    (P.orient hxy).footprint = (P.pal ⟨s(x,y),hxy⟩).footprint :=
  Books.footprint_orientTo ..

theorem pal_swap {x y : V} (hxy : J.Adj x y) :
    P.pal ⟨s(y,x),hxy.s⟩ = P.pal ⟨s(x,y),hxy⟩ :=
  congrArg P.pal (Subtype.ext Sym2.eq_swap)

/-- The two directional choices agree as full books after reversing every page. -/
theorem orient_symm {x y : V} (hxy : J.Adj x y) :
    P.orient hxy.s = (P.orient hxy).reverse := by
  let b := P.pal ⟨s(x,y), hxy⟩
  have hc := b.roots_eq_or_swap (x := x) (y := y) (P.spine _)
  have ne : (x,y) ≠ (y,x) := fun he ↦ hxy.ne (congrArg Prod.fst he)
  simp only [orient, Books.orientTo_eq, P.pal_swap hxy]
  change (if b.1.1 = (y,x) then b else b.reverse) =
    (if b.1.1 = (x,y) then b else b.reverse).reverse
  rcases hc with he | he <;> simp [he, ne, ne.symm]

theorem footprint_orient_symm {x y : V} (hxy : J.Adj x y) :
    (P.orient hxy.s).footprint = (P.orient hxy).footprint := by
  rw [P.orient_symm, Books.footprint_reverse]

@[simp] theorem orient_restrict (P₀ : Palette G J₀ s B) (h : J ≤ J₀) {x y : V} (hxy : J.Adj x y) :
    (P₀.restrict h).orient hxy = P₀.orient (h hxy) := rfl

@[simp] theorem orient_ofLE (h : G ≤ G') {x y : V} (hxy : J.Adj x y) :
    (P.ofLE h).orient hxy = (P.orient hxy).ofLE h := rfl

/-- Total footprint-valued flag on ordered pairs, empty on nonedges. -/
noncomputable def flag (x y : V) : Finset V :=
  if hxy : J.Adj x y then (P.pal ⟨s(x,y),hxy⟩).footprint else ∅

theorem flag_eq_pal {x y : V} (hxy : J.Adj x y) :
    P.flag x y = (P.pal ⟨s(x,y),hxy⟩).footprint := dif_pos hxy

theorem flag_eq_orient {x y : V} (hxy : J.Adj x y) :
    P.flag x y = (P.orient hxy).footprint :=
  (P.flag_eq_pal hxy).trans (P.footprint_orient hxy).symm

@[simp] theorem flag_of_not_adj {x y : V} (hxy : ¬J.Adj x y) : P.flag x y = ∅ := dif_neg hxy

theorem flag_swap (x y : V) : P.flag y x = P.flag x y := by
  by_cases h : J.Adj x y
  · rw [P.flag_eq_pal h.s, P.flag_eq_pal h, P.pal_swap h]
  · rw [P.flag_of_not_adj h, P.flag_of_not_adj (fun hyx ↦ h hyx.s)]

theorem mem_flag_iff {x y z : V} :
    z ∈ P.flag x y ↔ ∃ hxy : J.Adj x y, z ∈ (P.orient hxy).footprint := by
  by_cases h : J.Adj x y
  · rw [P.flag_eq_orient h]; exact ⟨fun hz ↦ ⟨h,hz⟩, fun ⟨_,hz⟩ ↦ hz⟩
  · simp [h]

theorem mem_flag_iff_root_or_slot {x y z : V} (hxy : J.Adj x y) :
    z ∈ P.flag x y ↔ z = x ∨ z = y ∨ ∃ t : Fin s × Bool, (P.orient hxy).1.2 t = z := by
  rw [P.flag_eq_orient hxy]
  simp only [Books.footprint, orient_roots, mem_insert, mem_image, mem_univ, true_and]

theorem flag_restrict_of_adj (P₀ : Palette G J₀ s B) (h : J ≤ J₀) {x y : V} (hxy : J.Adj x y) :
    (P₀.restrict h).flag x y = P₀.flag x y := by
  rw [flag_eq_orient _ hxy, flag_eq_orient _ (h hxy), orient_restrict]

@[simp] theorem flag_ofLE (h : G ≤ G') (x y : V) : (P.ofLE h).flag x y = P.flag x y := by
  by_cases hxy : J.Adj x y
  · rw [flag_eq_pal _ hxy, flag_eq_pal _ hxy]; rfl
  · simp [hxy]

theorem card_flag_le (x y : V) : (P.flag x y).card ≤ 2*s+2 := by
  by_cases h : J.Adj x y
  · rw [P.flag_eq_orient h]; exact Books.card_footprint _
  · simp [h]

end Palette

/-- Reindex a sum over ordered adjacent pairs by graph darts. -/
theorem sum_neighborFinset_eq_sum_dart {M : Type*} [AddCommMonoid M] (J : SimpleGraph V)
    [∀ x, Fintype (J.neighborSet x)] [Fintype J.Dart] (f : V → V → M) :
    (∑ x, ∑ y ∈ J.neighborFinset x, f x y) = ∑ d : J.Dart, f d.fst d.snd := by
  let e : (Σ x, J.neighborSet x) ≃ J.Dart :=
    { toFun := fun p ↦ ⟨(p.1, p.2), p.2.property⟩, invFun := fun d ↦ ⟨d.fst, d.snd, d.adj⟩ }
  calc
    _ = ∑ x, ∑ y : J.neighborSet x, f x y :=
      sum_congr rfl fun x _ ↦ sum_subtype _ (J.mem_neighborFinset x) _
    _ = ∑ p : (Σ x, J.neighborSet x), f p.1 p.2 :=
      (Fintype.sum_sigma (fun p : (Σ x, J.neighborSet x) ↦ f p.1 p.2)).symm
    _ = _ := Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Each unordered edge satisfying `q` contributes precisely two darts, not one. -/
theorem card_darts_of_edges (J : SimpleGraph V) [Fintype J.Dart] [Fintype J.edgeSet]
    (q : J.edgeSet → Prop) [DecidablePred q] :
    (univ.filter fun d : J.Dart ↦ q ⟨d.edge,d.edge_mem⟩).card = 2 * (univ.filter q).card := by
  classical
  let π (d : J.Dart) : J.edgeSet := ⟨d.edge,d.edge_mem⟩
  let T := univ.filter q
  have h (e : J.edgeSet) : (univ.filter fun d ↦ π d = e).card = 2 := by
    refine (congrArg card ?_).trans (J.dart_edge_fiber_card e.1 e.2)
    ext d
    simp [π, Subtype.ext_iff]
  calc
    _ = (univ.filter fun d : J.Dart ↦ π d ∈ T).card := by simp [π,T]
    _ = ∑ e ∈ T, (univ.filter fun d ↦ π d = e).card :=
      (sum_card_fiberwise_eq_card_filter _ T π).symm
    _ = 2 * T.card := by simp [h, Nat.mul_comm]

namespace Palette
variable (P : Palette G J s B) [DecidableEq V]

/-- `Palette.bound` for any enumeration of the edge set. -/
theorem edge_load_le [Fintype J.edgeSet] (z : V) :
    (univ.filter fun e : J.edgeSet ↦ z ∈ (P.pal e).footprint).card ≤ B := by
  apply le_trans (card_le_card ?_) (P.bound z)
  intro e he
  simpa only [mem_filter, mem_univ, true_and] using he

/-- Exact incidence count on all darts carrying a label. -/
theorem card_dart_flag_eq [Fintype J.Dart] [Fintype J.edgeSet] (z : V) :
    (univ.filter fun d : J.Dart ↦ z ∈ P.flag d.fst d.snd).card =
      2 * (univ.filter fun e : J.edgeSet ↦ z ∈ (P.pal e).footprint).card := by
  rw [← card_darts_of_edges J (fun e ↦ z ∈ (P.pal e).footprint)]
  exact congrArg card (filter_congr fun d _ ↦ by rw [P.flag_eq_pal d.adj]; rfl)

theorem card_dart_flag_le [Fintype J.Dart] (z : V) :
    (univ.filter fun d : J.Dart ↦ z ∈ P.flag d.fst d.snd).card ≤ 2 * B := by
  rw [P.card_dart_flag_eq]; exact Nat.mul_le_mul_left 2 (P.edge_load_le z)

omit [DecidableEq V] in
/-- The corresponding `Nat.card` cap, phrased directly on oriented books. -/
theorem natCard_dart_orient_le (z : V) :
    Nat.card {d : J.Dart // z ∈ (P.orient d.adj).footprint} ≤ 2 * B := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [P.flag_eq_orient (Dart.adj _)] using P.card_dart_flag_le z

/-- Exact directed flag weight, also valid on an empty graph. -/
theorem flag_weight_eq [∀ x, Fintype (J.neighborSet x)] [Fintype J.edgeSet] (z : V) :
    (∑ x, ∑ y ∈ J.neighborFinset x, if z ∈ P.flag x y then 1 else 0) =
      2 * (univ.filter fun e : J.edgeSet ↦ z ∈ (P.pal e).footprint).card := by
  rw [sum_neighborFinset_eq_sum_dart J, sum_boole]; exact P.card_dart_flag_eq z

theorem flag_weight_le [∀ x, Fintype (J.neighborSet x)] (z : V) :
    (∑ x, ∑ y ∈ J.neighborFinset x, if z ∈ P.flag x y then 1 else 0) ≤ 2 * B := by
  rw [P.flag_weight_eq]; exact Nat.mul_le_mul_left 2 (P.edge_load_le z)

end Palette
end E713.Packing
