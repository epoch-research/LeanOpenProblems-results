import FormalConjecturesUtil

/-!
# Geometric reduction for Erdős 107

A cup and a cap with common endpoints give a set in convex position. We sort
by a generic horizontal projection, so the reduction involves only sequences
of real coordinates, independently of the size bound for such chains.
-/

open EuclideanGeometry

namespace Erdos107.UpperGeo

noncomputable section

variable {α : Type*}

/-- The two consecutive slopes increase (when the abscissae increase). -/
def Cup3 (x y : α → ℝ) (i j k : α) : Prop :=
  (y j - y i) * (x k - x j) < (y k - y j) * (x j - x i)

/-- The two consecutive slopes decrease. -/
def Cap3 (x y : α → ℝ) (i j k : α) : Prop :=
  (y j - y i) * (x k - x j) > (y k - y j) * (x j - x i)

/-- Test a ternary predicate on each consecutive triple of a list. -/
def Consecutive (r : α → α → α → Prop) : List α → Prop
  | a :: b :: c :: l => r a b c ∧ Consecutive r (b :: c :: l)
  | _ => True

theorem Consecutive.tail {r : α → α → α → Prop} {a : α} {s : List α}
    (h : Consecutive r (a :: s)) : Consecutive r s := by
  match s with
  | [] | [_] => trivial
  | _ :: _ :: _ => exact h.2

/-- Slope of the secant from vertex `i` to vertex `j`. -/
def secant (x y : α → ℝ) (i j : α) : ℝ := (y j - y i) / (x j - x i)

variable {x y : α → ℝ} {i j k l : α}

theorem cup3_neg_iff : Cup3 x (-y) i j k ↔ Cap3 x y i j k := by
  simp only [Cup3, Cap3, Pi.neg_apply]
  constructor <;> intro h <;> linarith

theorem cap3_neg_iff : Cap3 x (-y) i j k ↔ Cup3 x y i j k := by
  rw [← cup3_neg_iff, neg_neg]

variable [LinearOrder α]

/-- The determinant of every increasing triple is nonzero. -/
def NoFlat (x y : α → ℝ) : Prop :=
  ∀ ⦃i j k⦄, i < j → j < k → (y j - y i) * (x k - x j) ≠ (y k - y j) * (x j - x i)

def Cup (x y : α → ℝ) (l : List α) : Prop :=
  l.IsChain (· < ·) ∧ Consecutive (Cup3 x y) l

def Cap (x y : α → ℝ) (l : List α) : Prop :=
  l.IsChain (· < ·) ∧ Consecutive (Cap3 x y) l

/-- Lengths count vertices, hence two copies of each common endpoint. -/
def HasCupCap (x y : α → ℝ) (n : ℕ) : Prop :=
  ∃ a b : List α, Cup x y a ∧ Cap x y b ∧ 2 ≤ a.length ∧ 2 ≤ b.length ∧
    a.head? = b.head? ∧ a.getLast? = b.getLast? ∧ n + 2 ≤ a.length + b.length

theorem NoFlat.cup_or_cap (h : NoFlat x y) (hij : i < j) (hjk : j < k) :
    Cup3 x y i j k ∨ Cap3 x y i j k :=
  lt_or_gt_of_ne (h hij hjk)

theorem NoFlat.det_ne (h : NoFlat x y) (hij : i < j) (hjk : j < k) :
    (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0 := by
  intro hdet
  exact h hij hjk (by linarith)

theorem NoFlat.secant_ne (h : NoFlat x y) (hx : StrictMono x) (hij : i < j) (hjk : j < k) :
    secant x y i j ≠ secant x y j k := by
  unfold secant
  exact fun e => h hij hjk ((div_eq_div_iff (sub_ne_zero.mpr (hx hij).ne')
    (sub_ne_zero.mpr (hx hjk).ne')).mp e)

theorem cup3_iff (hx : StrictMono x) (hij : i < j) (hjk : j < k) :
    Cup3 x y i j k ↔ secant x y i j < secant x y j k :=
  (div_lt_div_iff₀ (sub_pos.mpr (hx hij)) (sub_pos.mpr (hx hjk))).symm

theorem cap3_iff (hx : StrictMono x) (hij : i < j) (hjk : j < k) :
    Cap3 x y i j k ↔ secant x y j k < secant x y i j :=
  (div_lt_div_iff₀ (sub_pos.mpr (hx hjk)) (sub_pos.mpr (hx hij))).symm

/-- A long secant has slope strictly between the two short slopes. -/
theorem Cup3.between (h : Cup3 x y i j k) (hx : StrictMono x) (hij : i < j) (hjk : j < k) :
    secant x y i j < secant x y i k ∧ secant x y i k < secant x y j k := by
  unfold Cup3 at h
  have a := sub_pos.mpr (hx hij)
  have b := sub_pos.mpr (hx hjk)
  have c := sub_pos.mpr (hx (hij.trans hjk))
  exact ⟨(div_lt_div_iff₀ a c).mpr (by linarith), (div_lt_div_iff₀ c b).mpr (by linarith)⟩

/-- Omit either internal vertex of a four-vertex cup. -/
theorem Cup3.trans (h : Cup3 x y i j k) (h' : Cup3 x y j k l) (hx : StrictMono x)
    (hij : i < j) (hjk : j < k) (hkl : k < l) : Cup3 x y i j l ∧ Cup3 x y i k l := by
  refine ⟨(cup3_iff hx hij (hjk.trans hkl)).mpr ?_, (cup3_iff hx (hij.trans hjk) hkl).mpr ?_⟩
  · exact ((cup3_iff hx hij hjk).mp h).trans (h'.between hx hjk hkl).1
  · exact (h.between hx hij hjk).2.trans ((cup3_iff hx hjk hkl).mp h')

theorem Cap3.trans (h : Cap3 x y i j k) (h' : Cap3 x y j k l) (hx : StrictMono x)
    (hij : i < j) (hjk : j < k) (hkl : k < l) : Cap3 x y i j l ∧ Cap3 x y i k l := by
  obtain ⟨u, v⟩ := (cup3_neg_iff.mpr h).trans (cup3_neg_iff.mpr h') hx hij hjk hkl
  exact ⟨cup3_neg_iff.mp u, cup3_neg_iff.mp v⟩

private theorem mem_tail_of_lt {a : α} {s : List α} (hs : (a :: s).Pairwise (· < ·))
    (hi : i ∈ a :: s) (hj : j ∈ a :: s) (hij : i < j) : j ∈ s := by
  have hai : a ≤ i := (hs.imp (S := (· ≤ ·)) (fun h => h.le)).rel_head hi
  exact (List.mem_cons.mp hj).resolve_left (hai.trans_lt hij).ne'

/-- The local cup condition forces the orientation of all increasing triples. -/
theorem Cup.all (hx : StrictMono x) {s : List α} (hs : Cup x y s) :
    ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → i < j → j < k → Cup3 x y i j k := by
  induction s with
  | nil => simp
  | cons a s ih =>
    intro i j k hi hj hk hij hjk
    have hp := hs.1.pairwise
    have hj' := mem_tail_of_lt hp hi hj hij
    have hk' := mem_tail_of_lt hp hj hk hjk
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    specialize ih ⟨List.isChain_iff_pairwise.mpr ht, hs.2.tail⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · cases s with
      | nil => simp at hj'
      | cons b s =>
        have hk'' := mem_tail_of_lt ht hj' hk' hjk
        obtain ⟨hb, htt⟩ := List.pairwise_cons.mp ht
        have hib := ha b (by simp)
        have first : ∀ z ∈ s, Cup3 x y i b z := by
          cases s with
          | nil => simp
          | cons c s =>
            have h0 : Cup3 x y i b c := hs.2.1
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact h0
            · have hbc := hb c (by simp)
              have hcz := (List.pairwise_cons.mp htt).1 z hz
              have h1 := ih (by simp) (by simp) (by simp [hz]) hbc hcz
              exact (h0.trans h1 hx hib hbc hcz).1
        rcases List.mem_cons.mp hj' with rfl | hj''
        · exact first k hk''
        · have hbj := hb j hj''
          exact ((first j hj'').trans (ih (by simp) hj' hk' hbj hjk) hx hib hbj hjk).2
    · exact ih hi hj' hk' hij hjk

theorem Cap.cup_neg {s : List α} (hs : Cap x y s) : Cup x (-y) s := by
  have e : Cup3 x (-y) = Cap3 x y := by funext; exact propext cup3_neg_iff
  exact ⟨hs.1, e.symm ▸ hs.2⟩

theorem Cap.all (hx : StrictMono x) {s : List α} (hs : Cap x y s) :
    ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → i < j → j < k → Cap3 x y i j k :=
  fun _ _ _ hi hj hk hij hjk => cup3_neg_iff.mp (hs.cup_neg.all hx hi hj hk hij hjk)

/- Generic ordering by a horizontal shear. -/

private def shearX (t : ℝ) : ℝ² →ₗ[ℝ] ℝ :=
  EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1

private theorem shear_ext {a b : ℝ²} {t : ℝ} (h : shearX t a = shearX t b) (hy : a 1 = b 1) :
    a = b := by
  change a 0 + t * a 1 = b 0 + t * b 1 at h
  rw [hy] at h
  ext i
  fin_cases i
  · exact add_right_cancel h
  · exact hy

private theorem exists_shear (S : Finset ℝ²) : ∃ t, Set.InjOn (shearX t) (↑S : Set ℝ²) := by
  let bad (p : ℝ² × ℝ²) := (p.2 0 - p.1 0) / (p.1 1 - p.2 1)
  obtain ⟨t, ht⟩ := ((S ×ˢ S).image bad).exists_notMem
  refine ⟨t, ?_⟩
  intro a ha b hb h
  apply shear_ext h
  by_contra hy
  apply ht
  refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
  change a 0 + t * a 1 = b 0 + t * b 1 at h
  exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by linarith)

private theorem collinear_of_flat {a b c : ℝ²} {t : ℝ} (hab : shearX t a ≠ shearX t b)
    (h : (b 1 - a 1) * (shearX t c - shearX t b) = (c 1 - b 1) * (shearX t b - shearX t a)) :
    Collinear ℝ {a, b, c} := by
  apply (collinear_iff_of_mem (p₀ := a) (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | hpc
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · subst p
    have hd := sub_ne_zero.mpr (Ne.symm hab)
    refine ⟨(shearX t c - shearX t a) / (shearX t b - shearX t a), ?_⟩
    rw [vadd_eq_add]
    apply shear_ext (t := t)
    · rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ hd, sub_add_cancel]
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [← sub_eq_iff_eq_add, div_mul_eq_mul_div, eq_div_iff hd]
      linarith

/-- Sort the original points by their values under a separating linear form. -/
theorem sorted_coordinates (S : Finset ℝ²) (hS : NonTrilinear (↑S : Set ℝ²)) :
    ∃ (p : Fin S.card → ℝ²) (X Y : ℝ² →ₗ[ℝ] ℝ), (∀ i, p i ∈ S) ∧
      StrictMono (X ∘ p) ∧ NoFlat (X ∘ p) (Y ∘ p) := by
  obtain ⟨t, ht⟩ := exists_shear S
  let U := S.image (shearX t)
  have hU : U.card = S.card := Finset.card_image_of_injOn ht
  have h (i : Fin S.card) : ∃ a ∈ S, shearX t a = U.orderEmbOfFin hU i :=
    Finset.mem_image.mp (U.orderEmbOfFin_mem hU i)
  choose p hp he using h
  have hx : StrictMono (shearX t ∘ p) := by
    rw [show shearX t ∘ p = U.orderEmbOfFin hU by funext i; exact he i]
    exact (U.orderEmbOfFin hU).strictMono
  have hinj : Function.Injective p := hx.injective.of_comp
  refine ⟨p, shearX t, EuclideanSpace.projₗ 1, hp, hx, ?_⟩
  intro i j k hij hjk hflat
  exact hS (hp i) (hp j) (hp k) (hinj.ne hij.ne) (hinj.ne hjk.ne)
    (hinj.ne (hij.trans hjk).ne) (collinear_of_flat (hx hij).ne hflat)

/- Supporting lines for the union of a cup and a cap. -/

/-- All increasing triples of a finite set have the prescribed orientation. -/
def AllTriples (r : α → α → α → Prop) (s : Finset α) : Prop :=
  ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → i < j → j < k → r i j k

/-- The given vertices are the left and right endpoints of `s`. -/
structure Ends (s : Finset α) (a b : α) : Prop where
  left : a ∈ s
  right : b ∈ s
  bounds : ∀ ⦃i⦄, i ∈ s → a ≤ i ∧ i ≤ b

theorem Ends.of_list {s : List α} (h : s.IsChain (· < ·)) (hs : s ≠ []) :
    Ends s.toFinset (s.head hs) (s.getLast hs) := by
  refine ⟨List.mem_toFinset.mpr (List.head_mem hs), List.mem_toFinset.mpr (List.getLast_mem hs), ?_⟩
  intro i hi
  have h' : s.Pairwise (· ≤ ·) := h.pairwise.imp fun hl => hl.le
  exact ⟨h'.rel_head (List.mem_toFinset.mp hi), h'.rel_getLast (List.mem_toFinset.mp hi)⟩

private theorem left_iff (hx : StrictMono x) (hij : i < j) {m : ℝ} :
    secant x y i j < m ↔ y j - m * x j < y i - m * x i := by
  rw [secant, div_lt_iff₀ (sub_pos.mpr (hx hij))]
  constructor <;> intro h <;> linarith

private theorem right_iff (hx : StrictMono x) (hij : i < j) {m : ℝ} :
    m < secant x y i j ↔ y i - m * x i < y j - m * x j := by
  rw [secant, lt_div_iff₀ (sub_pos.mpr (hx hij))]
  constructor <;> intro h <;> linarith

variable {C D : Finset α} {a b : α}

/-- At an internal cup vertex, all left slopes are below all right slopes. -/
private theorem cup_support (hx : StrictMono x) (ec : Ends C a b)
    (hc : AllTriples (Cup3 x y) C) (hi : i ∈ C) (hai : a < i) (hib : i < b) :
    ∃ m : ℝ, ∀ j ∈ C, j ≠ i → y i - m * x i < y j - m * x j := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (C.filter (· < i)) (fun j => secant x y j i)
    ⟨a, Finset.mem_filter.mpr ⟨ec.left, hai⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (C.filter (i < ·)) (secant x y i)
    ⟨b, Finset.mem_filter.mpr ⟨ec.right, hib⟩⟩
  obtain ⟨hu, hui⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hiv⟩ := Finset.mem_filter.mp hv
  obtain ⟨m, hm, hm'⟩ := exists_between ((cup3_iff hx hui hiv).mp (hc hu hi hv hui hiv))
  refine ⟨m, ?_⟩
  intro j hj hji
  rcases lt_or_gt_of_ne hji with h | h
  · exact (left_iff hx h).mp ((hmax j (Finset.mem_filter.mpr ⟨hj, h⟩)).trans_lt hm)
  · exact (right_iff hx h).mp (hm'.trans_le (hmin j (Finset.mem_filter.mpr ⟨hj, h⟩)))

/-- A line strictly below both endpoints is strictly below the whole cap. -/
private theorem below_cap (hx : StrictMono x) (ed : Ends D a b) (hd : AllTriples (Cap3 x y) D)
    {m z : ℝ} (ha : z < y a - m * x a) (hb : z < y b - m * x b) :
    ∀ j ∈ D, z < y j - m * x j := by
  intro j hj
  rcases (ed.bounds hj).1.eq_or_lt with e | haj
  · exact e ▸ ha
  rcases (ed.bounds hj).2.eq_or_lt with e | hjb
  · exact e.symm ▸ hb
  by_contra! h
  have hm : secant x y a j < m := (left_iff hx haj).mpr (h.trans_lt ha)
  have hm' : m < secant x y j b := (right_iff hx hjb).mpr (h.trans_lt hb)
  exact lt_asymm (hm.trans hm') ((cap3_iff hx haj hjb).mp (hd ed.left hj ed.right haj hjb))

variable {p : α → ℝ²} {X Y : ℝ² →ₗ[ℝ] ℝ}

private theorem separate_cup (hx : StrictMono (X ∘ p)) (ec : Ends C a b) (ed : Ends D a b)
    (hc : AllTriples (Cup3 (X ∘ p) (Y ∘ p)) C) (hd : AllTriples (Cap3 (X ∘ p) (Y ∘ p)) D)
    (hi : i ∈ C) :
    ∃ f : ℝ² →ₗ[ℝ] ℝ, ∀ j ∈ C ∪ D, j ≠ i → f (p i) < f (p j) := by
  have bounds {j : α} (hj : j ∈ C ∪ D) : a ≤ j ∧ j ≤ b :=
    (Finset.mem_union.mp hj).elim (fun h => ec.bounds h) (fun h => ed.bounds h)
  rcases (ec.bounds hi).1.eq_or_lt with e | hai
  · subst i
    exact ⟨X, fun j hj h => hx ((bounds hj).1.lt_of_ne h.symm)⟩
  rcases (ec.bounds hi).2.eq_or_lt with e | hib
  · subst i
    exact ⟨-X, fun j hj h => neg_lt_neg (hx ((bounds hj).2.lt_of_ne h))⟩
  obtain ⟨m, hm⟩ := cup_support hx ec hc hi hai hib
  refine ⟨Y - m • X, ?_⟩
  intro j hj hji
  rcases Finset.mem_union.mp hj with hj | hj
  · exact hm j hj hji
  · exact below_cap hx ed hd (hm a ec.left hai.ne) (hm b ec.right hib.ne') j hj

private theorem inter_card_le_two (ec : Ends C a b) (ed : Ends D a b)
    (hc : AllTriples (Cup3 x y) C) (hd : AllTriples (Cap3 x y) D) : (C ∩ D).card ≤ 2 := by
  have hsub : C ∩ D ⊆ {a, b} := by
    intro i hi
    obtain ⟨hci, hdi⟩ := Finset.mem_inter.mp hi
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h
    have hai := (ec.bounds hci).1.lt_of_ne h.1.symm
    have hib := (ec.bounds hci).2.lt_of_ne h.2
    exact lt_asymm (hc ec.left hci ec.right hai hib) (hd ed.left hdi ed.right hai hib)
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le a {b}).trans (by simp))

variable {S : Set ℝ²} {n : ℕ}

/-- Finset formulation: only the endpoints can be shared. Restrict to any `n`
vertices of the union and use the supporting linear forms in the original plane. -/
theorem polygon_of_sets (hp : ∀ i, p i ∈ S) (hx : StrictMono (X ∘ p))
    (ec : Ends C a b) (ed : Ends D a b) (hc : AllTriples (Cup3 (X ∘ p) (Y ∘ p)) C)
    (hd : AllTriples (Cap3 (X ∘ p) (Y ∘ p)) D) (hn : n + 2 ≤ C.card + D.card) :
    HasConvexNGon n S := by
  have hsize : n ≤ (C ∪ D).card := by
    have hsmall := inter_card_le_two ec ed hc hd
    have hcount := Finset.card_union_add_card_inter C D
    omega
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hsize
  refine ⟨T.image p, (Finset.card_image_of_injective T hx.injective.of_comp).trans hcard, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hp i
  intro z hz hzHull
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have hsep : ∃ f : ℝ² →ₗ[ℝ] ℝ, ∀ j ∈ C ∪ D, j ≠ i → f (p i) < f (p j) := by
    rcases Finset.mem_union.mp (hT hi) with hi | hi
    · exact separate_cup hx ec ed hc hd hi
    rw [Finset.union_comm]
    refine separate_cup (Y := -Y) hx ed ec ?_ ?_ hi
    · exact fun _ _ _ hu hv hw huv hvw => cup3_neg_iff.mpr (hd hu hv hw huv hvw)
    · exact fun _ _ _ hu hv hw huv hvw => cap3_neg_iff.mpr (hc hu hv hw huv hvw)
  obtain ⟨f, hf⟩ := hsep
  have hsub : (↑(T.image p) : Set ℝ²) \ {p i} ⊆ {q | f (p i) < f q} := by
    rintro q ⟨hq, hqi⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact hf j (hT hj) (fun e => hqi (Set.mem_singleton_iff.mpr (congrArg p e)))
  exact (lt_irrefl (f (p i))) (convexHull_min hsub (convex_halfSpace_gt f.isLinear _) hzHull)

/-- List formulation, using only the orientations of consecutive triples. -/
theorem polygon_of_lists (hp : ∀ i, p i ∈ S) (hx : StrictMono (X ∘ p))
    (h : HasCupCap (X ∘ p) (Y ∘ p) n) : HasConvexNGon n S := by
  obtain ⟨c, d, hc, hd, hcl, hdl, hhead, hlast, hn⟩ := h
  have hc0 := List.ne_nil_of_length_pos (show 0 < c.length by omega)
  have hd0 := List.ne_nil_of_length_pos (show 0 < d.length by omega)
  rw [List.head?_eq_some_head hc0, List.head?_eq_some_head hd0, Option.some.injEq] at hhead
  rw [List.getLast?_eq_some_getLast hc0, List.getLast?_eq_some_getLast hd0,
    Option.some.injEq] at hlast
  have ec := Ends.of_list hc.1 hc0
  have ed := Ends.of_list hd.1 hd0
  rw [← hhead, ← hlast] at ed
  refine polygon_of_sets (Y := Y) hp hx ec ed ?_ ?_ ?_
  · simpa only [AllTriples, List.mem_toFinset] using hc.all hx
  · simpa only [AllTriples, List.mem_toFinset] using hd.all hx
  · rwa [List.toFinset_card_of_nodup hc.1.pairwise.nodup,
      List.toFinset_card_of_nodup hd.1.pairwise.nodup]

/-- Geometric reduction. The coordinates work simultaneously for every `n`. -/
theorem reduction (S : Finset ℝ²) (hS : NonTrilinear (↑S : Set ℝ²)) :
    ∃ x y : Fin S.card → ℝ, StrictMono x ∧ NoFlat x y ∧
      ∀ n : ℕ, HasCupCap x y n → HasConvexNGon n (↑S : Set ℝ²) := by
  obtain ⟨p, X, Y, hp, hx, hf⟩ := sorted_coordinates S hS
  exact ⟨X ∘ p, Y ∘ p, hx, hf, fun _ h => polygon_of_lists (S := ↑S) hp hx h⟩

/-- A bound in sorted coordinates suffices for the upper-bound predicate in Erdős 107. -/
theorem hasConvexNGon_of_bound {N : ℕ}
    (bound : ∀ x y : Fin N → ℝ, StrictMono x → NoFlat x y → HasCupCap x y n)
    (S : Finset ℝ²) (hN : S.card = N) (hS : NonTrilinear (↑S : Set ℝ²)) :
    HasConvexNGon n (↑S : Set ℝ²) := by
  subst N
  obtain ⟨x, y, hx, hf, h⟩ := reduction S hS
  exact h n (bound x y hx hf)

/- Projective reduction with a distinguished extreme point. -/

/-- In the new chart `q` lies at vertical infinity. A line of finite slope
pulls back to a line in the old plane, with `q` on its positive side. -/
structure Anchor (S : Set ℝ²) (q : ℝ²) (p : α → ℝ²) (x y : α → ℝ) : Prop where
  root : q ∈ S
  pts : ∀ i, p i ∈ S
  inj : Function.Injective p
  extreme : ∃ X : ℝ² →ₗ[ℝ] ℝ, ∀ i, X q < X (p i)
  inc : StrictMono x
  generic : NoFlat x y
  line : ∀ (i : α) (m : ℝ), ∃ f : ℝ² →ₗ[ℝ] ℝ, f (p i) < f q ∧
    (∀ j, y i - m * x i < y j - m * x j → f (p i) < f (p j)) ∧
    (∀ j, y j - m * x j < y i - m * x i → f (p j) < f (p i))

private lemma chart_flat {u v w b c d : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : (1/v - 1/u) * (d/w - c/v) = (1/w - 1/v) * (c/v - b/u)) :
    (c-b)*(w-v) = (d-c)*(v-u) := by
  field_simp at h
  have t : v * ((c-b)*(w-v) - (d-c)*(v-u)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left hv)

omit [LinearOrder α] in
private lemma chart_line (X Y : ℝ² →ₗ[ℝ] ℝ) (q : ℝ²) (p : α → ℝ²)
    (h : ∀ i, X q < X (p i)) (i : α) (m : ℝ) :
    let x := fun i => (Y (p i) - Y q) / (X (p i) - X q)
    let y := fun i => 1 / (X (p i) - X q)
    ∃ f : ℝ² →ₗ[ℝ] ℝ, f (p i) < f q ∧
      (∀ j, y i - m * x i < y j - m * x j → f (p i) < f (p j)) ∧
      (∀ j, y j - m * x j < y i - m * x i → f (p j) < f (p i)) := by
  intro x y
  let r := y i - m * x i
  let f := -(m • Y) - r • X
  have he (j : α) : f (p j) - f q + 1 = (y j - m * x j - r) * (X (p j) - X q) := by
    have ne := (sub_pos.mpr (h j)).ne'
    simp only [f, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, x, y]
    field_simp
    ring
  have hi : f (p i) - f q + 1 = 0 := (he i).trans (by rw [show y i - m * x i = r from rfl,
    sub_self, zero_mul])
  refine ⟨f, by linarith, ?_, ?_⟩
  · intro j hj
    have ht : 0 < f (p j) - f q + 1 := by
      rw [he]; exact mul_pos (sub_pos.mpr hj) (sub_pos.mpr (h j))
    linarith
  · intro j hj
    have ht : f (p j) - f q + 1 < 0 := by
      rw [he]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hj) (sub_pos.mpr (h j))
    linarith

/-- Sort all but the leftmost point by their angle at the leftmost point.
The new coordinates are `(B/A, 1/A)` where `(A,B)` are sheared coordinates
relative to the leftmost point. -/
theorem exists_anchor (S : Finset ℝ²) {N : ℕ} (hN : S.card = N + 1)
    (hS : NonTrilinear (↑S : Set ℝ²)) :
    ∃ (q : ℝ²) (p : Fin N → ℝ²) (x y : Fin N → ℝ), Anchor (↑S) q p x y := by
  obtain ⟨t, ht⟩ := exists_shear S
  let X := shearX t
  let Y := EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image S X (Finset.card_pos.mp (by omega))
  let T := S.erase q
  have hT : T.card = N := by simp [T, Finset.card_erase_of_mem hq, hN]
  have hs : T ⊆ S := Finset.erase_subset _ _
  have hp {a} (ha : a ∈ T) : X q < X a :=
    (hmin a (hs ha)).lt_of_ne (fun e => (Finset.mem_erase.mp ha).1 (ht (hs ha) hq e.symm))
  let z := fun a => (Y a - Y q) / (X a - X q)
  have hin : Set.InjOn z (↑T : Set ℝ²) := by
    intro a ha b hb e
    by_contra hab
    have ha' := hp ha
    have hb' := hp hb
    have eq := (div_eq_div_iff (sub_pos.mpr ha').ne' (sub_pos.mpr hb').ne').mp e
    refine hS hq (hs ha) (hs hb) (ne_of_apply_ne X ha'.ne) hab (ne_of_apply_ne X hb'.ne)
      (collinear_of_flat ha'.ne ?_)
    change (Y a - Y q) * (X b - X a) = (Y b - Y a) * (X a - X q)
    linarith
  let U := T.image z
  have hU : U.card = N := (Finset.card_image_of_injOn hin).trans hT
  have he (i : Fin N) : ∃ a ∈ T, z a = U.orderEmbOfFin hU i :=
    Finset.mem_image.mp (U.orderEmbOfFin_mem hU i)
  choose p htp heq using he
  have hx : StrictMono (z ∘ p) := by
    rw [show z ∘ p = U.orderEmbOfFin hU by funext i; exact heq i]
    exact (U.orderEmbOfFin hU).strictMono
  have hi : Function.Injective p := hx.injective.of_comp
  have hd (i) := hp (htp i)
  have hm (i) := hs (htp i)
  refine ⟨q, p, z ∘ p, fun i => 1 / (X (p i) - X q), hq, hm, hi, ⟨X, hd⟩, hx, ?_,
    chart_line X Y q p hd⟩
  intro i j k hij hjk hf
  have ne : X (p i) ≠ X (p j) := fun e => hi.ne hij.ne (ht (hm i) (hm j) e)
  have eq := chart_flat (sub_pos.mpr (hd i)).ne' (sub_pos.mpr (hd j)).ne'
    (sub_pos.mpr (hd k)).ne' (b := Y (p i) - Y q) (c := Y (p j) - Y q)
    (d := Y (p k) - Y q) hf
  simp only [sub_sub_sub_cancel_right] at eq
  exact hS (hm i) (hm j) (hm k) (hi.ne hij.ne) (hi.ne hjk.ne) (hi.ne (hij.trans hjk).ne)
    (collinear_of_flat ne eq)

variable {q : ℝ²}

private theorem cup_line (hx : StrictMono x) (ec : Ends C a b) (ed : Ends D a b)
    (hc : AllTriples (Cup3 x y) C) (hd : AllTriples (Cap3 x y) D) (hi : i ∈ C) :
    ∃ m : ℝ, ∀ j ∈ C ∪ D, j ≠ i → y i - m * x i < y j - m * x j := by
  have bounds {j : α} (hj : j ∈ C ∪ D) : a ≤ j ∧ j ≤ b :=
    (Finset.mem_union.mp hj).elim (fun h => ec.bounds h) (fun h => ed.bounds h)
  have hn : (C ∪ D).Nonempty := ⟨i, Finset.mem_union_left _ hi⟩
  rcases (ec.bounds hi).1.eq_or_lt with e | hai
  · subst i
    obtain ⟨v, _, hv⟩ := Finset.exists_min_image _ (secant x y a) hn
    refine ⟨secant x y a v - 1, fun j hj h => (right_iff hx ((bounds hj).1.lt_of_ne h.symm)).mp ?_⟩
    exact (sub_lt_self _ zero_lt_one).trans_le (hv j hj)
  rcases (ec.bounds hi).2.eq_or_lt with e | hib
  · subst i
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image _ (fun j => secant x y j b) hn
    refine ⟨secant x y v b + 1, fun j hj h => (left_iff hx ((bounds hj).2.lt_of_ne h)).mp ?_⟩
    exact (hv j hj).trans_lt (lt_add_one _)
  obtain ⟨m, hm⟩ := cup_support hx ec hc hi hai hib
  refine ⟨m, ?_⟩
  intro j hj hji
  rcases Finset.mem_union.mp hj with hj | hj
  · exact hm j hj hji
  · exact below_cap hx ed hd (hm a ec.left hai.ne) (hm b ec.right hib.ne') j hj

private lemma polygon_of_separated {P : Finset ℝ²} (hs : (↑P : Set ℝ²) ⊆ S)
    (hn : n ≤ P.card) (h : ∀ z ∈ P, ∃ f : ℝ² →ₗ[ℝ] ℝ, ∀ w ∈ P, w ≠ z → f z < f w) :
    HasConvexNGon n S := by
  obtain ⟨T, ht, hc⟩ := Finset.exists_subset_card_eq hn
  refine ⟨T, hc, (Finset.coe_subset.mpr ht).trans hs, ?_⟩
  intro z hz hHull
  obtain ⟨f, hf⟩ := h z (ht hz)
  have hsub : (↑T : Set ℝ²) \ {z} ⊆ {w | f z < f w} := fun _ hw => hf _ (ht hw.1) hw.2
  exact (lt_irrefl (f z)) (convexHull_min hsub (convex_halfSpace_gt f.isLinear _) hHull)

/-- The point at infinity augments each cup by one vertex. -/
lemma Anchor.cup (ha : Anchor S q p x y) {l : List α} (hl : Cup x y l)
    (hl' : l ≠ []) (hn : n ≤ l.length + 1) : HasConvexNGon n S := by
  obtain ⟨X, hX⟩ := ha.extreme
  have ec := Ends.of_list hl.1 hl'
  have hc : AllTriples (Cup3 x y) l.toFinset := by
    simpa only [AllTriples, List.mem_toFinset] using hl.all ha.inc
  let A := insert q (l.toFinset.image p)
  have hq : q ∉ l.toFinset.image p := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact (hX i).ne (congrArg X hi.symm)
  refine polygon_of_separated (P := A) ?_ ?_ ?_
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact ha.root
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ha.pts i
  · rwa [show A = _ from rfl, Finset.card_insert_of_notMem hq,
      Finset.card_image_of_injective _ ha.inj, List.toFinset_card_of_nodup hl.1.pairwise.nodup]
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | h
  · refine ⟨X, ?_⟩
    intro w hw hw'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hw).resolve_left hw')
    exact hX j
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  have ed : Ends {l.head hl', l.getLast hl'} (l.head hl') (l.getLast hl') := by
    refine ⟨by simp, by simp, ?_⟩
    intro j hj
    apply ec.bounds
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ec.left
    · exact ec.right
  have hd : AllTriples (Cap3 x y) {l.head hl', l.getLast hl'} := by
    intro u v w hu hv hw huv hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
    grind
  obtain ⟨m, hm⟩ := cup_line ha.inc ec ed hc hd hi
  obtain ⟨f, hf, he, _⟩ := ha.line i m
  refine ⟨f, ?_⟩
  intro w hw hw'
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hf
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
  exact he j (hm j (Finset.mem_union_left _ hj) (fun e => hw' (congrArg p e)))

private theorem Anchor.polygon_aux (ha : Anchor S q p x y) (ec : Ends C a b) (ed : Ends D a b)
    (hc : AllTriples (Cup3 x y) C) (hd : AllTriples (Cap3 x y) D)
    (hn : n + 2 ≤ C.card + D.card) : HasConvexNGon n S := by
  refine polygon_of_separated (P := (C ∪ D).image p) ?_ ?_ ?_
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ha.pts i
  · rw [Finset.card_image_of_injective _ ha.inj]
    have hsmall := inter_card_le_two ec ed hc hd
    have hcount := Finset.card_union_add_card_inter C D
    omega
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨m, hm⟩ := cup_line ha.inc ec ed hc hd hi
    obtain ⟨f, _, hf, _⟩ := ha.line i m
    refine ⟨f, ?_⟩
    intro w hw hw'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    exact hf j (hm j hj (fun e => hw' (congrArg p e)))
  have hc' : AllTriples (Cup3 x (-y)) D :=
    fun _ _ _ hu hv hw huv hvw => cup3_neg_iff.mpr (hd hu hv hw huv hvw)
  have hd' : AllTriples (Cap3 x (-y)) C :=
    fun _ _ _ hu hv hw huv hvw => cap3_neg_iff.mpr (hc hu hv hw huv hvw)
  obtain ⟨m, hm⟩ := cup_line ha.inc ed ec hc' hd' hi
  obtain ⟨f, _, _, hf⟩ := ha.line i (-m)
  refine ⟨-f, ?_⟩
  intro w hw hw'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
  rw [Finset.union_comm] at hj
  have ht := hm j hj (fun e => hw' (congrArg p e))
  simp only [Pi.neg_apply] at ht
  exact neg_lt_neg (hf j (by linarith))

lemma Anchor.polygon (ha : Anchor S q p x y) (h : HasCupCap x y n) : HasConvexNGon n S := by
  obtain ⟨c, d, hc, hd, hcl, hdl, hhead, hlast, hn⟩ := h
  have hc0 := List.ne_nil_of_length_pos (show 0 < c.length by omega)
  have hd0 := List.ne_nil_of_length_pos (show 0 < d.length by omega)
  rw [List.head?_eq_some_head hc0, List.head?_eq_some_head hd0, Option.some.injEq] at hhead
  rw [List.getLast?_eq_some_getLast hc0, List.getLast?_eq_some_getLast hd0,
    Option.some.injEq] at hlast
  have ec := Ends.of_list hc.1 hc0
  have ed := Ends.of_list hd.1 hd0
  rw [← hhead, ← hlast] at ed
  refine ha.polygon_aux ec ed ?_ ?_ ?_
  · simpa only [AllTriples, List.mem_toFinset] using hc.all ha.inc
  · simpa only [AllTriples, List.mem_toFinset] using hd.all ha.inc
  · rwa [List.toFinset_card_of_nodup hc.1.pairwise.nodup,
      List.toFinset_card_of_nodup hd.1.pairwise.nodup]

end

end Erdos107.UpperGeo
