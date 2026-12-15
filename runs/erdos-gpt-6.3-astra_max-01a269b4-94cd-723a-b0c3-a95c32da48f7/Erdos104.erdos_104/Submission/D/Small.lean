import Submission.D.Corner

/-!
# Small parts of an additive labeling

We bound the number of distinct tags, then use the bounded number of edges
in each small part. For the tag bound, a label with a large fiber is rare;
for the other labels we can separate vertices of each fiber by a bounded
number of colors and apply `few_injective` within each color triple.
-/

noncomputable section
namespace Erdos104.D
namespace Small

open Finset

lemma card_le_cube (E : System) : #E ≤ (N E)^3 := by
  have h : E ⊆ E.image fst ×ˢ E.image mid ×ˢ E.image lst := by
    intro e he
    exact mem_product.mpr ⟨mem_image_of_mem fst he, mem_product.mpr
      ⟨mem_image_of_mem mid he, mem_image_of_mem lst he⟩⟩
  apply (card_le_card h).trans
  rw [card_product, card_product, pow_succ, sq, mul_assoc]
  exact Nat.mul_le_mul (le_max_left _ _) (Nat.mul_le_mul
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))

/-- Use an ambient bound `n` on all three projections, even for subsystems
whose own projection sizes do not reach the threshold of `few_injective`. -/
lemma uniform (η : ℝ) (he : 0 < η) : ∃ T : ℕ, ∀ {n : ℕ} {F : System} {a b c : ℕ → ℝ},
    T ≤ n → N F ≤ n → Realized F → labels a b c F →
    Set.InjOn a ↑(F.image fst) → Set.InjOn b ↑(F.image mid) → Set.InjOn c ↑(F.image lst) →
    (#F : ℝ) ≤ η * (n : ℝ)^2 := by
  obtain ⟨K, hK⟩ := few_injective η he
  obtain ⟨T, hT⟩ := exists_nat_gt ((K : ℝ)^3 / η)
  refine ⟨T, ?_⟩
  intro n F a b c hn hF hr hl ha hb hc
  by_cases hk : K ≤ N F
  · have ht : (#F : ℝ) < η * (N F : ℝ)^2 := lt_of_not_ge (hK hr hl hk ha hb hc)
    exact ht.le.trans (by gcongr)
  · calc
      (#F : ℝ) ≤ (K : ℝ)^3 := by
        exact_mod_cast (card_le_cube F).trans (Nat.pow_le_pow_left (le_of_not_ge hk) 3)
      _ ≤ (n : ℝ) * η := (div_le_iff₀ he).mp (hT.le.trans (Nat.cast_le.mpr hn))
      _ ≤ η * (n : ℝ)^2 := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ he.le
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n

section Fibers

variable {s : Finset ℕ} {a : ℕ → ℝ} {x y L : ℕ}

def fiber (s : Finset ℕ) (a : ℕ → ℝ) (u : ℝ) := s.filter fun x => a x = u

def heavy (L : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) :=
  (s.image a).filter fun u => L < #(fiber s a u)

lemma heavy_card (L : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) : #(heavy L s a) * L ≤ #s := by
  calc
    _ = ∑ _u ∈ heavy L s a, L := by simp
    _ ≤ ∑ u ∈ heavy L s a, #(fiber s a u) := sum_le_sum fun _ hu => (mem_filter.mp hu).2.le
    _ ≤ #s := by
      unfold fiber
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

/-- Count possible tags specified by one heavy label and a vertex of a
second part. -/
lemma pair_bound {n : ℕ} {t : Finset ℕ} {η : ℝ} (he : 0 < η) (hL : 1 ≤ L * η)
    (hs : #s ≤ n) (ht : #t ≤ n) (a : ℕ → ℝ) (f : ℝ × ℕ → Tag) :
    (#((heavy L s a ×ˢ t).image f) : ℝ) ≤ η * (n : ℝ)^2 := by
  have hm : (#(heavy L s a) : ℝ) * L ≤ n := by exact_mod_cast (heavy_card L s a).trans hs
  have hh : (#(heavy L s a) : ℝ) ≤ η * n := by
    calc
      _ = (#(heavy L s a) : ℝ) * 1 := (mul_one _).symm
      _ ≤ (#(heavy L s a) : ℝ) * (L * η) := by gcongr
      _ = (#(heavy L s a) : ℝ) * L * η := (mul_assoc _ _ _).symm
      _ ≤ (n : ℝ) * η := by gcongr
      _ = _ := mul_comm _ _
  calc
    _ ≤ (#(heavy L s a ×ˢ t) : ℝ) := Nat.cast_le.mpr card_image_le
    _ ≤ η * n * (n : ℝ) := by rw [card_product, Nat.cast_mul]; gcongr
    _ = _ := by rw [sq, mul_assoc]

/-- An index in the fiber, used to separate vertices with equal labels. -/
def index (s : Finset ℕ) (x : ℕ) : ℕ :=
  if h : x ∈ s then (s.equivFin ⟨x, h⟩).val else 0

lemma index_lt (hx : x ∈ s) : index s x < #s := by
  rw [index, dif_pos hx]
  exact Fin.isLt _

lemma index_inj (hx : x ∈ s) (hy : y ∈ s) (h : index s x = index s y) : x = y := by
  rw [index, dif_pos hx, index, dif_pos hy] at h
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext h))

def color (s : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) := index (fiber s a (a x)) x

lemma color_lt (hx : x ∈ s) (h : a x ∉ heavy L s a) : color s a x < L := by
  have hf : #(fiber s a (a x)) ≤ L :=
    le_of_not_gt fun ht => h (mem_filter.mpr ⟨mem_image_of_mem _ hx, ht⟩)
  exact (index_lt (s := fiber s a (a x)) (mem_filter.mpr ⟨hx, rfl⟩)).trans_le hf

lemma injOn_color {F : System} {p : Edge → ℕ} {i : ℕ}
    (h : ∀ e ∈ F, p e ∈ s ∧ color s a (p e) = i) : Set.InjOn a ↑(F.image p) := by
  intro x hx y hy he
  obtain ⟨e, he₁, rfl⟩ := mem_image.mp hx
  obtain ⟨f, hf₁, rfl⟩ := mem_image.mp hy
  obtain ⟨hx, hi⟩ := h e he₁
  obtain ⟨hy, hj⟩ := h f hf₁
  have heq := hi.trans hj.symm
  unfold color at heq
  rw [he] at heq
  exact index_inj (s := fiber s a (a (p f))) (mem_filter.mpr ⟨hx, he⟩)
    (mem_filter.mpr ⟨hy, rfl⟩) heq

end Fibers

section Light

def colors (L : ℕ) := range L ×ˢ range L ×ˢ range L

def code (E : System) (a b c : ℕ → ℝ) (e : Edge) : Edge :=
  (color (E.image fst) a (fst e), color (E.image mid) b (mid e), color (E.image lst) c (lst e))

def light (L : ℕ) (E : System) (a b c : ℕ → ℝ) :=
  E.filter fun e => code E a b c e ∈ colors L

/-- All edges with bounded color indices can be counted, including any
whose label is heavy but whose particular index happens to be small. -/
lemma light_bound (η : ℝ) (he : 0 < η) (L : ℕ) (hL : 0 < L) :
    ∃ T : ℕ, ∀ {E : System} {a b c : ℕ → ℝ}, Realized E → labels a b c E → T ≤ N E →
      (#(light L E a b c) : ℝ) ≤ η * (N E : ℝ)^2 := by
  obtain ⟨T, hT⟩ := uniform (η / (L : ℝ)^3) (by positivity)
  refine ⟨T, ?_⟩
  intro E a b c hr hl hn
  unfold light
  rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ colors L, η / (L : ℝ)^3 * (N E : ℝ)^2 := by
      refine sum_le_sum fun i _ => ?_
      let F := E.filter fun e => code E a b c e = i
      have hs : F ⊆ E := filter_subset _ _
      have hm (p : Edge → ℕ) : #(F.image p) ≤ #(E.image p) :=
        card_le_card (image_subset_image hs)
      have hN : N F ≤ N E := max_le_max (hm fst) (max_le_max (hm mid) (hm lst))
      have hi (e) (h : e ∈ F) : code E a b c e = i := (mem_filter.mp h).2
      apply hT hn hN (hr.sub hs) (fun e h => hl e (hs h))
      · exact injOn_color fun e h => ⟨mem_image_of_mem _ (hs h), congrArg fst (hi e h)⟩
      · exact injOn_color fun e h => ⟨mem_image_of_mem _ (hs h), congrArg mid (hi e h)⟩
      · exact injOn_color fun e h => ⟨mem_image_of_mem _ (hs h), congrArg lst (hi e h)⟩
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, colors, card_product, card_product, card_range]
      push_cast
      field_simp

end Light

lemma cover_bound {S A B C R : Finset Tag} {r : ℝ} (h : S ⊆ A ∪ (B ∪ (C ∪ R)))
    (ha : (#A : ℝ) ≤ r) (hb : (#B : ℝ) ≤ r) (hc : (#C : ℝ) ≤ r) (hr : (#R : ℝ) ≤ r) :
    (#S : ℝ) ≤ 4 * r := by
  have hcard : #S ≤ #A + (#B + (#C + #R)) :=
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  calc
    _ ≤ (#A : ℝ) + (#B + (#C + (#R : ℝ))) := by exact_mod_cast hcard
    _ ≤ r + (r + (r + r)) := add_le_add ha (add_le_add hb (add_le_add hc hr))
    _ = _ := by ring

/-- A tag either has a heavy label, in which case a second coordinate
completes it by additivity, or comes from an edge counted in `light`. -/
lemma few_tags (δ : ℝ) (hd : 0 < δ) : ∃ T : ℕ, ∀ {E : System} {a b c : ℕ → ℝ},
    Realized E → labels a b c E → T ≤ N E →
    (#(E.image (tag a b c)) : ℝ) ≤ δ * (N E : ℝ)^2 := by
  let η := δ / 4
  have he : 0 < η := by unfold η; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / η)
  have hpos : 0 < L := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 1 / η).trans hL)
  have hmul : 1 ≤ L * η := (div_le_iff₀ he).mp hL.le
  obtain ⟨T, hT⟩ := light_bound η he L hpos
  refine ⟨T, ?_⟩
  intro E a b c hr hl hn
  let A := (heavy L (E.image fst) a ×ˢ E.image mid).image fun p => (p.1, b p.2, p.1 + b p.2)
  let B := (heavy L (E.image mid) b ×ˢ E.image fst).image fun p => (a p.2, p.1, a p.2 + p.1)
  let C := (heavy L (E.image lst) c ×ˢ E.image fst).image fun p => (a p.2, p.1 - a p.2, p.1)
  have hcov : E.image (tag a b c) ⊆ A ∪ (B ∪ (C ∪ (light L E a b c).image (tag a b c))) := by
    apply image_subset_iff.mpr
    intro e h
    have hx := mem_image_of_mem fst h
    have hy := mem_image_of_mem mid h
    have hz := mem_image_of_mem lst h
    rw [mem_union, mem_union, mem_union]
    by_cases ha : a (fst e) ∈ heavy L (E.image fst) a
    · left
      refine mem_image.mpr ⟨(a (fst e), mid e), mem_product.mpr ⟨ha, hy⟩, ?_⟩
      simp only [tag, hl e h]
    right
    by_cases hb : b (mid e) ∈ heavy L (E.image mid) b
    · left
      refine mem_image.mpr ⟨(b (mid e), fst e), mem_product.mpr ⟨hb, hx⟩, ?_⟩
      simp only [tag, hl e h]
    right
    by_cases hc : c (lst e) ∈ heavy L (E.image lst) c
    · left
      refine mem_image.mpr ⟨(c (lst e), fst e), mem_product.mpr ⟨hc, hx⟩, ?_⟩
      simp only [tag, ← hl e h, add_sub_cancel_left]
    right
    apply mem_image_of_mem
    exact mem_filter.mpr ⟨h, mem_product.mpr ⟨mem_range.mpr (color_lt hx ha),
      mem_product.mpr ⟨mem_range.mpr (color_lt hy hb), mem_range.mpr (color_lt hz hc)⟩⟩⟩
  have hx : #(E.image fst) ≤ N E := le_max_left _ _
  have hy : #(E.image mid) ≤ N E := le_max_of_le_right (le_max_left _ _)
  have hz : #(E.image lst) ≤ N E := le_max_of_le_right (le_max_right _ _)
  rw [show δ = 4 * η by unfold η; ring, mul_assoc]
  apply cover_bound hcov
  · exact pair_bound he hmul hx hy a _
  · exact pair_bound he hmul hy hx b _
  · exact pair_bound he hmul hz hx c _
  · exact (Nat.cast_le.mpr card_image_le).trans (hT hr hl hn)

end Small

open Finset in
theorem few_small (δ : ℝ) (hd : 0 < δ) (M : ℕ) : ∃ L : ℕ, ∀ {E : System} {a b c : ℕ → ℝ},
    Realized E → labels a b c E → L ≤ N E →
    (∑ t ∈ (E.image (tag a b c)).filter (fun t => N (part E a b c t) < M),
      ((part E a b c t).card : ℝ)) ≤ δ * (N E : ℝ)^2 := by
  obtain ⟨T, hT⟩ := Small.few_tags (δ / ((M : ℝ) + 1)^3) (by positivity)
  refine ⟨T, ?_⟩
  intro E a b c hr hl hn
  let U := (E.image (tag a b c)).filter fun t => N (part E a b c t) < M
  have hb : ∀ t ∈ U, ((part E a b c t).card : ℝ) ≤ ((M : ℝ) + 1)^3 := by
    intro t ht
    have hm : N (part E a b c t) < M := (mem_filter.mp ht).2
    exact_mod_cast (Small.card_le_cube _).trans
      (Nat.pow_le_pow_left (hm.le.trans (Nat.le_succ M)) 3)
  calc
    _ ≤ #U • ((M : ℝ) + 1)^3 := sum_le_card_nsmul _ _ _ hb
    _ ≤ (#(E.image (tag a b c)) : ℝ) * ((M : ℝ) + 1)^3 := by
      rw [nsmul_eq_mul]
      have hu : #U ≤ #(E.image (tag a b c)) := card_filter_le _ _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)
    _ ≤ δ / ((M : ℝ) + 1)^3 * (N E : ℝ)^2 * ((M : ℝ) + 1)^3 :=
      mul_le_mul_of_nonneg_right (hT hr hl hn) (by positivity)
    _ = _ := by field_simp

end Erdos104.D
