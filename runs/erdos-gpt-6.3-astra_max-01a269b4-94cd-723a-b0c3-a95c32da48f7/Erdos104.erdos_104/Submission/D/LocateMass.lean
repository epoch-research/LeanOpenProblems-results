import Submission.D.Paint

/-!
## Averaging over a bounded paint

The cost of a tag is the sum of its three pair areas. We can afford to enlarge
some classes, for example to assign a child the size of its parent. A tag
carrying enough edges relative to this cost has comparable sides by slimness.
-/

noncomputable section
namespace Erdos104.D.Locate
open Finset

variable {D n : ℕ} {s : Finset ℕ} {f g : ℕ → ℕ}

/-- A map of multiplicity at most `D` increases a sum by at most that factor. -/
lemma sum_pull {α β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β}
    {π : α → β} (hm : ∀ a ∈ S, π a ∈ T) (hc : ∀ b, #(S.filter fun a => π a = b) ≤ D)
    {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) :
    ∑ a ∈ S, w (π a) ≤ (D : ℝ) * ∑ b ∈ T, w b := by
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun b _ => ?_
  calc
    _ = ∑ _a ∈ S with π _a = b, w b :=
      sum_congr rfl fun _ ha => congrArg w (mem_filter.mp ha).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc b)) (hw b)

/-- On colors that occur, refinement induces a parent map. -/
lemma parent (h : refines D s f g) :
    ∃ u : ℕ → ℕ, (∀ x ∈ s, u (g x) = f x) ∧
      ∀ i, #((s.image g).filter fun j => u j = i) ≤ D := by
  have hg : ∀ j, ∃ i, ∀ x ∈ s, g x = j → f x = i := by
    intro j
    by_cases hj : j ∈ s.image g
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
      exact ⟨f y, fun x hx => h.1 x hx y hy⟩
    · exact ⟨0, fun x hx he => (hj (mem_image.mpr ⟨x, hx, he⟩)).elim⟩
  choose u hu using hg
  refine ⟨u, fun x hx => (hu (g x) x hx rfl).symm, fun i => ?_⟩
  refine le_trans (card_le_card ?_) (h.2 i)
  intro j hj
  obtain ⟨hj, hi⟩ := mem_filter.mp hj
  obtain ⟨x, hx, he⟩ := mem_image.mp hj
  exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, (hu j x hx he).trans hi⟩, he⟩

lemma child_count (h : refines D s f g) : #(s.image g) ≤ D * #(s.image f) := by
  obtain ⟨u, hu, hc⟩ := parent h
  refine card_le_mul_card_image_of_maps_to (f := u) ?_ D (fun i _ => hc i)
  intro j hj
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
  exact mem_image.mpr ⟨x, hx, (hu x hx).symm⟩

def mass (s : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) : ℝ := #(s.filter fun x => f x = i)

lemma mass_sum (s : Finset ℕ) (f : ℕ → ℕ) : ∑ i ∈ s.image f, mass s f i = s.card := by
  unfold mass
  rw [← Nat.cast_sum, ← card_eq_sum_card_image]

lemma mass_le (h : refines D s f g) {x : ℕ} (hx : x ∈ s) :
    mass s g (g x) ≤ mass s f (f x) := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy, h.1 y hy x hx he⟩

structure Paid (D n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) : Prop where
  dom : ∀ i, mass s f i ≤ w i
  total : ∑ i ∈ s.image f, w i ≤ ((D : ℝ) + 1) * n

lemma Paid.nn {w : ℕ → ℝ} (h : Paid D n s f w) (i : ℕ) : 0 ≤ w i :=
  (Nat.cast_nonneg _).trans (h.dom i)

lemma paid_mass (f : ℕ → ℕ) (hn : s.card ≤ n) : Paid D n s f (mass s f) := by
  refine ⟨fun _ => le_rfl, ?_⟩
  rw [mass_sum, add_mul, one_mul]
  exact (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_left (by positivity))

lemma paid_pad (hD : 0 < D) (hn : s.card ≤ n) {M : ℕ} (hm : #(s.image f) * M ≤ n) :
    Paid D n s f (fun i => mass s f i + M) := by
  refine ⟨fun i => le_add_of_nonneg_right (Nat.cast_nonneg _), ?_⟩
  rw [sum_add_distrib, mass_sum, sum_const, nsmul_eq_mul, add_mul, one_mul]
  have h : (1 : ℝ) ≤ D := by exact_mod_cast hD
  refine add_le_add ((Nat.cast_le.mpr hn).trans (le_mul_of_one_le_left (by positivity) h)) ?_
  exact_mod_cast hm

/-- Charging each child the mass of its parent costs at most `D` copies of
all vertices, even though individual children may be much smaller. -/
lemma paid_parent (hn : s.card ≤ n) (h : refines D s f g) :
    ∃ w, Paid D n s g w ∧ ∀ x ∈ s, w (g x) = mass s f (f x) := by
  obtain ⟨u, hu, hc⟩ := parent h
  refine ⟨fun j => mass s f (u j), ⟨?_, ?_⟩, fun x hx => congrArg _ (hu x hx)⟩
  · intro j
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, (hu x hx).symm.trans (congrArg u he)⟩
  · have hm : ∀ j ∈ s.image g, u j ∈ s.image f := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨x, hx, (hu x hx).symm⟩
    refine le_trans (sum_pull hm hc (w := mass s f) (fun _ => Nat.cast_nonneg _)) ?_
    rw [mass_sum, add_mul, one_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))

variable {E F : System} {p : Paint} {X Y Z : ℕ → ℝ}

lemma pair_sum {A B : Finset ℕ} {T : Finset Edge} (r v : Edge → ℕ)
    (hx : Paid D n A f X) (hy : Paid D n B g Y)
    (hm : ∀ t ∈ T, r t ∈ A.image f ∧ v t ∈ B.image g)
    (hc : ∀ i j, #(T.filter fun t => r t = i ∧ v t = j) ≤ D) :
    (∑ t ∈ T, X (r t) * Y (v t)) ≤ (D : ℝ) * (((D : ℝ) + 1) * n)^2 := by
  have hb : ∀ ij : ℕ × ℕ, #(T.filter fun t => (r t, v t) = ij) ≤ D := by
    rintro ⟨i,j⟩
    simpa only [Prod.mk.injEq] using hc i j
  have hmem : ∀ t ∈ T, (r t, v t) ∈ A.image f ×ˢ B.image g :=
    fun t ht => mem_product.mpr (hm t ht)
  refine le_trans (sum_pull hmem hb (w := fun ij => X ij.1 * Y ij.2)
    (fun _ => mul_nonneg (hx.nn _) (hy.nn _))) ?_
  rw [sum_product, ← sum_mul_sum, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hx.total hy.total (sum_nonneg' hy.nn)
    (by positivity)) (Nat.cast_nonneg _)

/-- The three pair areas are summed, not the volumes of the boxes. -/
def cost (X Y Z : ℕ → ℝ) (t : Edge) :=
  X (fst t) * Y (mid t) + Y (mid t) * Z (lst t) + Z (lst t) * X (fst t)

def factor (D : ℕ) : ℝ := 3 * D * ((D : ℝ) + 1)^2

lemma cost_bound (hp : bounded D E p)
    (hx : Paid D (N E) (E.image fst) p.a X) (hy : Paid D (N E) (E.image mid) p.b Y)
    (hz : Paid D (N E) (E.image lst) p.c Z) :
    ∑ t ∈ E.image p.showAt, cost X Y Z t ≤ factor D * (N E : ℝ)^2 := by
  have hm : ∀ t ∈ E.image p.showAt, fst t ∈ (E.image fst).image p.a ∧
      mid t ∈ (E.image mid).image p.b ∧ lst t ∈ (E.image lst).image p.c := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact ⟨mem_image_of_mem p.a (mem_image_of_mem fst he),
      mem_image_of_mem p.b (mem_image_of_mem mid he), mem_image_of_mem p.c (mem_image_of_mem lst he)⟩
  have hxy := pair_sum fst mid hx hy (fun t ht => ⟨(hm t ht).1, (hm t ht).2.1⟩)
    (fun i j => (hp i j).1)
  have hyz := pair_sum mid lst hy hz (fun t ht => (hm t ht).2) (fun i j => (hp i j).2.1)
  have hzx := pair_sum lst fst hz hx (fun t ht => ⟨(hm t ht).2.2, (hm t ht).1⟩)
    (fun i j => (hp i j).2.2)
  unfold cost factor
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [hxy,hyz,hzx]

lemma sides {q x y z u v w e : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hux : u ≤ x) (hvy : v ≤ y) (hwz : w ≤ z)
    (huv : e ≤ u * v) (hvw : e ≤ v * w) (hwu : e ≤ w * u)
    (he : q * (x*y + y*z + z*x) ≤ e) :
    q^3 * (max u (max v w))^2 ≤ e ∧ q*x ≤ max u (max v w) ∧
      q * max u (max v w) ≤ y ∧ q*y ≤ x := by
  have hx := hu.trans_le hux
  have hy := hv.trans_le hvy
  have hz := hw.trans_le hwz
  have hxy : q*(x*y) ≤ e := le_trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity : 0 ≤ y*z)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ z*x))) hq.le) he
  have hyz : q*(y*z) ≤ e := le_trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (by positivity : 0 ≤ x*y)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ z*x))) hq.le) he
  have hzx : q*(z*x) ≤ e := le_trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity : 0 ≤ x*y + y*z)) hq.le) he
  have hxv : q*x ≤ v := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hzx, hvw, mul_le_mul_of_nonneg_left hwz hv.le]
  have hzv : q*z ≤ v := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [hzx, huv, mul_le_mul_of_nonneg_right hux hv.le]
  have hyu : q*y ≤ u := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hyz, hwu, mul_le_mul_of_nonneg_right hwz hu.le]
  have hzu : q*z ≤ u := by
    apply le_of_mul_le_mul_right _ hy
    linarith only [hyz, huv, mul_le_mul_of_nonneg_left hvy hu.le]
  have hnx : q * max u (max v w) ≤ x := by
    rw [mul_max_of_nonneg _ _ hq.le, mul_max_of_nonneg _ _ hq.le]
    exact (max_le (mul_le_of_le_one_left hu.le hq') (max_le
      ((mul_le_mul_of_nonneg_left hvy hq.le).trans hyu)
      ((mul_le_mul_of_nonneg_left hwz hq.le).trans hzu))).trans hux
  have hny : q * max u (max v w) ≤ y := by
    rw [mul_max_of_nonneg _ _ hq.le, mul_max_of_nonneg _ _ hq.le]
    exact (max_le ((mul_le_mul_of_nonneg_left hux hq.le).trans hxv) (max_le
      (mul_le_of_le_one_left hv.le hq') ((mul_le_mul_of_nonneg_left hwz hq.le).trans hzv))).trans hvy
  refine ⟨?_, hxv.trans (le_max_of_le_right (le_max_left _ _)), hny, hyu.trans hux⟩
  calc
    _ = q * (q * max u (max v w) * (q * max u (max v w))) := by ring
    _ ≤ q * (x*y) := mul_le_mul_of_nonneg_left (mul_le_mul hnx hny (by positivity) hx.le) hq.le
    _ ≤ _ := hxy

lemma proj_mass {r : Edge → ℕ} {i : ℕ} (h : Paid D n (E.image r) f X)
    (hf : F ⊆ E) (hc : ∀ e ∈ F, f (r e) = i) : ((F.image r).card : ℝ) ≤ X i := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.dom i)
  intro a ha
  obtain ⟨e, he, rfl⟩ := mem_image.mp ha
  exact mem_filter.mpr ⟨mem_image_of_mem _ (hf he), hc e he⟩

/-- From any sufficiently large collection `S` of edges, take a single tag
in which the projection sizes, charged masses, and edge count are comparable. -/
lemma dense_tag {r q : ℝ} {S : System} (hq : 0 < q) (hq' : q ≤ 1)
    (hr : q * factor D < r^2) (hs : Slim E) (hn : 0 < N E) (hp : bounded D E p)
    (hx : Paid D (N E) (E.image fst) p.a X) (hy : Paid D (N E) (E.image mid) p.b Y)
    (hS : S ⊆ E) (hbig : r^2 * (N E : ℝ)^2 ≤ S.card) :
    ∃ e ∈ S, ∃ F ⊆ E, oneTag p F ∧ Large (q^3) F ∧
      q * X (p.a (fst e)) ≤ N F ∧ q * N F ≤ Y (p.b (mid e)) ∧
      q * Y (p.b (mid e)) ≤ X (p.a (fst e)) := by
  let T := E.image p.showAt
  let U := fun t => S.filter (fun e => p.showAt e = t)
  let Z := mass (E.image lst) p.c
  have hz : Paid D (N E) (E.image lst) p.c Z :=
    paid_mass _ (le_max_of_le_right (le_max_right _ _))
  have hsum : (∑ t ∈ T, ((U t).card : ℝ)) = S.card := by
    unfold U T
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem (fun e he => mem_image_of_mem _ (hS he))]
  have hlt : (∑ t ∈ T, q * cost X Y Z t) < ∑ t ∈ T, ((U t).card : ℝ) := by
    rw [hsum, ← mul_sum]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cost_bound hp hx hy hz) hq.le) ?_
    rw [← mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hr (by positivity)) hbig
  obtain ⟨t, _, ht⟩ := exists_lt_of_sum_lt hlt
  have hc : 0 ≤ cost X Y Z t := add_nonneg (add_nonneg (mul_nonneg (hx.nn _) (hy.nn _))
    (mul_nonneg (hy.nn _) (hz.nn _))) (mul_nonneg (hz.nn _) (hx.nn _))
  have hne : (U t).Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_nonneg hq.le hc).trans_lt ht))
  have hfe : U t ⊆ E := (filter_subset _ _).trans hS
  have htag : ∀ e ∈ U t, p.showAt e = t := fun _ he => (mem_filter.mp he).2
  have hu := hs.sub hfe
  have hpos (v : Edge → ℕ) : 0 < ((U t).image v).card := (hne.image v).card_pos
  have hb := sides hq hq' (Nat.cast_pos.mpr (hpos fst)) (Nat.cast_pos.mpr (hpos mid))
    (Nat.cast_pos.mpr (hpos lst))
    (proj_mass hx hfe (fun e he => congrArg fst (htag e he)))
    (proj_mass hy hfe (fun e he => congrArg mid (htag e he)))
    (proj_mass hz hfe (fun e he => congrArg lst (htag e he)))
    (Clean.pair_card _ _ hu.1) (Clean.pair_card _ _ hu.2.1) (Clean.pair_card _ _ hu.2.2) ht.le
  obtain ⟨e, he⟩ := hne
  refine ⟨e, (mem_filter.mp he).1, U t, hfe,
    fun a ha b hb => (htag a ha).trans (htag b hb).symm, ?_⟩
  have heq := htag e he
  subst t
  simp only [Large, N, Nat.cast_max]
  exact hb

end Erdos104.D.Locate
