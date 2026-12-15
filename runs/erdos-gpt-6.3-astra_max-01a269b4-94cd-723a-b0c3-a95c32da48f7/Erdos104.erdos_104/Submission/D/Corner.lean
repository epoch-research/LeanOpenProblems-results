import Submission.D.Base

/-!
# Dense systems with injective additive labels

On the set of label pairs, triangle removal yields many corners. Keeping just the
origins of corners with a common increment leaves another dense set. Iterating
this operation builds the disjoint-subset addition table forbidden by `Cu.grid_bound`.
-/

noncomputable section
namespace Erdos104.D
namespace Corner

open Finset

/-- The three supports are held fixed even as we thin the set of label pairs. -/
structure Box (n : ℕ) where
  X : Finset ℝ
  Y : Finset ℝ
  Z : Finset ℝ
  hX : #X ≤ n
  hY : #Y ≤ n
  hZ : #Z ≤ n
  total : n ≤ #X + #Y + #Z

variable {n : ℕ} {T : Box n} {A : Finset (ℝ × ℝ)}

def Fits (T : Box n) (A : Finset (ℝ × ℝ)) : Prop :=
  ∀ ⦃x y⦄, (x, y) ∈ A → x ∈ T.X ∧ y ∈ T.Y ∧ x + y ∈ T.Z

/-- Origins of corners with increment `d`. -/
def origins (A : Finset (ℝ × ℝ)) (d : ℝ) :=
  A.filter fun p => (p.1 + d, p.2) ∈ A ∧ (p.1, p.2 + d) ∈ A

section Triangles
open SimpleGraph TripartiteFromTriangles

def indices (T : Box n) (A : Finset (ℝ × ℝ)) : Finset (T.X × T.Y × T.Z) :=
  univ.filter fun t => ((t.1 : ℝ), (t.2.1 : ℝ)) ∈ A ∧ (t.1 : ℝ) + t.2.1 = t.2.2

lemma mem_indices {x : T.X} {y : T.Y} {z : T.Z} :
    (x, y, z) ∈ indices T A ↔ ((x : ℝ), (y : ℝ)) ∈ A ∧ (x : ℝ) + y = z := by
  simp [indices]

instance (T : Box n) (A : Finset (ℝ × ℝ)) : ExplicitDisjoint (indices T A) where
  inj₀ := by
    intro x y z x' h h'
    exact Subtype.ext (add_right_cancel ((mem_indices.mp h).2.trans (mem_indices.mp h').2.symm))
  inj₁ := by
    intro x y z y' h h'
    exact Subtype.ext (add_left_cancel ((mem_indices.mp h).2.trans (mem_indices.mp h').2.symm))
  inj₂ := by
    intro x y z z' h h'
    exact Subtype.ext ((mem_indices.mp h).2.symm.trans (mem_indices.mp h').2)

lemma many_triangles {δ : ℝ} (hd : 0 < δ) (h : Fits T A) (hA : δ * (n : ℝ)^2 ≤ #A) :
    triangleRemovalBound (δ / 9) * (n : ℝ)^3 ≤ #((graph (indices T A)).cliqueFinset 3) := by
  have hcard : #A ≤ #(indices T A) := by
    apply card_le_card_of_surjOn (fun t => ((t.1 : ℝ), (t.2.1 : ℝ)))
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy, hz⟩ := h hxy
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩, ⟨x+y, hz⟩), mem_indices.mpr ⟨hxy, rfl⟩, rfl⟩
  have hf : (graph (indices T A)).FarFromTriangleFree (δ / 9) := by
    apply farFromTriangleFree
    simp only [Fintype.card_coe, Nat.cast_pow]
    calc
      _ ≤ δ / 9 * ((↑(3 * n : ℕ) : ℝ))^2 := by
        gcongr
        have := T.hX
        have := T.hY
        have := T.hZ
        omega
      _ = δ * (n : ℝ)^2 := by push_cast; ring
      _ ≤ _ := hA.trans (Nat.cast_le.mpr hcard)
  apply le_trans _ hf.le_card_cliqueFinset
  simp only [Fintype.card_sum, Fintype.card_coe, ← add_assoc]
  gcongr
  exact T.total

/-- All triangles, not just the explicit ones, encode corners. The third
vertex determines the increment once the horizontal and vertical vertices are fixed. -/
lemma triangles_le (h : Fits T A) :
    #((graph (indices T A)).cliqueFinset 3) ≤
      ∑ d ∈ (T.X ×ˢ T.X).image (fun p => p.2 - p.1), #(origins A d) := by
  let D := (T.X ×ˢ T.X).image (fun p => p.2 - p.1)
  let step : T.X × T.Y × T.Z → ℝ := fun t => (t.2.2 : ℝ) - t.1 - t.2.1
  let U := univ.filter fun t : T.X × T.Y × T.Z =>
    ((t.1 : ℝ), (t.2.1 : ℝ)) ∈ origins A (step t)
  have hu : #((graph (indices T A)).cliqueFinset 3) ≤ #U := by
    apply card_le_card_of_surjOn toTriangle
    intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨x, y, z, he, hxy, hxz, hyz⟩ := graph_triple huv huw hvw
    obtain ⟨z', hz'⟩ := Graph.in₀₁_iff.mp hxy
    obtain ⟨y', hy'⟩ := Graph.in₀₂_iff.mp hxz
    obtain ⟨x', hx'⟩ := Graph.in₁₂_iff.mp hyz
    refine ⟨(x, y, z), mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
    obtain ⟨h₁, e₁⟩ := mem_indices.mp hx'
    obtain ⟨h₂, e₂⟩ := mem_indices.mp hy'
    refine mem_filter.mpr ⟨(mem_indices.mp hz').1, ?_⟩
    have ex : (x : ℝ) + step (x,y,z) = x' := by dsimp [step]; linarith
    have ey : (y : ℝ) + step (x,y,z) = y' := by dsimp [step]; linarith
    change ((x : ℝ) + step (x,y,z), (y : ℝ)) ∈ A ∧ ((x : ℝ), (y : ℝ) + step (x,y,z)) ∈ A
    rw [ex, ey]
    exact ⟨h₁, h₂⟩
  have hD : Set.MapsTo step ↑U ↑D := by
    rintro ⟨x, y, z⟩ ht
    have hx := (h (mem_filter.mp (mem_filter.mp ht).2).2.1).1
    exact mem_image.mpr ⟨(_, _), mem_product.mpr ⟨x.property, hx⟩, add_sub_cancel_left _ _⟩
  apply hu.trans
  rw [card_eq_sum_card_fiberwise hD]
  refine sum_le_sum fun d _ => ?_
  apply card_le_card_of_injOn (fun t => ((t.1 : ℝ), (t.2.1 : ℝ)))
  · intro t ht
    obtain ⟨htU, he⟩ := mem_filter.mp ht
    rw [← he]
    exact (mem_filter.mp htU).2
  · rintro ⟨x,y,z⟩ ht ⟨x',y',z'⟩ ht' he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he |>.imp Subtype.ext Subtype.ext
    have hz := (mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm
    have : z = z' := Subtype.ext (sub_left_injective (sub_left_injective hz))
    rw [this]

end Triangles

/-- Ordered pairs in a support realizing a given difference. -/
def changes (X : Finset ℝ) (d : ℝ) :=
  (X ×ˢ X).filter fun p => p.2 - p.1 = d

lemma sum_changes_le {X : Finset ℝ} (hX : #X ≤ n) (D : Finset ℝ) :
    ∑ d ∈ D, (#(changes X d) : ℝ) ≤ (n : ℝ)^2 := by
  norm_cast
  unfold changes
  rw [sum_card_fiberwise_eq_card_filter (X ×ˢ X) D (fun p => p.2 - p.1)]
  apply (card_filter_le _ _).trans
  rw [card_product, sq]
  exact Nat.mul_le_mul hX hX

lemma origins_le_changes (h : Fits T A) (d : ℝ) :
    (#(origins A d) : ℝ) ≤ (#(changes T.X d) : ℝ) * #(changes T.Y d) := by
  norm_cast
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => ((p.1, p.1 + d), (p.2, p.2 + d)))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hxy, hx, hy⟩ := mem_filter.mp hp
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(h hxy).1, (h hx).1⟩, add_sub_cancel_left _ _⟩,
       mem_filter.mpr ⟨mem_product.mpr ⟨(h hxy).2.1, (h hy).2.1⟩, add_sub_cancel_left _ _⟩⟩
  · exact fun _ _ _ _ he => congrArg (fun p => (p.1.1, p.2.1)) he

lemma origins_le_sq (h : Fits T A) (d : ℝ) : (#(origins A d) : ℝ) ≤ (n : ℝ)^2 := by
  norm_cast
  apply (card_filter_le _ _).trans
  have hsub : A ⊆ T.X ×ˢ T.Y := by
    rintro ⟨x,y⟩ hp
    exact mem_product.mpr ⟨(h hp).1, (h hp).2.1⟩
  apply (card_le_card hsub).trans
  rw [card_product, sq]
  exact Nat.mul_le_mul T.hX T.hY

/-- If every increment under consideration has few origins, the total number
of corners is small: charge each increment to the more frequent difference. -/
lemma few_corners (h : Fits T A) {ε : ℝ} (he : 0 < ε) (D : Finset ℝ)
    (hf : ∀ d ∈ D, (#(origins A d) : ℝ) ≤ ε^2 * (n : ℝ)^2) :
    ∑ d ∈ D, (#(origins A d) : ℝ) ≤ 2 * ε * (n : ℝ)^3 := by
  calc
    _ ≤ ∑ d ∈ D, ε * n * ((#(changes T.X d) : ℝ) + #(changes T.Y d)) := by
      apply sum_le_sum
      intro d hd
      rcases le_total (#(changes T.X d) : ℝ) (ε * n) with hle | hge
      · apply (origins_le_changes h d).trans
        exact mul_le_mul hle (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
      · apply (hf d hd).trans
        rw [← mul_pow, sq]
        exact mul_le_mul_of_nonneg_left (hge.trans (le_add_of_nonneg_right (by positivity)))
          (by positivity)
    _ ≤ ε * n * ((n : ℝ)^2 + (n : ℝ)^2) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (sum_changes_le T.hX D) (sum_changes_le T.hY D))
        (by positivity)
    _ = _ := by ring

/-- A positive density of label pairs persists on passing to corner origins,
with a common increment avoiding an arbitrary bounded set. -/
lemma dense_step (δ : ℝ) (hd : 0 < δ) (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ L : ℕ, ∀ {n : ℕ} {T : Box n} {A : Finset (ℝ × ℝ)},
    L ≤ n → Fits T A → δ * (n : ℝ)^2 ≤ #A →
    ∀ F : Finset ℝ, #F ≤ m → ∃ d ∉ F, η * (n : ℝ)^2 ≤ #(origins A d) := by
  let ε := SimpleGraph.triangleRemovalBound (δ / 9) / 3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (m / ε)
  refine ⟨ε^2, by positivity, L, ?_⟩
  intro n T A hn h hA F hF
  have hm : (m : ℝ) < ε * n := (div_lt_iff₀' he).mp (hL.trans_le (Nat.cast_le.mpr hn))
  have hn' : (0 : ℝ) < n := pos_of_mul_pos_right ((Nat.cast_nonneg m).trans_lt hm) he.le
  by_contra! hno
  let D := (T.X ×ˢ T.X).image fun p => p.2 - p.1
  have hall : SimpleGraph.triangleRemovalBound (δ / 9) * (n : ℝ)^3 ≤
      ∑ d ∈ D, (#(origins A d) : ℝ) := by
    apply (many_triangles hd h hA).trans
    exact_mod_cast triangles_le h
  have hsmall := few_corners h he (D \ F) fun d hd => (hno d (mem_sdiff.mp hd).2).le
  have hbad : ∑ d ∈ D ∩ F, (#(origins A d) : ℝ) ≤ m * (n : ℝ)^2 := by
    apply (sum_le_card_nsmul _ _ _ (fun d _ => origins_le_sq h d)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hF))
      (by positivity)
  rw [← sum_inter_add_sum_sdiff D F] at hall
  apply hall.not_gt
  calc
    _ ≤ (m : ℝ) * (n : ℝ)^2 + 2 * ε * (n : ℝ)^3 := add_le_add hbad hsmall
    _ < ε * n * (n : ℝ)^2 + 2 * ε * (n : ℝ)^3 := by gcongr
    _ = _ := by unfold ε; ring

section Cubes
variable {ι : Type} {s : Finset ι} {w : ι → ℝ} {B : Finset (ℝ × ℝ)}

/-- Every point of `B` is the origin of a cube inside `A`, with the same
increments `w` indexed by `s`. -/
structure Cubes (A B : Finset (ℝ × ℝ)) (s : Finset ι) (w : ι → ℝ) : Prop where
  unique : ∀ I ⊆ s, ∀ J ⊆ s, (∑ i ∈ I, w i) = (∑ j ∈ J, w j) → I = J
  covered : ∀ ⦃x y⦄, (x,y) ∈ B → ∀ I ⊆ s, ∀ J ⊆ s, Disjoint I J →
    (x + ∑ i ∈ I, w i, y + ∑ j ∈ J, w j) ∈ A

lemma Cubes.fits (c : Cubes A B s w) (h : Fits T A) : Fits T B := by
  intro x y hxy
  apply h
  simpa using c.covered hxy ∅ (empty_subset _) ∅ (empty_subset _) (disjoint_empty_right _)

/-- A fresh increment can only create a collision between two subset sums if
it is the difference of two old subset sums. -/
def forbidden (s : Finset ι) (w : ι → ℝ) : Finset ℝ :=
  (s.powerset ×ˢ s.powerset).image fun p => (∑ i ∈ p.1, w i) - ∑ j ∈ p.2, w j

variable [DecidableEq ι]

lemma Cubes.extend (c : Cubes A B s w) {d : ℝ} (hd : d ∉ forbidden s w) (i : ι) :
    Cubes A (origins B d) (insert i s) (Function.update w i d) := by
  have avoid : ∀ I ⊆ s, ∀ J ⊆ s, d ≠ (∑ a ∈ I, w a) - ∑ b ∈ J, w b := by
    intro I hI J hJ he
    exact hd (mem_image.mpr ⟨(I,J), mem_product.mpr
      ⟨mem_powerset.mpr hI, mem_powerset.mpr hJ⟩, he.symm⟩)
  constructor
  · intro I hI J hJ he
    by_cases hi : i ∈ I
    · rw [sum_update_of_mem hi, sdiff_singleton_eq_erase] at he
      have hI' := subset_insert_iff.mp hI
      by_cases hj : i ∈ J
      · rw [sum_update_of_mem hj, sdiff_singleton_eq_erase] at he
        have e := c.unique _ hI' _ (subset_insert_iff.mp hJ) (add_left_cancel he)
        exact (insert_erase hi).symm.trans ((congrArg (insert i) e).trans (insert_erase hj))
      · rw [sum_update_of_notMem hj] at he
        exact (avoid _ ((subset_insert_iff_of_notMem hj).mp hJ) _ hI' (eq_sub_of_add_eq he)).elim
    · rw [sum_update_of_notMem hi] at he
      have hI' := (subset_insert_iff_of_notMem hi).mp hI
      by_cases hj : i ∈ J
      · rw [sum_update_of_mem hj, sdiff_singleton_eq_erase] at he
        exact (avoid _ hI' _ (subset_insert_iff.mp hJ) (eq_sub_of_add_eq he.symm)).elim
      · rw [sum_update_of_notMem hj] at he
        exact c.unique _ hI' _ ((subset_insert_iff_of_notMem hj).mp hJ) he
  · intro x y hxy I hI J hJ hdis
    obtain ⟨hb, hx, hy⟩ := mem_filter.mp hxy
    by_cases hi : i ∈ I
    · have hj := disjoint_left.mp hdis hi
      rw [sum_update_of_mem hi, sdiff_singleton_eq_erase, sum_update_of_notMem hj, ← add_assoc]
      exact c.covered hx _ (subset_insert_iff.mp hI) _ ((subset_insert_iff_of_notMem hj).mp hJ)
        (hdis.mono_left (erase_subset _ _))
    · have hI' := (subset_insert_iff_of_notMem hi).mp hI
      rw [sum_update_of_notMem hi]
      by_cases hj : i ∈ J
      · rw [sum_update_of_mem hj, sdiff_singleton_eq_erase, ← add_assoc]
        exact c.covered hy _ hI' _ (subset_insert_iff.mp hJ) (hdis.mono_right (erase_subset _ _))
      · rw [sum_update_of_notMem hj]
        exact c.covered hb _ hI' _ ((subset_insert_iff_of_notMem hj).mp hJ) hdis

/-- Build the cube one coordinate at a time, retaining a positive density of
possible origins at every stage. -/
lemma dense_cubes (s : Finset ι) (δ : ℝ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ L : ℕ, ∀ {n : ℕ} {T : Box n} {A : Finset (ℝ × ℝ)},
    L ≤ n → Fits T A → δ * (n : ℝ)^2 ≤ #A →
    ∃ B : Finset (ℝ × ℝ), η * (n : ℝ)^2 ≤ #B ∧ ∃ w, Cubes A B s w := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨δ, hd, 0, ?_⟩
    intro n T A _ _ hA
    refine ⟨A, hA, fun _ => 0, ?_, ?_⟩
    · exact fun _ hI _ hJ _ => (subset_empty.mp hI).trans (subset_empty.mp hJ).symm
    · intro x y hxy I hI J hJ _
      simpa [subset_empty.mp hI, subset_empty.mp hJ] using hxy
  | @insert i s _ ih =>
    obtain ⟨η, he, L, hL⟩ := ih
    obtain ⟨θ, ht, M, hM⟩ := dense_step η he #(s.powerset ×ˢ s.powerset)
    refine ⟨θ, ht, max L M, ?_⟩
    intro n T A hn h hA
    obtain ⟨B, hB, w, c⟩ := hL ((le_max_left _ _).trans hn) h hA
    obtain ⟨d, hd, hc⟩ := hM ((le_max_right _ _).trans hn) (c.fits h) hB
      (forbidden s w) card_image_le
    exact ⟨origins B d, hc, _, c.extend hd i⟩

end Cubes

section Systems
variable {E : System} {a b c : ℕ → ℝ}

def pair (a b : ℕ → ℝ) (e : Edge) : ℝ × ℝ := (a (fst e), b (mid e))

/-- No edges coalesce when passing to label pairs: their sum recovers the
third label, and all three label maps are injective on their supports. -/
lemma pair_set (hl : labels a b c E) (ha : Set.InjOn a ↑(E.image fst))
    (hb : Set.InjOn b ↑(E.image mid)) (hc : Set.InjOn c ↑(E.image lst)) :
    #(E.image (pair a b)) = #E ∧ ∃ T : Box (N E), Fits T (E.image (pair a b)) := by
  constructor
  · apply card_image_of_injOn
    intro e he e' he' h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have h₃ : c (lst e) = c (lst e') := by rw [← hl e he, ← hl e' he', h₁, h₂]
    exact Prod.ext (ha (mem_image_of_mem _ he) (mem_image_of_mem _ he') h₁)
      (Prod.ext (hb (mem_image_of_mem _ he) (mem_image_of_mem _ he') h₂)
                (hc (mem_image_of_mem _ he) (mem_image_of_mem _ he') h₃))
  · let T : Box (N E) := {
      X := (E.image fst).image a
      Y := (E.image mid).image b
      Z := (E.image lst).image c
      hX := by rw [card_image_of_injOn ha]; exact le_max_left _ _
      hY := by rw [card_image_of_injOn hb]; exact le_max_of_le_right (le_max_left _ _)
      hZ := by rw [card_image_of_injOn hc]; exact le_max_of_le_right (le_max_right _ _)
      total := by
        rw [card_image_of_injOn ha, card_image_of_injOn hb, card_image_of_injOn hc]
        unfold N
        omega }
    refine ⟨T, ?_⟩
    intro x y hxy
    obtain ⟨e, he, heq⟩ := mem_image.mp hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    rw [hl e he]
    exact ⟨mem_image_of_mem a (mem_image_of_mem fst he),
      mem_image_of_mem b (mem_image_of_mem mid he), mem_image_of_mem c (mem_image_of_mem lst he)⟩

/-- The edges of the label cube give a geometric grid. Representatives for
the three axes may be read off along the two empty-set slices. -/
lemma grid_of_cubes (hr : Realized E) (hl : labels a b c E) (ha : Set.InjOn a ↑(E.image fst))
    (hb : Set.InjOn b ↑(E.image mid)) (hc : Set.InjOn c ↑(E.image lst))
    {k : ℕ} {w : Fin k → ℝ} {B : Finset (ℝ × ℝ)} (hB : B.Nonempty)
    (q : Cubes (E.image (pair a b)) B univ w) : Cu.Grid k := by
  obtain ⟨⟨x,y⟩, hxy⟩ := hB
  obtain ⟨X,Y,Z,P,hX,hY,hZ,hP,hR⟩ := hr
  let f (I : Finset (Fin k)) := ∑ i ∈ I, w i
  have hf : Function.Injective f := fun I J => q.unique _ (subset_univ I) _ (subset_univ J)
  let e (I J : Finset (Fin k)) := Function.invFunOn (pair a b) ↑E (x + f I, y + f J)
  have edge (I J) (h : Disjoint I J) : e I J ∈ E ∧ pair a b (e I J) = (x + f I, y + f J) :=
    Function.invFunOn_pos (mem_image.mp (q.covered hxy I (subset_univ _) J (subset_univ _) h))
  have hx I J (h : Disjoint I J) : a (fst (e I J)) = x + f I := (Prod.mk.inj (edge I J h).2).1
  have hy I J (h : Disjoint I J) : b (mid (e I J)) = y + f J := (Prod.mk.inj (edge I J h).2).2
  have hz I J (h : Disjoint I J) : c (lst (e I J)) = x + y + f (I ∪ J) := by
    rw [← hl _ (edge I J h).1, hx I J h, hy I J h]
    unfold f
    rw [sum_union h]
    ring
  have hz' I : c (lst (e I ∅)) = x + y + f I := by simpa using hz I ∅ (disjoint_empty_right _)
  have h₁ I : fst (e I ∅) ∈ E.image fst :=
    mem_image_of_mem _ (edge I ∅ (disjoint_empty_right _)).1
  have h₂ J : mid (e ∅ J) ∈ E.image mid :=
    mem_image_of_mem _ (edge ∅ J (disjoint_empty_left _)).1
  have h₃ I : lst (e I ∅) ∈ E.image lst :=
    mem_image_of_mem _ (edge I ∅ (disjoint_empty_right _)).1
  refine ⟨fun I => X (fst (e I ∅)), fun J => Y (mid (e ∅ J)), fun K => Z (lst (e K ∅)),
    fun I J => P (e I J), ?_, ?_, ?_, ?_, ?_⟩
  · intro I J he
    have hi := hX (h₁ I) (h₁ J) he
    apply hf
    apply add_left_cancel (a := x)
    rw [← hx I ∅ (disjoint_empty_right _), ← hx J ∅ (disjoint_empty_right _), hi]
  · intro I J he
    have hi := hY (h₂ I) (h₂ J) he
    apply hf
    apply add_left_cancel (a := y)
    rw [← hy ∅ I (disjoint_empty_left _), ← hy ∅ J (disjoint_empty_left _), hi]
  · intro I J he
    have hi := hZ (h₃ I) (h₃ J) he
    apply hf
    apply add_left_cancel (a := x + y)
    rw [← hz' I, ← hz' J, hi]
  · intro I J M R hIJ hMR he
    have hi := hP (edge I J hIJ).1 (edge M R hMR).1 he
    have hh := (edge I J hIJ).2.symm.trans ((congrArg (pair a b) hi).trans (edge M R hMR).2)
    exact ⟨hf (add_left_cancel (Prod.mk.inj hh).1), hf (add_left_cancel (Prod.mk.inj hh).2)⟩
  · intro I J h
    have he := (edge I J h).1
    have hi := ha (h₁ I) (mem_image_of_mem _ he)
      ((hx I ∅ (disjoint_empty_right _)).trans (hx I J h).symm)
    have hj := hb (h₂ J) (mem_image_of_mem _ he)
      ((hy ∅ J (disjoint_empty_left _)).trans (hy I J h).symm)
    have hk := hc (h₃ (I ∪ J)) (mem_image_of_mem _ he) ((hz' _).trans (hz I J h).symm)
    dsimp only
    rw [hi, hj, hk]
    exact hR _ he

end Systems
end Corner

open Corner in
theorem few_injective (δ : ℝ) (hd : 0 < δ) : ∃ L : ℕ, ∀ {E : System} {a b c : ℕ → ℝ},
    Realized E → labels a b c E → L ≤ N E →
    Set.InjOn a ↑(E.image fst) → Set.InjOn b ↑(E.image mid) → Set.InjOn c ↑(E.image lst) →
    ¬ Large δ E := by
  obtain ⟨k, hk⟩ := Cu.grid_bound
  obtain ⟨η, he, L, hL⟩ := dense_cubes (Finset.univ : Finset (Fin k)) δ hd
  refine ⟨max 1 L, ?_⟩
  intro E a b c hr hl hn ha hb hc hlarge
  obtain ⟨hcard, T, hT⟩ := pair_set hl ha hb hc
  obtain ⟨B, hB, w, hw⟩ := hL ((le_max_right _ _).trans hn) hT (by rw [hcard]; exact hlarge)
  have hn' : 0 < N E := (le_max_left 1 L).trans hn
  have hp : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hB
  exact hk (grid_of_cubes hr hl ha hb hc (Finset.card_pos.mp (Nat.cast_pos.mp hp)) hw)

end Erdos104.D
