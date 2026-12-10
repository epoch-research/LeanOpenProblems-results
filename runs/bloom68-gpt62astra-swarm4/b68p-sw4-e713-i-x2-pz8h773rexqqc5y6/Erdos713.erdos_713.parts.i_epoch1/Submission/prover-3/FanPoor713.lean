import FormalConjecturesUtil

/-!
# Poor roots of a fan

The distinguished vertex of the `K_{2,m+1}` is on its `(m+1)`-side.
A poor root has a blocker of size at most `N` off the root. First discard
all incidences from poor roots to their blockers. In the remaining graph
a heavy wedge at `v` has *another* common neighbour in the blocker of `v`.
Transposing this square gives a linear bound for the number of heavy wedges,
without incurring any `N`-dependence in the leading term.
-/

namespace Erdos713.FanPoor

open Finset SimpleGraph
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

/-- A rooted fan disjoint from `W` off its root. The two spokes are distinct;
all `m` extra points are common neighbours and avoid both `W` and the root.
Looplessness excludes the spokes themselves from the extra points. -/
def RootedFanAvoids (D : SimpleGraph V) (v : V) (m : ℕ) (W : Finset V) : Prop :=
  ∃ x y : V, x ≠ y ∧ D.Adj v x ∧ D.Adj v y ∧ x ∉ W ∧ y ∉ W ∧
    m ≤ ((D.neighborFinset x ∩ D.neighborFinset y) \ insert v W).card

/-- Every collection of at most `N` forbidden vertices can be avoided off `v`.
It is harmless for that collection to contain `v` itself. -/
def FanAffluent (D : SimpleGraph V) (v : V) (m N : ℕ) : Prop :=
  ∀ W : Finset V, W.card ≤ N → RootedFanAvoids D v m W

/-- The poor-induced graph, keeping the remaining vertices as isolates. -/
def poorGraph (D : SimpleGraph V) (m N : ℕ) : SimpleGraph V where
  Adj x y := D.Adj x y ∧ ¬ FanAffluent D x m N ∧ ¬ FanAffluent D y m N
  symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun _ h ↦ h.1.ne rfl

@[simp] theorem poorGraph_adj {D : SimpleGraph V} {m N : ℕ} {x y : V} :
    (poorGraph D m N).Adj x y ↔ D.Adj x y ∧ ¬ FanAffluent D x m N ∧ ¬ FanAffluent D y m N :=
  Iff.rfl

/-- `poorGraph` really is the induced graph, extended by isolates to `V`. -/
theorem poorGraph_eq_spanningCoe (D : SimpleGraph V) (m N : ℕ) :
    poorGraph D m N = (D.induce {v | ¬ FanAffluent D v m N}).spanningCoe := by
  ext x y
  constructor
  · intro h
    exact ⟨h.1.ne, ⟨x, h.2.1⟩, ⟨y, h.2.2⟩, h.1, rfl, rfl⟩
  · rintro ⟨_, a, b, hab, rfl, rfl⟩
    exact ⟨hab, a.property, b.property⟩

theorem poorGraph_card_eq_induce (D : SimpleGraph V) (m N : ℕ) :
    (poorGraph D m N).edgeFinset.card = (D.induce {v | ¬ FanAffluent D v m N}).edgeFinset.card := by
  rw [poorGraph_eq_spanningCoe]
  convert! card_edgeFinset_map (Function.Embedding.subtype _) (D.induce {v | ¬ FanAffluent D v m N})

@[simp] theorem rootedFanAvoids_erase {D : SimpleGraph V} {v : V} {m : ℕ} {W : Finset V} :
    RootedFanAvoids D v m (W.erase v) ↔ RootedFanAvoids D v m W := by
  have he : insert v (W.erase v) = insert v W := by
    by_cases hv : v ∈ W <;> simp [hv]
  constructor <;> rintro ⟨x, y, hxy, hx, hy, hxW, hyW, hc⟩
  · exact ⟨x, y, hxy, hx, hy, fun h ↦ hxW (mem_erase.mpr ⟨hx.ne.symm, h⟩),
      fun h ↦ hyW (mem_erase.mpr ⟨hy.ne.symm, h⟩), by rwa [he] at hc⟩
  · exact ⟨x, y, hxy, hx, hy, fun h ↦ hxW (mem_of_mem_erase h),
      fun h ↦ hyW (mem_of_mem_erase h), by rwa [he]⟩

private noncomputable abbrev common (D : SimpleGraph V) (x y : V) : Finset V :=
  D.neighborFinset x ∩ D.neighborFinset y

private lemma mem_common {D : SimpleGraph V} {x y z : V} :
    z ∈ common D x y ↔ D.Adj x z ∧ D.Adj y z := by simp [common]

private lemma common_mono {J D : SimpleGraph V} (hle : J ≤ D) (x y : V) :
    common J x y ⊆ common D x y := fun _ hz ↦
  mem_common.mpr ⟨hle (mem_common.mp hz).1, hle (mem_common.mp hz).2⟩

/-- Unpack the cardinal condition into labelled, mutually distinct extra
points. This form is convenient when extending a partial guest drawing. -/
theorem rootedFanAvoids_iff_witnesses {D : SimpleGraph V} {v : V} {m : ℕ} {W : Finset V} :
    RootedFanAvoids D v m W ↔
      ∃ x y : V, x ≠ y ∧ D.Adj v x ∧ D.Adj v y ∧ x ∉ W ∧ y ∉ W ∧
        ∃ z : Fin m ↪ V, ∀ i, D.Adj x (z i) ∧ D.Adj y (z i) ∧ z i ≠ v ∧ z i ∉ W := by
  constructor
  · rintro ⟨x, y, hxy, hx, hy, hxW, hyW, hc⟩
    let S := common D x y \ insert v W
    obtain ⟨z, hz⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m) (s := S)
      (by simpa only [Fintype.card_fin] using hc)
    refine ⟨x, y, hxy, hx, hy, hxW, hyW, z, ?_⟩
    intro i
    obtain ⟨ha, hb⟩ := mem_sdiff.mp (hz (Set.mem_range_self i))
    obtain ⟨hzx, hzy⟩ := mem_common.mp ha
    exact ⟨hzx, hzy, fun he ↦ hb (mem_insert.mpr (.inl he)),
      fun hw ↦ hb (mem_insert_of_mem hw)⟩
  · rintro ⟨x, y, hxy, hx, hy, hxW, hyW, z, hz⟩
    let S := common D x y \ insert v W
    let f : Fin m ↪ S := ⟨fun i ↦ ⟨z i, mem_sdiff.mpr ⟨mem_common.mpr ⟨(hz i).1, (hz i).2.1⟩,
      fun hi ↦ (mem_insert.mp hi).elim (hz i).2.2.1 (hz i).2.2.2⟩⟩,
      fun _ _ he ↦ z.injective (congrArg Subtype.val he)⟩
    refine ⟨x, y, hxy, hx, hy, hxW, hyW, ?_⟩
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_embedding f

/-- The predicate describes an actual (not necessarily induced) copy of
`K_{2,m+1}`: `Bool` indexes the two spokes, `.inr none` is the specified root,
and the `.inr (some i)` are the `m` extra distinct vertices. -/
theorem rootedFanAvoids_iff_copy {D : SimpleGraph V} {v : V} {m : ℕ} {W : Finset V} :
    RootedFanAvoids D v m W ↔
      ∃ c : (completeBipartiteGraph Bool (Option (Fin m))).Copy D,
        c (.inr none) = v ∧ ∀ a, a ≠ .inr none → c a ∉ W := by
  rw [rootedFanAvoids_iff_witnesses]
  constructor
  · rintro ⟨x, y, hxy, hx, hy, hxW, hyW, z, hz⟩
    let L : Bool → V | false => x | true => y
    let R : Option (Fin m) → V | none => v | some i => z i
    have hinc (b : Bool) (j : Option (Fin m)) : D.Adj (L b) (R j) := by
      cases b <;> cases j with
      | none => first | exact hx.symm | exact hy.symm
      | some i => first | exact (hz i).1 | exact (hz i).2.1
    have hL : Function.Injective L := by
      rintro (_|_) (_|_) he <;> first | rfl | exact (hxy he).elim | exact (hxy he.symm).elim
    have hR : Function.Injective R := by
      rintro (_|i) (_|j) he
      · rfl
      · exact ((hz j).2.2.1 he.symm).elim
      · exact ((hz i).2.2.1 he).elim
      · exact congrArg some (z.injective he)
    let c : (completeBipartiteGraph Bool (Option (Fin m))).Copy D :=
      ⟨⟨Sum.elim L R, by
        rintro (b|i) (d|j) ha
        · simp [completeBipartiteGraph_adj] at ha
        · exact hinc b j
        · exact (hinc d i).symm
        · simp [completeBipartiteGraph_adj] at ha⟩,
        Sum.elim_injective.mpr ⟨hL, hR, fun b i ↦ (hinc b i).ne⟩⟩
    refine ⟨c, rfl, ?_⟩
    rintro ((_|_)|(_|i)) ha
    · exact hxW
    · exact hyW
    · exact (ha rfl).elim
    · exact (hz i).2.2.2
  · rintro ⟨c, rfl, h⟩
    have cross (b : Bool) (j : Option (Fin m)) : D.Adj (c (.inl b)) (c (.inr j)) :=
      c.toHom.map_adj (by simp [completeBipartiteGraph_adj])
    let z : Fin m ↪ V := ⟨fun i ↦ c (.inr (some i)),
      fun _ _ he ↦ Option.some.inj (Sum.inr.inj (c.injective he))⟩
    refine ⟨c (.inl false), c (.inl true), fun he ↦ Bool.false_ne_true (Sum.inl.inj (c.injective he)),
      (cross false none).symm, (cross true none).symm, h _ (by simp), h _ (by simp), z, ?_⟩
    intro i
    refine ⟨cross false (some i), cross true (some i), ?_, h _ (by simp)⟩
    intro he
    exact Option.some_ne_none _ (Sum.inr.inj (c.injective he))

/-- The data actually used after removing the blocked incidences. -/
private structure Clean (D J : SimpleGraph V) (m N : ℕ) (W : V → Finset V) : Prop where
  le : J ≤ D
  small : ∀ v, (W v).card ≤ N
  nself : ∀ v, v ∉ W v
  safe : ∀ {v x}, J.Adj v x → x ∉ W v
  blocked : ∀ {v x}, J.Adj v x → ¬ RootedFanAvoids D v m (W v)

/-- Choose one blocker per poor vertex and discard at most `N*n` edges. -/
private lemma clean_exists (D : SimpleGraph V) (m N : ℕ) :
    ∃ (J : SimpleGraph V) (W : V → Finset V), Clean D J m N W ∧
      (poorGraph D m N).edgeFinset.card ≤ J.edgeFinset.card + N * Fintype.card V := by
  have chooseW (v : V) : ∃ S : Finset V, S.card ≤ N ∧ v ∉ S ∧
      (¬ FanAffluent D v m N → ¬ RootedFanAvoids D v m S) := by
    by_cases hv : FanAffluent D v m N
    · exact ⟨∅, by simp, by simp, fun hn ↦ (hn hv).elim⟩
    · obtain ⟨T, hT, hf⟩ : ∃ T : Finset V, T.card ≤ N ∧ ¬ RootedFanAvoids D v m T := by
        simpa only [FanAffluent, not_forall, exists_prop] using hv
      exact ⟨T.erase v, (card_le_card (erase_subset v T)).trans hT, by simp,
        fun _ h ↦ hf (rootedFanAvoids_erase.mp h)⟩
  choose W hsize hnself hblock using chooseW
  let H := poorGraph D m N
  let E : Finset (Sym2 V) := univ.biUnion fun v ↦ (W v).image (fun w ↦ s(v,w))
  let J := H.deleteEdges E
  have hJ : J ≤ H := H.deleteEdges_le _
  have hE : E.card ≤ N * Fintype.card V := calc
    _ ≤ ∑ v, ((W v).image (fun w ↦ s(v,w))).card := card_biUnion_le
    _ ≤ ∑ _v : V, N := sum_le_sum fun v _ ↦ card_image_le.trans (hsize v)
    _ = _ := by simp [mul_comm]
  refine ⟨J, W, ⟨fun _ _ h ↦ (hJ h).1, hsize, hnself, ?_, fun h ↦ hblock _ (hJ h).2.1⟩, ?_⟩
  · intro v x hvx hx
    apply (deleteEdges_adj.mp hvx).2
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_image_of_mem _ hx⟩
  · dsimp only [J]
    rw [edgeFinset_deleteEdges]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hE _)

private lemma Clean.few {D J : SimpleGraph V} {m N : ℕ} {W : V → Finset V}
    (h : Clean D J m N W) {v x y : V} (hxy : x ≠ y) (hx : J.Adj v x) (hy : J.Adj v y) :
    (common D x y \ insert v (W v)).card < m :=
  lt_of_not_ge fun hc ↦ h.blocked hx ⟨x, y, hxy, h.le hx, h.le hy, h.safe hx, h.safe hy, hc⟩

/-- Any pair seen from a surviving centre has bounded *ambient* codegree. -/
private lemma Clean.ambient_cap {D J : SimpleGraph V} {m N : ℕ} {W : V → Finset V}
    (h : Clean D J m N W) {v x y : V} (hxy : x ≠ y) (hx : J.Adj v x) (hy : J.Adj v y) :
    (common D x y).card ≤ N + m + 1 := by
  have := h.few hxy hx hy
  have := h.small v
  have := card_insert_le v (W v)
  have := card_le_card_sdiff_add_card (s := common D x y) (t := insert v (W v))
  omega

private lemma Clean.cap {D J : SimpleGraph V} {m N : ℕ} {W : V → Finset V}
    (h : Clean D J m N W) {x y : V} (hxy : x ≠ y) :
    (common J x y).card ≤ N + m + 1 := by
  rcases (common J x y).eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he]
  · obtain ⟨hx, hy⟩ := mem_common.mp hv
    exact (card_le_card (common_mono h.le x y)).trans (h.ambient_cap hxy hx.symm hy.symm)

/-- A heavy wedge must complete to a square whose opposite corner is a blocker. -/
private lemma Clean.charged {D J : SimpleGraph V} {m N : ℕ} {W : V → Finset V}
    (h : Clean D J m N W) {v x y : V} (hxy : x ≠ y) (hx : J.Adj v x) (hy : J.Adj v y)
    (hi : m < (common J x y).card) : ∃ w ∈ W v, w ∈ common J x y := by
  by_contra! hn
  have hs : (common J x y).erase v ⊆ common D x y \ insert v (W v) := by
    intro z hz
    obtain ⟨hzv, hzJ⟩ := mem_erase.mp hz
    exact mem_sdiff.mpr ⟨common_mono h.le _ _ hzJ, fun hmem ↦
      (mem_insert.mp hmem).elim hzv (fun hw ↦ hn z hw hzJ)⟩
  have he := card_erase_of_mem (mem_common.mpr ⟨hx.symm, hy.symm⟩)
  have := card_le_card hs
  have := h.few hxy hx hy
  omega

private def Heavy (J : SimpleGraph V) (m : ℕ) (p : V × V) : Prop :=
  p.1 ≠ p.2 ∧ m < (common J p.1 p.2).card

private lemma Clean.heavy_at {D J : SimpleGraph V} {m N : ℕ} {W : V → Finset V}
    (h : Clean D J m N W) (v : V) :
    ((J.neighborFinset v ×ˢ J.neighborFinset v).filter (Heavy J m)).card ≤
      N * (N + m + 1)^2 := by
  let Q (w : V) := common J v w ×ˢ common J v w
  have hs : (J.neighborFinset v ×ˢ J.neighborFinset v).filter (Heavy J m) ⊆
      (W v).biUnion Q := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hmem, hxy, hi⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hmem
    have hx' := (J.mem_neighborFinset _ _).mp hx
    have hy' := (J.mem_neighborFinset _ _).mp hy
    obtain ⟨w, hw, hc⟩ := h.charged hxy hx' hy' hi
    obtain ⟨hxw, hyw⟩ := mem_common.mp hc
    exact mem_biUnion.mpr ⟨w, hw, mem_product.mpr
      ⟨mem_common.mpr ⟨hx', hxw.symm⟩, mem_common.mpr ⟨hy', hyw.symm⟩⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ w ∈ W v, (Q w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ W v, (N + m + 1)^2 := by
      apply sum_le_sum; intro w hw
      have hne : v ≠ w := fun he ↦ h.nself v (he ▸ hw)
      simpa only [Q, card_product, sq] using Nat.mul_self_le_mul_self (h.cap hne)
    _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right _ (h.small v)

/-- Count ordered wedges with a specified endpoint predicate in two ways. -/
private lemma swap_wedges (J : SimpleGraph V) (P : V × V → Prop) :
    (∑ p ∈ univ.filter P, (common J p.1 p.2).card) =
      ∑ v, ((J.neighborFinset v ×ˢ J.neighborFinset v).filter P).card := by
  let r (p : V × V) (v : V) := J.Adj p.1 v ∧ J.Adj p.2 v
  have above (p : V × V) : univ.bipartiteAbove r p = common J p.1 p.2 := by
    ext v; simp [r, common]
  have below (v : V) : (univ.filter P).bipartiteBelow r v =
      (J.neighborFinset v ×ˢ J.neighborFinset v).filter P := by
    ext p
    simp only [mem_bipartiteBelow, mem_filter, mem_univ, true_and, mem_product,
      mem_neighborFinset, r]
    exact ⟨fun h ↦ ⟨⟨h.2.1.symm, h.2.2.symm⟩, h.1⟩,
      fun h ↦ ⟨h.2, h.1.1.symm, h.1.2.symm⟩⟩
  simpa only [above, below] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := univ.filter P) (t := univ))

/-- Diagonals contribute the sum of degrees. Light distinct pairs contribute
at most `m*n²`, and the transposed blocker charge controls all the rest. -/
private lemma Clean.degree_sq {D J : SimpleGraph V} {m N : ℕ} {W : V → Finset V}
    (h : Clean D J m N W) :
    (∑ v, J.degree v ^ 2) ≤ (∑ v, J.degree v) + m * Fintype.card V ^ 2 +
      N * (N + m + 1)^2 * Fintype.card V := by
  have hall : (∑ p : V × V, (common J p.1 p.2).card) = ∑ v, J.degree v ^ 2 := by
    simpa only [filter_true, card_product, card_neighborFinset_eq_degree, sq] using
      swap_wedges J (fun _ ↦ True)
  have hhigh : (∑ p ∈ univ.filter (Heavy J m), (common J p.1 p.2).card) ≤
      N * (N + m + 1)^2 * Fintype.card V := calc
    _ = _ := swap_wedges J (Heavy J m)
    _ ≤ ∑ _v : V, N * (N + m + 1)^2 := sum_le_sum fun v _ ↦ h.heavy_at v
    _ = _ := by simp [mul_comm]
  have hdiag : (∑ p : V × V, if p.2 = p.1 then J.degree p.1 else 0) = ∑ v, J.degree v := by
    rw [Fintype.sum_prod_type]; simp
  have charge (p : V × V) : (common J p.1 p.2).card ≤
      (if p.2 = p.1 then J.degree p.1 else 0) + m +
      (if Heavy J m p then (common J p.1 p.2).card else 0) := by
    rcases p with ⟨x, y⟩
    by_cases hd : y = x
    · subst y; simp [common, Heavy]
    · by_cases hh : Heavy J m (x, y)
      · simp [hh]
      · have hc : (common J x y).card ≤ m := le_of_not_gt fun hi ↦ hh ⟨Ne.symm hd, hi⟩
        simpa only [if_neg hd, if_neg hh, zero_add, add_zero] using hc
  rw [← hall]
  calc
    _ ≤ _ := sum_le_sum fun p _ ↦ charge p
    _ = (∑ v, J.degree v) + m * Fintype.card V ^ 2 +
        ∑ p ∈ univ.filter (Heavy J m), (common J p.1 p.2).card := by
      simp only [sum_add_distrib, hdiag, sum_const, card_univ, Fintype.card_prod,
        nsmul_eq_mul, Nat.cast_id, sum_filter, sq, mul_comm m]
    _ ≤ _ := Nat.add_le_add_left hhigh _

/-- Solve the quadratic obtained from degree Cauchy–Schwarz, keeping the
coefficient of the square-root main term equal to one. This also works at
`n = 0` and requires no division by the order. -/
private lemma quadratic_bound {x a n k : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hh : x^2 ≤ n*x + a^2 + k*n^2) : x ≤ a + 2*(k+1)*n := by
  by_cases hx : x ≤ n
  · nlinarith only [hx, ha, hn, mul_nonneg hk hn]
  · have h₁ : (x-n)^2 ≤ a^2 + k*n^2 := by
      nlinarith only [hh, mul_nonneg hn (sub_nonneg.mpr (le_of_not_ge hx))]
    have h₂ : k ≤ (k+1)^2 := by nlinarith only [hk, sq_nonneg k]
    have h₃ : a^2 + k*n^2 ≤ (a + (k+1)*n)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg n),
        mul_nonneg ha (mul_nonneg (by positivity : 0 ≤ k+1) hn)]
    have h₄ := le_of_sq_le_sq (h₁.trans h₃) (by positivity)
    nlinarith only [h₄, mul_nonneg hk hn]

/-- **Rooted fan blocker lemma**, finite form. The leading term is independent
of the size of the blockers; all `N`-dependence is in an explicit linear
remainder. No order, degree, or codegree hypothesis is imposed on `D`. -/
theorem poorGraph_card_le (D : SimpleGraph V) (m N : ℕ) :
    ((poorGraph D m N).edgeFinset.card : ℝ) ≤
      Real.sqrt m / 2 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) +
        ((N + 1 + N * (N + m + 1)^2 : ℕ) : ℝ) * Fintype.card V := by
  obtain ⟨J, W, h, hcost⟩ := clean_exists D m N
  let n := Fintype.card V
  let K := N * (N + m + 1)^2
  have hnat : (2 * J.edgeFinset.card)^2 ≤ n * (2 * J.edgeFinset.card + m*n^2 + K*n) := calc
    _ = (∑ v, J.degree v)^2 := by rw [J.sum_degrees_eq_twice_card_edges]
    _ ≤ n * ∑ v, J.degree v ^ 2 := by
      simpa only [n, card_univ, Nat.cast_id] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v ↦ J.degree v))
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [J.sum_degrees_eq_twice_card_edges] using h.degree_sq)
  have hreal : (2 * (J.edgeFinset.card : ℝ))^2 ≤
      (n:ℝ) * (2 * (J.edgeFinset.card : ℝ) + (m:ℝ)*n^2 + (K:ℝ)*n) := by exact_mod_cast hnat
  let A := Real.sqrt m * n * Real.sqrt n
  have hA : A^2 = (m:ℝ)*n^3 := by
    dsimp only [A]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hJ := quadratic_bound (x := 2 * (J.edgeFinset.card : ℝ)) (a := A) (n := n) (k := K)
    (by dsimp only [A]; positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by nlinarith only [hreal, hA])
  have he : ((poorGraph D m N).edgeFinset.card : ℝ) ≤ J.edgeFinset.card + (N:ℝ)*n := by
    exact_mod_cast hcost
  change _ ≤ Real.sqrt m / 2 * n * Real.sqrt n + ((N+1+K : ℕ):ℝ)*n
  push_cast
  dsimp only [A] at hJ
  nlinarith only [he, hJ]

/-- For fixed `m,N`, the excess in the coefficient tends to zero uniformly
over finite hosts. Taking `ε = 1` suffices for the deep-edge estimate. -/
theorem poorGraph_card_le_eventually (m N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : SimpleGraph V), n₀ ≤ Fintype.card V →
      ((poorGraph D m N).edgeFinset.card : ℝ) ≤
        (Real.sqrt m / 2 + ε) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  let C := N + 1 + N * (N+m+1)^2
  obtain ⟨n₀, h₀⟩ := exists_nat_ge (((C:ℝ)/ε)^2)
  refine ⟨n₀, ?_⟩
  intro V _ D hn
  have hs : (C:ℝ)/ε ≤ Real.sqrt (Fintype.card V) :=
    Real.le_sqrt_of_sq_le (h₀.trans (Nat.cast_le.mpr hn))
  have hr := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hs) (Nat.cast_nonneg (Fintype.card V))
  apply (poorGraph_card_le D m N).trans
  change _ + (C:ℝ)*Fintype.card V ≤ _
  nlinarith only [hr]

end Erdos713.FanPoor
