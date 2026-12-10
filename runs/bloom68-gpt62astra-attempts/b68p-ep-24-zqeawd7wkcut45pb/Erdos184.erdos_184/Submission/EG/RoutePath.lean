import Submission.EG.RouteCut

/-! # Short simple links in a damaged core

Use the component of the first terminal to prove reachability. On a shortest
walk, a vertex at index `3*i` has distance `3*i` from the first terminal.
Neighbors of two different such vertices cannot coincide. This packing costs
no logarithmic factor. The path length always counts **edges**.
-/
namespace EG.Route

/-- An oriented vertex word, with actual endpoints (including for the length-zero path). -/
structure Path (E : Edges) (S : VSet) (x y : ℕ) (l : List ℕ) : Prop where
  nonempty : l ≠ []
  first : l.head? = some x
  last : l.getLast? = some y
  simple : l.Nodup
  vertices : l.toFinset ⊆ S
  edges : (line l).toFinset ⊆ E

/-- The vertex count of a nonempty word is one more than its edge count. -/
theorem length_line_cons (x : ℕ) : ∀ xs : List ℕ, (line (x :: xs)).length = xs.length
  | [] => rfl
  | y :: ys => by simp only [line, List.length_cons, length_line_cons y ys]

theorem Path.length_eq {E S x y l} (hp : Path E S x y l) : l.length = (line l).length + 1 := by
  cases l with
  | nil => exact (hp.nonempty rfl).elim
  | cons v vs => simp only [List.length_cons, length_line_cons]

private def graph (F : Edges) (R : VSet) : SimpleGraph ℕ where
  Adj v w := v ∈ R ∧ w ∈ R ∧ v ≠ w ∧ s(v,w) ∈ F
  symm := ⟨fun v w ⟨hv, hw, hn, he⟩ => ⟨hw, hv, hn.symm, Sym2.eq_swap (a := v) (b := w) ▸ he⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

private theorem reachable {F R g} (hg : 0 < g) (he : Expands F R g) {x y : ℕ}
    (hx : x ∈ R) (hy : y ∈ R) : (graph F R).Reachable x y := by
  classical
  by_contra hn
  let X := R.filter ((graph F R).Reachable x)
  have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hx, .refl _⟩
  have hyY : y ∈ R \ X := Finset.mem_sdiff.mpr ⟨hy, fun h => hn (Finset.mem_filter.mp h).2⟩
  have hcut := he X (Finset.filter_subset ..)
  have hzero : cross F X (R \ X) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hw', hev⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwR, hwX⟩ := Finset.mem_sdiff.mp hw'
    obtain ⟨hvR, hr⟩ := Finset.mem_filter.mp hv
    have hadj : (graph F R).Adj v w := ⟨hvR, hwR, fun h => hwX (h ▸ hv), hev⟩
    exact hwX (Finset.mem_filter.mpr ⟨hwR, hr.trans hadj.reachable⟩)
  rw [hzero, Nat.cast_zero] at hcut
  have hmin : 0 < min X.card (R \ X).card := lt_min (Finset.card_pos.mpr ⟨_, hxX⟩)
    (Finset.card_pos.mpr ⟨_, hyY⟩)
  exact (not_lt_of_ge hcut) (mul_pos hg (by exact_mod_cast hmin))

private theorem min_degree {F R g} (he : Expands F R g) (hR : 2 ≤ R.card) {v : ℕ}
    (hv : v ∈ R) : g ≤ ((nbr F v (R \ {v})).card : ℝ) := by
  have hsub : {v} ⊆ R := Finset.singleton_subset_iff.mpr hv
  have h := he {v} hsub
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  simp only [Finset.card_singleton] at h hc
  simpa only [min_eq_left (show 1 ≤ (R \ {v}).card by omega), Nat.cast_one, mul_one, cross,
    Finset.sum_singleton] using h

private theorem support_sub {F R x y} (p : (graph F R).Walk x y) (hx : x ∈ R) : p.support.toFinset ⊆ R := by
  induction p with
  | nil => simpa
  | cons ha _ ih => simpa only [SimpleGraph.Walk.support_cons, List.toFinset_cons,
      Finset.insert_subset_iff] using And.intro hx (ih ha.2.1)

private theorem line_sub {F : Edges} : ∀ {l : List ℕ}, l.IsChain (fun x y => s(x,y) ∈ F) →
    (line l).toFinset ⊆ F
  | [], _ => by simp [line]
  | [_], _ => by simp [line]
  | x :: y :: ys, hl => by
    simp only [line, List.toFinset_cons, Finset.insert_subset_iff]
    exact ⟨(List.isChain_cons_cons.mp hl).1, line_sub (List.isChain_cons_cons.mp hl).2⟩

/-- Every third neighborhood on a geodesic packs disjointly in the core. -/
private theorem geodesic_bound {F R g} (he : Expands F R g) (hR : 2 ≤ R.card) (hg : 0 < g)
    {x y : ℕ} (hx : x ∈ R) (p : (graph F R).Walk x y) (hp : p.length = (graph F R).dist x y) :
    (p.length : ℝ) * g ≤ 3 * R.card := by
  let I := Finset.range (p.length / 3 + 1)
  let c := fun i : ℕ => p.getVert (3*i)
  let N := fun i : ℕ => nbr F (c i) (R \ {c i})
  have hc (i) : c i ∈ R := support_sub p hx (List.mem_toFinset.mpr (p.getVert_mem_support _))
  have level (i) (hi : i ∈ I) : (graph F R).dist x (c i) = 3*i := by
    have hi' : 3*i ≤ p.length := by have := Finset.mem_range.mp hi; omega
    have h := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take (3*i))
    simpa only [SimpleGraph.Walk.take_length, min_eq_left hi'] using h.symm
  have adj {i w} (hw : w ∈ N i) : (graph F R).Adj (c i) w := by
    obtain ⟨hwR, hwne⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1
    exact ⟨hc i, hwR, Ne.symm (by simpa using hwne), (Finset.mem_filter.mp hw).2⟩
  have disj : (I : Set ℕ).PairwiseDisjoint N := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have h1 := (adj hwi).diff_dist_adj (u := x)
    have h2 := (adj hwj).diff_dist_adj (u := x)
    rw [level i hi] at h1
    rw [level j hj] at h2
    omega
  have hsub : I.biUnion N ⊆ R := Finset.biUnion_subset.mpr fun i _ =>
    (Finset.filter_subset ..).trans Finset.sdiff_subset
  have hsum : (I.card : ℝ) * g ≤ R.card := calc
    _ = ∑ _i ∈ I, g := by simp
    _ ≤ ∑ i ∈ I, ((N i).card : ℝ) := Finset.sum_le_sum fun i _ => min_degree he hR (hc i)
    _ = ((I.biUnion N).card : ℝ) := by rw [Finset.card_biUnion disj, Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub
  have hi : p.length ≤ 3 * I.card := by
    simp only [I, Finset.card_range]; omega
  have hi' : (p.length : ℝ) ≤ 3 * I.card := by exact_mod_cast hi
  linarith [mul_le_mul_of_nonneg_right hi' hg.le]

/-- Positive expansion alone gives a simple path of length at most `3*|R|/g`
(measured in edges). Edges elsewhere in the ambient graph are irrelevant. -/
theorem path_of_expands {F R g} (hg : 0 < g) (he : Expands F R g) {x y : ℕ}
    (hx : x ∈ R) (hy : y ∈ R) :
    ∃ l, Path F R x y l ∧ ((line l).length : ℝ) ≤ 3 * R.card / g := by
  by_cases hxy : x = y
  · subst y
    refine ⟨[x], ⟨by simp, rfl, rfl, by simp, by simpa, by simp [line]⟩, ?_⟩
    simp only [line, List.length_nil, Nat.cast_zero]; positivity
  obtain ⟨p, hs, hp⟩ := (reachable hg he hx hy).exists_path_of_dist
  have hR : 2 ≤ R.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  have hl : Path F R x y p.support := ⟨p.support_ne_nil,
    by simp [List.head?_eq_some_head p.support_ne_nil],
    by simp [List.getLast?_eq_some_getLast p.support_ne_nil], hs.support_nodup, support_sub p hx,
    line_sub (p.isChain_adj_support.imp fun _ _ h => h.2.2.2)⟩
  refine ⟨_, hl, (le_div_iff₀ hg).mpr ?_⟩
  have hl' : (line p.support).length = p.length := by
    have := hl.length_eq; have := p.length_support; omega
  rw [hl']; exact geodesic_bound he hR hg hx p hp

/-- The robust short-link primitive. `B` contains the effective bans (the
ends are kept); no assumption `U ⊆ E` or support hypothesis is needed. -/
theorem short_path {E U : Edges} {S B : VSet} {h : ℝ} {x y : ℕ}
    (hh : 0 < h) (he : Expands E S h) (hu : ∀ v ∈ S, ((nbr U v S).card : ℝ) ≤ h/4)
    (hb : (B.card : ℝ) ≤ h/4) (hx : x ∈ S \ B) (hy : y ∈ S \ B) :
    ∃ l, Path (E \ U) (S \ B) x y l ∧ ((line l).length : ℝ) ≤ 6 * S.card / h := by
  have hg : Expands (E \ U) (S \ B) (h/2) := by
    intro X hX
    exact (mul_le_mul_of_nonneg_right (by linarith : h/2 ≤ h - h/4 - B.card) (Nat.cast_nonneg _)).trans
      (expands_delete he hu X hX)
  obtain ⟨l, hp, hl⟩ := path_of_expands (by linarith : 0 < h/2) hg hx hy
  refine ⟨l, hp, hl.trans ?_⟩
  have hc : ((S \ B).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  rw [div_div_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hh.le

end EG.Route
