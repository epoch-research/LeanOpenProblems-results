import FormalConjecturesUtil

/-!
# An elementary almost-regular induced subgraph reduction

We maximize twice the induced edge count divided by the `(1+u)` power of
order. In such a maximizing set, few incidences can come from vertices of
very high degree: a set of that size on the other side captures at least its
proportional share of those incidences. After discarding the high-degree
vertices we maximize a linear edge surplus to remove low-degree vertices.
-/

open Finset Fintype SimpleGraph

namespace Erdos571.Regularize

variable {V : Type*}

/-- Deterministic sampling without replacement: one can keep any prescribed
number of entries without decreasing a lower bound on the average. -/
theorem exists_subset_sum_ge (s : Finset V) (w : V → ℝ) (a : ℝ) (k : ℕ)
    (hk : k ≤ #s) (hs : a * #s ≤ ∑ x ∈ s, w x) :
    ∃ t ⊆ s, #t = k ∧ a * k ≤ ∑ x ∈ t, w x := by
  classical
  induction s using Finset.eraseInduction with | H s ih
  by_cases heq : k = #s
  · exact ⟨s, Subset.rfl, heq.symm, heq ▸ hs⟩
  by_cases hall : ∀ x ∈ s, a ≤ w x
  · obtain ⟨t, ht, htk⟩ := exists_subset_card_eq hk
    refine ⟨t, ht, htk, ?_⟩
    calc
      _ = ∑ _ ∈ t, a := by simp [htk, mul_comm]
      _ ≤ _ := sum_le_sum fun x hx ↦ hall x (ht hx)
  push Not at hall
  obtain ⟨x, hx, hax⟩ := hall
  have hc := card_erase_add_one hx
  have he : k ≤ #(s.erase x) := by omega
  have hc' : (#s : ℝ) = #(s.erase x) + 1 := by exact_mod_cast hc.symm
  have hs' := sum_erase_add s w hx
  rw [hc', mul_add, mul_one] at hs
  obtain ⟨t, ht, ht'⟩ := ih x hx he (by linarith : a * #(s.erase x) ≤ ∑ y ∈ s.erase x, w y)
  exact ⟨t, ht.trans (erase_subset x s), ht'⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree into a vertex set, counted also for vertices not in the set. -/
private noncomputable def row (s : Finset V) (x : V) : ℝ :=
  ∑ y ∈ s, if G.Adj x y then 1 else 0

/-- Number of ordered adjacencies from `s` to `t`, as a real number. -/
private noncomputable def mass (s t : Finset V) : ℝ := ∑ x ∈ s, row G t x

private lemma row_nonneg (s : Finset V) (x : V) : 0 ≤ row G s x := by
  unfold row
  exact sum_nonneg fun _ _ ↦ by positivity

private lemma row_mono {s t : Finset V} (hst : s ⊆ t) (x : V) : row G s x ≤ row G t x :=
  sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ by positivity

private lemma mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' :=
  (sum_le_sum (s := s) fun x _ ↦ row_mono G ht x).trans
    (sum_le_sum_of_subset_of_nonneg hs fun x _ _ ↦ row_nonneg G _ x)

private lemma mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass row
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by simp only [G.adj_comm x y]

private lemma mass_sdiff_add [DecidableEq V] {s t : Finset V} (h : s ⊆ t) (z : Finset V) :
    mass G (t \ s) z + mass G s z = mass G t z := sum_sdiff h

private lemma degree_induce_eq (s : Finset V) (x : s) :
    ((G.induce (s : Set V)).degree x : ℝ) = row G s x := by
  rw [SimpleGraph.degree_eq_sum_if_adj]
  exact s.sum_coe_sort (fun y ↦ if G.Adj x y then (1 : ℝ) else 0)

private lemma mass_univ [Fintype V] : mass G univ univ = 2 * (#G.edgeFinset : ℝ) := by
  unfold mass
  have hr (x : V) : row G univ x = (G.degree x : ℝ) := (G.degree_eq_sum_if_adj x).symm
  simp_rw [hr]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Maximality controls all edges incident to a small set. Here `ρ` is
the maximizing normalized ordered edge count, and `s` is at most a
`1 / (2 * 8^(1/u))` fraction of `f`. -/
private lemma small_mass {u ρ : ℝ} (hu : 0 < u) (hρ : 0 ≤ ρ) {s f : Finset V}
    (hf : f.Nonempty) (hsf : s ⊆ f)
    (hsmall : (8 : ℝ) ^ (1/u) * (2 * #s) ≤ #f)
    (hcap : ∀ z ⊆ f, mass G z z ≤ ρ * (#z : ℝ) ^ (1 + u)) :
    mass G f s ≤ (ρ * (#f : ℝ)^u / 4) * #f := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [mass, row]; positivity
  have hF : 0 < (#f : ℝ) := by exact_mod_cast hf.card_pos
  have hS : 0 < (#s : ℝ) := by exact_mod_cast hs.card_pos
  let a := mass G f s / (#f : ℝ)
  have ha : a * #f = mass G f s := div_mul_cancel₀ _ hF.ne'
  obtain ⟨t, htf, hts, hav⟩ := exists_subset_sum_ge f (row G s) a #s (card_le_card hsf) ha.le
  have hst : (#(s ∪ t) : ℝ) ≤ 2 * #s := by
    have hn := card_union_le s t
    rw [hts] at hn
    exact_mod_cast (by omega : #(s ∪ t) ≤ 2 * #s)
  have hbase : ((8 : ℝ) ^ (1/u)) ^ u = 8 := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hu.ne', Real.rpow_one]
  have hp := Real.rpow_le_rpow (by positivity) hsmall hu.le
  rw [Real.mul_rpow (by positivity) (by positivity), hbase] at hp
  have htop : mass G t s ≤ ρ * (2 * (#s : ℝ)) ^ (1 + u) := calc
    _ ≤ mass G (s ∪ t) (s ∪ t) := mass_mono G subset_union_right subset_union_left
    _ ≤ _ := (hcap _ (union_subset hsf htf)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hst (by linarith)) hρ)
  have h : a * #s ≤ (ρ * (#f : ℝ)^u / 4) * #s := calc
    _ ≤ mass G t s := hav
    _ ≤ _ := htop
    _ = (ρ * #s / 4) * (8 * (2 * (#s : ℝ))^u) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
    _ ≤ (ρ * #s / 4) * ((#f : ℝ)^u) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring
  exact (div_le_iff₀ hF).mp (le_of_mul_le_mul_right h hS)

/-- Truncate the high-degree tail of a density-maximal set. The rest still
has strictly positive surplus against one quarter of the original average. -/
private lemma cut_high {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) {f : Finset V}
    (hf : f.Nonempty) (heq : mass G f f = ρ * (#f : ℝ)^(1+u))
    (hcap : ∀ z ⊆ f, mass G z z ≤ ρ * (#z : ℝ) ^ (1+u)) :
    ∃ b ⊆ f, (ρ * (#f : ℝ)^u / 4) * #b < mass G b b ∧
      ∀ x ∈ b, row G f x ≤ 2 * (8 : ℝ)^(1/u) * (ρ * (#f : ℝ)^u) := by
  classical
  let d := ρ * (#f : ℝ)^u
  let L := (8 : ℝ)^(1/u)
  let s := f.filter fun x ↦ 2 * L * d < row G f x
  let b := f \ s
  have hsf : s ⊆ f := filter_subset ..
  have hbf : b ⊆ f := sdiff_subset
  have hF : 0 < (#f : ℝ) := by exact_mod_cast hf.card_pos
  have hd : 0 < d := mul_pos hρ (Real.rpow_pos_of_pos hF _)
  have hm : mass G f f = #f * d := by
    rw [heq, Real.rpow_add hF, Real.rpow_one]; dsimp only [d]; ring
  have hsm : L * (2 * #s) * d ≤ #f * d := calc
    _ = ∑ _ ∈ s, 2 * L * d := by simp; ring
    _ ≤ mass G s f := sum_le_sum fun x hx ↦ ((mem_filter.mp hx).2 : 2*L*d < row G f x).le
    _ ≤ mass G f f := mass_mono G hsf Subset.rfl
    _ = _ := hm
  have hcut : mass G s f ≤ (d/4) * #f := (mass_comm G s f).le.trans
    (small_mass G hu hρ.le hf hsf (le_of_mul_le_mul_right hsm hd) hcap)
  have hdec₁ : mass G b f + mass G s f = mass G f f := mass_sdiff_add G hsf f
  have hdec₂ : mass G b b + mass G s b = mass G f b := mass_sdiff_add G hsf b
  rw [mass_comm G f b] at hdec₂
  have hsb : mass G s b ≤ mass G s f := mass_mono G Subset.rfl hbf
  have hmass : #f * d / 2 ≤ mass G b b := by linarith only [hcut, hdec₁, hdec₂, hsb, hm]
  have hbcard : (#b : ℝ) ≤ #f := by exact_mod_cast card_le_card hbf
  refine ⟨b, hbf, ?_, ?_⟩
  · calc
      d / 4 * #b ≤ d / 4 * #f := mul_le_mul_of_nonneg_left hbcard (by positivity)
      _ < #f * d / 2 := by linarith only [mul_pos hF hd]
      _ ≤ _ := hmass
  · intro x hx
    obtain ⟨hxf, hxs⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun hx' ↦ hxs (mem_filter.mpr ⟨hxf, hx'⟩)

/-- Maximize ordered edge count minus `a` times order. Removing a vertex
costs at most twice its degree, so every degree at the maximizer is ≥ `a/2`. -/
private lemma prune (b : Finset V) (a : ℝ) (hb : a * #b < mass G b b) :
    ∃ s ⊆ b, s.Nonempty ∧ ∀ x ∈ s, a/2 ≤ row G s x := by
  classical
  let score := fun z : Finset V ↦ mass G z z - a * #z
  have hbb : b ∈ b.powerset := mem_powerset.mpr Subset.rfl
  obtain ⟨s, hs, hmax⟩ := b.powerset.exists_max_image score ⟨b, hbb⟩
  have hsb := mem_powerset.mp hs
  have hpos : 0 < score s := (sub_pos.mpr hb).trans_le (hmax b hbb)
  rcases s.eq_empty_or_nonempty with rfl | hsn
  · simp [score, mass] at hpos
  refine ⟨s, hsb, hsn, ?_⟩
  intro x hx
  have her := erase_subset x s
  have hdel := hmax (s.erase x) (mem_powerset.mpr (her.trans hsb))
  dsimp only [score] at hdel
  have hc : (#s : ℝ) = #(s.erase x) + 1 := by exact_mod_cast (card_erase_add_one hx).symm
  rw [hc, mul_add, mul_one] at hdel
  have h₁ : mass G (s.erase x) s + row G s x = mass G s s := sum_erase_add _ _ hx
  have h₂ : mass G (s.erase x) (s.erase x) + row G (s.erase x) x = mass G s (s.erase x) :=
    sum_erase_add _ _ hx
  rw [mass_comm G s (s.erase x)] at h₂
  linarith only [hdel, h₁, h₂, row_mono G her x]

/-- Choose a set maximizing `mass(z,z) / |z|^(1+u)`. Nonemptiness of the
original vertex type is necessary, since the density hypothesis would be
vacuous on zero vertices. -/
private lemma density_maximal [Fintype V] [Nonempty V] {u C : ℝ} (hu : 0 < u) (hC : 0 < C)
    (he : C * (card V : ℝ)^(1+u) ≤ (#G.edgeFinset : ℝ)) :
    ∃ ρ : ℝ, 2*C ≤ ρ ∧ ∃ f : Finset V, f.Nonempty ∧ mass G f f = ρ * (#f : ℝ)^(1+u) ∧
      ∀ z ⊆ f, mass G z z ≤ ρ * (#z : ℝ)^(1+u) := by
  classical
  let score := fun z : Finset V ↦ mass G z z / (#z : ℝ)^(1+u)
  obtain ⟨f, _, hf⟩ := (univ : Finset (Finset V)).exists_max_image score univ_nonempty
  have hn : 0 < (card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht : 2 * C ≤ score univ := by
    dsimp only [score]; rw [card_univ, mass_univ]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hn _)).mpr
    linarith only [he]
  have hρ := ht.trans (hf univ (mem_univ _))
  have hρp : 0 < score f := by linarith only [hC, hρ]
  rcases f.eq_empty_or_nonempty with rfl | hfn
  · simp [score, mass] at hρp
  refine ⟨score f, hρ, f, hfn, ?_, ?_⟩
  · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hfn.card_pos) _).ne').symm
  · intro z _
    rcases z.eq_empty_or_nonempty with rfl | hz
    · simp [mass, Real.zero_rpow (by linarith : 1+u ≠ 0)]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hz.card_pos) _)).mp (hf z (mem_univ _))

/-- **Almost-regular induced subgraph reduction.** In a nonempty graph with
at least `C n^(1+u)` edges (`u,C > 0`), some induced subgraph on `s` has
minimum degree at least `(C/4) |s|^u`, and maximum degree at most
`16 * 8^(1/u)` times its minimum degree. Its order is in particular greater
than `C/4`. No lower threshold on the order or coefficient is needed. -/
theorem exists_almost_regular [Fintype V] [Nonempty V] {u C : ℝ} (hu : 0 < u) (hC : 0 < C)
    (he : C * (card V : ℝ)^(1+u) ≤ (#G.edgeFinset : ℝ)) :
    ∃ s : Finset V, s.Nonempty ∧ G.induce (s : Set V) ⊑ G ∧
      (C/4) * (#s : ℝ)^u ≤ ((G.induce (s : Set V)).minDegree : ℝ) ∧
      ((G.induce (s : Set V)).maxDegree : ℝ) ≤
        (16 * (8 : ℝ)^(1/u)) * (G.induce (s : Set V)).minDegree ∧
      C/4 < (#s : ℝ) := by
  classical
  obtain ⟨ρ, hρ, f, hf, heq, hcap⟩ := density_maximal G hu hC he
  have hρp : 0 < ρ := by linarith
  let d := ρ * (#f : ℝ)^u
  obtain ⟨b, hbf, hv, hupper⟩ := cut_high G hu hρp hf heq hcap
  obtain ⟨s, hsb, hsn, hlower⟩ := prune G b (d/4) hv
  let H := G.induce (s : Set V)
  have : Nonempty (s : Set V) := hsn.to_subtype
  obtain ⟨x, hx⟩ := H.exists_minimal_degree_vertex
  obtain ⟨y, hy⟩ := H.exists_maximal_degree_vertex
  have hmin : d/8 ≤ (H.minDegree : ℝ) := calc
    d/8 = (d/4)/2 := by ring
    _ ≤ row G s x := hlower x x.prop
    _ = (H.degree x : ℝ) := (degree_induce_eq G s x).symm
    _ = _ := by rw [hx]
  have hmax : (H.maxDegree : ℝ) ≤ 2 * (8 : ℝ)^(1/u) * d := calc
    _ = (H.degree y : ℝ) := by rw [hy]
    _ = row G s y := degree_induce_eq G s y
    _ ≤ row G f y := row_mono G (hsb.trans hbf) _
    _ ≤ _ := hupper y (hsb y.prop)
  have hpower : (#s : ℝ)^u ≤ (#f : ℝ)^u := Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast card_le_card (hsb.trans hbf)) hu.le
  have hl : C/4 * (#s : ℝ)^u ≤ (H.minDegree : ℝ) := calc
    _ ≤ C/4 * (#f : ℝ)^u := mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = (2*C) * (#f : ℝ)^u / 8 := by ring
    _ ≤ d/8 := by dsimp only [d]; gcongr
    _ ≤ _ := hmin
  refine ⟨s, hsn, ⟨Copy.induce G _⟩, hl, ?_, ?_⟩
  · calc
      (H.maxDegree : ℝ) ≤ _ := hmax
      _ = (16 * (8 : ℝ)^(1/u)) * (d/8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)
  · have h1 : 1 ≤ (#s : ℝ)^u := Real.one_le_rpow (by exact_mod_cast hsn.card_pos) hu.le
    have hlt : H.minDegree < #s := H.minDegree_lt_card.trans_eq (Fintype.card_coe s)
    calc C/4 = C/4 * 1 := by ring
         _ ≤ C/4 * (#s : ℝ)^u := mul_le_mul_of_nonneg_left h1 (by positivity)
         _ ≤ (H.minDegree : ℝ) := hl
         _ < (#s : ℝ) := by exact_mod_cast hlt

open scoped Classical in
/-- The same reduction, relabelled for use with embedding lemmas on `Fin q`. -/
theorem exists_almost_regular_fin [Fintype V] [Nonempty V] {u C : ℝ} (hu : 0 < u) (hC : 0 < C)
    (he : C * (card V : ℝ)^(1+u) ≤ (#G.edgeFinset : ℝ)) :
    ∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H ⊑ G ∧
      (C/4) * (q : ℝ)^u ≤ (H.minDegree : ℝ) ∧
      (H.maxDegree : ℝ) ≤ (16 * (8 : ℝ)^(1/u)) * H.minDegree ∧ C/4 < (q : ℝ) := by
  classical
  obtain ⟨s, _, hcont, hmin, hmax, hcard⟩ := exists_almost_regular G hu hC he
  let H := (G.induce (s : Set V)).map s.equivFin.toEmbedding
  let : DecidableRel H.Adj := fun _ _ ↦ Classical.propDecidable _
  let e : G.induce (s : Set V) ≃g H := Iso.map s.equivFin _
  refine ⟨#s, H, e.symm.isContained.trans hcont, ?_, ?_, hcard⟩
  · calc _ ≤ _ := hmin
         _ = _ := congrArg Nat.cast e.minDegree_eq
  · calc _ = _ := congrArg Nat.cast e.maxDegree_eq.symm
         _ ≤ _ := hmax
         _ = _ := congrArg (fun m : ℕ ↦ (16 * (8 : ℝ)^(1/u)) * m) e.minDegree_eq

open scoped Classical in
/-- To bound an extremal number, it suffices to force the forbidden graph in
almost-regular hosts of large order and large normalized minimum degree. -/
theorem extremalNumber_le_of_almost_regular {W : Type*} (J : SimpleGraph W) {u c : ℝ}
    (hu : 0 < u) (hc : 0 < c)
    (h : ∀ (q : ℕ) (H : SimpleGraph (Fin q)), c < (q : ℝ) →
      c * (q : ℝ)^u ≤ (H.minDegree : ℝ) →
      (H.maxDegree : ℝ) ≤ (16 * (8 : ℝ)^(1/u)) * H.minDegree → J ⊑ H)
    (n : ℕ) : (extremalNumber n J : ℝ) ≤ (4*c) * (n : ℝ)^(1+u) := by
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg _ (by positivity)]
  intro G _ hfree
  rcases n.eq_zero_or_pos with rfl | hn
  · have h0 : #G.edgeFinset = 0 := by simpa using (card_edgeFinset_le_card_choose_two (G := G))
    simp [h0, Real.zero_rpow (by linarith : 1+u ≠ 0)]
  have : NeZero n := ⟨hn.ne'⟩
  by_contra! hbad
  have he : (4*c) * (card (Fin n) : ℝ)^(1+u) ≤ (#G.edgeFinset : ℝ) := by simpa using hbad.le
  obtain ⟨q, H, hcont, hmin, hmax, hcard⟩ := exists_almost_regular_fin G hu (by positivity) he
  rw [show 4*c/4 = c by ring] at hmin hcard
  exact hfree ((h q H hcard hmin hmax).trans hcont)

end Erdos571.Regularize
