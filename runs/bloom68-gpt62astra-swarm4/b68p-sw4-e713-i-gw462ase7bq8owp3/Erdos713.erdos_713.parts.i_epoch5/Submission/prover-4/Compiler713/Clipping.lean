import FormalConjecturesUtil

/-!
# Finite degree clipping from an extremal power bound

`PowerBound F C α` concerns only the ordinary extremal numbers of `F`. A uniform
sample of `k` vertices sees a fraction `k/n` of the degree mass of a given
`k`-set; its union with the given set induces an `F`-free graph on at most `2*k`
vertices. This yields `degree_sum_le` without regularity or density assumptions.
-/

open Finset SimpleGraph
open scoped Classical

namespace Compiler713.Clipping

universe u v
variable {X : Type u} {V : Type v}

/-- A global power upper bound, only at positive orders. -/
def PowerBound (F : SimpleGraph X) (C α : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (extremalNumber k F : ℝ) ≤ C * (k : ℝ) ^ α

/-- The order-one bound already implies nonnegativity of its leading constant. -/
theorem PowerBound.nonneg {F : SimpleGraph X} {C α : ℝ} (hp : PowerBound F C α) : 0 ≤ C := by
  simpa using (Nat.cast_nonneg (α := ℝ) (extremalNumber 1 F)).trans (hp 1 le_rfl)

/-- Double counting the incidences of vertices with a uniform `k`-set. -/
private theorem average_blocks [Fintype V] (f : V → ℝ) {k : ℕ} {M : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (hM : ∀ B : Finset V, B.card = k → ∑ x ∈ B, f x ≤ M) :
    (k : ℝ) * ∑ x, f x ≤ Fintype.card V * M := by
  classical
  let n := Fintype.card V
  let P := (univ : Finset V).powersetCard k
  let d := (n - 1).choose (k - 1)
  have incid (x : V) : (P.filter (x ∈ ·)).card = d := by
    simpa [P, d, n] using card_filter_powersetCard_subset {x} univ k (subset_univ _) (by simpa using hk)
  have expand (B : Finset V) : ∑ x ∈ B, f x = ∑ x : V, if x ∈ B then f x else 0 := by
    rw [← sum_filter]; simp
  have doubleCount : (d : ℝ) * ∑ x, f x = ∑ B ∈ P, ∑ x ∈ B, f x := by
    simp_rw [expand]; rw [sum_comm, mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [← sum_filter]; simp [incid]
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkn 1)
  have hchoose : (P.card : ℝ) * k = n * (d : ℝ) := by
    exact_mod_cast (by simpa [P, d, n] using (Nat.choose_mul (n := n) hk) : P.card * k = n * d)
  apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hd
  calc
    _ = (d * ∑ x, f x) * k := by ring
    _ ≤ ((P.card : ℝ) * M) * k := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [doubleCount]
      simpa using sum_le_sum (s := P) fun B hB ↦ hM B (mem_powersetCard.mp hB).2
    _ = (P.card * (k : ℝ)) * M := by ring
    _ = _ := by rw [hchoose]; dsimp [n]; ring

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count both orientations if the block and the marked set overlap. -/
private theorem block_le (W B : Finset V) :
    ∑ x ∈ B, (W.filter (G.Adj x)).card ≤ 2 * (G.induce (↑(W ∪ B) : Set V)).edgeFinset.card := by
  classical
  let U := W ∪ B
  have grow (x : V) : (W.filter (G.Adj x)).card ≤ (U.filter (G.Adj x)).card :=
    card_le_card (filter_subset_filter _ subset_union_left)
  have eqdeg (x : U) : (U.filter (G.Adj x)).card = (G.induce (U : Set V)).degree x := by
    rw [← card_neighborFinset_eq_degree]
    have e := congrArg card (map_neighborFinset_induce (G := G) (s := (U : Set V)) x)
    rw [card_map] at e
    calc
      _ = (G.neighborFinset x ∩ (↑U : Set V).toFinset).card := congrArg card (by ext y; simp [and_comm])
      _ = _ := by convert! e.symm using 2 <;> ext z <;> simp
  calc
    _ ≤ ∑ x ∈ B, (U.filter (G.Adj x)).card := sum_le_sum fun x _ ↦ grow x
    _ ≤ ∑ x ∈ U, (U.filter (G.Adj x)).card := sum_le_sum_of_subset subset_union_right
    _ = ∑ x : U, (G.induce (U : Set V)).degree x := by
      rw [← sum_coe_sort]; exact sum_congr rfl fun x _ ↦ eqdeg x
    _ = _ := (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges

private theorem full_incidence (W : Finset V) :
    ∑ x : V, (W.filter (G.Adj x)).card = ∑ y ∈ W, G.degree y := by
  classical
  simp_rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  rw [sum_comm]; exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by simp only [G.adj_comm x y]

/-- For every marked set `W`, its total original degree is at most
`8 C n |W|^(α-1)`. Neither a positive host order nor a nonempty `W` is required. -/
theorem degree_sum_le {F : SimpleGraph X} {C α : ℝ} (hp : PowerBound F C α)
    (hα₀ : 0 ≤ α) (hα₂ : α ≤ 2) (free : F.Free G) (W : Finset V) :
    (∑ x ∈ W, G.degree x : ℕ) ≤ 8 * C * Fintype.card V * (W.card : ℝ) ^ (α - 1) := by
  classical
  have hC := hp.nonneg
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp
    positivity
  have hk : 1 ≤ W.card := hW.card_pos
  have hkR : 0 < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  have htwo : (2 : ℝ) ^ α ≤ 4 := calc
    _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₂
    _ = _ := by norm_num
  have hM (B : Finset V) (hB : B.card = W.card) :
      ∑ x ∈ B, ((W.filter (G.Adj x)).card : ℝ) ≤ 8 * C * (W.card : ℝ) ^ α := by
    let U := W ∪ B
    let H := G.induce (U : Set V)
    have hU : 1 ≤ U.card := hk.trans (card_le_card subset_union_left)
    have hUk : (U.card : ℝ) ≤ 2 * W.card := by
      exact_mod_cast ((card_union_le W B).trans_eq (by rw [hB, two_mul]) : U.card ≤ 2 * W.card)
    have hfree : F.Free H := fun e ↦ free (e.trans ⟨Copy.induce G _⟩)
    have he : H.edgeFinset.card ≤ extremalNumber U.card F := by
      simpa [H] using card_edgeFinset_le_extremalNumber hfree
    calc
      _ ≤ 2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast block_le G W B
      _ ≤ 2 * (extremalNumber U.card F : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 he
      _ ≤ 2 * (C * (U.card : ℝ) ^ α) := by gcongr; exact hp _ hU
      _ ≤ 2 * (C * ((2 : ℝ) * W.card) ^ α) := by
        gcongr
      _ = 2 * (C * (2 : ℝ) ^ α) * (W.card : ℝ) ^ α := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
      _ ≤ 2 * (C * 4) * (W.card : ℝ) ^ α := by gcongr
      _ = _ := by ring
  have h := average_blocks (fun x ↦ ((W.filter (G.Adj x)).card : ℝ)) hk W.card_le_univ hM
  rw [← Nat.cast_sum, full_incidence] at h
  apply le_of_mul_le_mul_left (a := (W.card : ℝ)) _ hkR
  calc
    _ ≤ _ := h
    _ = _ := by rw [Real.rpow_sub hkR, Real.rpow_one]; field_simp

/-- Delete all edges touching a vertex of original degree strictly greater than `t`.
The vertex type does not change; in particular, high vertices become isolated. -/
noncomputable def clipAt (t : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (G.degree x : ℝ) ≤ t ∧ (G.degree y : ℝ) ≤ t
  symm := ⟨fun _ _ h ↦ ⟨G.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

noncomputable instance (t : ℝ) : DecidableRel (clipAt G t).Adj := fun _ _ ↦ Classical.propDecidable _

/-- The power-scaled clip; the default exponent gives the cutoff `D * √n`. -/
noncomputable abbrev clip (D : ℝ) (α : ℝ := 3/2) : SimpleGraph V :=
  clipAt G (D * (Fintype.card V : ℝ) ^ (α - 1))

@[simp] theorem clipAt_adj (t : ℝ) {x y : V} :
    (clipAt G t).Adj x y ↔ G.Adj x y ∧ (G.degree x : ℝ) ≤ t ∧ (G.degree y : ℝ) ≤ t := Iff.rfl

theorem clipAt_le (t : ℝ) : clipAt G t ≤ G := fun _ _ h ↦ h.1

theorem free_clipAt {F : SimpleGraph X} (free : F.Free G) (t : ℝ) : F.Free (clipAt G t) :=
  fun e ↦ free (e.trans (.of_le (clipAt_le G t)))

theorem degree_clipAt_eq_zero {t : ℝ} {x : V} (hx : t < G.degree x) :
    (clipAt G t).degree x = 0 := (degree_eq_zero _ _).mpr fun _ h ↦ hx.not_ge h.2.1

theorem degree_clipAt_le {t : ℝ} (ht : 0 ≤ t) (x : V) : ((clipAt G t).degree x : ℝ) ≤ t := by
  by_cases hx : (G.degree x : ℝ) ≤ t
  · exact le_trans (by exact_mod_cast degree_le_of_le (v := x) (clipAt_le G t)) hx
  · simpa [degree_clipAt_eq_zero G (lt_of_not_ge hx)] using ht

theorem maxDegree_clipAt_le {t : ℝ} (ht : 0 ≤ t) : ((clipAt G t).maxDegree : ℝ) ≤ t := by
  cases isEmpty_or_nonempty V with
  | inl _ => simpa using ht
  | inr _ =>
    obtain ⟨x, hx⟩ := (clipAt G t).exists_maximal_degree_vertex
    rw [hx]; exact degree_clipAt_le G ht x

/-- The vertices used to decide edge deletion, measured before clipping. -/
noncomputable def highVertices (t : ℝ) : Finset V := univ.filter fun x ↦ t < (G.degree x : ℝ)

@[simp] theorem mem_highVertices {t : ℝ} {x : V} : x ∈ highVertices G t ↔ t < G.degree x :=
  by simp [highVertices]

/-- Charge a missing edge once to a high original endpoint. -/
theorem card_edges_le_clipAt_add (t : ℝ) : G.edgeFinset.card ≤ (clipAt G t).edgeFinset.card +
    ∑ x ∈ highVertices G t, G.degree x := by
  classical
  let H := clipAt G t
  let W := highVertices G t
  have cover : G.edgeFinset ⊆ H.edgeFinset ∪ W.biUnion (fun x ↦ G.incidenceFinset x) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have adj := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      by_cases hx : t < G.degree x
      · exact mem_union_right _ (mem_biUnion.mpr ⟨x, (mem_highVertices G).mpr hx,
          (G.mem_incidenceFinset ..).mpr (G.mk'_mem_incidenceSet_left_iff.mpr adj)⟩)
      by_cases hy : t < G.degree y
      · exact mem_union_right _ (mem_biUnion.mpr ⟨y, (mem_highVertices G).mpr hy,
          (G.mem_incidenceFinset ..).mpr (G.mk'_mem_incidenceSet_right_iff.mpr adj)⟩)
      exact mem_union_left _ (mem_edgeFinset.mpr (H.mem_edgeSet.mpr ⟨adj, le_of_not_gt hx, le_of_not_gt hy⟩))
  apply (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left _ _))
  simpa only [card_incidenceFinset_eq_degree] using (card_biUnion_le (s := W) (t := fun x ↦ G.incidenceFinset x))

/-- Split off the ambient degree scale at positive order. -/
private theorem split_power {a : ℝ} (ha : 0 < a) (α : ℝ) : a ^ α = a * a ^ (α - 1) := by
  rw [Real.rpow_sub ha, Real.rpow_one]; field_simp

/-- The normalized degree mass of a set is bounded by a constant times the
square root of its relative size, uniformly for all exponents in `[3/2,2]`. -/
theorem degree_sum_le_sqrt_fraction {F : SimpleGraph X} {C α : ℝ} (hp : PowerBound F C α)
    (hα : 3/2 ≤ α) (hα₂ : α ≤ 2) (free : F.Free G) (W : Finset V) :
    (∑ x ∈ W, G.degree x : ℕ) ≤ 8 * C * Real.sqrt (W.card / (Fintype.card V : ℝ)) *
      (Fintype.card V : ℝ) ^ α := by
  have hC := hp.nonneg
  by_cases hn₀ : Fintype.card V = 0
  · have hW := W.card_le_univ.trans_eq hn₀
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero hW)]
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀
  have hfrac : W.card / (Fintype.card V : ℝ) ≤ 1 :=
    (div_le_one hn).mpr (by exact_mod_cast W.card_le_univ)
  calc
    _ ≤ 8 * C * Fintype.card V * (W.card : ℝ) ^ (α - 1) := degree_sum_le G hp (by linarith) hα₂ free W
    _ = 8 * C * (W.card / (Fintype.card V : ℝ)) ^ (α - 1) * (Fintype.card V : ℝ) ^ α := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hn.le, split_power hn α]
      field_simp [(Real.rpow_pos_of_pos hn (α - 1)).ne']
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn.le _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hfrac (by norm_num) (by linarith)

/-- Markov bound on the fraction of original vertices above the power cutoff. -/
theorem high_fraction_le {F : SimpleGraph X} {C α D : ℝ} (hp : PowerBound F C α)
    (hD : 0 < D) (free : F.Free G) :
    (highVertices G (D * (Fintype.card V : ℝ) ^ (α - 1))).card / (Fintype.card V : ℝ) ≤ 2 * C / D := by
  have hC := hp.nonneg
  by_cases hn₀ : Fintype.card V = 0
  · simp [hn₀, div_nonneg (show 0 ≤ 2*C by positivity) hD.le]
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀
  let s := (Fintype.card V : ℝ) ^ (α - 1)
  let W := highVertices G (D * s)
  have he : (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ α :=
    (by exact_mod_cast card_edgeFinset_le_extremalNumber free : (G.edgeFinset.card : ℝ) ≤ extremalNumber (Fintype.card V) F).trans
      (hp _ (Nat.pos_of_ne_zero hn₀))
  apply (div_le_div_iff₀ hn hD).mpr
  apply le_of_mul_le_mul_right (a := s) _ (Real.rpow_pos_of_pos hn _)
  calc
    _ = ∑ _x ∈ W, D * s := by simp [W, s]; ring
    _ ≤ ∑ x ∈ W, (G.degree x : ℝ) := sum_le_sum fun _ hx ↦ ((mem_highVertices G).mp hx).le
    _ ≤ ∑ x : V, (G.degree x : ℝ) := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
    _ ≤ 2 * (C * (Fintype.card V : ℝ) ^ α) := by gcongr
    _ = _ := by rw [split_power hn α]; dsimp [s]; ring

/-- Uniform quantitative bound on the total **original degree** of all high vertices.
This also bounds the number of removed edges, not merely high-to-high edges. -/
theorem high_degree_mass_le {F : SimpleGraph X} {C α D : ℝ} (hp : PowerBound F C α)
    (hα : 3/2 ≤ α) (hα₂ : α ≤ 2) (hD : 0 < D) (free : F.Free G) :
    (∑ x ∈ highVertices G (D * (Fintype.card V : ℝ) ^ (α - 1)), G.degree x : ℕ) ≤
      8 * C * Real.sqrt (2*C) / Real.sqrt D * (Fintype.card V : ℝ) ^ α := by
  have hC := hp.nonneg
  apply (degree_sum_le_sqrt_fraction G hp hα hα₂ free _).trans
  calc
    _ ≤ 8 * C * Real.sqrt (2*C / D) * (Fintype.card V : ℝ) ^ α := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (high_fraction_le G hp hD free)) (by positivity)) (by positivity)
    _ = _ := by rw [Real.sqrt_div (by positivity)]; ring

/-- At every positive `D`, clipping loses at most `8 C √(2C)/√D` times `n^α` edges. -/
theorem clip_edge_loss {F : SimpleGraph X} {C α D : ℝ} (hp : PowerBound F C α)
    (hα : 3/2 ≤ α) (hα₂ : α ≤ 2) (hD : 0 < D) (free : F.Free G) :
    (G.edgeFinset.card : ℝ) - (clip G D α).edgeFinset.card ≤
      8 * C * Real.sqrt (2*C) / Real.sqrt D * (Fintype.card V : ℝ) ^ α := by
  have cover := card_edges_le_clipAt_add G (D * (Fintype.card V : ℝ) ^ (α - 1))
  have hmass := high_degree_mass_le G hp hα hα₂ hD free
  have h : (G.edgeFinset.card : ℝ) ≤ (clip G D α).edgeFinset.card +
      (∑ x ∈ highVertices G (D * (Fintype.card V : ℝ) ^ (α - 1)), G.degree x : ℕ) := by exact_mod_cast cover
  linarith

/-- Choose one multiplier before the order or the graph. The resulting graph on
the *same* vertex type is `F`-free, has the asserted maximum degree and loses
at most `η n^α` edges. -/
theorem exists_clip {F : SimpleGraph X} {C α : ℝ} (hp : PowerBound F C α)
    (hα : 3/2 ≤ α) (hα₂ : α ≤ 2) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (V : Type v) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      F.Free G → F.Free (clip G D α) ∧ ((clip G D α).maxDegree : ℝ) ≤ D * (Fintype.card V : ℝ) ^ (α - 1) ∧
        (G.edgeFinset.card : ℝ) - (clip G D α).edgeFinset.card ≤ η * (Fintype.card V : ℝ) ^ α := by
  let A := 8 * C * Real.sqrt (2*C)
  let s := max 1 (A / η)
  have hs : 1 ≤ s := le_max_left ..
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hcoef : A / Real.sqrt (s^2) ≤ η := by
    rw [Real.sqrt_sq hs₀.le, div_le_iff₀ hs₀, mul_comm]
    exact (div_le_iff₀ hη).mp (le_max_right ..)
  refine ⟨s^2, one_le_pow₀ hs, ?_⟩
  intro V _ G _ free
  refine ⟨free_clipAt G free _, maxDegree_clipAt_le G (by positivity), (clip_edge_loss G hp hα hα₂ (by positivity : 0 < s^2) free).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Compiler713.Clipping
