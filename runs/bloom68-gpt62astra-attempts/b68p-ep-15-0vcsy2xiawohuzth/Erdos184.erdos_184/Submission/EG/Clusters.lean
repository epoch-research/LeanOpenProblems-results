import Submission.EG.Interface

/-! # Disjoint expanding clusters

Split a part across a cut that fails `Expands`, keeping the nontrivial terminal
parts. The potential `n * n.log2` pays for the smaller side of every split.
We count both orientations of the discarded edges, so that each omitted vertex
can charge its entire degree to those edges.
-/

open scoped Classical

namespace Research184

universe u

variable {V : Type u}

private theorem mem_links_iff {G : SimpleGraph V} {A B : Finset V} {e : V × V} :
    e ∈ links G A B ↔ e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2 :=
  G.mem_interedges_iff

private theorem links_card_comm (G : SimpleGraph V) (A B : Finset V) :
    (links G A B).card = (links G B A).card := by
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) A B

/-- The ordered edges in `S` not internal to any retained part. -/
private noncomputable def crossArcs (G : SimpleGraph V) (S : Finset V)
    (P : Finset (Finset V)) : Finset (V × V) :=
  (links G S S).filter fun e => ¬ ∃ A ∈ P, e.1 ∈ A ∧ e.2 ∈ A

private theorem crossArcs_union_le (G : SimpleGraph V) (X Y : Finset V)
    (P Q : Finset (Finset V)) :
    (crossArcs G (X ∪ Y) (P ∪ Q)).card ≤
      (crossArcs G X P).card + (crossArcs G Y Q).card + 2 * (links G X Y).card := by
  have hsub : crossArcs G (X ∪ Y) (P ∪ Q) ⊆
      (crossArcs G X P ∪ crossArcs G Y Q) ∪ (links G X Y ∪ links G Y X) := by
    rintro ⟨a, b⟩
    simp only [crossArcs, Finset.mem_filter, mem_links_iff, Finset.mem_union]
    grind
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((crossArcs G X P).card + (crossArcs G Y Q).card) +
          ((links G X Y).card + (links G Y X).card) :=
      (Finset.card_union_le ..).trans <|
        Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..)
    _ = _ := by rw [links_card_comm G Y X, two_mul]

private theorem log2_mono {x y : ℕ} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h

/-- In the smaller child the logarithm falls by at least one, and in the
larger child it does not increase. -/
private theorem split_charge_of_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    x * x.log2 + y * y.log2 + min x y ≤ (x + y) * (x + y).log2 := by
  have hsmall : x.log2 + 1 ≤ (x + y).log2 := by
    rw [← Nat.log2_two_mul hx.ne']
    exact log2_mono (by omega)
  have hlarge : y.log2 ≤ (x + y).log2 := log2_mono (by omega)
  calc
    _ = x * (x.log2 + 1) + y * y.log2 := by
      rw [min_eq_left hxy, Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ x * (x + y).log2 + y * (x + y).log2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsmall) (Nat.mul_le_mul_left _ hlarge)
    _ = _ := (Nat.add_mul ..).symm

private theorem split_charge {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x * x.log2 + y * y.log2 + min x y ≤ (x + y) * (x + y).log2 := by
  rcases le_total x y with h | h
  · exact split_charge_of_le hx h
  · simpa only [Nat.add_comm y x, Nat.add_comm (y * y.log2) (x * x.log2), min_comm y x]
      using split_charge_of_le hy h

/-- Recursively split all sparse cuts. Singleton leaves need not be retained:
they have no internal edges, so omitting them does not add to `crossArcs`. -/
private theorem split_parts (G : SimpleGraph V) (σ : ℕ) (S : Finset V) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ A ∈ P, A ⊆ S ∧ 1 < A.card ∧ Expands G A σ) ∧
      (crossArcs G S P).card ≤ 2 * σ * (S.card * S.card.log2) := by
  induction S using (measure (fun s : Finset V => s.card)).wf.induction with
  | h S ih =>
    by_cases hsize : S.card ≤ 1
    · have hz : crossArcs G S ∅ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨ha, hb, hab⟩ := mem_links_iff.mp (Finset.mem_filter.mp he).1
        exact hab.ne (Finset.card_le_one_iff.mp hsize ha hb)
      exact ⟨∅, by simp, by simp, by simp [hz]⟩
    by_cases hE : Expands G S σ
    · have hz : crossArcs G S {S} = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hl, hn⟩ := Finset.mem_filter.mp he
        obtain ⟨ha, hb, _⟩ := mem_links_iff.mp hl
        exact hn ⟨S, Finset.mem_singleton_self _, ha, hb⟩
      exact ⟨{S}, by simp, by simpa using And.intro (lt_of_not_ge hsize) hE, by simp [hz]⟩
    obtain ⟨X, hX, hcut⟩ : ∃ X ⊆ S,
        (links G X (S \ X)).card < σ * min X.card (S \ X).card := by
      by_contra! h
      exact hE h
    let Y := S \ X
    change (links G X Y).card < σ * min X.card Y.card at hcut
    have hmin : 0 < min X.card Y.card :=
      Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hcut)
    have hxp := hmin.trans_le (min_le_left ..)
    have hyp := hmin.trans_le (min_le_right ..)
    have hsum : X.card + Y.card = S.card :=
      (Nat.add_comm ..).trans (Finset.card_sdiff_add_card_eq_card hX)
    obtain ⟨P, hdP, hpP, hcP⟩ := ih X (show X.card < S.card by omega)
    obtain ⟨Q, hdQ, hpQ, hcQ⟩ := ih Y (show Y.card < S.card by omega)
    have hY : Y ⊆ S := Finset.sdiff_subset
    have hdXY : Disjoint X Y := Finset.disjoint_sdiff
    refine ⟨P ∪ Q, ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact hdP.union hdQ fun _ hA _ hB _ => hdXY.mono (hpP _ hA).1 (hpQ _ hB).1
    · intro A hA
      rcases Finset.mem_union.mp hA with hA | hA
      · exact ⟨(hpP A hA).1.trans hX, (hpP A hA).2⟩
      · exact ⟨(hpQ A hA).1.trans hY, (hpQ A hA).2⟩
    · have hjoin := crossArcs_union_le G X Y P Q
      rw [show X ∪ Y = S from Finset.union_sdiff_of_subset hX] at hjoin
      calc
        _ ≤ _ := hjoin
        _ ≤ 2 * σ * (X.card * X.card.log2) + 2 * σ * (Y.card * Y.card.log2) +
              2 * (σ * min X.card Y.card) :=
          Nat.add_le_add (Nat.add_le_add hcP hcQ) (Nat.mul_le_mul_left _ hcut.le)
        _ = 2 * σ * (X.card * X.card.log2 + Y.card * Y.card.log2 + min X.card Y.card) := by ring
        _ ≤ 2 * σ * ((X.card + Y.card) * (X.card + Y.card).log2) :=
          Nat.mul_le_mul_left _ (split_charge hxp hyp)
        _ = _ := by rw [hsum]

private theorem links_card_sum (G : SimpleGraph V) (A B : Finset V) :
    (links G A B).card = ∑ v ∈ A, (B.filter (G.Adj v)).card := by
  simp only [links, Finset.card_filter, Finset.sum_product]

/-- Testing a nontrivial expanding part on a singleton lower-bounds the
number of internal neighbors of the specified vertex. -/
private theorem singleton_cut {G : SimpleGraph V} {A : Finset V} {σ : ℕ}
    (hE : Expands G A σ) (hA : 1 < A.card) {v : V} (hv : v ∈ A) :
    σ ≤ ((A \ {v}).filter (G.Adj v)).card := by
  have hsub := Finset.singleton_subset_iff.mpr hv
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_singleton] at hsum
  have hrem : 1 ≤ (A \ {v}).card := by omega
  simpa only [Finset.card_singleton, min_eq_left hrem, Nat.mul_one, links_card_sum,
    Finset.sum_singleton] using hE {v} hsub

private theorem size_of_expands {G : SimpleGraph V} {A : Finset V} {σ : ℕ}
    (hE : Expands G A σ) (hA : 1 < A.card) : σ < A.card := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hv)
  rw [Finset.card_singleton] at hsum
  exact ((singleton_cut hE hA hv).trans (Finset.card_filter_le ..)).trans_lt (by omega)

private theorem packing_le [Fintype V] {P : Finset (Finset V)} {σ : ℕ}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, σ ≤ A.card) :
    P.card * σ ≤ Fintype.card V := by
  calc
    _ = ∑ _ ∈ P, σ := by simp
    _ ≤ ∑ A ∈ P, (id A).card := Finset.sum_le_sum hs
    _ = _ := (Finset.card_biUnion hd).symm
    _ ≤ _ := Finset.card_le_univ _

/-- Every ordered edge starting at an omitted target vertex is a crossing
arc. In particular its other endpoint need not lie in `T`. -/
private theorem omitted_degree_le [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (P : Finset (Finset V)) {d : ℕ} (hdeg : ∀ v ∈ T, d ≤ G.degree v) :
    (T \ P.biUnion id).card * d ≤ (crossArcs G Finset.univ P).card := by
  let B := T \ P.biUnion id
  have hsub : links G B Finset.univ ⊆ crossArcs G Finset.univ P := by
    intro e he
    obtain ⟨hx, hy, hadj⟩ := mem_links_iff.mp he
    refine Finset.mem_filter.mpr ⟨mem_links_iff.mpr ⟨Finset.mem_univ _, hy, hadj⟩, ?_⟩
    rintro ⟨A, hA, ha, _⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨A, hA, ha⟩)
  calc
    B.card * d = ∑ _ ∈ B, d := by simp
    _ ≤ ∑ v ∈ B, G.degree v := Finset.sum_le_sum fun v hv => hdeg v (Finset.mem_sdiff.mp hv).1
    _ = (links G B Finset.univ).card := by
      simp only [links_card_sum, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    _ ≤ _ := Finset.card_le_card hsub

-- The fixed natural exponents in the scale comparisons range up to 1001.
set_option exponentiation.threshold 1001

/-- A uniform elementary log bound at the given polynomial scale. -/
private theorem log_bound {n t : ℕ} (ht : 1002 ≤ t) (hn : n ≤ t ^ 1001) :
    n.log2 + 1 ≤ t ^ 10 := by
  have hexp : n ≤ 2 ^ (t * 1001) := by
    rw [Nat.pow_mul]
    have hpow : t ≤ 2 ^ t := (Nat.lt_pow_self Nat.one_lt_two).le
    exact hn.trans (Nat.pow_le_pow_left hpow 1001)
  have hlog : n.log2 ≤ t * 1001 := by simpa only [Nat.log2_two_pow] using log2_mono hexp
  have hquad : t * 1001 + 1 ≤ t ^ 2 := by
    have := Nat.mul_le_mul_left t ht
    rw [pow_two]
    omega
  exact (Nat.succ_le_succ hlog).trans (hquad.trans (Nat.pow_le_pow_right (by omega) (by decide)))

private theorem cut_budget {n t : ℕ} (ht : 1002 ≤ t) (hn : n ≤ t ^ 1001) :
    24 * (2 * t ^ 950 * (n * n.log2)) ≤ n * t ^ 980 := by
  have hlog : n.log2 ≤ t ^ 10 := (Nat.le_succ _).trans (log_bound ht hn)
  have h48 : 48 ≤ t ^ 20 := (show 48 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 24 * (2 * t ^ 950 * (n * t ^ 10)) := by gcongr
    _ = n * (48 * (t ^ 950 * t ^ 10)) := by ring
    _ ≤ n * (t ^ 20 * (t ^ 950 * t ^ 10)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h48)
    _ = _ := by rw [← Nat.pow_add t 950 10, ← Nat.pow_add t 20 (950 + 10)]

/-- At all sufficiently large scales there are few pairwise disjoint expanding
parts, of order at least `t^950`, covering at least one eighth of the graph's
order in target vertices. The threshold is independent of the vertex type. -/
theorem find_clusters :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (T : Finset V),
      t ^ 1000 ≤ Fintype.card V → Fintype.card V ≤ t ^ 1001 →
      Fintype.card V ≤ 6 * T.card → (∀ v ∈ T, t ^ 980 ≤ G.degree v) →
      ∃ (q : ℕ) (C : Fin q → Finset V), Clusters G T t q C := by
  refine Filter.eventually_atTop.mpr ⟨1002, ?_⟩
  intro t ht V inst G T _hmin hmax hdens hdeg
  obtain ⟨P, hdisj, hparts, hcost⟩ := split_parts G (t ^ 950) Finset.univ
  rw [Finset.card_univ] at hcost
  have hsize (A : Finset V) (hA : A ∈ P) : t ^ 950 ≤ A.card :=
    (size_of_expands (hparts A hA).2.2 (hparts A hA).2.1).le
  have hcount : P.card ≤ t ^ 51 := by
    refine Nat.le_of_mul_le_mul_right (c := t ^ 950) ?_ (Nat.pow_pos (by omega))
    calc
      _ ≤ Fintype.card V := packing_le hdisj hsize
      _ ≤ t ^ 1001 := hmax
      _ = t ^ 51 * t ^ 950 := Nat.pow_add t 51 950
  have hlost : 24 * (T \ P.biUnion id).card ≤ Fintype.card V := by
    refine Nat.le_of_mul_le_mul_right (c := t ^ 980) ?_ (Nat.pow_pos (by omega))
    calc
      _ = 24 * ((T \ P.biUnion id).card * t ^ 980) := Nat.mul_assoc ..
      _ ≤ 24 * (2 * t ^ 950 * (Fintype.card V * (Fintype.card V).log2)) :=
        Nat.mul_le_mul_left _ ((omitted_degree_le G T P hdeg).trans hcost)
      _ ≤ _ := cut_budget ht hmax
  let e : Fin P.card ≃ P := P.equivFin.symm
  let C (i : Fin P.card) : Finset V := (e i).1
  have hunion : Finset.univ.biUnion C = P.biUnion id := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
    refine ⟨fun ⟨i, hi⟩ => ⟨C i, (e i).2, hi⟩, ?_⟩
    rintro ⟨A, hA, hv⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨A, hA⟩
    exact ⟨i, by simpa only [C, hi] using hv⟩
  refine ⟨P.card, C, hcount, ?_, ?_, ?_⟩
  · intro i j hij
    exact hdisj (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  · intro i
    exact ⟨hsize _ (e i).2, (hparts _ (e i).2).2.2⟩
  · rw [hunion]
    have := Finset.card_sdiff_add_card_inter T (P.biUnion id)
    omega

end Research184
