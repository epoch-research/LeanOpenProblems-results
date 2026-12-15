import FormalConjecturesUtil

/-!
# Basic Lemmas on Spanning Induced Subgraphs and Odd Walks
-/

open SimpleGraph

namespace Erdos74

universe u
variable {U : Type u}

/-- The spanning subgraph of `G` retaining only edges with both endpoints in `s`. -/
def onSet (G : SimpleGraph U) (s : Set U) : SimpleGraph U where
  Adj u v := G.Adj u v ∧ u ∈ s ∧ v ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

@[simp]
lemma onSet_adj (G : SimpleGraph U) (s : Set U) (u v : U) :
    (onSet G s).Adj u v ↔ G.Adj u v ∧ u ∈ s ∧ v ∈ s := Iff.rfl

lemma onSet_le (G : SimpleGraph U) (s : Set U) : onSet G s ≤ G :=
  fun _ _ h => h.1

lemma onSet_mono (G : SimpleGraph U) {s t : Set U} (hst : s ⊆ t) :
    onSet G s ≤ onSet G t :=
  fun _ _ h => ⟨h.1, hst h.2.1, hst h.2.2⟩

lemma onSet_mono_graph {G H : SimpleGraph U} (hGH : G ≤ H) (s : Set U) :
    onSet G s ≤ onSet H s :=
  fun _ _ h => ⟨hGH h.1, h.2.1, h.2.2⟩

lemma colorable_of_le {G H : SimpleGraph U} {k : ℕ} (hGH : G ≤ H) (hH : H.Colorable k) :
    G.Colorable k := by
  rcases hH with ⟨c⟩
  exact ⟨Coloring.mk c (fun {u v} huv => c.valid (hGH huv))⟩

lemma onSet_empty_colorable (G : SimpleGraph U) (k : ℕ) [NeZero k] :
    (onSet G ∅).Colorable k := by
  refine ⟨Coloring.mk (fun _ => 0) ?_⟩
  intro u v h
  exact False.elim h.2.1

/-- If `onSet G s₁` is `k₁`-colorable and `onSet G s₂` is `k₂`-colorable, then
`onSet G (s₁ ∪ s₂)` is `(k₁ + k₂)`-colorable. -/
lemma onSet_union_colorable {G : SimpleGraph U} {s₁ s₂ : Set U} {k₁ k₂ : ℕ}
    (h₁ : (onSet G s₁).Colorable k₁) (h₂ : (onSet G s₂).Colorable k₂) :
    (onSet G (s₁ ∪ s₂)).Colorable (k₁ + k₂) := by
  classical
  rcases h₁ with ⟨c₁⟩
  rcases h₂ with ⟨c₂⟩
  refine ⟨Coloring.mk (fun v => if v ∈ s₁ then Fin.castAdd k₂ (c₁ v) else Fin.natAdd k₁ (c₂ v)) ?_⟩
  intro u v huv
  rcases huv with ⟨hadj, hu, hv⟩
  by_cases hu1 : u ∈ s₁ <;> by_cases hv1 : v ∈ s₁
  · simp only [hu1, hv1, ↓reduceIte]
    intro heq
    exact c₁.valid ⟨hadj, hu1, hv1⟩ (Fin.castAdd_injective k₁ k₂ heq)
  · simp only [hu1, hv1, ↓reduceIte]
    intro heq
    have hlt : (Fin.castAdd k₂ (c₁ u)).val < k₁ := (c₁ u).isLt
    have hge : k₁ ≤ (Fin.natAdd k₁ (c₂ v)).val := Nat.le_add_right k₁ (c₂ v).val
    rw [heq] at hlt
    omega
  · simp only [hu1, hv1, ↓reduceIte]
    intro heq
    have hlt : (Fin.castAdd k₂ (c₁ v)).val < k₁ := (c₁ v).isLt
    have hge : k₁ ≤ (Fin.natAdd k₁ (c₂ u)).val := Nat.le_add_right k₁ (c₂ u).val
    rw [← heq] at hlt
    omega
  · simp only [hu1, hv1, ↓reduceIte]
    have hu2 : u ∈ s₂ := hu.resolve_left hu1
    have hv2 : v ∈ s₂ := hv.resolve_left hv1
    intro heq
    exact c₂.valid ⟨hadj, hu2, hv2⟩ (Fin.natAdd_injective k₂ k₁ heq)

/-- If a family of sets `P : ι → Set U` has no edges of `G` between distinct sets `P i` and `P j`,
and each `onSet G (P i)` is `k`-colorable (`k ≥ 1`), then `onSet G (⋃ i, P i)` is `k`-colorable. -/
lemma onSet_iUnion_colorable {ι : Type*} {G : SimpleGraph U} {P : ι → Set U} {k : ℕ} [NeZero k]
    (h_col : ∀ i, (onSet G (P i)).Colorable k)
    (h_no_edge : ∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, ¬ G.Adj u v) :
    (onSet G (⋃ i, P i)).Colorable k := by
  classical
  have hc : ∀ i, (onSet G (P i)).Coloring (Fin k) := fun i => (h_col i).some
  let f : U → Fin k := fun u =>
    if h : u ∈ ⋃ i, P i then
      hc (Classical.choose (Set.mem_iUnion.mp h)) u
    else 0
  refine ⟨Coloring.mk f ?_⟩
  intro u v huv
  rcases huv with ⟨hadj, hu, hv⟩
  dsimp only [f]
  rw [dif_pos hu, dif_pos hv]
  set i := Classical.choose (Set.mem_iUnion.mp hu)
  have hui : u ∈ P i := Classical.choose_spec (Set.mem_iUnion.mp hu)
  set j := Classical.choose (Set.mem_iUnion.mp hv)
  have hvj : v ∈ P j := Classical.choose_spec (Set.mem_iUnion.mp hv)
  by_cases hij : i = j
  · rw [← hij] at hvj ⊢
    exact (hc i).valid ⟨hadj, hui, hvj⟩
  · exact False.elim (h_no_edge i j hij u hui v hvj hadj)

/-- Every vertex in the support of a non-trivial walk in `onSet G s` belongs to `s`. -/
lemma mem_of_mem_support_onSet {G : SimpleGraph U} {s : Set U} {a b : U}
    (p : (onSet G s).Walk a b) (hp : 0 < p.length) {x : U} (hx : x ∈ p.support) : x ∈ s := by
  induction p with
  | nil => simp at hp
  | @cons u v w hadj p' ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hadj.2.1
    · cases p' with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hx'
        subst hx'
        exact hadj.2.2
      | cons hadj' p'' =>
        exact ih (by simp) hx'

/-- Universal Midpoint Odd-Walk Lemma: if `w` is an odd closed walk in `Γ` of minimum length
among all odd closed walks in `Γ`, then for any walk `q` from the start vertex `u` to the
midpoint `w.getVert (w.length / 2)`, we have `w.length ≤ 2 * q.length + 1`. -/
lemma odd_walk_length_le_of_min {Γ : SimpleGraph U} {u : U} (w : Γ.Walk u u)
    (hodd : Odd w.length)
    (hmin : ∀ (x : U) (w' : Γ.Walk x x), Odd w'.length → w.length ≤ w'.length)
    (q : Γ.Walk u (w.getVert (w.length / 2))) :
    w.length ≤ 2 * q.length + 1 := by
  have hlen : w.length = 2 * (w.length / 2) + 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hm_le : w.length / 2 ≤ w.length := by omega
  let p₁ : Γ.Walk u (w.getVert (w.length / 2)) := w.take (w.length / 2)
  let p₂ : Γ.Walk (w.getVert (w.length / 2)) u := w.drop (w.length / 2)
  let c₁ : Γ.Walk u u := p₁.append q.reverse
  let c₂ : Γ.Walk u u := q.append p₂
  have hc₁ : c₁.length = w.length / 2 + q.length := by
    simp [c₁, p₁, Nat.min_eq_left hm_le]
  have hc₂ : c₂.length = q.length + (w.length / 2 + 1) := by
    simp [c₂, p₂]
    omega
  rcases Nat.even_or_odd (w.length / 2 + q.length) with hev | hod
  · have hod₂ : Odd c₂.length := by
      rw [hc₂]
      rcases hev with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hle := hmin u c₂ hod₂
    rw [hc₂] at hle
    omega
  · have hod₁ : Odd c₁.length := by rwa [hc₁]
    have hle := hmin u c₁ hod₁
    rw [hc₁] at hle
    omega

/-- Existence of a minimum-length odd closed walk whenever `Γ` is not 2-colorable. -/
lemma exists_min_odd_walk_of_not_colorable_two {Γ : SimpleGraph U} (h : ¬ Γ.Colorable 2) :
    ∃ (u : U) (w : Γ.Walk u u), Odd w.length ∧
      ∀ (x : U) (w' : Γ.Walk x x), Odd w'.length → w.length ≤ w'.length := by
  classical
  rw [two_colorable_iff_forall_loop_even] at h
  push Not at h
  rcases h with ⟨u₀, w₀, hw₀⟩
  rw [Nat.not_even_iff_odd] at hw₀
  have hne : ∃ n, ∃ (u : U) (w : Γ.Walk u u), Odd w.length ∧ w.length = n :=
    ⟨w₀.length, u₀, w₀, hw₀, rfl⟩
  rcases Nat.find_spec hne with ⟨u, w, hodd, hlen⟩
  refine ⟨u, w, hodd, fun x w' hw' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hne ⟨x, w', hw', rfl⟩

/-- Corollary 1 (Vertex-Count Bipartiteness): If `S : Finset U` and every odd closed walk in
`onSet G (S : Set U)` has length at least `2 * S.card + 1`, then `onSet G (S : Set U)` is
2-colorable. -/
lemma colorable_two_of_odd_girth_gt_two_mul_card [DecidableEq U] {G : SimpleGraph U}
    (S : Finset U)
    (hgirth : ∀ (u : U) (w : (onSet G (S : Set U)).Walk u u),
      Odd w.length → 2 * S.card + 1 ≤ w.length) :
    (onSet G (S : Set U)).Colorable 2 := by
  by_contra hnot
  rcases exists_min_odd_walk_of_not_colorable_two hnot with ⟨u, w, hodd, hmin⟩
  let q : (onSet G (S : Set U)).Walk u (w.getVert (w.length / 2)) :=
    (w.take (w.length / 2)).bypass
  have hq_path : q.IsPath := Walk.bypass_isPath (w.take (w.length / 2))
  have hlen_pos : 0 < w.length := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hu_mem : u ∈ S := mem_of_mem_support_onSet w hlen_pos (Walk.start_mem_support w)
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨u, hu_mem⟩
  have hq_len : q.length < S.card := by
    by_cases hq0 : q.length = 0
    · omega
    · have hq_pos : 0 < q.length := Nat.pos_of_ne_zero hq0
      have hq_sub : ∀ x ∈ q.support, x ∈ S :=
        fun x hx => mem_of_mem_support_onSet q hq_pos hx
      have hnodup : q.support.Nodup := hq_path.support_nodup
      have hq_card : q.support.length ≤ S.card := by
        calc q.support.length
          _ = q.support.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ ≤ S.card := Finset.card_le_card (fun x hx => hq_sub x (List.mem_toFinset.mp hx))
      have hsupp : q.support.length = q.length + 1 := Walk.length_support q
      omega
  have hbound := odd_walk_length_le_of_min w hodd hmin q
  have hg := hgirth u w hodd
  omega

/-- Pick one endpoint from a `Sym2 U` element. -/
noncomputable def sym2Endpoint (e : Sym2 U) : U :=
  (Quot.out e).1

lemma sym2Endpoint_eq_left_or_right (u v : U) :
    sym2Endpoint s(u, v) = u ∨ sym2Endpoint s(u, v) = v := by
  unfold sym2Endpoint
  have h : Quot.mk _ (Quot.out s(u, v)) = s(u, v) := Quot.out_eq s(u, v)
  change s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- The 4-Colorability Lemma (Theorem 23): If `onSet G (S : Set U)` can be made 2-colorable by
deleting a `Finset` of edges `E` with `E.card ≤ k`, and every odd closed walk in
`onSet G (S : Set U)` has length at least `2 * k + 1`, then `onSet G (S : Set U)` is 4-colorable. -/
lemma colorable_four_of_deleteEdges_bipartite [DecidableEq U] {G : SimpleGraph U}
    (S : Finset U) (E : Finset (Sym2 U)) {k : ℕ} (hE_card : E.card ≤ k)
    (hE_bip : ((onSet G (S : Set U)).deleteEdges (E : Set (Sym2 U))).Colorable 2)
    (hgirth : ∀ (u : U) (w : (onSet G (S : Set U)).Walk u u),
      Odd w.length → 2 * k + 1 ≤ w.length) :
    (onSet G (S : Set U)).Colorable 4 := by
  classical
  let T : Finset U := E.image sym2Endpoint
  have hT_card : T.card ≤ k := le_trans Finset.card_image_le hE_card
  let S₁ : Finset U := S \ T
  let S₂ : Finset U := S ∩ T
  have hS₂_card : S₂.card ≤ k := le_trans (Finset.card_le_card Finset.inter_subset_right) hT_card
  have h_sub₁ : onSet G (S₁ : Set U) ≤ (onSet G (S : Set U)).deleteEdges (E : Set (Sym2 U)) := by
    intro u v ⟨hadj, hu, hv⟩
    simp only [S₁, Finset.mem_coe, Finset.mem_sdiff] at hu hv
    rw [deleteEdges_adj, onSet_adj]
    refine ⟨⟨hadj, hu.1, hv.1⟩, ?_⟩
    intro he
    have hmem : sym2Endpoint s(u, v) ∈ T := Finset.mem_image_of_mem sym2Endpoint he
    rcases sym2Endpoint_eq_left_or_right u v with h1 | h2
    · rw [h1] at hmem; exact hu.2 hmem
    · rw [h2] at hmem; exact hv.2 hmem
  have hcol₁ : (onSet G (S₁ : Set U)).Colorable 2 := colorable_of_le h_sub₁ hE_bip
  have hcol₂ : (onSet G (S₂ : Set U)).Colorable 2 := by
    apply colorable_two_of_odd_girth_gt_two_mul_card S₂
    intro u w hodd
    have hsub₂ : onSet G (S₂ : Set U) ≤ onSet G (S : Set U) :=
      onSet_mono G (by intro x hx; exact (Finset.mem_inter.mp hx).1)
    let w' : (onSet G (S : Set U)).Walk u u := w.map (Hom.ofLE hsub₂)
    have hw'_len : w'.length = w.length := Walk.length_map _ _
    have hw'_odd : Odd w'.length := by rwa [hw'_len]
    have hg := hgirth u w' hw'_odd
    omega
  have hunion : (S : Set U) ⊆ (S₁ : Set U) ∪ (S₂ : Set U) := by
    intro x hx
    by_cases hxT : x ∈ T
    · exact Or.inr (Finset.mem_inter.mpr ⟨hx, hxT⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
  exact colorable_of_le (onSet_mono G hunion) (onSet_union_colorable hcol₁ hcol₂)

/-- The radius-`R` ball around a vertex set `U₀` in a graph `H'`. -/
def ballSet (H' : SimpleGraph U) (U₀ : Set U) (R : ℕ) : Set U :=
  {v : U | ∃ c ∈ U₀, ∃ w : H'.Walk c v, w.length ≤ R}

/-- Any walk `p : H'.Walk x z` whose start vertex `x` is within distance `R - p.length` of `U₀`
lifts to a walk of the same length in `onSet H' (ballSet H' U₀ R)`. -/
lemma lift_walk_to_ballSet {H' : SimpleGraph U} {U₀ : Set U} {R : ℕ}
    {x z : U} (p : H'.Walk x z)
    (hx : ∃ c ∈ U₀, ∃ q : H'.Walk c x, q.length + p.length ≤ R) :
    ∃ p' : (onSet H' (ballSet H' U₀ R)).Walk x z, p'.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons x y z hadj p_tail ih =>
    rcases hx with ⟨c, hc, q, hq⟩
    simp only [Walk.length_cons] at hq
    have hxB : x ∈ ballSet H' U₀ R := ⟨c, hc, q, by omega⟩
    let q' : H'.Walk c y := q.concat hadj
    have hq'_len : q'.length = q.length + 1 := Walk.length_concat q hadj
    have hyB : y ∈ ballSet H' U₀ R := ⟨c, hc, q', by omega⟩
    rcases ih ⟨c, hc, q', by omega⟩ with ⟨p'_tail, hp'_len⟩
    have hadjB : (onSet H' (ballSet H' U₀ R)).Adj x y := ⟨hadj, hxB, hyB⟩
    exact ⟨Walk.cons hadjB p'_tail, by simp [hp'_len]⟩

/-- Every vertex in `ballSet H' U₀ R` is connected to some vertex of `U₀` by a walk in
`onSet H' (ballSet H' U₀ R)` of length at most `R`. -/
lemma mem_ballSet_walk {H' : SimpleGraph U} {U₀ : Set U} {R : ℕ} {z : U}
    (hz : z ∈ ballSet H' U₀ R) :
    ∃ c ∈ U₀, ∃ p : (onSet H' (ballSet H' U₀ R)).Walk c z, p.length ≤ R := by
  rcases hz with ⟨c, hc, w, hw⟩
  rcases lift_walk_to_ballSet w ⟨c, hc, Walk.nil, by simpa using hw⟩ with ⟨p, hp⟩
  exact ⟨c, hc, p, by omega⟩

/-- Pigeonhole Shortcut Lemma: in `Γ := onSet H' (ballSet H' (U₀ : Set U) R)`, any two reachable
vertices `x, y` are connected by a walk in `Γ` of length at most `U₀.card * (2 * R + 1)`. -/
lemma ballSet_reachable_short_walk {H' : SimpleGraph U} (U₀ : Finset U) (R : ℕ)
    {x y : U} (w₀ : (onSet H' (ballSet H' (U₀ : Set U) R)).Walk x y) :
    ∃ p : (onSet H' (ballSet H' (U₀ : Set U) R)).Walk x y,
      p.length ≤ U₀.card * (2 * R + 1) := by
  classical
  let Γ := onSet H' (ballSet H' (U₀ : Set U) R)
  have hne : ∃ n, ∃ p : Γ.Walk x y, p.length = n := ⟨w₀.length, w₀, rfl⟩
  rcases Nat.find_spec hne with ⟨P, hP_len⟩
  refine ⟨P, ?_⟩
  by_contra hgt
  push Not at hgt
  have hP_pos : 0 < P.length := by omega
  have h_vert_mem : ∀ k : ℕ, P.getVert k ∈ ballSet H' (U₀ : Set U) R := by
    intro k
    exact mem_of_mem_support_onSet P hP_pos (Walk.getVert_mem_support P k)
  have h_center : ∀ i : Fin (U₀.card + 1),
      ∃ c : U₀, ∃ γ : Γ.Walk c.val (P.getVert (i.val * (2 * R + 1))), γ.length ≤ R := by
    intro i
    rcases mem_ballSet_walk (h_vert_mem (i.val * (2 * R + 1))) with ⟨c, hc, γ, hγ⟩
    exact ⟨⟨c, hc⟩, γ, hγ⟩
  choose center γ hγ using h_center
  have hcard_lt : Fintype.card U₀ < Fintype.card (Fin (U₀.card + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt center hcard_lt with ⟨i, j, hij, heq⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  have hij_val : i.val + 1 ≤ j.val := hlt
  have hj_le : j.val ≤ U₀.card := Nat.le_of_lt_succ j.isLt
  set a := i.val * (2 * R + 1)
  set b := j.val * (2 * R + 1)
  have hab : a + (2 * R + 1) ≤ b := by
    calc a + (2 * R + 1)
      _ = (i.val + 1) * (2 * R + 1) := by ring
      _ ≤ j.val * (2 * R + 1) := Nat.mul_le_mul_right (2 * R + 1) hij_val
  have hb_le : b ≤ P.length := by
    calc b
      _ ≤ U₀.card * (2 * R + 1) := Nat.mul_le_mul_right (2 * R + 1) hj_le
      _ ≤ P.length := by omega
  have ha_le : a ≤ P.length := by omega
  have heq_val : (center i).val = (center j).val := congrArg Subtype.val heq
  let γ_i' : Γ.Walk (center j).val (P.getVert a) := (γ i).copy heq_val rfl
  have hγ_i'_len : γ_i'.length ≤ R := by
    rw [Walk.length_copy]
    exact hγ i
  let σ : Γ.Walk (P.getVert a) (P.getVert b) := γ_i'.reverse.append (γ j)
  have hσ_len : σ.length ≤ 2 * R := by
    have : σ.length = γ_i'.length + (γ j).length := by simp [σ]
    have hγj := hγ j
    omega
  let P' : Γ.Walk x y := (P.take a).append (σ.append (P.drop b))
  have hP'_len : P'.length = a + (σ.length + (P.length - b)) := by
    simp [P', Nat.min_eq_left ha_le]
  have hP'_lt : P'.length < Nat.find hne := by
    rw [← hP_len]
    omega
  exact Nat.find_min hne hP'_lt ⟨P', rfl⟩

/-- Corollary 2 (Ball Bipartiteness — Theorem 14): If every odd closed walk in `H'` has length at
least `2 * (U₀.card * (2 * R + 1)) + 3`, then `onSet H' (ballSet H' (U₀ : Set U) R)` is
2-colorable. -/
lemma ballSet_colorable_two {H' : SimpleGraph U} (U₀ : Finset U) (R : ℕ)
    (hgirth : ∀ (u : U) (w : H'.Walk u u),
      Odd w.length → 2 * (U₀.card * (2 * R + 1)) + 3 ≤ w.length) :
    (onSet H' (ballSet H' (U₀ : Set U) R)).Colorable 2 := by
  by_contra hnot
  rcases exists_min_odd_walk_of_not_colorable_two hnot with ⟨u, w, hodd, hmin⟩
  rcases ballSet_reachable_short_walk U₀ R (w.take (w.length / 2)) with ⟨q, hq_len⟩
  have hbound := odd_walk_length_le_of_min w hodd hmin q
  let w' : H'.Walk u u := w.map (Hom.ofLE (onSet_le H' _))
  have hw'_len : w'.length = w.length := Walk.length_map _ _
  have hw'_odd : Odd w'.length := by rwa [hw'_len]
  have hg := hgirth u w' hw'_odd
  omega

end Erdos74
