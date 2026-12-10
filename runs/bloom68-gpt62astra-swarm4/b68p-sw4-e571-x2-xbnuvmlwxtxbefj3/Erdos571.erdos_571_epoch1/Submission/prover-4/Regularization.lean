import Mathlib

/-!
# An elementary almost-regular subgraph lemma

A graph with more than `4 * c * n ^ (1 + δ)` edges has a bipartite subgraph on `m > 0`
vertices whose vertex degrees all lie in `[d, factor δ * d]`, with `c * m ^ δ < d`.
Here `δ > 0` and `factor δ = 12 * (⌈6 ^ δ⁻¹⌉₊ + 2)` is independent of the forbidden graph.

The proof uses actual subgraphs, not vertex splitting (which need not preserve freeness).
After a bipartite cut, let `r = scale δ` and call a vertex a hub if its degree exceeds
`6 * r * e / n`. There are at most `n / (3*r)` hubs. If deleting them costs at least half
the edges, cover their incident edges by `3*r` induced graphs of order at most `n/r`.
One of these improves the normalized edge density, so we can descend in order. Otherwise
prune vertices of degree less than `e / (2*n)` from the remaining graph.
-/

open Finset
open scoped Classical
namespace SimpleGraph.Regularization

universe u
variable {V : Type u} [Fintype V]

private lemma cutColor_count {a b : V} (hab : a ≠ b) :
    2 * #{c : V → Bool | c a ≠ c b} = Fintype.card (V → Bool) := by
  classical
  let flip (c : V → Bool) := Function.update c a (!c a)
  have hi (c : V → Bool) : flip (flip c) = c := by simp [flip, Function.update_idem]
  have heq : #{c : V → Bool | c a ≠ c b} = #{c : V → Bool | c a = c b} := by
    apply card_bij' (fun c _ ↦ flip c) (fun c _ ↦ flip c)
    · intro c hc
      have h : c a ≠ c b := (mem_filter.mp hc).2
      simp only [mem_filter_univ, flip, Function.update_self, Function.update_of_ne hab.symm]
      cases ha : c a <;> cases hb : c b <;> simp_all
    · intro c hc
      have h : c a = c b := (mem_filter.mp hc).2
      simp [flip, Function.update_of_ne hab.symm, h]
    · exact fun c _ ↦ hi c
    · exact fun c _ ↦ hi c
  have hc := Finset.card_filter_add_card_filter_not (s := univ) (fun c : V → Bool ↦ c a ≠ c b)
  simpa [two_mul, heq] using hc

/-- A spanning bipartite subgraph retains at least half of the edges. -/
theorem exists_spanning_bipartite (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧ #G.edgeFinset ≤ 2 * #B.edgeFinset := by
  classical
  let P := (univ : Finset (V × V)).filter (fun z ↦ G.Adj z.1 z.2)
  let Q (c : V → Bool) := P.filter (fun z ↦ c z.1 ≠ c z.2)
  have htotal : ∑ c : V → Bool, 2 * #(Q c) = ∑ _c : V → Bool, #P := by
    calc
      _ = ∑ z ∈ P, 2 * #{c : V → Bool | c z.1 ≠ c z.2} := by
        simp only [Q, card_filter, mul_sum]; rw [sum_comm]
      _ = ∑ _z ∈ P, Fintype.card (V → Bool) := by
        apply sum_congr rfl
        intro z hz
        exact cutColor_count ((mem_filter.mp hz).2 : G.Adj z.1 z.2).ne
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty htotal.ge
  let B := G ⊓ (⊤ : SimpleGraph Bool).comap c
  have hcol : B.IsBipartite := by
    let e : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
    exact ⟨Coloring.mk (e ∘ c) fun {v w} h ↦ fun he ↦ h.2 (e.injective he)⟩
  refine ⟨B, inf_le_left, hcol, ?_⟩
  have hp : #P = 2 * #G.edgeFinset := by simpa [P, Function.uncurry] using G.two_mul_card_edgeFinset.symm
  have hq : #(Q c) = 2 * #B.edgeFinset := by
    trans #{z : V × V | B.Adj z.1 z.2}
    swap
    · convert! B.two_mul_card_edgeFinset.symm using 1; congr!
    congr 1
    ext z
    rcases z with ⟨x,y⟩
    simp [Q, P, B]
  rw [hp, hq] at hc
  convert! (Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_assoc] using hc) (by decide : 0 < 2)) using 1; congr!

/-- Delete vertices of degree below `d` while maintaining `d |V| < e`. -/
theorem exists_min_degree_core (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ)
    (h : d * Fintype.card V < #G.edgeFinset) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), 0 < m ∧ m ≤ Fintype.card V ∧ F ⊑ G ∧
      ∀ v, d ≤ (F.degree v : ℝ) := by
  classical
  generalize hn : Fintype.card V = n at *
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hall : ∀ v, d ≤ (G.degree v : ℝ)
    · let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
      let i := Iso.map e G
      have hpos : 0 < n := by
        by_contra! hn0
        have hV : Fintype.card V = 0 := by omega
        have he := G.card_edgeFinset_le_card_choose_two
        simp [hV] at he
        simp [he, Nat.eq_zero_of_le_zero hn0] at h
      refine ⟨n, G.map e, hpos, le_rfl, i.symm.isContained, fun v ↦ ?_⟩
      calc
        d ≤ _ := hall (i.symm v)
        _ = _ := by
          norm_cast
          convert! i.symm.degree_eq v using 1; congr!
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      let S : Set V := {v}ᶜ
      have hN : Fintype.card S = Fintype.card V - 1 := by
        dsimp only [S]
        rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V)]
      have hv0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      have hS : d * Fintype.card S < #(G.induce S).edgeFinset := by
        rw [hN, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
        rw [show #(G.induce S).edgeFinset = #G.edgeFinset - G.degree v by
          dsimp only [S]
          rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]]
        rw [Nat.cast_sub (degree_le_card_edgeFinset G v)]
        rw [hn]; linarith
      obtain ⟨m, F, hm, hmS, hFG, hmin⟩ := ih (Fintype.card S) (by omega) (G.induce S) rfl hS
      exact ⟨m, F, hm, by omega, hFG.trans ⟨Copy.induce G S⟩, hmin⟩

private lemma exists_cover (V : Type u) [Fintype V] {k L : ℕ} (h : Fintype.card V ≤ k * L) :
    ∃ t : Fin k → Finset V, (∀ v, ∃ i, v ∈ t i) ∧ ∀ i, #(t i) ≤ L := by
  classical
  obtain ⟨f⟩ : Nonempty (V ↪ Fin k × Fin L) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  let t (i : Fin k) := univ.filter fun v ↦ (f v).1 = i
  refine ⟨t, fun v ↦ ⟨(f v).1, by simp [t]⟩, fun i ↦ ?_⟩
  let g (x : ↥(t i)) := (f x).2
  have hg : Function.Injective g := by
    intro x y he
    have hx : (f x).1 = i := (mem_filter.mp x.property).2
    have hy : (f y).1 = i := (mem_filter.mp y.property).2
    exact Subtype.ext <| f.injective <| Prod.ext (hx.trans hy.symm) he
  simpa using Fintype.card_le_of_injective g hg

private lemma count_cover (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (X : Finset V) (t : Fin k → Finset V) (ht : ∀ v, ∃ i, v ∈ t i) :
    #G.edgeFinset ≤ #(G.induce (↑(Xᶜ) : Set V)).edgeFinset +
      ∑ i, #(G.induce (↑(X ∪ t i) : Set V)).edgeFinset := by
  classical
  let E (s : Finset V) := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ s
  have hE (s : Finset V) : #(E s) = #(G.induce (↑s : Set V)).edgeFinset :=
    card_filter_edgeFinset_toFinset_subset s
  have hcov : G.edgeFinset ⊆ E Xᶜ ∪ univ.biUnion (fun i ↦ E (X ∪ t i)) := by
    rintro ⟨a,b⟩ he
    change s(a,b) ∈ _ at he ⊢
    by_cases ha : a ∈ X
    · obtain ⟨i, hi⟩ := ht b
      apply mem_union_right; apply mem_biUnion.mpr
      exact ⟨i, mem_univ i, by simp [E, Sym2.toFinset_mk_eq, insert_subset_iff, he, ha, hi]⟩
    by_cases hb : b ∈ X
    · obtain ⟨i, hi⟩ := ht a
      apply mem_union_right; apply mem_biUnion.mpr
      exact ⟨i, mem_univ i, by simp [E, Sym2.toFinset_mk_eq, insert_subset_iff, he, hb, hi]⟩
    apply mem_union_left
    simp [E, Sym2.toFinset_mk_eq, insert_subset_iff, he, ha, hb]
  calc
    _ ≤ _ := card_le_card hcov
    _ ≤ #(E Xᶜ) + #(univ.biUnion (fun i ↦ E (X ∪ t i))) := card_union_le _ _
    _ ≤ #(E Xᶜ) + ∑ i, #(E (X ∪ t i)) := Nat.add_le_add_left card_biUnion_le _
    _ = _ := by simp only [hE]

private lemma few_high (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (he : 0 < #G.edgeFinset) :
    #{v | 2 * k * #G.edgeFinset < G.degree v * Fintype.card V} * k ≤ Fintype.card V := by
  classical
  let X := univ.filter (fun v ↦ 2 * k * #G.edgeFinset < G.degree v * Fintype.card V)
  change #X * k ≤ _
  refine Nat.le_of_mul_le_mul_right (c := 2 * #G.edgeFinset) ?_ (by omega)
  calc
    _ = ∑ _v ∈ X, 2 * k * #G.edgeFinset := by simp; ring
    _ ≤ ∑ v ∈ X, G.degree v * Fintype.card V := sum_le_sum fun _ hv ↦ (mem_filter.mp hv).2.le
    _ ≤ ∑ v, G.degree v * Fintype.card V := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = _ := by rw [← sum_mul, G.sum_degrees_eq_twice_card_edges, Nat.mul_comm]

-- Either discarding the hubs keeps half the edges, or one small set spans many edges.
private lemma regularization_step (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (he : 0 < #G.edgeFinset) :
    (∃ s : Finset V, #G.edgeFinset < 2 * #(G.induce (↑s : Set V)).edgeFinset ∧
      ∀ v, (G.induce (↑s : Set V)).degree v * Fintype.card V ≤ 6 * r * #G.edgeFinset) ∨
    (∃ s : Finset V, r * #s ≤ Fintype.card V ∧
      #G.edgeFinset ≤ 6 * r * #(G.induce (↑s : Set V)).edgeFinset) := by
  classical
  let n := Fintype.card V
  let k := 3 * r
  let e := #G.edgeFinset
  let X := univ.filter (fun v ↦ 2 * k * e < G.degree v * n)
  let E (s : Finset V) := #(G.induce (↑s : Set V)).edgeFinset
  have hX : #X * k ≤ n := few_high G k he
  by_cases hlow : e < 2 * E Xᶜ
  · left; refine ⟨Xᶜ, hlow, fun v ↦ ?_⟩
    have hv : (v : V) ∉ X := mem_compl.mp v.property
    have bound : G.degree v * n ≤ 2 * k * e := by simpa [X] using hv
    have hdeg := (Copy.induce G (↑(Xᶜ) : Set V)).degree_le v
    calc
      _ ≤ G.degree v * n := Nat.mul_le_mul_right _ hdeg
      _ ≤ _ := by simpa [k, e, ← Nat.mul_assoc] using bound
  right
  have hnon : X.Nonempty := by
    by_contra! hx
    have hfull : E Xᶜ = e := by
      dsimp only [E, e]
      rw [← card_filter_edgeFinset_toFinset_subset]
      simp [hx]
    omega
  have hk : k ≤ n := (Nat.le_mul_of_pos_left k hnon.card_pos).trans hX
  have hk0 : 0 < k := by dsimp [k]; omega
  have : NeZero k := ⟨hk0.ne'⟩
  obtain ⟨t, hcov, hsize⟩ := exists_cover V (Nat.lt_mul_div_succ n hk0).le
  obtain ⟨i, _, hmax⟩ := univ.exists_max_image (fun j ↦ E (X ∪ t j)) univ_nonempty
  refine ⟨X ∪ t i, ?_, ?_⟩
  · have h1 : #(t i) * k ≤ 2 * n := calc
      _ ≤ (n / k + 1) * k := Nat.mul_le_mul_right _ (hsize i)
      _ = n / k * k + k := by ring
      _ ≤ _ := by have := Nat.div_mul_le_self n k; omega
    have h2 : #(X ∪ t i) * k ≤ 3 * n := calc
      _ ≤ (#X + #(t i)) * k := Nat.mul_le_mul_right _ (card_union_le _ _)
      _ = #X * k + #(t i) * k := by ring
      _ ≤ _ := by omega
    change r * #(X ∪ t i) ≤ n
    dsimp only [k] at h2
    nlinarith only [h2]
  · have hs : ∑ j, E (X ∪ t j) ≤ k * E (X ∪ t i) := by
      simpa using sum_le_card_nsmul univ (fun j ↦ E (X ∪ t j)) _ hmax
    have hc : e ≤ E Xᶜ + ∑ j, E (X ∪ t j) := count_cover G X t hcov
    change e ≤ 6 * r * E (X ∪ t i)
    dsimp only [k] at hs
    nlinarith only [hc, hs, not_lt.mp hlow]

/-- The number of blocks in the small-vertex-set alternative is `3 * scale δ`. -/
noncomputable def scale (δ : ℝ) : ℕ := ⌈(6 : ℝ) ^ δ⁻¹⌉₊ + 2

private lemma scale_ge_two (δ : ℝ) : 2 ≤ scale δ := by simp [scale]

private lemma scale_rpow_ge (δ : ℝ) (hδ : 0 < δ) : (6 : ℝ) ≤ (scale δ : ℝ) ^ δ := by
  calc
    6 = ((6 : ℝ) ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow (by norm_num) hδ.ne').symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      exact (Nat.le_ceil _).trans (by simp [scale])

private lemma small_mass {δ : ℝ} (hδ : 0 < δ) {r n m : ℕ} (hr : (6 : ℝ) ≤ (r : ℝ) ^ δ)
    (h : r * m ≤ n) :
    6 * r * (m : ℝ) ^ (1 + δ) ≤ (n : ℝ) ^ (1 + δ) := by
  have hr0 : 0 < r := by
    by_contra! hz
    norm_num [Nat.eq_zero_of_le_zero hz, Real.zero_rpow hδ.ne'] at hr
  calc
    _ ≤ ((r : ℝ) * m) ^ (1 + δ) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Real.rpow_add (Nat.cast_pos.mpr hr0), Real.rpow_one]
      rw [mul_comm (6 : ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by linarith)

/-- The maximum-to-minimum degree factor in the regularization lemma. -/
noncomputable def factor (δ : ℝ) : ℕ := 12 * scale δ

/-- The almost-regular subgraph lemma, before passing to a bipartite graph. -/
theorem exists_almost_regular (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 ≤ c)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 * c * (Fintype.card V : ℝ) ^ (1 + δ) < #G.edgeFinset) :
    ∃ (m : ℕ) (B : SimpleGraph (Fin m)) (d : ℝ),
      0 < m ∧ m ≤ Fintype.card V ∧ B ⊑ G ∧ c * (m : ℝ) ^ δ < d ∧
        ∀ v, d ≤ (B.degree v : ℝ) ∧ (B.degree v : ℝ) ≤ (factor δ : ℝ) * d := by
  classical
  generalize hn : Fintype.card V = n at *
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    have he : 0 < #G.edgeFinset := Nat.cast_pos.mp <| lt_of_le_of_lt (by positivity) h
    have hn0 : 0 < n := by
      by_contra! hz
      have := G.card_edgeFinset_le_card_choose_two
      simp [hn, Nat.eq_zero_of_le_zero hz] at this
      subst G; simp at he
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    obtain ⟨s, he₁, hdeg⟩ | ⟨s, hs, he₂⟩ := regularization_step G (scale_ge_two δ) he
    · -- The non-hubs still span more than half the edges.
      let F := G.induce (↑s : Set V)
      let d : ℝ := #G.edgeFinset / (2 * n)
      have hd0 : 0 ≤ d := by dsimp [d]; positivity
      have hsn : Fintype.card (↑s : Set V) ≤ n := by simpa [← hn] using s.card_le_univ
      have hd : c * (n : ℝ) ^ δ < d := by
        apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
        rw [Real.rpow_add hnr, Real.rpow_one] at h
        linarith
      have hF : d * Fintype.card (↑s : Set V) < #F.edgeFinset := calc
        _ ≤ d * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hsn) hd0
        _ = (#G.edgeFinset : ℝ) / 2 := by dsimp [d]; field_simp
        _ < _ := by apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr; exact_mod_cast (Nat.mul_comm .. ▸ he₁)
      obtain ⟨m, B, hm, hms, hBF, hmin⟩ := exists_min_degree_core F d hF
      have hmn : m ≤ n := hms.trans hsn
      refine ⟨m, B, d, hm, hmn, hBF.trans ⟨Copy.induce G _⟩, ?_, fun v ↦ ⟨hmin v, ?_⟩⟩
      · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc) hd
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmn) hδ.le
      · let w := hBF.some v
        have hw : (F.degree w : ℝ) * n ≤ 6 * (scale δ : ℝ) * #G.edgeFinset := by
          have hb := hdeg w
          rw [hn] at hb
          exact_mod_cast hb
        calc
          _ ≤ (F.degree w : ℝ) := by exact_mod_cast hBF.some.degree_le v
          _ = (F.degree w * (n : ℝ)) / n := by field_simp
          _ ≤ (6 * (scale δ : ℝ) * #G.edgeFinset) / n := (div_le_div_iff_of_pos_right hnr).mpr hw
          _ = _ := by simp only [factor, d, Nat.cast_mul, Nat.cast_ofNat]; ring
    · -- A smaller induced graph retains the required normalized density.
      rw [hn] at hs
      have hsmall : #s < n := by
        have := Nat.mul_le_mul_right (#s) (scale_ge_two δ)
        omega
      have hmass := small_mass hδ (scale_rpow_ge δ hδ) hs
      let F := G.induce (↑s : Set V)
      have hF : 2 * c * (#s : ℝ) ^ (1 + δ) < #F.edgeFinset := by
        by_contra! hnot
        have hle : (#G.edgeFinset : ℝ) ≤ 2 * c * (n : ℝ) ^ (1 + δ) := calc
          _ ≤ 6 * (scale δ : ℝ) * #F.edgeFinset := by exact_mod_cast he₂
          _ ≤ 6 * (scale δ : ℝ) * (2 * c * (#s : ℝ) ^ (1 + δ)) := by gcongr
          _ = 2 * c * (6 * (scale δ : ℝ) * (#s : ℝ) ^ (1 + δ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
        exact (not_le.mpr h) hle
      obtain ⟨m, B, d, hm, hms, hBF, hd, hwindow⟩ :=
        ih (#s) hsmall F (Fintype.card_coe s) hF
      exact ⟨m, B, d, hm, hms.trans hsmall.le, hBF.trans ⟨Copy.induce G _⟩, hd, hwindow⟩

/-- **Bipartite almost-regular subgraph lemma.** A positive normalized edge surplus yields a
nonempty bipartite *subgraph*, so the reduction preserves every forbidden-subgraph condition. -/
theorem exists_bipartite_almost_regular (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 ≤ c)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 4 * c * (Fintype.card V : ℝ) ^ (1 + δ) < #G.edgeFinset) :
    ∃ (m : ℕ) (B : SimpleGraph (Fin m)) (d : ℝ),
      0 < m ∧ m ≤ Fintype.card V ∧ B ⊑ G ∧ B.IsBipartite ∧ c * (m : ℝ) ^ δ < d ∧
        ∀ v, d ≤ (B.degree v : ℝ) ∧ (B.degree v : ℝ) ≤ (factor δ : ℝ) * d := by
  classical
  obtain ⟨F, hFG, hF, he⟩ := exists_spanning_bipartite G
  have he' : (#G.edgeFinset : ℝ) ≤ 2 * #F.edgeFinset := by exact_mod_cast he
  obtain ⟨m, B, d, hm, hmn, hBF, hd, hdeg⟩ := exists_almost_regular δ hδ c hc F (by linarith)
  exact ⟨m, B, d, hm, hmn, hBF.trans_le hFG, Colorable.of_hom hBF.some.toHom hF, hd, hdeg⟩

/-- A growing-order variant, useful when embedding lemmas require a sufficiently large host.
Run regularization at `δ/2`, with coefficient `c * n ^ (δ/2)`. -/
theorem exists_large_bipartite_almost_regular (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 ≤ c)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 4 * c * (Fintype.card V : ℝ) ^ (1 + δ) < #G.edgeFinset) :
    ∃ (m : ℕ) (B : SimpleGraph (Fin m)) (d : ℝ),
      0 < m ∧ m ≤ Fintype.card V ∧ c * (Fintype.card V : ℝ) ^ (δ / 2) < m ∧
      B ⊑ G ∧ B.IsBipartite ∧ c * (m : ℝ) ^ δ < d ∧
        ∀ v, d ≤ (B.degree v : ℝ) ∧ (B.degree v : ℝ) ≤ (factor (δ / 2) : ℝ) * d := by
  let n : ℝ := Fintype.card V
  let β := δ / 2
  have hβ : 0 < β := half_pos hδ
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h' : 4 * (c * n ^ β) * n ^ (1 + β) < #G.edgeFinset := by
    calc
      _ = 4 * c * (n ^ β * n ^ (1 + β)) := by ring
      _ = 4 * c * n ^ (1 + δ) := by
        rw [← Real.rpow_add_of_nonneg hn0 hβ.le (by linarith : 0 ≤ 1 + β)]
        congr 2; dsimp [β]; ring
      _ < _ := h
  obtain ⟨m, B, d, hm, hmn, hBG, hb, hd, hdeg⟩ :=
    exists_bipartite_almost_regular β hβ (c * n ^ β) (by positivity) G h'
  have hm1 : 1 ≤ (m : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hm) hβ.le
  let v : Fin m := ⟨0, hm⟩
  refine ⟨m, B, d, hm, hmn, ?_, hBG, hb, ?_, hdeg⟩
  · calc
      c * n ^ β ≤ (c * n ^ β) * (m : ℝ) ^ β := le_mul_of_one_le_right (by positivity) hm1
      _ < d := hd
      _ ≤ B.degree v := (hdeg v).1
      _ < m := by exact_mod_cast (show B.degree v < m by simpa using degree_lt_card_verts v)
  · calc
      c * (m : ℝ) ^ δ = c * ((m : ℝ) ^ β * (m : ℝ) ^ β) := by
        rw [← Real.rpow_add (by exact_mod_cast hm)]; congr 2; dsimp [β]; ring
      _ ≤ c * (n ^ β * (m : ℝ) ^ β) := by
        gcongr; dsimp only [n]; exact_mod_cast hmn
      _ = (c * n ^ β) * (m : ℝ) ^ β := by ring
      _ < d := hd

/-- Quantitative extremal reduction: a bound `d ≤ C m^δ` for bipartite `H`-free graphs with
all degrees in `[d, factor δ * d]` implies the bound `4 C n^(1+δ)` for *all* graphs. -/
theorem extremalNumber_le_of_degree_window {W : Type*} (H : SimpleGraph W)
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ {m : ℕ} (B : SimpleGraph (Fin m)) [DecidableRel B.Adj] (d : ℝ),
      0 < m → 0 < d → B.IsBipartite → H.Free B →
      (∀ v, d ≤ (B.degree v : ℝ) ∧ (B.degree v : ℝ) ≤ (factor δ : ℝ) * d) →
      d ≤ C * (m : ℝ) ^ δ) (n : ℕ) :
    (extremalNumber n H : ℝ) ≤ 4 * C * (n : ℝ) ^ (1 + δ) := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G _ hfree
  by_contra! hdense
  obtain ⟨m, B, d, hm, _, hBG, hB, hd, hdeg⟩ := exists_bipartite_almost_regular δ hδ C hC G hdense
  exact hd.not_ge <| hreg B d hm (lt_of_le_of_lt (by positivity) hd) hB
    (fun hc ↦ hfree (hc.trans hBG)) hdeg

/-- The same reduction with `d` equal to the actual minimum degree and a purely natural-number
almost-regularity hypothesis. -/
theorem extremalNumber_le_of_minDegree {W : Type*} (H : SimpleGraph W)
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C)
    (hreg : ∀ {m : ℕ} (B : SimpleGraph (Fin m)) [DecidableRel B.Adj],
      0 < m → B.IsBipartite → H.Free B → B.maxDegree ≤ factor δ * B.minDegree →
      (B.minDegree : ℝ) ≤ C * (m : ℝ) ^ δ) (n : ℕ) :
    (extremalNumber n H : ℝ) ≤ 4 * C * (n : ℝ) ^ (1 + δ) := by
  apply extremalNumber_le_of_degree_window H δ hδ C hC _ n
  intro m B _ d hm _ hb hf hd
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨x, hx⟩ := B.exists_minimal_degree_vertex
  have hmin : d ≤ (B.minDegree : ℝ) := hx.symm ▸ (hd x).1
  refine hmin.trans (hreg B hm hb hf ?_)
  obtain ⟨y, hy⟩ := B.exists_maximal_degree_vertex
  rw [hy]
  exact_mod_cast ((hd y).2.trans <| mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _))

/-- Asymptotic version: the regular-graph estimate is needed only from some order `N` onwards. -/
theorem isBigO_extremalNumber_of_minDegree {W : Type*} (H : SimpleGraph W)
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (C : ℝ)
    (hreg : ∀ {m : ℕ} (B : SimpleGraph (Fin m)) [DecidableRel B.Adj],
      N ≤ m → B.IsBipartite → H.Free B → B.maxDegree ≤ factor δ * B.minDegree →
      (B.minDegree : ℝ) ≤ C * (m : ℝ) ^ δ) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + δ)) := by
  let D := max C (N : ℝ)
  have hD : 0 ≤ D := (Nat.cast_nonneg N).trans (le_max_right ..)
  apply Asymptotics.IsBigO.of_bound (4 * D)
  apply Filter.Eventually.of_forall
  intro n
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (extremalNumber n H) (α := ℝ)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  apply extremalNumber_le_of_minDegree H δ hδ D hD _ n
  intro m B _ hm hb hf hd
  by_cases hmN : N ≤ m
  · exact (hreg B hmN hb hf hd).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hmin : B.minDegree < m := by simpa using B.minDegree_lt_card
    calc
      (B.minDegree : ℝ) ≤ N := by exact_mod_cast (by omega : B.minDegree ≤ N)
      _ ≤ D := le_max_right ..
      _ ≤ _ := le_mul_of_one_le_right hD (Real.one_le_rpow (by exact_mod_cast hm) hδ.le)

end SimpleGraph.Regularization
