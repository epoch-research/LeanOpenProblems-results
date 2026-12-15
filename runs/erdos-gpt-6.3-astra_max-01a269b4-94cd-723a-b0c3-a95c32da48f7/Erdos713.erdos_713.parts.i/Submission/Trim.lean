import Submission.PlaneDef

/-! Trimming a nearly extremal host with few repeated joins. -/

namespace EP713
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V]

namespace Trim

/-- Count ordered wedges with distinct endpoints by their centers. Those not
counted by `crowd` inject into the ordered pairs of endpoints. -/
private lemma degree_squares (G : SimpleGraph V) :
    ∑ x, G.degree x ^ 2 ≤ #(crowd G) + Fintype.card V ^ 2 + ∑ x, G.degree x := by
  let W : Finset (Σ _ : V, V × V) := univ.sigma fun x => (G.neighborFinset x).offDiag
  let rep (z : Σ _ : V, V × V) := Repeated G z.2.1 z.2.2 z.1
  have hr : #(W.filter rep) ≤ #(crowd G) := by
    refine card_le_card_of_injOn (fun z => (z.2.1, z.2.2, z.1)) ?_ ?_
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
    · rintro ⟨x, a, b⟩ _ ⟨y, c, e⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
  have hu : #{z ∈ W | ¬rep z} ≤ #(univ : Finset (V × V)) := by
    refine card_le_card_of_injOn (fun z => z.2) (fun z _ => mem_univ _) ?_
    rintro ⟨x, a, b⟩ hx ⟨y, c, e⟩ hy h
    change (a, b) = (c, e) at h
    cases h
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    obtain ⟨hax, hbx, hab⟩ := mem_offDiag.mp (mem_sigma.mp hx).2
    obtain ⟨hay, hby, -⟩ := mem_offDiag.mp (mem_sigma.mp (mem_filter.mp hy).1).2
    rw [mem_neighborFinset] at hax hbx hay hby
    have heq : y = x := by
      by_contra hne
      exact hn ⟨hab, hax.symm, hbx.symm,
        y, hne, hay.symm, hby.symm⟩
    subst y
    rfl
  rw [card_univ, Fintype.card_prod, ← pow_two] at hu
  calc
    _ ≤ #W + ∑ x, G.degree x := by
      unfold W
      rw [card_sigma, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      rw [offDiag_card, card_neighborFinset_eq_degree, pow_two]
      omega
    _ ≤ _ := by
      rw [← card_filter_add_card_filter_not (s := W) rep]
      exact Nat.add_le_add_right (Nat.add_le_add hr hu) _

/-- The diagonal term in `degree_squares` changes the coefficient of the
first moment to `-(2*q-1)`, so we still only need a lower bound on it. -/
private lemma variance {q : ℕ} (G : SimpleGraph V) (hc : Fintype.card V = q^2)
    {d : ℝ} (hq : 1 ≤ d^2 * (q:ℝ))
    (he : (1-d^2) * (q:ℝ)^3 ≤ 2 * G.edgeFinset.card)
    (hw : ((crowd G).card : ℝ) ≤ d^2 * (q:ℝ)^4) :
    ∑ x, ((G.degree x : ℝ) - q)^2 ≤ 4 * d^2 * (q:ℝ)^4 := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    norm_num at hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0
  have hsum : (1-d^2) * (q:ℝ)^3 ≤ ∑ x, (G.degree x : ℝ) := by
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
    exact he
  have hsq := degree_squares G
  rw [hc] at hsq
  have hsq' : ∑ x, (G.degree x : ℝ)^2 ≤
      ((crowd G).card : ℝ) + ((q:ℝ)^2)^2 + ∑ x, (G.degree x : ℝ) := by
    exact_mod_cast hsq
  calc
    _ = (∑ x, (G.degree x : ℝ)^2) - 2 * (q:ℝ) * (∑ x, (G.degree x : ℝ)) + (q:ℝ)^4 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        sum_const, card_univ, nsmul_eq_mul, hc, Nat.cast_pow]
      ring
    _ ≤ _ := by
      have hcub : 0 ≤ (q:ℝ)^3 := by positivity
      linarith only [hsq', hw, mul_le_mul_of_nonneg_right hq hcub,
        mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * (q:ℝ) - 1 by linarith only [hq1]),
        mul_nonneg (sq_nonneg d) hcub]

/-- Cauchy–Schwarz bounds the number of directed neighbor choices we discard. -/
private lemma excess {q : ℕ} (G : SimpleGraph V) (hc : Fintype.card V = q^2)
    {d : ℝ} (hd : 0 < d) (hv : ∑ x, ((G.degree x : ℝ) - q)^2 ≤ 4 * d^2 * (q:ℝ)^4) :
    ((∑ x, (G.degree x - q) : ℕ) : ℝ) ≤ 2 * d * (q:ℝ)^3 := by
  calc
    _ ≤ ∑ x, |(G.degree x : ℝ) - q| := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro x _
      rcases le_total q (G.degree x) with h | h
      · rw [Nat.cast_sub h]
        exact le_abs_self _
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        exact abs_nonneg _
    _ ≤ _ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc
        _ ≤ ↑(#(univ : Finset V)) * ∑ x, |(G.degree x : ℝ) - q|^2 :=
          sq_sum_le_card_mul_sum_sq
        _ ≤ (q:ℝ)^2 * (4 * d^2 * (q:ℝ)^4) := by
          simp only [card_univ, hc, Nat.cast_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
        _ = _ := by ring

/-- Choose at most `q` neighbors of each vertex and keep only mutual choices.
Each missing edge is covered by a discarded choice at one of its ends. -/
private lemma cap (G : SimpleGraph V) (q : ℕ) :
    ∃ R : SimpleGraph V, R ≤ G ∧ (∀ x, R.degree x ≤ q) ∧
      #G.edgeFinset ≤ #R.edgeFinset + ∑ x, (G.degree x - q) := by
  have hs (x : V) : ∃ T ⊆ G.neighborFinset x, #T = min q (G.degree x) :=
    exists_subset_card_eq (min_le_right _ _)
  choose S hS hcard using hs
  let R : SimpleGraph V := {
    Adj := fun x y => y ∈ S x ∧ x ∈ S y
    symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
    loopless := ⟨fun x h => G.notMem_neighborFinset_self x (hS x h.1)⟩ }
  -- Use the same decidability instance as in the existential conclusion.
  let : DecidableRel R.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x y h
    exact (G.mem_neighborFinset x y).mp (hS x h.1)
  · intro x
    have hsub : R.neighborFinset x ⊆ S x := by
      intro y hy
      exact ((R.mem_neighborFinset x y).mp hy).1
    exact (card_le_card hsub).trans ((hcard x).le.trans (min_le_left _ _))
  let D (x : V) := (G.neighborFinset x \ S x).image (fun y => s(x, y))
  have hmiss (x y : V) (h : G.Adj x y) (hm : y ∉ S x) : s(x, y) ∈ univ.biUnion D := by
    refine mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr ⟨y, ?_, rfl⟩⟩
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr h, hm⟩
  have hcov : G.edgeFinset ⊆ R.edgeFinset ∪ univ.biUnion D := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [mem_union, mem_edgeFinset, mem_edgeSet]
      by_cases hxy : y ∈ S x
      · by_cases hyx : x ∈ S y
        · exact Or.inl ⟨hxy, hyx⟩
        · right
          rw [Sym2.eq_swap]
          exact hmiss y x he.symm hyx
      · exact Or.inr (hmiss x y he hxy)
  calc
    _ ≤ #R.edgeFinset + #(univ.biUnion D) := (card_le_card hcov).trans (card_union_le _ _)
    _ ≤ #R.edgeFinset + ∑ x, #(D x) := Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro x _
      refine card_image_le.trans ?_
      rw [card_sdiff_of_subset (hS x), hcard x, card_neighborFinset_eq_degree]
      omega

private lemma crowd_subset {R G : SimpleGraph V} (hRG : R ≤ G) : crowd R ⊆ crowd G := by
  have hm := le_iff_adj.mp hRG
  intro z hz
  obtain ⟨hab, hax, hbx, y, hy, hay, hby⟩ := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _, hab, hm _ _ hax, hm _ _ hbx, y, hy, hm _ _ hay, hm _ _ hby⟩

end Trim

theorem trim_host {q : ℕ} (G : SimpleGraph V)
    (hc : Fintype.card V = q^2) (d : ℝ) (hd : 0 < d) (hle : d ≤ 1)
    (hq : 1 ≤ d^2 * (q:ℝ))
    (he : (1-d^2) * (q:ℝ)^3 ≤ 2 * G.edgeFinset.card)
    (hw : ((crowd G).card : ℝ) ≤ d^2 * (q:ℝ)^4) :
    ∃ R : SimpleGraph V, R ≤ G ∧ (∀ v, R.degree v ≤ q) ∧
      (1-100*d) * (q:ℝ)^3 ≤ 2 * R.edgeFinset.card ∧ ((crowd R).card : ℝ) ≤ d^2 * (q:ℝ)^4 := by
  obtain ⟨R, hRG, hdeg, hloss⟩ := Trim.cap G q
  refine ⟨R, hRG, hdeg, ?_, ?_⟩
  · have hex := Trim.excess G hc hd (Trim.variance G hc hq he hw)
    have hcount : (G.edgeFinset.card : ℝ) ≤ (R.edgeFinset.card : ℝ) +
        ((∑ x, (G.degree x - q) : ℕ) : ℝ) := by exact_mod_cast hloss
    have hd2 : d^2 ≤ d := by nlinarith only [hd, hle]
    have hb : d^2 ≤ 96*d := by linarith only [hd2, hd]
    linarith only [he, hcount, hex, mul_le_mul_of_nonneg_right hb (show 0 ≤ (q:ℝ)^3 by positivity)]
  · exact (Nat.cast_le.mpr (card_le_card (Trim.crowd_subset hRG))).trans hw

end EP713
