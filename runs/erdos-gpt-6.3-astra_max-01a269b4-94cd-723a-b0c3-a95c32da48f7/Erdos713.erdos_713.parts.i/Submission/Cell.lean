import Submission.PlaneDef

/-! Counting pairs of projections with the same center and carriers. -/

namespace EP713
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V]

namespace CellCount
noncomputable section

private def spots (R : SimpleGraph V) : Finset (V × V × V × V × V × V) :=
  univ.filter fun z => Spot R z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

/-- Inputs admitting a projection, for a fixed triple `(L,M,c)`. -/
private def inputs (R : SimpleGraph V) (u : V × V × V) : Finset V :=
  univ.filter fun x => ∃ t y, Spot R u.1 u.2.1 x u.2.2 t y

/-- Forgetting `t` and `y` is injective: `x,c` determine `t`, then `M,t` determine `y`. -/
private lemma spot_count (R : SimpleGraph V) : #(spots R) ≤ ∑ u, #(inputs R u) := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun ⟨L, M, x, c, _, _⟩ => ⟨(L, M, c), x⟩) ?_ ?_
  · rintro ⟨L, M, x, c, t, y⟩ hz
    exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, t, y, (mem_filter.mp hz).2⟩⟩
  · rintro ⟨L, M, x, c, t, y⟩ hz ⟨L', M', x', c', t', y'⟩ hz' he
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at he
    rcases he with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    have h : Spot R L M x c t y := (mem_filter.mp hz).2
    have h' : Spot R L M x c t' y' := (mem_filter.mp hz').2
    have et := h.xc.uniq t' h'.xc.left h'.xc.right
    subst t'
    have ey := h.my.uniq y' h'.my.left h'.my.right
    subst y'
    rfl

private abbrev Block (V : Type) := Σ _ : V × V × V, V × V

private def doubles (R : SimpleGraph V) : Finset (Block V) :=
  univ.sigma fun u => inputs R u ×ˢ inputs R u

/-- There are `q^6` triples. Sum `a² ≥ 2qa − q²` over their input counts. -/
private lemma doubles_lower {q : ℕ} (R : SimpleGraph V) (hc : Fintype.card V = q^2)
    {d : ℝ} (ht : (1-d) * (q:ℝ)^7 ≤ (#(spots R) : ℝ)) :
    (1-2*d) * (q:ℝ)^8 ≤ (#(doubles R) : ℝ) := by
  have hi : (1-d) * (q:ℝ)^7 ≤ ∑ u, (#(inputs R u) : ℝ) := by
    rw [← Nat.cast_sum]
    exact ht.trans (Nat.cast_le.mpr (spot_count R))
  have hp (u : V × V × V) : 2 * (q:ℝ) * #(inputs R u) - (q:ℝ)^2 ≤
      (#(inputs R u) : ℝ) * #(inputs R u) := by
    linarith only [sq_nonneg ((#(inputs R u) : ℝ) - q)]
  have hs := sum_le_sum (s := univ) fun u _ => hp u
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod,
    nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_mul] at hs
  simp only [doubles, card_sigma, card_product, Nat.cast_sum, Nat.cast_mul]
  linarith only [hs, mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * (q:ℝ) by positivity)]

/-- A failed join is either a diagonal wedge or a repeated join. -/
private def failed (R : SimpleGraph V) : Finset (V × V × V) :=
  univ.filter fun w => R.Adj w.1 w.2.2 ∧ R.Adj w.2.1 w.2.2 ∧ ¬ Join R w.1 w.2.1 w.2.2

private lemma failed_bound {q : ℕ} {R : SimpleGraph V} (hc : Fintype.card V = q^2)
    (hr : ∀ v, R.degree v ≤ q) : #(failed R) ≤ #(crowd R) + q^3 := by
  let E : Finset (Σ _ : V, V) := univ.sigma fun a => R.neighborFinset a
  have he : #E ≤ q^3 := by
    simp only [E, card_sigma, card_neighborFinset_eq_degree]
    calc
      _ ≤ #(univ : Finset V) • q := sum_le_card_nsmul _ _ _ (fun a _ => hr a)
      _ = _ := by rw [smul_eq_mul, card_univ, hc, pow_succ q 2]
  have hs : failed R ⊆ crowd R ∪ E.image (fun e => (e.1, e.1, e.2)) := by
    rintro ⟨a, b, c⟩ hw
    obtain ⟨ha, hb, hn⟩ := (mem_filter.mp hw).2
    by_cases hab : a = b
    · subst b
      exact mem_union_right _ (mem_image.mpr ⟨⟨a, c⟩,
        mem_sigma.mpr ⟨mem_univ _, (R.mem_neighborFinset _ _).mpr ha⟩, rfl⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hab, ha, hb, ?_⟩)
      by_contra h
      exact hn ⟨hab, ha, hb, fun y hay hby => not_not.mp fun hy => h ⟨y, hy, hay, hby⟩⟩
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (card_image_le.trans he)))

/-- For coinciding or adjacent carriers, `M` has at most `q+1` choices given `L`. -/
private def badLines (R : SimpleGraph V) : Finset (Block V) :=
  (univ.sigma fun L => insert L (R.neighborFinset L) ×ˢ (univ : Finset V) ×ˢ
    R.neighborFinset L ×ˢ R.neighborFinset L).image
      fun ⟨L, M, c, x, x'⟩ => ⟨(L, M, c), x, x'⟩

private lemma badLines_bound {q : ℕ} {R : SimpleGraph V} (hc : Fintype.card V = q^2)
    (hr : ∀ v, R.degree v ≤ q) (hq : 1 ≤ q) : #(badLines R) ≤ 2*q^7 := by
  refine card_image_le.trans ?_
  rw [card_sigma]
  calc
    _ ≤ #(univ : Finset V) • (2*q * (q^2 * (q*q))) := by
      apply sum_le_card_nsmul
      intro L _
      have hm : #(insert L (R.neighborFinset L)) ≤ 2*q := by
        refine (card_insert_le _ _).trans ?_
        rw [card_neighborFinset_eq_degree, two_mul]
        exact Nat.add_le_add (hr L) hq
      simp only [card_product, card_neighborFinset_eq_degree, card_univ, hc]
      exact Nat.mul_le_mul hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hr L) (hr L)))
    _ = _ := by rw [smul_eq_mul, card_univ, hc]; ring

/-- For a failed join at `(x,x',L)` we allow arbitrary `M,c`. -/
private def badInputs (R : SimpleGraph V) : Finset (Block V) :=
  (failed R ×ˢ (univ : Finset (V × V))).image
    fun ⟨⟨x, x', L⟩, M, c⟩ => ⟨(L, M, c), x, x'⟩

private lemma badInputs_bound {q : ℕ} (R : SimpleGraph V) (hc : Fintype.card V = q^2) :
    #(badInputs R) ≤ #(failed R) * q^4 := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_prod, hc]
  exact le_of_eq (by ring)

/-- Recover the first carrier from its two inputs in the remaining cases. -/
private def carrier (R : SimpleGraph V) (x x' : V) : V :=
  if h : ∃ L, Join R x x' L then h.choose else x

private lemma carrier_eq {R : SimpleGraph V} {x x' L : V} (h : Join R x x' L) :
    carrier R x x' = L := by
  have hex : ∃ L, Join R x x' L := ⟨L, h⟩
  rw [carrier, dif_pos hex]
  exact h.uniq _ hex.choose_spec.left hex.choose_spec.right

/-- For a failed join at `(t,t',c)` choose `x,x'` among neighbors of `t,t'`, and `M` freely. -/
private def badCenters (R : SimpleGraph V) : Finset (Block V) :=
  ((failed R).sigma fun w => R.neighborFinset w.1 ×ˢ R.neighborFinset w.2.1 ×ˢ
    (univ : Finset V)).image
      fun ⟨⟨_, _, c⟩, x, x', M⟩ => ⟨(carrier R x x', M, c), x, x'⟩

private lemma badCenters_bound {q : ℕ} {R : SimpleGraph V} (hc : Fintype.card V = q^2)
    (hr : ∀ v, R.degree v ≤ q) : #(badCenters R) ≤ #(failed R) * q^4 := by
  refine card_image_le.trans ?_
  rw [card_sigma]
  calc
    _ ≤ #(failed R) • (q * (q * q^2)) := by
      apply sum_le_card_nsmul
      intro w _
      simp only [card_product, card_neighborFinset_eq_degree, card_univ, hc]
      exact Nat.mul_le_mul (hr _) (Nat.mul_le_mul_right _ (hr _))
    _ = _ := by rw [smul_eq_mul]; ring

private def carriers (R : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ ¬ R.Adj p.1 p.2

private def useful (R : SimpleGraph V) : Finset (Block V) :=
  ((carriers R).sigma fun p => pairsAt R p.1 p.2).image
    fun ⟨⟨L, M⟩, x, x', c⟩ => ⟨(L, M, c), x, x'⟩

/-- Check the two joins in order so the second failure can be counted using
`carrier_eq`, without spending an extra choice on `L`. -/
private lemma cover {q : ℕ} {R : SimpleGraph V} (hc : Fintype.card V = q^2)
    (hr : ∀ v, R.degree v ≤ q) (hq : 1 ≤ q) :
    #(doubles R) ≤ #(useful R) + 2 * (#(failed R) * q^4) + 2*q^7 := by
  have hs : doubles R ⊆ useful R ∪ badCenters R ∪ badInputs R ∪ badLines R := by
    rintro ⟨⟨L, M, c⟩, x, x'⟩ hz
    simp only [doubles, inputs, mem_sigma, mem_product, mem_filter, mem_univ, true_and] at hz
    obtain ⟨⟨t, y, h⟩, t', y', h'⟩ := hz
    simp only [mem_union]
    by_cases hl : L = M ∨ R.Adj L M
    · right
      refine mem_image.mpr ⟨⟨L, M, c, x, x'⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_product, mem_insert, mem_neighborFinset, mem_univ, true_and]
      exact ⟨hl.imp Eq.symm id, h.lx.left, h'.lx.left⟩
    left
    by_cases hx : Join R x x' L
    case neg =>
      right
      refine mem_image.mpr ⟨((x, x', L), M, c), ?_, rfl⟩
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.lx.left.symm, h'.lx.left.symm, hx⟩,
        mem_univ _⟩
    left
    by_cases ht : Join R t t' c
    case neg =>
      right
      refine mem_image.mpr ⟨⟨(t, t', c), x, x', M⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_product, mem_neighborFinset, mem_univ, and_true]
        exact ⟨mem_filter.mpr ⟨mem_univ _, h.xc.right.symm, h'.xc.right.symm, ht⟩,
          h.lx.right, h'.lx.right⟩
      · change (⟨(carrier R x x', M, c), x, x'⟩ : Block V) = _
        rw [carrier_eq hx]
    left
    refine mem_image.mpr ⟨⟨(L, M), x, x', c⟩, ?_, rfl⟩
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, not_or.mp hl⟩,
      mem_filter.mpr ⟨mem_univ _, t, y, t', y', h, h', ht⟩⟩
  calc
    _ ≤ #(useful R ∪ badCenters R ∪ badInputs R ∪ badLines R) := card_le_card hs
    _ ≤ #(useful R) + #(failed R) * q^4 + #(failed R) * q^4 + 2*q^7 := by
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ (badLines_bound hc hr hq))
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ (badInputs_bound R hc))
      exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (badCenters_bound hc hr))
    _ = _ := by ring

/-- Average the useful pairs over at most `q^4` admissible carrier pairs. -/
private lemma average {q : ℕ} (R : SimpleGraph V) (hc : Fintype.card V = q^2)
    {b : ℝ} (hb : 0 ≤ b) (hu : (q:ℝ)^4 * b < (#(useful R) : ℝ)) :
    ∃ L M : V, L ≠ M ∧ ¬ R.Adj L M ∧ b ≤ ((pairsAt R L M).card : ℝ) := by
  by_contra hn
  have hlines : #(carriers R) ≤ q^4 := by
    simpa only [Fintype.card_prod, hc, show q^4 = q^2 * q^2 by ring] using
      card_le_univ (carriers R)
  apply hu.not_ge
  calc
    _ ≤ (#((carriers R).sigma fun p => pairsAt R p.1 p.2) : ℝ) := Nat.cast_le.mpr card_image_le
    _ ≤ #(carriers R) • b := by
      rw [card_sigma, Nat.cast_sum]
      apply sum_le_card_nsmul
      intro p hp
      obtain ⟨hne, hna⟩ := (mem_filter.mp hp).2
      exact le_of_not_ge fun h => hn ⟨p.1, p.2, hne, hna, h⟩
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlines) hb

end
end CellCount

open CellCount in
theorem good_cell {q : ℕ} (R : SimpleGraph V) (hc : Fintype.card V = q^2)
    (d : ℝ) (hd : 0 < d) (hle : d ≤ 1/1000) (hq : 1 ≤ d * (q:ℝ))
    (hr : ∀ v, R.degree v ≤ q)
    (hw : ((crowd R).card : ℝ) ≤ d * (q:ℝ)^4)
    (ht : (1-d) * (q:ℝ)^7 ≤ ((#{z : V × V × V × V × V × V |
       Spot R z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2} : ℕ) : ℝ)) :
    ∃ L M : V, L ≠ M ∧ ¬ R.Adj L M ∧
      (1-100*d) * (q:ℝ)^4 ≤ ((pairsAt R L M).card : ℝ) := by
  have hq0 : 0 < q := by
    apply Nat.pos_iff_ne_zero.mpr
    rintro rfl
    norm_num at hq
  apply average R hc (mul_nonneg (by linarith only [hle]) (by positivity))
  have hl : (1-2*d) * (q:ℝ)^8 ≤ (#(doubles R) : ℝ) := doubles_lower R hc ht
  have hu : (#(doubles R) : ℝ) ≤ #(useful R) + 2 * (#(failed R) * (q:ℝ)^4) + 2*(q:ℝ)^7 := by
    exact_mod_cast cover hc hr hq0
  have hf : (#(failed R) : ℝ) ≤ #(crowd R) + (q:ℝ)^3 := by exact_mod_cast failed_bound hc hr
  have hf' := hf.trans (add_le_add hw le_rfl)
  have hdq : 0 < d * (q:ℝ)^8 := by positivity
  linarith only [hu, hl, hdq, mul_le_mul_of_nonneg_right hf' (show 0 ≤ (q:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right hq (show 0 ≤ (q:ℝ)^7 by positivity)]

end EP713
