import Submission.FieldLower

/-! Passing from the forcing and finite-field bounds for a cell to a bipartite
forbidden graph with a two-sided extremal estimate. -/

namespace E571
open SimpleGraph Filter Asymptotics

/-- Realizing a pattern is precisely containing its underlying simple graph. -/
theorem Pattern.into_iff_graph_isContained (P : Pattern) {V : Type} (G : SimpleGraph V) :
    P.Into G ↔ P.graph ⊑ G := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro x y hxy
    rcases hxy.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact hf e
    · exact (hf e).symm
  · rintro ⟨f⟩
    refine ⟨f.toEmbedding, fun e ↦ f.toHom.map_rel' ?_⟩
    refine ⟨?_, Or.inl ⟨e, rfl, rfl⟩⟩
    intro heq
    simpa [P.cl, P.cr] using congrArg P.col heq

/-- The two endpoint colors of a pattern give a proper coloring of its graph. -/
theorem Pattern.graph_isBipartite (P : Pattern) : P.graph.IsBipartite := by
  refine ⟨Coloring.mk (fun x ↦ if P.col x then (1 : Fin 2) else 0) ?_⟩
  intro x y hxy
  rcases hxy.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;> simp [P.cl, P.cr]

/-- If `n ≤ N ≤ K*n`, the extremal number at `N` exceeds that at `n` by at
most a fixed factor. This uses sampling rather than padding the host graph. -/
private theorem extremalNumber_le_of_bounded_ratio {W : Type} (H : SimpleGraph W)
    {n N K : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hK : N ≤ K * n) :
    (extremalNumber N H : ℝ) ≤ (2 * (K : ℝ)^2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hK' : (N : ℝ) ≤ (K : ℝ) * n := by exact_mod_cast hK
  have hc : (N.choose 2 : ℝ) ≤ (2 * (K : ℝ)^2) * n.choose 2 := calc
    (N.choose 2 : ℝ) ≤ (N : ℝ)^2 / 2 := by
      rw [Nat.cast_choose_two]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ((K : ℝ) * n)^2 / 2 := by gcongr
    _ = (K : ℝ)^2 * ((n : ℝ)^2 / 2) := by ring
    _ ≤ (K : ℝ)^2 * (2 * (n.choose 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [Nat.cast_choose_two]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')]
    _ = _ := by ring
  have cn : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have cN : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hnN)
  apply le_of_mul_le_mul_right _ cn
  calc
    (extremalNumber N H : ℝ) * n.choose 2 ≤ (extremalNumber n H : ℝ) * N.choose 2 :=
      (div_le_div_iff₀ cN cn).mp (antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnN) hnN)
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (K : ℝ)^2) * n.choose 2) := by gcongr
    _ = _ := by ring

/-- A field order at least `n`, with overshoot at most a factor of `p^b`. -/
private theorem exists_fieldOrder_near {p b n : ℕ} (hp : 2 ≤ p) (hb : 0 < b) (hn : 2 ≤ n) :
    ∃ l : ℕ, 0 < l ∧ n ≤ 2 * (p^l)^b ∧ 2 * (p^l)^b ≤ p^b * n := by
  let K := p^b
  let j := Nat.log K (n / 2)
  have hK : 1 < K := Nat.one_lt_pow hb.ne' hp
  have hlo : K^j ≤ n / 2 := Nat.pow_log_le_self K (by omega)
  have hhi : n / 2 < K^(j+1) := Nat.lt_pow_succ_log_self hK _
  have hpow : (p^(j+1))^b = K^(j+1) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  refine ⟨j+1, Nat.succ_pos _, ?_, ?_⟩
  · rw [hpow]; omega
  · rw [hpow, pow_succ]
    calc
      2 * (K^j * K) = K * (2 * K^j) := by ring
      _ ≤ K * n := Nat.mul_le_mul_left _ (by omega)

/-- Conversion of the natural edge exponent to the real extremal exponent. -/
private theorem fieldOrder_rpow (a b x : ℕ) (hb : 0 < b) (hab : a ≤ b) :
    ((2 * x^b : ℕ) : ℝ) ^ (2 - (a : ℝ)/b) =
      (2 : ℝ) ^ (2 - (a : ℝ)/b) * (x^(2*b-a) : ℕ) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : (b : ℝ) * (2 - (a : ℝ)/b) = ((2*b-a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp [hb']
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    ← Real.rpow_natCast_mul (by positivity), he, Real.rpow_natCast]

/-- Interpolation of the lower bound from the large field orders to all large orders. -/
private theorem fieldOrders_bigO {W : Type} (H : SimpleGraph W) {a b p B : ℕ}
    (hb : 0 < b) (hab : a ≤ b) (hp : 2 ≤ p)
    (horders : ∀ l : ℕ, 0 < l → B < p^l → (p^l)^(2*b-a) ≤ extremalNumber (2*(p^l)^b) H) :
    IsBigO atTop (fun n : ℕ ↦ (n : ℝ)^(2-(a : ℝ)/b)) (fun n ↦ (extremalNumber n H : ℝ)) := by
  let d := 2 - (a : ℝ)/b
  let K := p^b
  have hd : 0 ≤ d := by
    have hr : (a : ℝ) / b ≤ 1 := (div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
    dsimp [d]; linarith
  refine isBigO_iff.mpr ⟨(2 : ℝ)^d * (2 * (K : ℝ)^2), ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_gt_atTop (2*B^b)] with n hn hnB
  obtain ⟨l, hl, hnN, hK⟩ := exists_fieldOrder_near hp hb hn
  let N := 2 * (p^l)^b
  have hlB : B < p^l := by
    by_contra! h
    have := Nat.pow_le_pow_left h b
    omega
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ)^d ≤ (N : ℝ)^d := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnN) hd
    _ = (2 : ℝ)^d * ((p^l)^(2*b-a) : ℕ) := fieldOrder_rpow a b (p^l) hb hab
    _ ≤ (2 : ℝ)^d * (extremalNumber N H : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast horders l hl hlB
    _ ≤ (2 : ℝ)^d * ((2 * (K : ℝ)^2) * extremalNumber n H) :=
      mul_le_mul_of_nonneg_left (extremalNumber_le_of_bounded_ratio H hn hnN hK) (by positivity)
    _ = _ := by ring

/-- The forcing threshold bounds every free host and hence the extremal number. -/
private theorem forces_extremal_bigO (P : Pattern) {s : ℝ} (hf : Forces P s) :
    IsBigO atTop (fun n : ℕ ↦ (extremalNumber n P.graph : ℝ)) (fun n ↦ (n : ℝ)^(1+s)) := by
  obtain ⟨C, hC, h⟩ := hf
  refine isBigO_iff.mpr ⟨C, .of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg P.graph (by positivity)]
  intro G _ hfree
  exact le_of_not_gt (fun he ↦ hfree ((P.into_iff_graph_isContained G).mp (h G he)))

/-- A cell whose positive powers have the required forcing exponent realizes
`2 - a/b` as the extremal exponent of a finite bipartite graph. -/
theorem finishCell (a b : ℕ) (F : Cell) (hU : Fintype.card F.U = a)
    (hE : Fintype.card F.E = b) (ha : 0 < a) (hab : a ≤ b)
    (force : ∀ t, 0 < t → Forces (F.pow t) (1-(a:ℝ)/b)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^(2-(a:ℝ)/b)) := by
  obtain ⟨t, p, B, ht, hp, hfield⟩ := fieldLower F a b hU hE ha hab
  let P := F.pow t
  let H := P.graph.overFin rfl
  let e : P.graph ≃g H := P.graph.overFinIso rfl
  refine ⟨Fintype.card P.V, H, Colorable.of_hom e.symm.toHom P.graph_isBipartite, ?_⟩
  have hcongr (n : ℕ) : extremalNumber n H = extremalNumber n P.graph :=
    extremalNumber_congr_right e.symm
  simp only [hcongr]
  constructor
  · have hexp : 1 + (1 - (a : ℝ)/b) = 2 - (a : ℝ)/b := by ring
    simpa only [hexp] using forces_extremal_bigO P (force t ht)
  · apply fieldOrders_bigO P.graph (B := B) (ha.trans_le hab) hab hp
    intro l hl hBl
    obtain ⟨G, inst, hno, hedges⟩ := hfield l hl hBl
    have hfree : P.graph.Free G := fun hc ↦ hno ((P.into_iff_graph_isContained G).mpr hc)
    exact hedges.trans (by simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree)

end E571
