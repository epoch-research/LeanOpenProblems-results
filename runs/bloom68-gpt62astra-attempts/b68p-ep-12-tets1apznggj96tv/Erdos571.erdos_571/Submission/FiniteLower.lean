import Submission.Polynomials

/-!
# Finite graphs from a polynomial certificate

Over a sufficiently large finite field, a nonzero certificate has a nonvanishing
specialization. The color fibers of the score partition all pairs of vectors,
so one of the certified graphs contains at least the average number of edges.
-/

namespace E571

open MvPolynomial (aeval)

noncomputable section

/-- A polynomial of total degree less than the field size cannot vanish on the
whole grid, even when its coefficients start in a smaller field. -/
private theorem exists_aeval_ne_zero {I R : Type} [Finite I] [Field R]
    (K : Type) [Field K] [Fintype K] [Algebra R K]
    (f : MvPolynomial I R) (hf : f ≠ 0) (hdeg : f.totalDegree < Fintype.card K) :
    ∃ c : I → K, aeval c f ≠ 0 := by
  by_contra! h
  let g := algebraMap R K
  have hz : MvPolynomial.map g f = 0 := by
    apply MvPolynomial.eq_zero_of_eval_eq_zero I K
    · intro c
      rw [MvPolynomial.eval_map]
      exact h c
    · apply (MvPolynomial.mem_restrictDegree I _ _).mpr
      intro s hs i
      have hs' := MvPolynomial.support_map_subset g f hs
      have hi := (MvPolynomial.monomial_le_degreeOf i hs').trans (f.degreeOf_le_totalDegree i)
      omega
  exact hf (MvPolynomial.map_injective g g.injective (hz.trans (map_zero _).symm))

private theorem adj_inl_inr {a e d : ℕ} {K : Type} [Field K] {c : Param a e d → K}
    {b : Fin a → K} {x y : Vec e K} :
    (algGraph c b).Adj (.inl x) (.inr y) ↔
      ∀ i, score (fun m => c (i, m)) (Sum.elim x y) = b i := by
  simp [algGraph]

open scoped Classical in
/-- Each pair contributes to exactly one fiber. Within a fiber the pairs give
*distinct unordered edges*, since their endpoints lie on distinguished sides. -/
private theorem exists_dense_offset {a e d : ℕ} {K : Type} [Field K] [Fintype K]
    (hae : a ≤ e) (c : Param a e d → K) :
    ∃ b : Fin a → K, Fintype.card K ^ (2 * e - a) ≤ (algGraph c b).edgeFinset.card := by
  let color (p : Vec e K × Vec e K) (i : Fin a) := score (fun m => c (i, m)) (Sum.elim p.1 p.2)
  have hcount : Fintype.card (Fin a → K) * Fintype.card K ^ (2 * e - a) ≤
      Fintype.card (Vec e K × Vec e K) := by
    simp only [Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    rw [show a + (2 * e - a) = e + e by omega]
  obtain ⟨b, hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card color hcount
  let S := Finset.univ.filter (fun p => color p = b)
  let edges : S ↪ (algGraph c b).edgeSet := {
    toFun := fun p => ⟨s(Sum.inl p.val.1, Sum.inr p.val.2), by
      apply adj_inl_inr.mpr
      exact congrFun (Finset.mem_filter.mp p.property).2⟩
    inj' := by
      intro p q hpq
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hpq) with h | h
      · exact Subtype.ext (Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2))
      · exact (Sum.inl_ne_inr h.1).elim }
  refine ⟨b, hb.trans ?_⟩
  simpa only [Fintype.card_coe, SimpleGraph.card_edgeSet] using Fintype.card_le_of_embedding edges

private theorem score_map {K L I : Type} [Field K] [Field L] [Fintype I] {d : ℕ}
    (φ : K →+* L) (c : Word I d → K) (z : I → K) :
    score (φ ∘ c) (φ ∘ z) = φ (score c z) := by
  have h (o : Option I) : o.elim 1 (φ ∘ z) = φ (o.elim 1 z) := by cases o <;> simp
  simp only [score, Function.comp_apply, h, map_sum, map_prod, map_mul]

/-- A field embedding sends a finite-field graph into the graph of the same
parameters over the extension. -/
private def fieldCopy {a e d : ℕ} {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (c : Param a e d → K) (b : Fin a → K) :
    (algGraph c b).Copy (algGraph (φ ∘ c) (φ ∘ b)) := by
  let F (x : Vec e K) : Vec e L := φ ∘ x
  have lr (x y : Vec e K) (h : (algGraph c b).Adj (.inl x) (.inr y)) :
      (algGraph (φ ∘ c) (φ ∘ b)).Adj (.inl (F x)) (.inr (F y)) := by
    have he : Sum.elim (F x) (F y) = φ ∘ Sum.elim x y := by funext i; cases i <;> rfl
    apply adj_inl_inr.mpr
    intro i
    change score (φ ∘ (fun m => c (i, m))) (Sum.elim (F x) (F y)) = φ (b i)
    rw [he, score_map, (adj_inl_inr.mp h) i]
  refine ⟨⟨Sum.map F F, ?_⟩,
    Sum.map_injective.mpr ⟨φ.injective.comp_left, φ.injective.comp_left⟩⟩
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · simp [algGraph] at h
  · exact lr x y h
  · exact (lr y x h.symm).symm
  · simp [algGraph] at h

open scoped Classical in
/-- Enlarge the image of `G` to an `n`-element set in the infinite free graph
`A`. Inducing on that set preserves freeness even if `H` has isolated vertices. -/
private theorem le_extremal_of_copy_into_infinite {U V W : Type} [Fintype V] [Infinite W]
    {H : SimpleGraph U} {G : SimpleGraph V} {A : SimpleGraph W} (j : G.Copy A)
    (hfree : H.Free A) {n : ℕ} (hV : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ SimpleGraph.extremalNumber n H := by
  let s := Finset.univ.map j.toEmbedding
  obtain ⟨t, hst, ht⟩ := Infinite.exists_superset_card_eq s n (by simpa [s] using hV)
  let T := A.induce (↑t : Set W)
  let k : G.Copy T := {
    toHom := ⟨fun v => ⟨j v, hst (Finset.mem_map_of_mem _ (Finset.mem_univ v))⟩,
      fun h => j.toHom.map_adj h⟩
    injective' := fun _ _ h => j.injective (congrArg Subtype.val h) }
  have hT : H.Free T := fun h => hfree (h.trans ⟨SimpleGraph.Copy.induce A _⟩)
  calc
    G.edgeFinset.card ≤ T.edgeFinset.card := by
      simpa only [SimpleGraph.card_edgeSet] using Fintype.card_le_of_embedding k.mapEdgeSet
    _ ≤ SimpleGraph.extremalNumber n H := by
      simpa only [Finset.coe_sort_coe, Fintype.card_coe, ht] using
        SimpleGraph.card_edgeFinset_le_extremalNumber hT

private abbrev Fbar := AlgebraicClosure (ZMod 2)

/-- The discrete lower bound at field size `2 ^ m`, also valid on any larger
number of vertices. -/
private theorem finite_field_lower {a e d : ℕ} {U : Type} {H : SimpleGraph U}
    (he : 0 < e) (hae : a ≤ e) (f : MvPolynomial (Param a e d) (ZMod 2)) (hf : f ≠ 0)
    (cert : ∀ c : Param a e d → Fbar, aeval c f ≠ 0 → ∀ b : Fin a → Fbar,
      H.Free (algGraph c b)) {m n : ℕ} (hm : m ≠ 0) (hdeg : f.totalDegree < 2 ^ m)
    (hn : 2 * (2 ^ m) ^ e ≤ n) :
    (2 ^ m) ^ (2 * e - a) ≤ SimpleGraph.extremalNumber n H := by
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m hm)
  obtain ⟨c, hc⟩ := exists_aeval_ne_zero K f hf (by rwa [hK])
  obtain ⟨b, hb⟩ := exists_dense_offset hae c
  let φ : K →ₐ[ZMod 2] Fbar := IsAlgClosed.lift
  have hc' : aeval (fun i => φ (c i)) f ≠ 0 := by
    rw [← MvPolynomial.comp_aeval_apply c φ f]
    exact (map_ne_zero φ).mpr hc
  have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  have hV : Fintype.card (Vec e K ⊕ Vec e K) ≤ n := by
    simpa only [Vec, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, hK, two_mul] using hn
  rw [hK] at hb
  exact hb.trans (le_extremal_of_copy_into_infinite (fieldCopy φ.toRingHom c b)
    (cert (φ ∘ c) hc' (φ ∘ b)) hV)

/-- Round down to the last admissible power-of-two field size. The gap between
successive vertex counts is the fixed factor `2 ^ e`. -/
private theorem exists_field_scale {e D n : ℕ} (he : 0 < e)
    (hn : 2 * (2 ^ e) ^ (D + 1) ≤ n) :
    ∃ m : ℕ, m ≠ 0 ∧ D < 2 ^ m ∧ 2 * (2 ^ m) ^ e ≤ n ∧
      n < (2 * 2 ^ e) * (2 ^ m) ^ e := by
  let B := 2 ^ e
  have hB : 1 < B := Nat.one_lt_pow he.ne' Nat.one_lt_two
  let m := Nat.log B (n / 2)
  have hd : B ^ (D + 1) ≤ n / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    (by simpa only [B, Nat.mul_comm _ 2] using hn)
  have hm : D + 1 ≤ m := Nat.le_log_of_pow_le hB hd
  have hn2 : n / 2 ≠ 0 := (lt_of_lt_of_le (pow_pos (by omega : 0 < B) _) hd).ne'
  have hpow : B ^ m = (2 ^ m) ^ e := by
    dsimp only [B]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm e m]
  refine ⟨m, by omega, lt_of_le_of_lt (by omega : D ≤ m) Nat.lt_two_pow_self, ?_, ?_⟩
  · have hl : B ^ m ≤ n / 2 := Nat.pow_log_le_self B hn2
    rw [hpow] at hl
    omega
  · have hu : n / 2 < B ^ (m + 1) := Nat.lt_pow_succ_log_self hB _
    rw [pow_succ, hpow, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)] at hu
    simpa only [B, mul_assoc, mul_left_comm, mul_comm] using hu

/-- Convert the integer power in the edge count to the desired real power. -/
private theorem rpow_bound_of_scale {a e C n q E : ℕ} (he : 0 < e) (hae : a ≤ e)
    (hn : n ≤ C * q ^ e) (hE : q ^ (2 * e - a) ≤ E) :
    (n : ℝ) ^ (2 - (a : ℝ) / e) ≤ (C : ℝ) ^ (2 - (a : ℝ) / e) * (E : ℝ) := by
  let r := 2 - (a : ℝ) / e
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hr : 0 ≤ r := by
    have h := (div_le_one he').mpr (show (a : ℝ) ≤ e by exact_mod_cast hae)
    dsimp only [r]
    linarith
  have hr_eq : (e : ℝ) * r = ((2 * e - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [r]
    rw [mul_sub, mul_div_cancel₀ _ he'.ne', mul_comm]
  calc
    (n : ℝ) ^ r ≤ ((C : ℝ) * (q : ℝ) ^ e) ^ r :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hr
    _ = (C : ℝ) ^ r * (q : ℝ) ^ (2 * e - a) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg q), hr_eq, Real.rpow_natCast]
    _ ≤ (C : ℝ) ^ r * (E : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hE) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- A polynomial certificate forbidding `P.power t` uniformly in the offsets
gives the extremal lower exponent `2 - #F / #E`. -/
theorem Rooted.finiteLower (P : Rooted) (ha : 0 < Fintype.card P.F)
    (hae : Fintype.card P.F ≤ Fintype.card P.E) {t : ℕ} (_ht : 1 ≤ t)
    (f : MvPolynomial P.Params (ZMod 2)) (hf : f ≠ 0)
    (cert : ∀ c : P.Params → AlgebraicClosure (ZMod 2), aeval c f ≠ 0 →
      ∀ b : Fin (Fintype.card P.F) → AlgebraicClosure (ZMod 2),
        (P.power t).graph.Free (algGraph c b)) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card P.F : ℝ) / Fintype.card P.E))
      =O[Filter.atTop] (fun n : ℕ => (SimpleGraph.extremalNumber n (P.power t).graph : ℝ)) := by
  let e := Fintype.card P.E
  have he : 0 < e := ha.trans_le hae
  let r := 2 - (Fintype.card P.F : ℝ) / e
  let C := 2 * 2 ^ e
  apply Asymptotics.IsBigO.of_bound ((C : ℝ) ^ r)
  filter_upwards [Filter.eventually_ge_atTop (2 * (2 ^ e) ^ (f.totalDegree + 1))] with n hn
  obtain ⟨m, hm, hdeg, hl, hu⟩ := exists_field_scale he hn
  have hE := finite_field_lower he hae f hf cert hm hdeg hl
  change ‖(n : ℝ) ^ r‖ ≤ (C : ℝ) ^ r * ‖(SimpleGraph.extremalNumber n (P.power t).graph : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact rpow_bound_of_scale he hae hu.le hE

end
end E571
