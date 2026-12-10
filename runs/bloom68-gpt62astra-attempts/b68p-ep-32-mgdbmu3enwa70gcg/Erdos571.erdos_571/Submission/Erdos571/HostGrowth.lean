import Submission.Erdos571.Interface

/-!
# Edge counts and growth from algebraic hosts

An input specifies all coordinates of the left endpoint and the free coordinates
of the right endpoint. The polynomials then determine the remaining coordinates.
-/

namespace E571Work
open SimpleGraph

section Edges

variable {K : Type} [Field K] {a c n : ℕ}

private def leftVector (z : Input a c → K) : Coord a c → K := fun i ↦ z (.inl i)

private noncomputable def rightVector (v : Coeff a c n → K) (z : Input a c → K) :
    Coord a c → K := Sum.elim (polynomialValue v z) (fun j ↦ z (.inr j))

private lemma inputOf_vectors (v : Coeff a c n → K) (z : Input a c → K) :
    inputOf (leftVector z) (rightVector v z) = z := by
  funext i
  cases i <;> rfl

private noncomputable def edgeOfInput (v : Coeff a c n → K) (z : Input a c → K) :
    (algHost v).edgeSet :=
  ⟨s((false, leftVector z), (true, rightVector v z)), by
    apply (mem_edgeSet _).mpr
    refine ⟨by simp, Or.inl ⟨rfl, rfl, ?_⟩⟩
    change ∀ l, rightVector v z (.inl l) = polynomialValue v (inputOf _ _) l
    rw [inputOf_vectors]
    exact fun _ ↦ rfl⟩

/-- Inputs parametrize unordered edges bijectively: the Boolean tags distinguish
which endpoint supplied the left vector. This does not require the field to be finite. -/
noncomputable def algHostEdgeEquiv (v : Coeff a c n → K) :
    (Input a c → K) ≃ (algHost v).edgeSet := by
  apply Equiv.ofBijective (edgeOfInput v)
  constructor
  · intro z t h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hL, hR⟩ | ⟨hswap, _⟩
    · funext i
      cases i with
      | inl j => exact congrArg (fun p : HostVertex K a c ↦ p.2 j) hL
      | inr j => exact congrArg (fun p : HostVertex K a c ↦ p.2 (.inr j)) hR
    · cases hswap
  · have cover (x y : HostVertex K a c) (hx : x.1 = false) (hy : y.1 = true)
        (h : ∀ l, y.2 (.inl l) = polynomialValue v (inputOf x.2 y.2) l) :
        (edgeOfInput v (inputOf x.2 y.2)).val = s(x, y) := by
      have hR : rightVector v (inputOf x.2 y.2) = y.2 := by
        funext i
        cases i with
        | inl l => exact (h l).symm
        | inr j => rfl
      exact congrArg₂ Sym2.mk (Prod.ext hx.symm rfl) (Prod.ext hy.symm hR)
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases ((mem_edgeSet _).mp he).2 with ⟨hx, hy, h⟩ | ⟨hy, hx, h⟩
      · exact ⟨_, Subtype.ext (cover x y hx hy h)⟩
      · exact ⟨_, Subtype.ext ((cover y x hy hx h).trans Sym2.eq_swap)⟩

/-- There are `q^(a+2*c)` edges over a field of size `q`, for every choice of coefficients. -/
theorem algHost_edge_count [Fintype K] (v : Coeff a c n → K) [DecidableRel (algHost v).Adj] :
    (algHost v).edgeFinset.card = Fintype.card K ^ (a + 2 * c) := by
  rw [edgeFinset_card, ← Fintype.card_congr (algHostEdgeEquiv v), Fintype.card_fun]
  simp [Input, Coord, two_mul, Nat.add_assoc]

end Edges

/-- The two color classes each have `q^(a+c)` vertices. -/
theorem hostVertex_card (K : Type) [Fintype K] (a c : ℕ) :
    Fintype.card (HostVertex K a c) = 2 * Fintype.card K ^ (a + c) := by
  simp [HostVertex, Coord]

/-- Mapping a graph along a vertex embedding only adds isolated vertices. A copy
of a graph with no isolated vertices would therefore lift to the original graph. -/
theorem free_map_of_no_isolates {U V W : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (hH : ∀ u, ∃ w, H.Adj u w) (hf : H.Free G) (e : V ↪ W) : H.Free (G.map e) := by
  rintro ⟨f⟩
  apply hf
  have hpre (u : U) : ∃ x : V, e x = f u := by
    obtain ⟨w, huw⟩ := hH u
    obtain ⟨x, _, _, hx, _⟩ := (map_adj e G (f u) (f w)).mp (f.toHom.map_adj huw)
    exact ⟨x, hx⟩
  choose g hg using hpre
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro u w huw
    apply (map_adj_apply (f := e)).mp
    simpa only [hg, Copy.toHom_apply] using f.toHom.map_adj huw
  · intro u w h
    exact f.injective ((hg u).symm.trans ((congrArg e h).trans (hg w)))

/-- Pad an `H`-free graph on at most `N` vertices to a witness for the extremal number. -/
theorem pad_lower {U V : Type*} {H : SimpleGraph U} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hH : ∀ u, ∃ w, H.Adj u w) (hf : H.Free G) {N : ℕ}
    (hN : Fintype.card V ≤ N) : G.edgeFinset.card ≤ extremalNumber N H := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using hN)
  calc
    _ = (G.map e).edgeFinset.card := (card_edgeFinset_map e G).symm
    _ ≤ _ := by simpa using card_edgeFinset_le_extremalNumber (free_map_of_no_isolates hH hf e)

/-- At every sufficiently large vertex budget `N`, some binary field size `2^m`
exceeds `D` and fits the budget, whereas the next binary field size does not fit. -/
theorem host_dyadic_scale (b D : ℕ) (hb : 0 < b) {N : ℕ}
    (hN : 2 * (2 ^ b) ^ (D + 1) ≤ N) :
    ∃ m : ℕ, m ≠ 0 ∧ D < 2 ^ m ∧ 2 * (2 ^ m) ^ b ≤ N ∧ N < (2 * 2 ^ b) * (2 ^ m) ^ b := by
  let B : ℕ := 2 ^ b
  have hB : 1 < B := Nat.one_lt_pow hb.ne' (by decide)
  let m := Nat.log B (N / 2)
  change 2 * B ^ (D + 1) ≤ N at hN
  have hD : B ^ (D + 1) ≤ N / 2 := by omega
  have hm : D + 1 ≤ m := Nat.le_log_of_pow_le hB hD
  have hhalf : N / 2 ≠ 0 := by
    have : 0 < B ^ (D + 1) := pow_pos (by omega) _
    omega
  have hlo : B ^ m ≤ N / 2 := Nat.pow_log_le_self B hhalf
  have hhi : N / 2 < B ^ (m + 1) := Nat.lt_pow_succ_log_self hB _
  rw [pow_succ] at hhi
  have heq : (2 ^ m) ^ b = B ^ m := by
    dsimp only [B]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm m b]
  refine ⟨m, by omega, (show D ≤ m by omega).trans_lt Nat.lt_two_pow_self, ?_, ?_⟩
  · rw [heq]; omega
  · change N < (2 * B) * (2 ^ m) ^ b
    rw [heq, mul_assoc, mul_comm B (B ^ m)]
    omega

/-- Converting the vertex comparison to the edge comparison costs only a constant
factor: the exponent `t/b` takes `q^b` exactly to `q^t`. -/
private lemma rpow_lower_of_scale {N q C b t E : ℕ} (hb : 0 < b)
    (hs : N ≤ C * q ^ b) (he : q ^ t ≤ E) :
    (N : ℝ) ^ ((t : ℝ) / b) ≤ (C : ℝ) ^ ((t : ℝ) / b) * (E : ℝ) := by
  let p : ℝ := (t : ℝ) / b
  change (N : ℝ) ^ p ≤ (C : ℝ) ^ p * (E : ℝ)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hbp : (b : ℝ) * p = (t : ℝ) := mul_div_cancel₀ _ (by exact_mod_cast hb.ne')
  have hpow : ((q : ℝ) ^ b) ^ p = (q : ℝ) ^ t := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q), hbp, Real.rpow_natCast]
  calc
    _ ≤ ((C : ℝ) * (q : ℝ) ^ b) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hs) hp
    _ = (C : ℝ) ^ p * (q : ℝ) ^ t := by rw [Real.mul_rpow (by positivity) (by positivity), hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast he) (Real.rpow_nonneg (Nat.cast_nonneg C) p)

/-- Freeness of an algebraic host over every sufficiently large binary field gives
the lower growth bound at *all* sufficiently large vertex counts, by padding. -/
theorem host_growth (a c : ℕ) (ha : 0 < a) {U : Type} [Fintype U] (H : SimpleGraph U)
    (hH : ∀ u : U, ∃ v, H.Adj u v) (n D : ℕ)
    (hav : ∀ m : ℕ, m ≠ 0 → D < 2 ^ m →
      ∃ v : Coeff a c n → GaloisField 2 m, H.Free (algHost v)) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / (a + c : ℝ)))
      (fun n : ℕ ↦ (SimpleGraph.extremalNumber n H : ℝ)) := by
  classical
  let b := a + c
  let t := a + 2 * c
  have hb : 0 < b := by dsimp only [b]; omega
  have hexp : 2 - (a : ℝ) / (a + c : ℝ) = (t : ℝ) / b := by
    dsimp only [t, b]
    push_cast
    field_simp [show (a : ℝ) + c ≠ 0 by positivity]
    ring
  simp_rw [hexp]
  apply Asymptotics.isBigO_iff.mpr
  let C := 2 * 2 ^ b
  refine ⟨(C : ℝ) ^ ((t : ℝ) / b), Filter.eventually_atTop.mpr ⟨2 * (2 ^ b) ^ (D + 1), fun N hN ↦ ?_⟩⟩
  obtain ⟨m, hm, hD, hfit, hscale⟩ := host_dyadic_scale b D hb hN
  obtain ⟨v, hv⟩ := hav m hm hD
  let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  let q : ℕ := 2 ^ m
  have hq : Fintype.card (GaloisField 2 m) = q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm
  have hcard : Fintype.card (HostVertex (GaloisField 2 m) a c) ≤ N := by
    rw [hostVertex_card, hq]
    exact hfit
  have he : q ^ t ≤ extremalNumber N H := by
    simpa only [algHost_edge_count, hq] using pad_lower (algHost v) hH hv hcard
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] using rpow_lower_of_scale (C := C) hb hscale.le he

end E571Work
