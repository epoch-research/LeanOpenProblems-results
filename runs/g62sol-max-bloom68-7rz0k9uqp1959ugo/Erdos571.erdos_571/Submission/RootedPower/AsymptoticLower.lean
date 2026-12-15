import Submission.RootedPower.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fintype

/-!
# From dyadic algebraic hosts to all vertex counts

Use the largest available size `2 * (2^t)^b` not exceeding `n`, and pad the
host with isolated vertices. Forbiddenness is preserved once the old host
has at least as many vertices as the forbidden graph, even when the forbidden
graph itself has isolated vertices. No matching upper bound is asserted.
-/

namespace Erdos571Rooted

noncomputable section

open Function MvPolynomial SimpleGraph

abbrev hostDegree {α : Type*} [DecidableEq α] (R : Finset α) (b : ℕ) :=
  max 1 (incidenceLength R b * b)

abbrev dyadicHostSize (b t : ℕ) := 2 * (2 ^ t) ^ b

section Padding

variable {V W X : Type*} {G : SimpleGraph V} {F : SimpleGraph W}

private theorem nonempty_embedding_of_card_le {A B : Type*} [Finite A] [Finite B]
    (h : Nat.card A ≤ Nat.card B) : Nonempty (A ↪ B) := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  exact Function.Embedding.nonempty_of_card_le (by simpa only [Nat.card_eq_fintype_card] using h)

/-- Padding a host by isolates preserves `F`-freeness once the old host has at
least `|V(F)|` vertices. The support of any proposed copy is already in the
old host, and its images can be extended to an injection of all of `V(F)`. -/
theorem free_map_of_card_le [Finite V] [Finite W] (e : V ↪ X)
    (hsize : Nat.card W ≤ Nat.card V) (hfree : F.Free G) : F.Free (G.map e) := by
  obtain ⟨k⟩ := nonempty_embedding_of_card_le hsize
  rintro ⟨f⟩
  have hr (x : F.support) : f x.val ∈ Set.range e := by
    obtain ⟨y, hxy⟩ := F.mem_support.mp x.property
    obtain ⟨u, _, _, hu, _⟩ := (SimpleGraph.map_adj e G _ _).1 (f.toHom.map_adj hxy)
    exact ⟨u, hu⟩
  let g (x : F.support) : V := (Equiv.ofInjective e e.injective).symm ⟨f x.val, hr x⟩
  have he (x : F.support) : e (g x) = f x.val := Equiv.apply_ofInjective_symm e.injective _
  have hg : Injective g := by
    intro x y h
    apply Subtype.ext
    apply f.injective
    exact (he x).symm.trans ((congrArg e h).trans (he y))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : F.support ↦ k x.val) g
    (k.injective.comp Subtype.val_injective) hg
  refine hfree ⟨⟨⟨fun x ↦ σ (k x), ?_⟩, σ.injective.comp k.injective⟩⟩
  intro x y hxy
  have h : G.Adj (g ⟨x, hxy.mem_support_left⟩) (g ⟨y, hxy.mem_support_right⟩) := by
    apply (map_adj_apply (f := e)).1
    rw [he, he]
    exact f.toHom.map_adj hxy
  simpa only [← hσ] using h

/-- Pushing the host into a larger vertex type does not change its edge count. -/
theorem card_edgeSet_map_embedding (e : V ↪ X) (G : SimpleGraph V) :
    Nat.card (G.map e).edgeSet = Nat.card G.edgeSet := by
  rw [edgeSet_map]
  exact (Nat.card_congr (Equiv.Set.image e.sym2Map G.edgeSet e.sym2Map.injective)).symm

/-- The same two colours can be used after padding; the new isolates are
assigned colour zero. -/
theorem bipartite_map_embedding (e : V ↪ X) (hG : G.IsBipartite) : (G.map e).IsBipartite := by
  obtain ⟨χ, hχ⟩ := hG
  let χ' := Function.extend e χ (fun _ ↦ (0 : Fin 2))
  refine ⟨Coloring.mk χ' ?_⟩
  intro x y hxy
  obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj e G x y).1 hxy
  simpa only [χ', e.injective.extend_apply] using (show χ u ≠ χ v from hχ huv)

/-- Pad any sufficiently large `F`-free host to exactly `n` vertices, retaining
all edges and, if present, bipartiteness. -/
theorem exists_isolate_padded_graph [Finite V] [Finite W] {n : ℕ}
    (hfree : F.Free G) (hsize : Nat.card W ≤ Nat.card V) (hn : Nat.card V ≤ n) :
    ∃ G' : SimpleGraph (Fin n), F.Free G' ∧ Nat.card G'.edgeSet = Nat.card G.edgeSet ∧
      (G.IsBipartite → G'.IsBipartite) := by
  obtain ⟨e⟩ : Nonempty (V ↪ Fin n) := nonempty_embedding_of_card_le (by simpa only [Nat.card_fin])
  exact ⟨G.map e, free_map_of_card_le e hsize hfree, card_edgeSet_map_embedding e G,
    bipartite_map_embedding e⟩

/-- Mathlib's extremal bound in terms of `Nat.card`, without choosing a
particular `Fintype` instance on the host in the statement. -/
theorem card_edgeSet_le_extremalNumber [Finite V] (hfree : F.Free G) :
    Nat.card G.edgeSet ≤ extremalNumber (Nat.card V) F := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card (α := V), Nat.card_eq_fintype_card (α := G.edgeSet), card_edgeSet]
  exact card_edgeFinset_le_extremalNumber hfree

/-- `extremalNumber` is nondecreasing under isolate padding starting at the
vertex count of the forbidden graph. The starting-size condition matters for
forbidden graphs with isolates. -/
theorem extremalNumber_mono_of_card_le [Finite W] (F : SimpleGraph W) {m n : ℕ}
    (hsize : Nat.card W ≤ m) (hmn : m ≤ n) : extremalNumber m F ≤ extremalNumber n F := by
  classical
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hfree
  obtain ⟨G', hfree', hcard, _⟩ := exists_isolate_padded_graph hfree
    (by simpa only [Nat.card_fin] using hsize) (by simpa only [Nat.card_fin] using hmn)
  have h := card_edgeSet_le_extremalNumber hfree'
  rwa [hcard, Nat.card_fin, Nat.card_eq_fintype_card, card_edgeSet] at h

/-- Relabel a finite forbidden graph to a graph on `Fin`, retaining
bipartiteness and its entire extremal-number function. -/
theorem exists_fin_relabel [Finite W] (F : SimpleGraph W) :
    ∃ F' : SimpleGraph (Fin (Nat.card W)), Nonempty (F ≃g F') ∧
      (F.IsBipartite ↔ F'.IsBipartite) ∧ ∀ n, extremalNumber n F' = extremalNumber n F := by
  let : Fintype W := Fintype.ofFinite W
  let e : W ≃ Fin (Nat.card W) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  let iso := SimpleGraph.Iso.map e F
  refine ⟨F.map e, ⟨iso⟩, ⟨bipartite_map_embedding e.toEmbedding, ?_⟩, ?_⟩
  · exact fun h ↦ h.of_hom iso.toHom
  · intro n
    exact extremalNumber_congr_right iso.symm

end Padding

section DyadicTransfer

private theorem lt_dyadicHostSize_self {b : ℕ} (hb : 0 < b) (t : ℕ) :
    t < dyadicHostSize b t := by
  have hp : 2 ^ t ≤ (2 ^ t) ^ b := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by positivity : 0 < 2 ^ t) (show 1 ≤ b from hb)
  exact Nat.lt_two_pow_self.trans_le (hp.trans (Nat.le_mul_of_pos_left _ (by decide)))

/-- Use the smaller dyadic host: it fits inside `n` and differs from `n` by a
factor of less than `2^b`. -/
theorem exists_dyadicHostSize_le_lt_mul {b t₀ n : ℕ} (hb : 0 < b)
    (hn : dyadicHostSize b t₀ ≤ n) :
    ∃ t ≥ t₀, dyadicHostSize b t ≤ n ∧ n < 2 ^ b * dyadicHostSize b t := by
  classical
  have hstep (t : ℕ) : dyadicHostSize b (t + 1) = 2 ^ b * dyadicHostSize b t := by
    simp only [dyadicHostSize, pow_succ (2 : ℕ) t, mul_pow]
    ac_rfl
  have hex : ∃ k : ℕ, n < dyadicHostSize b (t₀ + k + 1) :=
    ⟨n, (show n ≤ t₀ + n + 1 by omega).trans_lt (lt_dyadicHostSize_self hb _)⟩
  let k := Nat.find hex
  refine ⟨t₀ + k, Nat.le_add_right .., ?_, ?_⟩
  · by_cases hk : k = 0
    · simpa only [hk, Nat.add_zero] using hn
    · have hp := Nat.find_min hex (show k - 1 < k by omega)
      rw [show t₀ + (k - 1) + 1 = t₀ + k by omega] at hp
      exact Nat.le_of_not_gt hp
  · rw [← hstep]
    exact Nat.find_spec hex

/-- A nonnegative real exponent throughout the range `a ≤ 2b`, `b > 0`. -/
theorem host_density_exponent_nonneg {a b : ℕ} (hb : 0 < b) (hab : a ≤ 2 * b) :
    (0 : ℝ) ≤ 2 - (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact sub_nonneg.mpr ((div_le_iff₀ hb').2 (by exact_mod_cast hab))

/-- The dyadic power conversion giving precisely the exponent `2 - a/b`. -/
theorem dyadicHostSize_rpow {a b : ℕ} (hb : 0 < b) (hab : a ≤ 2 * b) (t : ℕ) :
    (dyadicHostSize b t : ℝ) ^ (2 - (a : ℝ) / b) =
      (2 : ℝ) ^ (2 - (a : ℝ) / b) * ((((2 : ℕ) ^ t) ^ (2 * b - a) : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let ε : ℝ := 2 - (a : ℝ) / b
  have hεb : (b : ℝ) * ε = ((2 * b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hab, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [ε]
    field_simp
  change _ ^ ε = (2 : ℝ) ^ ε * _
  simp only [dyadicHostSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ t) b,
    ← Real.rpow_mul (by positivity), hεb, Real.rpow_natCast]

private def densityScale (a b : ℕ) : ℝ :=
  1 / (2 * ((2 : ℝ) ^ b * 2) ^ (2 - (a : ℝ) / b))

private theorem densityScale_pos (a b : ℕ) : 0 < densityScale a b := by
  unfold densityScale
  positivity

private theorem densityScale_mul_rpow_le_of_edges {a b t n E : ℕ} (hb : 0 < b) (hab : a ≤ 2 * b)
    (hn : n ≤ 2 ^ b * dyadicHostSize b t) (hedges : (2 ^ t) ^ (2 * b - a) ≤ 2 * E) :
    densityScale a b * (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ (E : ℝ) := by
  let ε : ℝ := 2 - (a : ℝ) / b
  let A : ℝ := (2 : ℝ) ^ b
  let S : ℝ := dyadicHostSize b t
  let μ : ℝ := (((2 : ℕ) ^ t) ^ (2 * b - a) : ℕ)
  have hn' : (n : ℝ) ≤ A * S := by dsimp [A, S]; exact_mod_cast hn
  have he' : μ ≤ 2 * (E : ℝ) := by dsimp [μ]; exact_mod_cast hedges
  have hden : 0 < 2 * (A * 2) ^ ε := by dsimp [A]; positivity
  have hpow : (n : ℝ) ^ ε ≤ 2 * (A * 2) ^ ε * (E : ℝ) := by
    calc
      _ ≤ (A * S) ^ ε := Real.rpow_le_rpow (by positivity) hn' (host_density_exponent_nonneg hb hab)
      _ = A ^ ε * S ^ ε := Real.mul_rpow (by dsimp [A]; positivity) (by dsimp [S]; positivity)
      _ = A ^ ε * ((2 : ℝ) ^ ε * μ) := by rw [show S ^ ε = _ from dyadicHostSize_rpow hb hab t]
      _ = (A * 2) ^ ε * μ := by rw [Real.mul_rpow (by dsimp [A]; positivity) (by norm_num)]; ring
      _ ≤ (A * 2) ^ ε * (2 * (E : ℝ)) :=
        mul_le_mul_of_nonneg_left he' (Real.rpow_nonneg (by dsimp [A]; positivity) _)
      _ = _ := by ring
  change 1 / (2 * (A * 2) ^ ε) * (n : ℝ) ^ ε ≤ _
  rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden, mul_comm (E : ℝ)]

end DyadicTransfer

section Integration

/-- An abstract nonzero algebraic guard for `F` yields exact-`n` bipartite
`F`-free witnesses for every large `n`, by isolate padding. -/
theorem exists_exact_bipartite_hosts_of_algebraic_guard {W : Type*} [Finite W] (F : SimpleGraph W)
    {a b d : ℕ} (hb : 0 < b) (hab : a ≤ 2 * b) (hd : 1 ≤ d)
    (H : MvPolynomial (CoeffIndex a b d) (ZMod 2)) (hH : H ≠ 0)
    (hguard : ∀ (t : ℕ) (c : CoefficientVector (GaloisField 2 t) a b d),
      aeval c H ≠ 0 → F.Free (algebraicGraph c)) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G : SimpleGraph (Fin n),
      F.Free G ∧ G.IsBipartite ∧
      c * (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ (Nat.card G.edgeSet : ℝ) := by
  obtain ⟨t₀, hseq⟩ := exists_guarded_dense_dyadic_algebraicGraph H hH hab hd
  refine ⟨densityScale a b, densityScale_pos a b, dyadicHostSize b (max t₀ (Nat.card W)), ?_⟩
  intro n hn
  obtain ⟨t, ht, htn, hnt⟩ := exists_dyadicHostSize_le_lt_mul hb hn
  have hsize : Nat.card W ≤ dyadicHostSize b t :=
    ((le_max_right t₀ _).trans ht).trans (lt_dyadicHostSize_self hb t).le
  obtain ⟨C, hC, hcard, hcount⟩ := hseq t ((le_max_left t₀ _).trans ht)
  obtain ⟨G, hfree, heq, hbi⟩ := exists_isolate_padded_graph (n := n) (hguard t C hC)
    (by rwa [hcard]) (by rwa [hcard])
  refine ⟨G, hfree, hbi (algebraicGraph_bipartite C), ?_⟩
  exact densityScale_mul_rpow_le_of_edges hb hab hnt.le (by rwa [heq])

/-- An abstract algebraic guard yields the eventual extremal-number lower
bound. In particular, it needs no padding or coefficient-selection hypothesis. -/
theorem extremal_lower_of_algebraic_guard {W : Type*} [Finite W] (F : SimpleGraph W)
    {a b d : ℕ} (hb : 0 < b) (hab : a ≤ 2 * b) (hd : 1 ≤ d)
    (H : MvPolynomial (CoeffIndex a b d) (ZMod 2)) (hH : H ≠ 0)
    (hguard : ∀ (t : ℕ) (c : CoefficientVector (GaloisField 2 t) a b d),
      aeval c H ≠ 0 → F.Free (algebraicGraph c)) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ extremalNumber n F := by
  obtain ⟨c, hc, n₀, hseq⟩ := exists_exact_bipartite_hosts_of_algebraic_guard F hb hab hd H hH hguard
  refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
  obtain ⟨G, hfree, -, hcount⟩ := hseq n hn
  have h := card_edgeSet_le_extremalNumber hfree
  rw [Nat.card_fin] at h
  exact hcount.trans (by exact_mod_cast h)

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For a balanced bipartite rooted graph with a nonroot and an edge, a fixed
bipartite disjoint power has the eventual Bukh–Conlon extremal lower bound. -/
theorem balanced_bipartite_rooted_power_lower (R : Finset α) (T : SimpleGraph α)
    (hT : T.IsBipartite) (hbal : GraphBalanced R T)
    (ha : 0 < nonrootCount R) (hb : 0 < Nat.card T.edgeSet) :
    ∃ s : ℕ, 0 < s ∧ (rootedPower R T s).IsBipartite ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ n ≥ n₀, c * (n : ℝ) ^ (2 - (nonrootCount R : ℝ) / (Nat.card T.edgeSet : ℝ)) ≤
        extremalNumber n (rootedPower R T s) := by
  have hA : Nonempty (Nonroot R) := Fintype.card_pos_iff.mp ha
  obtain ⟨H, hH, s, hs, hguard⟩ := exists_power_free_guard (ZMod 2) R T hbal hA
    (d := hostDegree R (Nat.card T.edgeSet)) (le_max_right ..)
  exact ⟨s, hs, rootedPower_bipartite R T s hT,
    extremal_lower_of_algebraic_guard (rootedPower R T s) hb (hbal.nonrootCount_le_twice_edges hb)
      (le_max_left ..) H hH (fun t c hc ↦ hguard (GaloisField 2 t) c hc)⟩

end Integration

end

end Erdos571Rooted
