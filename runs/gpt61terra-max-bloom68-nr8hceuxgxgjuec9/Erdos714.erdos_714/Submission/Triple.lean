import Submission.TripleAlgebra

/-!
# Erdős 714: the exact unconditional r=3 case

We use the bipartite double of the norm graph from `TripleAlgebra`, quadratic
finite fields of characteristic two, and isolated-vertex padding.  Neither
admitted theorem in `Submission.Spec` is imported or used.
-/

open Filter SimpleGraph

namespace Erdos714Triple

/-- In a quadratic extension of finite fields, the algebra norm is `z*z^q`. -/
lemma finite_quadratic_norm (K L : Type*) [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] (hdim : Module.finrank K L = 2) (z : L) :
    twistedNorm (FiniteField.frobeniusAlgHom K L) z =
      algebraMap K L (Algebra.norm K z) := by
  have h := FiniteField.algebraMap_norm_eq_prod_pow K L z
  rw [hdim] at h
  simpa [twistedNorm, FiniteField.coe_frobeniusAlgHom, Finset.prod_range_succ,
    Nat.card_eq_fintype_card] using h.symm

/-- For every quadratic finite field extension, the norm construction gives
    an explicit `K₃,₃`-free lower bound. -/
theorem finite_quadratic_lower (K L : Type*) [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] (hdim : Module.finrank K L = 2) :
    (Fintype.card L) * (Fintype.card K - 1) * (Fintype.card L - 1) ≤
      extremalNumber (2 * (Fintype.card L) * (Fintype.card K - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  norm_graph_lower (FiniteField.frobeniusAlgHom K L) (finite_quadratic_norm K L hdim)

/-- A concrete unbounded family: `q=2^k`, `|K|=q`, `|L|=q²`. -/
theorem binary_field_lower (k : ℕ) (hk : k ≠ 0) :
    (2^k)^2 * (2^k - 1) * ((2^k)^2 - 1) ≤
      extremalNumber (2 * (2^k)^2 * (2^k - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let K := GaloisField 2 k
  let L := FiniteField.Extension K 2 2
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  have hK : Fintype.card K = 2^k := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 k hk
  have hL : Fintype.card L = (2^k)^2 := by
    rw [Fintype.card_eq_nat_card]
    change Nat.card (FiniteField.Extension K 2 2) = (2^k)^2
    rw [FiniteField.natCard_extension, ← Fintype.card_eq_nat_card, hK]
  have hdim : Module.finrank K L = 2 := FiniteField.finrank_extension K 2 2
  simpa only [hK, hL] using finite_quadratic_lower K L hdim

/-- Adding isolated vertices preserves freeness for any graph without isolated vertices. -/
theorem free_map_of_no_isolates {U V W : Type*} {F : SimpleGraph W} {G : SimpleGraph U}
    (f : U ↪ V) (hF : ∀ w, ∃ w', F.Adj w w') (hfree : F.Free G) :
    F.Free (G.map f) := by
  classical
  intro hc
  rcases hc with ⟨φ⟩
  have hrange (w : W) : φ w ∈ Set.range f := by
    obtain ⟨w', hww'⟩ := hF w
    have hadj := φ.toHom.map_adj hww'
    obtain ⟨a, _, _, ha, _⟩ := (SimpleGraph.map_adj f G _ _).mp hadj
    exact ⟨a, ha⟩
  let ψ : W → U := fun w ↦ Classical.choose (hrange w)
  have hψ (w : W) : f (ψ w) = φ w := Classical.choose_spec (hrange w)
  apply hfree
  refine ⟨⟨⟨ψ, ?_⟩, ?_⟩⟩
  · intro a b hab
    have hadj := φ.toHom.map_adj hab
    have hadj' : (G.map f).Adj (f (ψ a)) (f (ψ b)) := by simpa [hψ] using hadj
    exact SimpleGraph.map_adj_apply.mp hadj'
  · intro a b heq
    apply φ.injective
    calc φ a = f (ψ a) := (hψ a).symm
      _ = f (ψ b) := congrArg f heq
      _ = φ b := hψ b

/-- The balanced biclique extremal number is monotone in the vertex count for `r > 0`. -/
theorem extremal_mono {n N r : ℕ} (hn : n ≤ N) (hr : 0 < r) :
    extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) ≤
      extremalNumber N (completeBipartiteGraph (Fin r) (Fin r)) := by
  classical
  let i : Fin r := ⟨0, hr⟩
  have hno (v : Fin r ⊕ Fin r) :
      ∃ w, (completeBipartiteGraph (Fin r) (Fin r)).Adj v w := by
    cases v with
    | inl j => exact ⟨.inr i, by simp⟩
    | inr j => exact ⟨.inl i, by simp⟩
  have he : extremalNumber (Fintype.card (Fin n))
      (completeBipartiteGraph (Fin r) (Fin r)) ≤
        extremalNumber N (completeBipartiteGraph (Fin r) (Fin r)) := by
    rw [extremalNumber_le_iff]
    intro G _ hfree
    have hmap := free_map_of_no_isolates (Fin.castLEEmb hn) hno hfree
    have hcard := card_edgeFinset_le_extremalNumber hmap
    have hcardeq : (G.map (Fin.castLEEmb hn)).edgeFinset.card = G.edgeFinset.card := by
      convert! card_edgeFinset_map (Fin.castLEEmb hn) G
    simpa only [hcardeq, Fintype.card_fin] using hcard
  simpa using he

/-- After padding the norm graph to `2q³` vertices, it has at least `q⁵/4` edges. -/
theorem padded_binary_field_lower (k : ℕ) (hk : k ≠ 0) :
    (2^k)^5 ≤ 4 * extremalNumber (2 * (2^k)^3)
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let q := 2^k
  have hq : 2 ≤ q := by
    dsimp [q]
    have hp := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ k by omega)
    simpa using hp
  have hq2 : 2 ≤ q^2 := by nlinarith
  have h₁ : q ≤ 2 * (q-1) := by omega
  have h₂ : q^2 ≤ 2 * (q^2-1) := by omega
  have hedge : q^5 ≤ 4 * (q^2 * (q-1) * (q^2-1)) := by
    calc
      q^5 = q^2 * (q * q^2) := by ring
      _ ≤ q^2 * ((2*(q-1))*(2*(q^2-1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
      _ = 4 * (q^2 * (q-1) * (q^2-1)) := by ring
  have hsize : 2 * q^2 * (q-1) ≤ 2 * q^3 := by
    calc
      _ ≤ 2 * q^2 * q := Nat.mul_le_mul_left _ (Nat.sub_le q 1)
      _ = 2 * q^3 := by ring
  have hfield : q^2 * (q-1) * (q^2-1) ≤
      extremalNumber (2 * q^2 * (q-1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) := binary_field_lower k hk
  have hpad := hfield.trans (extremal_mono hsize (r := 3) (by norm_num))
  exact hedge.trans (Nat.mul_le_mul_left 4 hpad)

/-- Powers of a fixed integer give a multiplicative bracket above any prescribed starting exponent. -/
theorem geometric_bracket_from (p r K n : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hn : 2*(p^r)^K ≤ n) :
    ∃ k : ℕ, K ≤ k ∧ 2*(p^k)^r ≤ n ∧ n ≤ 2*(p^r)*(p^k)^r := by
  let b := p^r
  let k := Nat.log b (n/2)
  have hb : 1 < b := by
    dsimp [b]
    exact Nat.one_lt_pow (by omega) (by omega)
  have hsmall : b^K ≤ n/2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    simpa [b, Nat.mul_comm] using hn
  have hk : K ≤ k := Nat.le_log_of_pow_le hb hsmall
  have hdiv : 0 < n/2 := by
    have hpowpos : 0 < b^K := Nat.pow_pos (by omega)
    omega
  have hlo : b^k ≤ n/2 := Nat.pow_log_le_self b (by omega)
  have hhi : n/2 < b^(k+1) := by
    simpa [k, Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self hb (n/2)
  have hdivision := Nat.div_add_mod n 2
  have hrem := Nat.mod_lt n (by norm_num : 0 < 2)
  have hpow : b^k = (p^k)^r := by
    dsimp [b]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm r k]
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← hpow]
    omega
  · have hnupper : n ≤ 2*b^(k+1) := by nlinarith
    rw [pow_succ, hpow] at hnupper
    dsimp [b] at hnupper
    nlinarith

/-- A power of two whose cubed size is within a factor eight of `n/2`. -/
theorem binary_bracket (n : ℕ) (hn : 16 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*(2^k)^3 ≤ n ∧ n ≤ 16*(2^k)^3 := by
  have hn' : 2*((2:ℕ)^3)^1 ≤ n := by simpa using hn
  obtain ⟨k, hk, hlo, hhi⟩ := geometric_bracket_from 2 3 1 n (by norm_num) (by norm_num) hn'
  refine ⟨k, hk, hlo, ?_⟩
  simpa using hhi

/-- Explicit exact-exponent lower bound, valid for every `n ≥ 16`. -/
theorem erdos_714_r3_bound (n : ℕ) (hn : 16 ≤ n) :
    (1/1024 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
  obtain ⟨k, hk, hsmall, hlarge⟩ := binary_bracket n hn
  let q := 2^k
  let α : ℝ := 2 - 1 / 3
  have hα : 0 ≤ α := by dsimp [α]; norm_num
  have hα2 : α ≤ 2 := by dsimp [α]; norm_num
  have h16 : (16 : ℝ)^α ≤ 256 := by
    calc
      (16 : ℝ)^α ≤ (16 : ℝ)^(2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hα2
      _ = 256 := by norm_num
  have hpow : ((q : ℝ)^3)^α = (q : ℝ)^5 := by
    calc
      ((q : ℝ)^3)^α = ((q : ℝ)^((3 : ℝ)))^α := by norm_num
      _ = (q : ℝ)^((3 : ℝ)*α) := (Real.rpow_mul (Nat.cast_nonneg q) _ _).symm
      _ = (q : ℝ)^(5 : ℕ) := by
        have he : (3 : ℝ)*α = 5 := by dsimp [α]; norm_num
        rw [he]
        norm_num
  have hnlarge : (n : ℝ) ≤ 16*(q : ℝ)^3 := by exact_mod_cast hlarge
  have hupper : (n : ℝ)^α ≤ 256 * (q : ℝ)^5 := by
    calc
      (n : ℝ)^α ≤ (16*(q : ℝ)^3)^α :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hnlarge hα
      _ = (16 : ℝ)^α * ((q : ℝ)^3)^α :=
        Real.mul_rpow (by norm_num) (pow_nonneg (Nat.cast_nonneg q) _)
      _ ≤ 256 * (q : ℝ)^5 := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right h16 (pow_nonneg (Nat.cast_nonneg q) _)
  have hfield : q^5 ≤ 4 * extremalNumber (2*q^3)
      (completeBipartiteGraph (Fin 3) (Fin 3)) := padded_binary_field_lower k (by omega)
  have hfieldn : q^5 ≤ 4 * extremalNumber n
      (completeBipartiteGraph (Fin 3) (Fin 3)) :=
    hfield.trans (Nat.mul_le_mul_left 4 (extremal_mono hsmall (r := 3) (by norm_num)))
  have he : (q : ℝ)^5 ≤ 4 *
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
    exact_mod_cast hfieldn
  change (1/1024 : ℝ) * (n : ℝ)^α ≤ _
  calc
    (1/1024 : ℝ) * (n : ℝ)^α ≤ (1/1024 : ℝ) * (256 * (q : ℝ)^5) :=
      mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = (1/4 : ℝ) * (q : ℝ)^5 := by ring
    _ ≤ (1/4 : ℝ) * (4 * (extremalNumber n
        (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ)) :=
      mul_le_mul_of_nonneg_left he (by norm_num)
    _ = (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by ring

/-- The exact `r=3` instance of the Erdős 714 assertion, proved unconditionally. -/
theorem erdos_714_r3 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) :=
  ⟨1/1024, by norm_num, Filter.eventually_atTop.mpr ⟨16, erdos_714_r3_bound⟩⟩

/-- `K₃,₃` embeds into `Kᵣ,ᵣ` whenever `r ≥ 3`. -/
theorem K33_isContained_Krr {r : ℕ} (hr : 3 ≤ r) :
    completeBipartiteGraph (Fin 3) (Fin 3) ⊑
      completeBipartiteGraph (Fin r) (Fin r) := by
  let f := Function.Embedding.sumMap (Fin.castLEEmb hr) (Fin.castLEEmb hr)
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro a b hab
  cases a <;> cases b <;>
    simp_all [completeBipartiteGraph, f, Function.Embedding.sumMap]

/-- The exact `r=3` exponent gives the same (weaker) bound for every `r ≥ 3`. -/
theorem uniform_5_3_bound (n r : ℕ) (hn : 16 ≤ n) (hr : 3 ≤ r) :
    (1/1024 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  have hnat : extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) ≤
      extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) :=
    (K33_isContained_Krr hr).extremalNumber_le
  have hreal : (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
    exact_mod_cast hnat
  exact (erdos_714_r3_bound n hn).trans hreal

#print axioms normInc_no_K33
#print axioms norm_graph_free
#print axioms normEdgeEmbedding
#print axioms norm_graph_lower
#print axioms finite_quadratic_lower
#print axioms binary_field_lower
#print axioms padded_binary_field_lower
#print axioms geometric_bracket_from
#print axioms erdos_714_r3_bound
#print axioms erdos_714_r3
#print axioms uniform_5_3_bound

end Erdos714Triple
