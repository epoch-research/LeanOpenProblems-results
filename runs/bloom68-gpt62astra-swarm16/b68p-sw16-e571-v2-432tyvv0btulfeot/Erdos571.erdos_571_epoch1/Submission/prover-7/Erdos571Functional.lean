import FormalConjecturesUtil

/-! # Functional graphs and a sampling bound for extremal lower estimates -/

open Filter SimpleGraph
open scoped Asymptotics Cardinal

namespace Erdos571.Functional

variable {X U Z : Type*}

/-- The functional bipartite graph, with incidences between a parameter `x` and a point
`(u,z)` precisely when the value `f x u` is `z`. -/
def host (f : X → U → Z) : SimpleGraph (X ⊕ (U × Z)) where
  Adj
    | .inl x, .inr (u,z) | .inr (u,z), .inl x => f x u = z
    | _, _ => False
  symm := ⟨by rintro (x|⟨u,z⟩) (y|⟨v,w⟩) <;> exact id⟩
  loopless := ⟨by rintro (x|⟨u,z⟩) <;> exact id⟩

abbrev Coord (i : ℕ) (K : Type*) := Fin i → K

/-- Every pair of inputs specifies a distinct edge. -/
theorem card_host [Fintype X] [Fintype U] [Fintype Z] (f : X → U → Z)
    [DecidableRel (host f).Adj] :
    (host f).edgeFinset.card = Fintype.card X * Fintype.card U := by
  classical
  let e : X × U → Sym2 (X ⊕ (U × Z)) := fun p => s(.inl p.1, .inr (p.2, f p.1 p.2))
  have he (p p' : X × U) : e p = e p' ↔ p = p' := by
    rcases p with ⟨x,u⟩
    rcases p' with ⟨x',u'⟩
    simp +contextual [e]
  have h : (host f).edgeFinset = Finset.univ.image e := by
    ext v
    induction v using Sym2.inductionOn with
    | _ v w =>
      rw [mem_edgeFinset, mem_edgeSet]
      rcases v with x|⟨u,z⟩ <;> rcases w with y|⟨v,w⟩ <;>
        simp only [host, Finset.mem_image, Finset.mem_univ, true_and,
          Prod.exists, e, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inr_ne_inl,
          Sum.inl_ne_inr, Prod.mk.injEq] <;> aesop
  rw [h, Finset.card_image_of_injective _ (fun p p' h => (he p p').mp h),
    Finset.card_univ, Fintype.card_prod]

/-- Decreasing the number of vertices by a bounded factor cannot decrease the extremal
number by more than a bounded factor (provided at least two vertices remain). -/
theorem sample_bound {W : Type*} (H : SimpleGraph W) {n N : ℕ} {D : ℝ} (hn : 2 ≤ n)
    (hN : n ≤ N) (hD : (N : ℝ) ≤ D * n) :
    (extremalNumber N H : ℝ) ≤ (2 * D ^ 2) * (extremalNumber n H : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hNc : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hN)
  have hnc : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have h1 := antitoneOn_extremalNumber_div_choose_two H (show n ∈ Set.Ici 2 from hn)
    (show N ∈ Set.Ici 2 from hn.trans hN) hN
  have h2 : (N.choose 2 : ℝ) ≤ 2 * D ^ 2 * (n.choose 2 : ℝ) := by
    have h3 : (N : ℝ) ^ 2 ≤ (D * n) ^ 2 := by gcongr
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    nlinarith [mul_nonneg (sq_nonneg D) (mul_nonneg (by positivity : (0 : ℝ) ≤ n)
      (sub_nonneg.mpr hnR))]
  calc
    (extremalNumber N H : ℝ) = (extremalNumber N H / (N.choose 2 : ℝ)) * N.choose 2 := by field_simp
    _ ≤ (extremalNumber n H / (n.choose 2 : ℝ)) * N.choose 2 := by gcongr
    _ ≤ (extremalNumber n H / (n.choose 2 : ℝ)) * (2 * D ^ 2 * n.choose 2) := by gcongr
    _ = _ := by field_simp

/-- Bounds at vertex counts `2*(q^k)^b` with at least `(q^k)^(b+c)` edges give the
lower exponent `1+c/b` at all sufficiently large vertex counts. -/
theorem isBigO_from_counts {W : Type*} (H : SimpleGraph W) {b c q : ℕ} (hb : 0 < b)
    (hq : 1 < q) (h : ∀ᶠ k : ℕ in atTop, (q ^ k) ^ (b + c) ≤ extremalNumber (2*(q^k)^b) H) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (1 + (c : ℝ) / b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp h
  let B := q ^ b
  have hB : 1 < B := one_lt_pow₀ hq hb.ne'
  refine Asymptotics.IsBigO.of_bound (2 * (2 * (B : ℝ))^2) ?_
  filter_upwards [eventually_ge_atTop (B ^ k₀ + 2)] with n hn
  have hn₂ : 2 ≤ n := by omega
  let k := Nat.log B n + 1
  let Q := q ^ k
  have hpk : B ^ k = Q ^ b := by simp [B, Q, ← pow_mul, Nat.mul_comm b k]
  have hk : k₀ ≤ k := by
    have := (Nat.le_log_iff_pow_le hB (by omega : n ≠ 0)).2 (by omega : B ^ k₀ ≤ n)
    exact this.trans (Nat.le_succ _)
  have hupper : n ≤ Q ^ b := hpk ▸ (Nat.lt_pow_succ_log_self hB n).le
  have hlower : Q ^ b ≤ n * B := calc
    Q ^ b = B ^ k := hpk.symm
    _ = B ^ Nat.log B n * B := pow_succ ..
    _ ≤ n * B := by gcongr; exact Nat.pow_log_le_self _ (by omega)
  have hs := sample_bound H hn₂ (hupper.trans (by omega : Q ^ b ≤ 2 * Q ^ b))
    (D := 2 * (B : ℝ)) (by exact_mod_cast (show 2 * Q ^ b ≤ (2 * B) * n by nlinarith))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ (1 + (c : ℝ) / b) ≤ ((Q : ℝ) ^ b) ^ (1 + (c : ℝ) / b) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact_mod_cast hupper
    _ = (Q : ℝ) ^ (b + c) := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast Q (b+c)]
      congr 1
      push_cast
      field_simp [Nat.cast_ne_zero.mpr hb.ne']
    _ ≤ (extremalNumber (2 * Q^b) H : ℝ) := by exact_mod_cast hk₀ k hk
    _ ≤ _ := hs

/-- Functional graphs realizing the same excluded pattern over successively larger
finite alphabets give its extremal lower estimate. No connectivity hypothesis on `H`
is needed since the passage to all `n` uses sampling rather than isolated-vertex padding. -/
theorem isBigO_from_host {W : Type*} (H : SimpleGraph W) {a b c q : ℕ} (hb : 0 < b)
    (hbc : b = c + a) (hq : 1 < q)
    (hh : ∀ᶠ k : ℕ in atTop, ∃ (K : Type) (_ : Fintype K), Fintype.card K = q^k ∧
      ∃ f : Coord b K → Coord c K → Coord a K, H.Free (host f)) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (1 + (c : ℝ) / b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  apply isBigO_from_counts H hb hq
  filter_upwards [hh] with k hk
  rcases hk with ⟨K, hK, hc, f, hf⟩
  classical
  let _ := hK
  have h := card_edgeFinset_le_extremalNumber hf
  rw [card_host] at h
  simpa [Coord, Fintype.card_fun, hc, ← pow_add, ← hbc, two_mul] using h

/-- Injecting the input spaces and commuting with evaluation gives a copy of functional
incidence graphs. -/
def copyMap {X' U' Z' : Type*} {f : X → U → Z} {g : X' → U' → Z'}
    (ex : X ↪ X') (eu : U ↪ U') (ez : Z ↪ Z') (h : ∀ x u, g (ex x) (eu u) = ez (f x u)) :
    (host f).Copy (host g) := by
  let emb := ex.sumMap (eu.prodMap ez)
  refine ⟨⟨emb, ?_⟩, emb.injective⟩
  rintro (x|⟨u,z⟩) (y|⟨v,w⟩) ha
  · contradiction
  · exact (h x v).trans (congrArg ez ha)
  · exact (h y u).trans (congrArg ez ha)
  · contradiction

/-- A polynomial parametrization over the algebraic closure of a finite field can be
used over finite fields of successively larger orders, all containing its finite list
of coefficients. The closure property `hfield` abstracts evaluation of field terms. -/
theorem isBigO_of_algClosed_host {W : Type*} (H : SimpleGraph W) {a b c : ℕ} (hb : 0 < b)
    (hbc : b = c + a) {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [IsAlgClosed F]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    {ι : Type*} [Finite ι] (C : ι → F)
    {f : Coord b F → Coord c F → Coord a F} (hfree : H.Free (host f))
    (hfield : ∀ (K : Type) [Field K] (φ : K →+* F), (∀ i, C i ∈ Set.range φ) →
      ∀ (x : Coord b K) (u : Coord c K) (j : Fin a), f (φ ∘ x) (φ ∘ u) j ∈ Set.range φ) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (1 + (c : ℝ) / b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  classical
  let L := IntermediateField.adjoin (ZMod p) (Set.range C)
  have : FiniteDimensional (ZMod p) L := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have : Finite L := Module.finite_of_finite (ZMod p)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  apply isBigO_from_host H hb hbc (q := Nat.card L) Finite.one_lt_card
  filter_upwards [eventually_ge_atTop 1] with k hk
  have : NeZero k := ⟨by omega⟩
  let K := FiniteField.Extension L p k
  let _ : Fintype K := Fintype.ofFinite K
  let e : K →ₐ[L] F := IsAlgClosed.lift
  have hr (i : ι) : C i ∈ Set.range (e : K →+* F) := by
    let x : L := ⟨C i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
    exact ⟨algebraMap L K x, e.commutes x⟩
  let emb (t : ℕ) : Coord t K ↪ Coord t F := Function.Embedding.piCongrRight
    (fun _ => ⟨e, e.injective⟩)
  let g (x : Coord b K) (u : Coord c K) (j : Fin a) := (hfield K (e : K →+* F) hr x u j).choose
  have he (x : Coord b K) (u : Coord c K) : f (emb b x) (emb c u) = emb a (g x u) :=
    funext fun j => (hfield K (e : K →+* F) hr x u j).choose_spec.symm
  exact ⟨K, inferInstance, by rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension],
    g, fun h => hfree (h.trans ⟨copyMap (emb b) (emb c) (emb a) he⟩)⟩

end Erdos571.Functional