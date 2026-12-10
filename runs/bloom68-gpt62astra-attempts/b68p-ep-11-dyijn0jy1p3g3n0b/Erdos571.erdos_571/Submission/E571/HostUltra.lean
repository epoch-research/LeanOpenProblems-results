import Submission.E571.HostDef
import Submission.E571.Trees
import Submission.E571.Extract

/-!
# Extracting a clean graph power in the ultraproduct host

Almost every row places a growing number of petals injectively. At a fixed private vertex,
forgetting the Boolean tag costs at most a factor of two in the number of distinct
coordinate tuples. This gives enough choices for petal extraction over the field
of coefficients alone. The tags, injectivity and edge equations transfer to the
ultraproduct; the transcendence-degree bound is in the field of the placed vertices.
-/

set_option autoImplicit false

namespace Erdos571.Host

open Filter Function Set IntermediateField Extract

noncomputable section

/-- Extract distinct petal indices using just the coordinates of a single marked
private vertex. Only on a filter-large set do the placements have to be injective. -/
private theorem select_rows {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {a b d : ℕ} {K : ℕ → Type*} [∀ k, Field (K k)] [∀ k, Algebra (ZMod 2) (K k)]
    (c : CIdx a b d → (k : ℕ) → K k) (v : (k : ℕ) → Fin (k + 1) → Vertex b (K k))
    (hv : ∀ᶠ k in U, Injective (v k)) (s : ℕ) :
    letI := baseAlgebra U K (ZMod 2)
    ∃ (w : Fin s → (k : ℕ) → Fin (k + 1)) (j : Fin s → Fin b),
      (∀ᶠ k in U, Injective fun i => w i k) ∧
      AlgebraicIndependent (adjoin (ZMod 2) (range (ofSeq U ∘ c)))
        (fun i => ofSeq U fun k => (v k (w i k)).2 (j i)) := by
  classical
  let _ := baseAlgebra U K (ZMod 2)
  let B := adjoin (ZMod 2) (range (ofSeq U ∘ c))
  have : Countable B := countable_adjoin (ZMod 2) (countable_range _)
  let A (k : ℕ) : Finset (Fin (k + 1)) := Finset.univ
  let coord (k : ℕ) (t : Fin (k + 1)) := (v k t).2
  let V (k : ℕ) := privateValues A coord k
  have mem (k : ℕ) (t : Fin (k + 1)) : (v k t).2 ∈ V k := by
    simp only [V, privateValues, Finset.mem_image]
    exact ⟨t, Finset.mem_univ _, rfl⟩
  have card : ∀ᶠ k in U, k + 1 ≤ 2 * (V k).card := by
    filter_upwards [hv] with k hk
    let enc (t : Fin (k + 1)) : Bool × ↥(V k) := ((v k t).1, ⟨_, mem k t⟩)
    have inj : Injective enc := by
      intro t u e
      have tags := congrArg Prod.fst e
      have coords := congrArg (fun x : Bool × ↥(V k) => x.2.val) e
      exact hk (Prod.ext tags coords)
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using
      Fintype.card_le_of_injective enc inj
  have grow : Tendsto (fun k => (V k).card) U atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [card, (eventually_ge_atTop (2 * n)).filter_mono hU] with k hcard hk
    omega
  obtain ⟨w, j, row, ind, _⟩ := extract_petals B A coord id grow s
  exact ⟨w, j, row.mono fun _ h => h.2, ind⟩

section Transfer

variable {b : ℕ} {K : ℕ → Type*}

/-- Unlike the scalar coordinates, a tag has an actual Boolean as its limit. -/
private theorem exists_tag (U : Ultrafilter ℕ) (t : ℕ → Bool) : ∃ q, ∀ᶠ k in U, t k = q :=
  Ultrafilter.eventually_exists_iff.mp <| Eventually.of_forall fun k => ⟨t k, rfl⟩

private def limitVertex (U : Ultrafilter ℕ) (v : (k : ℕ) → Vertex b (K k)) : Vertex b (Ultra U K) :=
  ((exists_tag U fun k => (v k).1).choose, fun j => ofSeq U fun k => (v k).2 j)

private theorem eventually_tag (U : Ultrafilter ℕ) (v : (k : ℕ) → Vertex b (K k)) :
    ∀ᶠ k in U, (v k).1 = (limitVertex U v).1 := (exists_tag U _).choose_spec

private theorem tag_eq {U : Ultrafilter ℕ} {v : (k : ℕ) → Vertex b (K k)} {t : Bool}
    (h : ∀ᶠ k in U, (v k).1 = t) : (limitVertex U v).1 = t := by
  obtain ⟨_, h₁, h₂⟩ := ((eventually_tag U v).and h).exists
  exact h₁.symm.trans h₂

private theorem eventually_eq_of_limitVertex_eq {U : Ultrafilter ℕ} {v w : (k : ℕ) → Vertex b (K k)}
    (h : limitVertex U v = limitVertex U w) : ∀ᶠ k in U, v k = w k := by
  have tags := congrArg Prod.fst h
  have coords := congrArg Prod.snd h
  have eqs (j : Fin b) : ∀ᶠ k in U, (v k).2 j = (w k).2 j := ofSeq_eq_iff.mp (congrFun coords j)
  filter_upwards [eventually_tag U v, eventually_tag U w, eventually_all.mpr eqs] with k hv hw he
  exact Prod.ext (hv.trans (tags.trans hw.symm)) (funext he)

universe u

/-- Evaluating the coefficient array commutes with passing to sequence classes. The
same finite sum of monomials in the sequence ring maps both to the limit evaluation
and, under each projection, to the evaluation in that row. -/
private theorem eval_limit {U : Ultrafilter ℕ} {L : ℕ → Type u} [∀ k, Field (L k)]
    {σ : Type*} [Finite σ] {d : ℕ} (x : σ → (k : ℕ) → L k)
    (c : Dimension.Powers σ d → (k : ℕ) → L k) :
    MvPolynomial.eval (ofSeq U ∘ x) (Dimension.polyOfCoeffs (ofSeq U ∘ c)) =
      ofSeq U (fun k => MvPolynomial.eval (fun j => x j k) (Dimension.polyOfCoeffs fun n => c n k)) := by
  let value := ∑ n : Dimension.Powers σ d, (n.1.prod fun j e => x j ^ e) * c n
  have mapped (M : Type u) [Field M] (φ : ((k : ℕ) → L k) →+* M) :
      φ value = MvPolynomial.eval (φ ∘ x) (Dimension.polyOfCoeffs (φ ∘ c)) := by
    simp only [value, Dimension.eval_polyOfCoeffs, Dimension.evalRow, Finsupp.prod, map_sum,
      map_mul, map_prod, map_pow, comp_apply]
  exact (mapped _ (seqHom U L)).symm.trans <| congrArg (ofSeq U) <|
    funext fun k => mapped _ (Pi.evalRingHom L k)

private theorem limit_fits {a d : ℕ} [∀ k, Field (K k)] {U : Ultrafilter ℕ}
    (hab : a ≤ b) (c : CIdx a b d → (k : ℕ) → K k) {v w : (k : ℕ) → Vertex b (K k)}
    (h : ∀ᶠ k in U, Fits hab (fun i => c i k) (v k).2 (w k).2) :
    Fits hab (ofSeq U ∘ c) (limitVertex U v).2 (limitVertex U w).2 := by
  let x (j : Sig a b) (k : ℕ) := input (a := a) (v k).2 (w k).2 j
  have hx : input (a := a) (limitVertex U v).2 (limitVertex U w).2 = ofSeq U ∘ x := by
    funext j; cases j <;> rfl
  intro i
  rw [hx]
  exact (eval_limit x (fun n => c (i, n))).trans (ofSeq_eq_iff.mpr (h.mono fun k hk => hk i))

private theorem limit_adj {a d : ℕ} [∀ k, Field (K k)] {U : Ultrafilter ℕ}
    (hab : a ≤ b) (c : CIdx a b d → (k : ℕ) → K k) {v w : (k : ℕ) → Vertex b (K k)}
    (h : ∀ᶠ k in U, (graph hab (fun i => c i k)).Adj (v k) (w k)) :
    (graph hab (ofSeq U ∘ c)).Adj (limitVertex U v) (limitVertex U w) := by
  have orient (x y : (k : ℕ) → Vertex b (K k))
      (hxy : ∀ᶠ k in U, (x k).1 = false ∧ (y k).1 = true ∧
        Fits hab (fun i => c i k) (x k).2 (y k).2) :
      (limitVertex U x).1 = false ∧ (limitVertex U y).1 = true ∧
        Fits hab (ofSeq U ∘ c) (limitVertex U x).2 (limitVertex U y).2 :=
    ⟨tag_eq (hxy.mono fun _ e => e.1), tag_eq (hxy.mono fun _ e => e.2.1),
      limit_fits hab c (hxy.mono fun _ e => e.2.2)⟩
  exact (Ultrafilter.eventually_or.mp h).imp (orient v w) (orient w v)

end Transfer

/-- Relabel the petals row by row and take the coordinatewise limit. Both the
placements and the relabellings need to be copies/injective only almost everywhere. -/
private def limitCopy {a b d s : ℕ} {R P : Type*} {K : ℕ → Type*} [∀ k, Field (K k)]
    {U : Ultrafilter ℕ} (hab : a ≤ b) (T : Trees.RootedGraph R P) (c : CIdx a b d → (k : ℕ) → K k)
    (C : (k : ℕ) → Trees.RootedGraph.PowerVertex R P (k + 1) → Vertex b (K k))
    (hC : ∀ᶠ k in U, Injective (C k) ∧ ∀ v w, (T.power (k + 1)).Adj v w →
      (graph hab (fun i => c i k)).Adj (C k v) (C k w))
    (w : Fin s → (k : ℕ) → Fin (k + 1)) (hw : ∀ᶠ k in U, Injective fun i => w i k) :
    (T.power s).Copy (graph hab (ofSeq U ∘ c)) := by
  let e (k : ℕ) := Sum.map (id : R → R) (Prod.map (fun i => w i k) (id : P → P))
  let x (v : R ⊕ Fin s × P) (k : ℕ) := C k (e k v)
  let f (v : R ⊕ Fin s × P) := limitVertex U (x v)
  have petal (k : ℕ) (i : Fin s) (v : R ⊕ P) :
      e k (Trees.RootedGraph.petalVertex i v) = Trees.RootedGraph.petalVertex (w i k) v := by
    cases v <;> rfl
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro v v' h
    obtain ⟨i, l, r', hlr, rfl, rfl⟩ := T.power_adj.mp h
    apply limit_adj hab c
    exact hC.mono fun k hk => hk.2 _ _ <| T.power_adj.mpr
      ⟨w i k, l, r', hlr, (petal k i l).symm, (petal k i r').symm⟩
  · intro v v' h
    have inj : ∀ᶠ k in U, Injective fun z => x z k := (hw.and hC).mono fun k ⟨hi, hk⟩ =>
      hk.1.comp (injective_id.sumMap (hi.prodMap injective_id))
    have he := eventually_eq_of_limitVertex_eq (v := x v) (w := x v') h
    exact (inj.and he).exists.elim fun _ ⟨hi, hz⟩ => hi hz

/-- A growing clean power need only be contained on a `U`-large set of rows. The
marked private vertex `p` belongs to the pattern, independently of the host parameters.
The trdeg lower bound is over the coefficients of this same ultraproduct. -/
theorem extract_graph_eventually {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {a b d : ℕ} (hab : a ≤ b) {R P : Type*} (T : Trees.RootedGraph R P) (p : P)
    {K : ℕ → Type*} [∀ k, Field (K k)] [∀ k, Algebra (ZMod 2) (K k)]
    (c : CIdx a b d → (k : ℕ) → K k)
    (contained : ∀ᶠ k in U, (T.power (k + 1)).IsContained (graph hab (fun i => c i k))) (s : ℕ) :
    letI := baseAlgebra U K (ZMod 2)
    let B := adjoin (ZMod 2) (range (ofSeq U ∘ c))
    ∃ f : (R ⊕ Fin s × P) → Vertex b (Ultra U K), Injective f ∧
      (∀ v w, (T.power s).Adj v w → (graph hab (ofSeq U ∘ c)).Adj (f v) (f w)) ∧
      (s : Cardinal) ≤ Algebra.trdeg B (adjoin B
        (range (fun z : Fin b × (R ⊕ Fin s × P) => (f z.2).2 z.1))) := by
  classical
  let _ := baseAlgebra U K (ZMod 2)
  let B := adjoin (ZMod 2) (range (ofSeq U ∘ c))
  -- Off the containment set no copy is promised; arbitrary vertex maps suffice there.
  let C (k : ℕ) : Trees.RootedGraph.PowerVertex R P (k + 1) → Vertex b (K k) :=
    if h : (T.power (k + 1)).IsContained (graph hab (fun i => c i k)) then ⇑h.some.toHom
    else fun _ => (false, 0)
  have hC : ∀ᶠ k in U, Injective (C k) ∧ ∀ v w, (T.power (k + 1)).Adj v w →
      (graph hab (fun i => c i k)).Adj (C k v) (C k w) := by
    filter_upwards [contained] with k hk
    simp only [C, dif_pos hk]
    exact ⟨hk.some.injective, fun _ _ h => hk.some.toHom.map_adj h⟩
  let v (k : ℕ) (t : Fin (k + 1)) := C k (.inr (t, p))
  have hv : ∀ᶠ k in U, Injective (v k) := hC.mono fun _ hk _ _ e =>
    (Prod.mk.inj (Sum.inr.inj (hk.1 e))).1
  obtain ⟨w, j, hw, ind⟩ := select_rows hU c v hv s
  let D := limitCopy hab T c C hC w hw
  refine ⟨D, D.injective, fun _ _ h => D.toHom.map_adj h, ?_⟩
  let X (z : Fin b × (R ⊕ Fin s × P)) := (D z.2).2 z.1
  let M := adjoin B (range X)
  -- The extracted scalars belong to the field of precisely this placement.
  let y (i : Fin s) : M := ⟨X (j i, .inr (i, p)), subset_adjoin B _ (mem_range_self _)⟩
  have hy : AlgebraicIndependent B y := .of_comp M.val ind
  simpa using hy.lift_cardinalMk_le_trdeg

/-- If every row contains the clean power with `k + 1` petals, then for any `s`
the limit host contains a placement of the `s`-petal power whose vertex coordinates
have transcendence degree at least `s` over the coefficients. Neither genericity of
the coefficients nor a prescribed placement of the roots is required. -/
theorem extract_graph {a b r d : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (T : Trees.RootedGraph (Fin r) (Fin a)) {K : ℕ → Type*} [∀ k, Field (K k)]
    [∀ k, Algebra (ZMod 2) (K k)] (c : CIdx a b d → (k : ℕ) → K k)
    (contained : ∀ k, (T.power (k + 1)).IsContained (graph hab (fun i => c i k))) (s : ℕ) :
    let U := hyperfilter ℕ
    letI := baseAlgebra U K (ZMod 2)
    let B := adjoin (ZMod 2) (range (ofSeq U ∘ c))
    ∃ f : (Fin r ⊕ Fin s × Fin a) → Vertex b (Ultra U K), Injective f ∧
      (∀ v w, (T.power s).Adj v w → (graph hab (ofSeq U ∘ c)).Adj (f v) (f w)) ∧
      (s : Cardinal) ≤ Algebra.trdeg B (adjoin B
        (range (fun z : Fin b × (Fin r ⊕ Fin s × Fin a) => (f z.2).2 z.1))) :=
  extract_graph_eventually Nat.hyperfilter_le_atTop hab T ⟨0, ha⟩ c
    (Eventually.of_forall contained) s

end
end Erdos571.Host
