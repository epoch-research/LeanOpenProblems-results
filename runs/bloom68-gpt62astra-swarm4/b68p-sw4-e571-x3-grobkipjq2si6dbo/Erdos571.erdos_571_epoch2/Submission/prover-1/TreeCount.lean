import FormalConjecturesUtil

/-! # Greedy counts of rooted tree embeddings

An ordering in which each vertex has at most one earlier neighbour lets us count
injective embeddings greedily. Pigeonholing on a tuple of designated roots
then yields distinct labelled embeddings agreeing there. This assertion does
not say that their sets of nonroots are pairwise disjoint.
-/

open Filter SimpleGraph Finset Function

namespace Erdos571.TreeCount

/-- A leaf-elimination order on the labelled pattern (read backwards). -/
def PriorForest {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃i j k : Fin n⦄, j < i → k < i → T.Adj i j → T.Adj i k → j = k

private theorem prior_comap {b : ℕ} {T : SimpleGraph (Fin (b+1))} (hT : PriorForest T) :
    PriorForest (T.comap Fin.castSucc) :=
  fun {_ _ _} h₁ h₂ a b => Fin.castSucc_injective _ <| hT (Fin.castSucc_lt_castSucc_iff.mpr h₁)
    (Fin.castSucc_lt_castSucc_iff.mpr h₂) a b

private theorem last_parent {b : ℕ} [Nonempty (Fin b)] {T : SimpleGraph (Fin (b+1))}
    (hT : PriorForest T) :
    ∃ par : Fin b, ∀ y : Fin b, T.Adj (Fin.last b) y.castSucc → y = par := by
  classical
  by_cases h : ∃ y : Fin b, T.Adj (Fin.last b) y.castSucc
  · obtain ⟨z, hz⟩ := h
    refine ⟨z, fun y hy => Fin.castSucc_injective b <|
      hT (Fin.castSucc_lt_last y) (Fin.castSucc_lt_last z) hy hz⟩
  · exact ⟨Classical.arbitrary _, fun y hy => (h ⟨y, hy⟩).elim⟩

open Classical in
private noncomputable def allowedEmb {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n m : ℕ} (d : ∀ v, n+m ≤ G.degree v)
    (f : Fin n ↪ V) (v : Fin n) : Fin m ↪ {w : V // G.Adj (f v) w ∧ w ∉ Set.range f} := by
  let A := G.neighborFinset (f v) \ Finset.univ.map f
  have hcard : m ≤ A.card := by
    have h₁ := Finset.card_le_card_sdiff_add_card (s := G.neighborFinset (f v)) (t := Finset.univ.map f)
    simp [card_neighborFinset_eq_degree] at h₁
    dsimp [A]
    have := d (f v)
    omega
  let e : Fin m ↪ A := (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  apply e.trans
  refine ⟨fun w => ⟨w.val, ?_⟩, ?_⟩
  · obtain ⟨hm, hnr⟩ := Finset.mem_sdiff.mp (show w.val ∈ A from w.prop)
    refine ⟨(G.mem_neighborFinset _ _).mp hm, ?_⟩
    rintro ⟨i,hi⟩
    exact hnr (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  · intro x y h
    exact Subtype.ext (congrArg (fun z : {w // G.Adj (f v) w ∧ w ∉ Set.range f} => z.val) h)

private def extendCopy {V : Type*} {b : ℕ} (T : SimpleGraph (Fin (b+1))) (G : SimpleGraph V)
    {par : Fin b} (hp : ∀ y : Fin b, T.Adj (Fin.last b) y.castSucc → y = par)
    (f : (T.comap Fin.castSucc).Copy G) (w : {w // G.Adj (f par) w ∧ w ∉ Set.range f.toEmbedding}) :
    T.Copy G := by
  let z := Fin.Embedding.snoc f.toEmbedding w.2.2
  refine ⟨⟨z, ?_⟩, z.injective⟩
  intro x y h
  cases x using Fin.lastCases <;> cases y using Fin.lastCases
  · exact (h.ne rfl).elim
  · rename_i j
    have h' := hp j h
    simpa [z, Fin.Embedding.snoc_last, Fin.Embedding.snoc_castSucc, h', SimpleGraph.Copy.toEmbedding] using w.2.1.symm
  · rename_i i
    have h' := hp i h.symm
    simpa [z, Fin.Embedding.snoc_last, Fin.Embedding.snoc_castSucc, h', SimpleGraph.Copy.toEmbedding] using w.2.1
  · simpa [z, Fin.Embedding.snoc_castSucc, SimpleGraph.Copy.toEmbedding] using f.toHom.map_adj h

private theorem labelled_natCard {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (T : SimpleGraph W) : G.labelledCopyCount T = Nat.card (T.Copy G) := by
  classical
  unfold SimpleGraph.labelledCopyCount
  exact Nat.card_eq_fintype_card.symm

/-- An `n`-vertex graph of minimum degree at least `m+b` contains at least
`n*m^b` labelled copies of an ordered forest on `b+1` vertices. -/
theorem greedy_count {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m b : ℕ} (T : SimpleGraph (Fin (b+1))) (hT : PriorForest T)
    (hd : ∀ v, m+b ≤ G.degree v) : Fintype.card V * m^b ≤ G.labelledCopyCount T := by
  classical
  induction b with
  | zero =>
    let : Subsingleton (Fin (0+1)) := Fin.subsingleton_one
    simp only [pow_zero, mul_one]
    let f (v : V) : T.Copy G := ⟨⟨fun _ => v, fun {x y} h => (h.ne (Subsingleton.elim x y)).elim⟩,
      fun x y _ => Subsingleton.elim x y⟩
    rw [labelled_natCard, ←Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective f (fun _ _ h => ?_)
    exact congrArg (fun g : T.Copy G => g ⟨0,by omega⟩) h
  | succ b ih =>
    let S := T.comap Fin.castSucc
    have h₀ := ih S (prior_comap hT) fun v => by have := hd v; omega
    obtain ⟨par, hp⟩ := last_parent hT
    let pick (f : S.Copy G) := allowedEmb G (n := b+1) (m := m) (fun v => by have := hd v; omega) f.toEmbedding par
    let ext (x : S.Copy G × Fin m) : T.Copy G := extendCopy T G hp x.1 (pick x.1 x.2)
    have hext (x : S.Copy G × Fin m) (i : Fin (b+1)) : ext x i.castSucc = x.1 i := by
      exact Fin.Embedding.snoc_castSucc (ha := (pick x.1 x.2).prop.2)
    have hext' (x : S.Copy G × Fin m) : ext x (Fin.last _) = (pick x.1 x.2).val := by
      exact Fin.Embedding.snoc_last (ha := (pick x.1 x.2).prop.2)
    have hi : Injective ext := by
      rintro ⟨f,j⟩ ⟨g,k⟩ h
      have he : f = g := by
        ext i
        simpa only [hext] using congrArg (fun z : T.Copy G => z i.castSucc) h
      subst g
      congr 1
      apply (pick f).injective
      apply Subtype.ext
      simpa only [hext'] using congrArg (fun z : T.Copy G => z (Fin.last _)) h
    have hh := Nat.card_le_card_of_injective ext hi
    rw [Nat.card_prod, Nat.card_fin, ←labelled_natCard, ←labelled_natCard] at hh
    rw [pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right m h₀).trans hh

/-- `p` different embeddings agreeing on the indicated root positions.
No disjointness off the roots is part of this predicate. -/
def ManyAtRoots {W V R : Type*} (T : SimpleGraph W) (roots : R → W) (p : ℕ)
    (G : SimpleGraph V) : Prop :=
  ∃ fs : Fin p ↪ (T.Copy G), ∀ i j k, fs i (roots k) = fs j (roots k)

/-- Copy containment transports an entire collection with fixed roots. -/
theorem ManyAtRoots.map {W V V' R : Type*} {T : SimpleGraph W} {root : R → W} {p : ℕ}
    {G : SimpleGraph V} {J : SimpleGraph V'} (h : ManyAtRoots T root p G) (f : G.Copy J) :
    ManyAtRoots T root p J := by
  obtain ⟨F, hF⟩ := h
  let fs (i : Fin p) := f.comp (F i)
  have hf : Injective fs := by
    intro i j h
    apply F.injective
    ext x
    apply f.injective
    exact congrArg (fun z : T.Copy J => z x) h
  exact ⟨⟨fs,hf⟩, fun i j k => congrArg f (hF i j k)⟩

/-- The labelled embeddings can be pigeonholed among at most `n ^ #R` root assignments. -/
theorem manyAtRoots_of_count {W V R : Type*} [Fintype W] [Fintype V] [Nonempty V] [Fintype R]
    (T : SimpleGraph W) (root : R → W) (G : SimpleGraph V) {p : ℕ}
    (hc : Fintype.card V ^ Fintype.card R * p ≤ G.labelledCopyCount T) :
    ManyAtRoots T root p G := by
  classical
  let rootMap (f : T.Copy G) (i : R) := f (root i)
  have hc' : Fintype.card (R → V) * p ≤ Fintype.card (T.Copy G) := by
    rwa [Fintype.card_fun, ←Nat.card_eq_fintype_card (α := T.Copy G), ←labelled_natCard]
  obtain ⟨y,hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := rootMap) hc'
  let A := Finset.univ.filter fun z => rootMap z = y
  let F : Fin p ↪ A := (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact hy)).some
  refine ⟨F.trans (Function.Embedding.subtype _), fun i j k => ?_⟩
  have hval (v : Fin p) : rootMap (F v).val = y := (Finset.mem_filter.mp (F v).prop).2
  exact congrFun ((hval i).trans (hval j).symm) k

/-- Natural-number form of the tree-counting upper bound. A graph with more than
`(m+b)*|V|` edges has a nonempty subgraph of minimum degree at least `m+b`.
If `m^b` is large compared with the number of additional root coordinates, then
many labelled copies agree on all the roots. -/
theorem manyAtRoots_of_edges {b r m p : ℕ} (T : SimpleGraph (Fin (b+1))) (hT : PriorForest T)
    (root : Fin (r+1) → Fin (b+1)) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : (m+b) * Fintype.card V < G.edgeFinset.card)
    (hroot : Fintype.card V ^ r * p ≤ m ^ b) : ManyAtRoots T root p G := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hempty => simp [Subsingleton.elim G ⊥] at he
  | inr hV =>
    by_cases hd : ∀ v, m+b ≤ G.degree v
    · apply manyAtRoots_of_count T root G
      rw [Fintype.card_fin, pow_succ]
      calc
        Fintype.card V ^ r * Fintype.card V * p = Fintype.card V * (Fintype.card V ^ r * p) := by ring
        _ ≤ Fintype.card V * m ^ b := Nat.mul_le_mul_left _ hroot
        _ ≤ _ := greedy_count G T hT hd
    · push Not at hd
      obtain ⟨v,hv⟩ := hd
      let s := ({v}ᶜ : Set V)
      let J := G.induce s
      have hc : Fintype.card s + 1 = Fintype.card V := by
        simp only [s, Fintype.card_compl_set, Fintype.card_unique]
        have := Fintype.card_pos (α := V)
        omega
      have hj : J.edgeFinset.card = G.edgeFinset.card - G.degree v := by
        dsimp [J,s]
        rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
      have h₁ : (m+b) * Fintype.card s < J.edgeFinset.card := by
        rw [hj]
        rw [←hc, Nat.mul_add, Nat.mul_one] at he
        omega
      have h₂ : Fintype.card s ^ r * p ≤ m ^ b := by
        apply le_trans _ hroot
        gcongr
        omega
      have hjr := manyAtRoots_of_edges T hT root J h₁ h₂
      exact hjr.map (Copy.induce G s)
termination_by Fintype.card V
decreasing_by classical change Fintype.card s < Fintype.card V; omega

/-- Above the tree counting threshold `n^(1+r/b)`, the host contains `p`
distinct embeddings of the `b`-edge tree agreeing on its `r+1` roots. The
constant here is explicit and independent of the host. -/
theorem manyAtRoots_of_dense {b r p : ℕ} (hb : 0 < b)
    (T : SimpleGraph (Fin (b+1))) (hT : PriorForest T)
    (root : Fin (r+1) → Fin (b+1)) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (he : (2 * (p+1) + b : ℝ) * (Fintype.card V : ℝ) ^ (1 + (r:ℝ)/b) < G.edgeFinset.card) :
    ManyAtRoots T root p G := by
  classical
  cases isEmpty_or_nonempty V with
  | inl heV =>
    have hze : G.edgeFinset.card = 0 := by simp [Subsingleton.elim G ⊥]
    rw [hze, Nat.cast_zero] at he
    exact False.elim (he.not_ge (by positivity))
  | inr hV =>
    let N := Fintype.card V
    let z : ℝ := (N:ℝ)^((r:ℝ)/b)
    have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
    have hz : 1 ≤ z := Real.one_le_rpow h1 (by positivity)
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hzpow : z ^ b = (N:ℝ)^r := by
      dsimp [z]
      rw [←Real.rpow_natCast _ b, ←Real.rpow_mul (by positivity), div_mul_cancel₀ _ hb', Real.rpow_natCast]
    let m := (p+1)*⌈z⌉₊
    have hm : (m+b : ℝ) ≤ (2*(p+1)+b : ℝ)*z := by
      have hc := Nat.ceil_lt_add_one (le_trans zero_le_one hz)
      dsimp [m]
      push_cast
      nlinarith
    apply manyAtRoots_of_edges T hT root (m := m) G
    · have haux : ((m+b)*N:ℝ) < G.edgeFinset.card := by
        have hx := mul_le_mul_of_nonneg_right hm (show 0 ≤ (N:ℝ) by positivity)
        calc
          ((m+b)*N:ℝ) ≤ (2*(p+1)+b:ℝ)*z*N := hx
          _ = (2 * (p+1) + b : ℝ) * (Fintype.card V : ℝ) ^ (1 + (r:ℝ)/b) := by
            rw [Real.rpow_add (by positivity : (0:ℝ) < Fintype.card V), Real.rpow_one]
            dsimp [z,N]; ring
          _ < _ := he
      exact_mod_cast haux
    · have hz' := pow_le_pow_left₀ (le_trans zero_le_one hz) (Nat.le_ceil z) b
      rw [hzpow] at hz'
      have hz'' : N^r ≤ ⌈z⌉₊^b := by exact_mod_cast hz'
      have hp : p ≤ (p+1)^b := by
        calc
          p ≤ p+1 := by omega
          _ ≤ (p+1)^b := Nat.le_self_pow hb.ne' _
      dsimp [m]
      rw [mul_pow, mul_comm]
      exact Nat.mul_le_mul hp hz''

open Classical in
/-- Extremal number when all unions of `p` distinct root-agreeing labelled copies
are forbidden (the copies may overlap outside the specified roots). -/
noncomputable def familyEx {b r : ℕ} (T : SimpleGraph (Fin (b+1)))
    (root : Fin (r+1) → Fin (b+1)) (p n : ℕ) : ℕ :=
  Finset.sup {G : SimpleGraph (Fin n) | ¬ManyAtRoots T root p G} (fun G => G.edgeFinset.card)

/-- The tree family has the Bukh--Conlon upper exponent. -/
theorem familyEx_upper {b r p : ℕ} (hb : 0 < b)
    (T : SimpleGraph (Fin (b+1))) (hT : PriorForest T) (root : Fin (r+1) → Fin (b+1)) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (familyEx T root p n : ℝ))
      (fun n : ℕ => (n:ℝ) ^ (1+(r:ℝ)/b)) := by
  classical
  refine Asymptotics.isBigO_iff.mpr ⟨2*(p+1)+b, Filter.Eventually.of_forall fun n => ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [←Nat.le_floor_iff (by positivity), familyEx, Finset.sup_le_iff]
  intro G hG
  rw [Nat.le_floor_iff (by positivity)]
  by_contra! h
  exact (Finset.mem_filter.mp hG).2 <| manyAtRoots_of_dense hb T hT root G (by simpa using h)

/-- A conditional single-graph consequence: suffices to retain a fixed positive
edge fraction while making all rooted copy multiplicities bounded. This hypothesis
is not asserted for general disjoint rooted powers. -/
theorem single_upper_of_cleaning {b r p : ℕ} (hb : 0 < b)
    (T : SimpleGraph (Fin (b+1))) (hT : PriorForest T) (root : Fin (r+1) → Fin (b+1))
    {W : Type*} (H : SimpleGraph W) {C : ℝ} (hC : 0 ≤ C)
    (clean : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj], H.Free G →
      ∃ J : SimpleGraph (Fin n), ∃ _ : DecidableRel J.Adj,
        (G.edgeFinset.card : ℝ) ≤ C * J.edgeFinset.card ∧ ¬ ManyAtRoots T root p J) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n:ℝ) ^ (1+(r:ℝ)/b)) := by
  classical
  refine Asymptotics.isBigO_iff.mpr ⟨C*(2*(p+1)+b), Filter.Eventually.of_forall fun n => ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [←Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G _ hG
  obtain ⟨J,instJ,hJ,hθ⟩ := clean n G hG
  rw [Fintype.card_fin, mul_assoc]
  apply hJ.trans <| mul_le_mul_of_nonneg_left _ hC
  by_contra! h
  exact hθ <| manyAtRoots_of_dense hb T hT root J (by simpa using h)

end Erdos571.TreeCount
