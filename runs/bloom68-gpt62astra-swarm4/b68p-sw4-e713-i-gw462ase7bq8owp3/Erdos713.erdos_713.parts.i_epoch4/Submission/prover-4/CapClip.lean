import FormalConjecturesUtil

/-!
# Removing a maximum-degree cap in the three-halves extremal regime

All losses count unordered edges. Clipping and thinning are spanning operations:
they do not change the order of the host, including its isolated vertices.
-/

noncomputable section

namespace E713.CapClip

open Finset SimpleGraph

/-- The normalization `n^(3/2)`, including at `n = 0`. -/
def rate (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt n

lemma rate_nonneg (n : ℕ) : 0 ≤ rate n := by unfold rate; positivity

lemma rate_pos {n : ℕ} (hn : 0 < n) : 0 < rate n := by unfold rate; positivity

lemma rate_mono : Monotone rate := by
  intro x y h
  unfold rate
  gcongr

@[simp] lemma rate_zero : rate 0 = 0 := by simp [rate]

lemma rate_eq_rpow (n : ℕ) : rate n = (n : ℝ)^(3/2 : ℝ) := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  rfl

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- The edges having at least one endpoint in `S`. -/
def incidentEdges (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e

open scoped Classical in
/-- Number of edges of the ordinary induced graph on `S`. -/
def inside (S : Finset V) : ℕ := (G.induce (S : Set V)).edgeFinset.card

open scoped Classical in
lemma inside_eq (S : Finset V) : inside G S = (G.edgeFinset.filter (·.toFinset ⊆ S)).card :=
  (G.card_filter_edgeFinset_toFinset_subset S).symm

/-- The hereditary hypothesis only involves induced graphs on subsets of this host. -/
def Hereditary (q : ℝ) : Prop := ∀ S : Finset V, (inside G S : ℝ) ≤ q * rate S.card

open scoped Classical in
lemma hereditary_of_extremalNumber {W : Type*} {J : SimpleGraph W} (hf : J.Free G) {q : ℝ}
    (h : ∀ k ≤ Fintype.card V, (extremalNumber k J : ℝ) ≤ q * rate k) : Hereditary G q := by
  intro S
  have hfree : J.Free (G.induce (S : Set V)) := fun hh ↦ hf (hh.trans ⟨Copy.induce G _⟩)
  have he := card_edgeFinset_le_extremalNumber hfree
  change (G.induce (S : Set V)).edgeFinset.card ≤ extremalNumber (Fintype.card ↥S) J at he
  rw [Fintype.card_coe] at he
  exact (show (inside G S : ℝ) ≤ extremalNumber S.card J by exact_mod_cast he).trans
    (h S.card S.card_le_univ)

open scoped Classical in
/-- Uniform fixed-size sampling, stated deterministically. Sample `T` from ALL
vertices (overlap with `S` is allowed). Each edge incident to `S` survives in
`S ∪ T` whenever `T` contains its other endpoint. -/
theorem exists_incidence_sample (S : Finset V) : ∃ T : Finset V, T.card = S.card ∧
    S.card * (incidentEdges G S).card ≤ Fintype.card V * inside G (S ∪ T) := by
  by_cases hs : S.card = 0
  · exact ⟨S, rfl, by simp [hs]⟩
  let n := Fintype.card V
  let s := S.card
  let U := (univ : Finset V).powersetCard s
  let f := fun T : Finset V ↦ inside G (S ∪ T)
  let r := fun (e : Sym2 V) (T : Finset V) ↦ e.toFinset ⊆ S ∪ T
  let p := (n-1).choose (s-1)
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
  have hsn : s ≤ n := S.card_le_univ
  have hU : S ∈ U := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  obtain ⟨T, hT, hmax⟩ := U.exists_max_image f ⟨S,hU⟩
  have hl (e : Sym2 V) (he : e ∈ incidentEdges G S) : p ≤ (U.bipartiteAbove r e).card := by
    obtain ⟨v, hvS, hv⟩ := (mem_filter.mp he).2
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have hc := card_filter_powersetCard_subset ({w} : Finset V) univ s (subset_univ _) (by simpa)
    simp only [card_univ, card_singleton] at hc
    change (Fintype.card V - 1).choose (s-1) ≤ _
    rw [← hc]
    apply card_le_card
    intro R hR
    obtain ⟨hm, hw⟩ := mem_filter.mp hR
    apply mem_filter.mpr
    refine ⟨hm, ?_⟩
    change s(v,w).toFinset ⊆ S ∪ R
    simp only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_union_left _ hvS, mem_union_right _ (hw (mem_singleton_self _))⟩
  have hu (R : Finset V) (hR : R ∈ U) : ((incidentEdges G S).bipartiteBelow r R).card ≤ f T := by
    apply le_trans _ (hmax R hR)
    change _ ≤ inside G (S ∪ R)
    rw [inside_eq]
    exact card_le_card <| filter_subset_filter _ <| filter_subset _ _
  have count := card_mul_le_card_mul r hl hu
  have hc : n * p = U.card * s := by
    simpa only [n, p, U, card_powersetCard, card_univ, Nat.sub_add_cancel (show 1 ≤ n by omega),
      Nat.sub_add_cancel hs1] using Nat.add_one_mul_choose_eq (n-1) (s-1)
  have hpos : 0 < U.card := card_pos.mpr ⟨S,hU⟩
  refine ⟨T, (mem_powersetCard.mp hT).2, Nat.le_of_mul_le_mul_left ?_ hpos⟩
  change U.card * (s * _) ≤ U.card * (n * f T)
  calc
    _ = n * ((incidentEdges G S).card * p) := by rw [← mul_assoc, ← hc]; ac_rfl
    _ ≤ n * (U.card * f T) := Nat.mul_le_mul_left _ count
    _ = _ := by ac_rfl

open scoped Classical in
/-- Sharp form of the sampling estimate: `2*√2 = 2^(3/2)`. -/
theorem incidence_bound {q : ℝ} (hq : 0 ≤ q) (h : Hereditary G q) (S : Finset V) :
    ((incidentEdges G S).card : ℝ) ≤
      (2 * Real.sqrt 2) * q * Fintype.card V * Real.sqrt S.card := by
  by_cases hS : S.card = 0
  · have := card_eq_zero.mp hS
    simp [this, incidentEdges]
  obtain ⟨T, hT, hs⟩ := exists_incidence_sample G S
  have hcard : (S ∪ T).card ≤ 2*S.card := by have := card_union_le S T; omega
  have hs' : (S.card : ℝ) * (incidentEdges G S).card ≤ Fintype.card V * (inside G (S ∪ T) : ℝ) :=
    by exact_mod_cast hs
  have hrate : rate (2*S.card) = (2 * Real.sqrt 2) * S.card * Real.sqrt S.card := by
    simp only [rate, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  apply le_of_mul_le_mul_left (a := (S.card : ℝ)) _ (by exact_mod_cast Nat.pos_of_ne_zero hS)
  calc
    _ ≤ _ := hs'
    _ ≤ (Fintype.card V : ℝ) * (q * rate (2*S.card)) := by
      gcongr
      exact (h _).trans (mul_le_mul_of_nonneg_left (rate_mono hcard) hq)
    _ = _ := by rw [hrate]; ring

open scoped Classical in
/-- Each edge incident to `S` is counted once or twice by the degree sum on `S`. -/
lemma incidence_sandwich (S : Finset V) :
    (incidentEdges G S).card ≤ ∑ v ∈ S, G.degree v ∧
      ∑ v ∈ S, G.degree v ≤ 2 * (incidentEdges G S).card := by
  let I := incidentEdges G S
  let r := fun (v : V) (e : Sym2 V) ↦ v ∈ e
  have hrow (v : V) (hv : v ∈ S) : I.bipartiteAbove r v = G.incidenceFinset v := by
    rw [G.incidenceFinset_eq_filter]
    ext e
    simp only [bipartiteAbove, I, incidentEdges, mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, v, hv, h.2⟩, h.2⟩⟩
  have hsum : ∑ v ∈ S, G.degree v = ∑ e ∈ I, (S.bipartiteBelow r e).card := calc
    _ = ∑ v ∈ S, (I.bipartiteAbove r v).card := by
      apply sum_congr rfl; intro v hv; rw [hrow v hv, card_incidenceFinset_eq_degree]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  rw [hsum]
  constructor
  · calc
      _ = ∑ _e ∈ I, 1 := by simp [I]
      _ ≤ _ := by
        apply sum_le_sum; intro e he
        obtain ⟨v,hv,hve⟩ := (mem_filter.mp he).2
        exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv,hve⟩⟩
  · calc
      _ ≤ ∑ _e ∈ I, 2 := by
        apply sum_le_sum; intro e _
        have hsub : S.bipartiteBelow r e ⊆ e.toFinset :=
          fun v hv ↦ Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
        apply (card_le_card hsub).trans
        obtain ⟨x,y⟩ := e
        rw [Sym2.toFinset_mk_eq]; exact card_le_two
      _ = _ := by simp [I, mul_comm]

open scoped Classical in
/-- The vertices above a real degree threshold. -/
def high (d : ℝ) : Finset V := univ.filter fun v ↦ d < (G.degree v : ℝ)

/-- Clip at the absolute degree threshold `d`, retaining the same vertex set. -/
def clip (d : ℝ) : SimpleGraph V := G.deleteEdges (incidentEdges G (high G d) : Set (Sym2 V))

lemma clip_le (d : ℝ) : clip G d ≤ G := deleteEdges_le _

open scoped Classical in
lemma clip_degree {d : ℝ} (hd : 0 ≤ d) (v : V) : ((clip G d).degree v : ℝ) ≤ d := by
  by_cases hv : d < (G.degree v : ℝ)
  · have hiso : (clip G d).IsIsolated v := by
      intro w hw
      obtain ⟨hadj, hkeep⟩ := deleteEdges_adj.mp hw
      apply hkeep
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, v, mem_filter.mpr ⟨mem_univ _, hv⟩, Sym2.mem_mk_left _ _⟩
    simpa [hiso.degree_eq_zero] using hd
  · exact (show ((clip G d).degree v : ℝ) ≤ G.degree v by
      exact_mod_cast degree_le_of_le (v := v) (clip_le G d)).trans (le_of_not_gt hv)

open scoped Classical in
lemma clip_edge_count (d : ℝ) : (clip G d).edgeFinset.card + (incidentEdges G (high G d)).card =
    G.edgeFinset.card := by
  rw [clip, edgeFinset_deleteEdges]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

open scoped Classical in
/-- Absolute threshold version. Self-consistency of the incidence and degree
bounds gives a `1/d` loss, without first using a Markov bound on the high set. -/
theorem high_incidence_mul {q d : ℝ} (hq : 0 ≤ q) (h : Hereditary G q) (hd : 0 ≤ d) :
    d * (incidentEdges G (high G d)).card ≤ 16 * q^2 * (Fintype.card V : ℝ)^2 := by
  let S := high G d
  let m : ℝ := (incidentEdges G S).card
  let n : ℝ := Fintype.card V
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have h₁ : d * S.card ≤ 2 * m := calc
    _ = ∑ _v ∈ S, d := by simp [mul_comm]
    _ ≤ ∑ v ∈ S, (G.degree v : ℝ) := by
      apply sum_le_sum; intro v hv; exact (mem_filter.mp hv).2.le
    _ ≤ _ := by dsimp only [m]; exact_mod_cast (incidence_sandwich G S).2
  have h₂ := incidence_bound G hq h S
  have hs : m^2 ≤ 8 * q^2 * n^2 * S.card := calc
    _ ≤ ((2 * Real.sqrt 2) * q * n * Real.sqrt S.card)^2 :=
      (sq_le_sq₀ hm (by dsimp [n]; positivity)).mpr h₂
    _ = _ := by ring_nf; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg _ )]; ring
  change d*m ≤ 16*q^2*n^2
  rcases hm.eq_or_lt with hzero | hmpos
  · rw [← hzero, mul_zero]; positivity
  apply le_of_mul_le_mul_right (a := m) _ hmpos
  calc
    _ = d * m^2 := by ring
    _ ≤ d * (8 * q^2 * n^2 * S.card) := mul_le_mul_of_nonneg_left hs hd
    _ = (8*q^2*n^2) * (d*S.card) := by ring
    _ ≤ (8*q^2*n^2) * (2*m) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

open scoped Classical in
/-- Clipping at `A*√n` costs at most `(16 q²/A)*n√n` unordered edges. -/
theorem clip_loss {q A : ℝ} (hq : 0 ≤ q) (h : Hereditary G q) (hA : 0 ≤ A) :
    A * ((G.edgeFinset.card : ℝ) - (clip G (A * Real.sqrt (Fintype.card V))).edgeFinset.card) ≤
      16 * q^2 * rate (Fintype.card V) := by
  let n := Fintype.card V
  let d := A * Real.sqrt n
  let m : ℝ := (incidentEdges G (high G d)).card
  have he : ((clip G d).edgeFinset.card : ℝ) + m = G.edgeFinset.card := by
    dsimp only [m]; exact_mod_cast clip_edge_count G d
  change A * ((G.edgeFinset.card : ℝ) - (clip G d).edgeFinset.card) ≤ 16*q^2*rate n
  rw [show (G.edgeFinset.card : ℝ) - (clip G d).edgeFinset.card = m by linarith only [he]]
  by_cases hn : n = 0
  · have hi : m ≤ (2*Real.sqrt 2)*q*n*Real.sqrt (high G d).card := incidence_bound G hq h _
    simp only [hn, Nat.cast_zero, mul_zero, zero_mul] at hi
    have hm : m = 0 := le_antisymm hi (Nat.cast_nonneg _)
    simp [hm, hn]
  apply le_of_mul_le_mul_right (a := Real.sqrt n) _ (by positivity)
  calc
    _ = d*m := by dsimp [d]; ring
    _ ≤ 16*q^2*(n:ℝ)^2 := high_incidence_mul G hq h (by dsimp [d]; positivity)
    _ = 16*q^2*(n:ℝ)*(Real.sqrt n)^2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    _ = _ := by unfold rate; ring

open scoped Classical in
private lemma sup_edge_degree_cap (H : SimpleGraph V) {b : ℕ} {x y : V}
    (hc : ∀ v, H.degree v ≤ b) (hx : H.degree x < b) (hy : H.degree y < b) :
    ∀ v, (H ⊔ edge x y).degree v ≤ b := by
  intro v
  have step (a c : V) : (H ⊔ edge a c).degree a ≤ H.degree a + 1 := by
    have sub : (H ⊔ edge a c).neighborFinset a ⊆ insert c (H.neighborFinset a) := by
      intro w hw
      rcases (mem_neighborFinset _ _ _).mp hw with h | h
      · exact mem_insert_of_mem ((H.mem_neighborFinset a w).mpr h)
      · rw [edge_adj] at h
        rcases h.1 with h' | h' <;> simp_all
    exact (card_le_card sub).trans (card_insert_le _ _)
  rcases eq_or_ne v x with rfl | hx'
  · exact (step _ _).trans hx
  rcases eq_or_ne v y with rfl | hy'
  · exact (degree_le_of_le (v := v) (G := H ⊔ edge x v) (H := H ⊔ edge v x)
      (le_of_eq (congrArg (H ⊔ ·) (edge_comm x v)))).trans ((step v x).trans hy)
  apply le_trans _ (hc v)
  apply card_le_card
  intro w hw
  rcases (mem_neighborFinset _ _ _).mp hw with h | h
  · exact (H.mem_neighborFinset v w).mpr h
  · rw [edge_adj] at h
    exact False.elim <| h.1.elim (fun h' ↦ hx' h'.1) (fun h' ↦ hy' h'.1)

open scoped Classical in
/-- Deterministic degree-`b` thinning. A maximum-size `b`-bounded spanning
subgraph is inclusion-maximal, so its saturated vertices cover all missing edges.
No positivity assumption on `b`, nor any independence or concentration, is needed. -/
theorem exists_thinning (b : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, H.degree v ≤ b) ∧
      (b : ℝ) * G.edgeFinset.card ≤ (2 * Δ + b) * H.edgeFinset.card := by
  let P := fun H : SimpleGraph V ↦ H ≤ G ∧ ∀ v, H.degree v ≤ b
  let U := univ.filter P
  have hbot : (⊥ : SimpleGraph V) ∈ U := mem_filter.mpr ⟨mem_univ _, bot_le, by simp⟩
  obtain ⟨H, hH, hmax⟩ := U.exists_max_image (fun K ↦ K.edgeFinset.card) ⟨⊥, hbot⟩
  obtain ⟨hle, hc⟩ := (mem_filter.mp hH).2
  refine ⟨H, hle, hc, ?_⟩
  let S := univ.filter fun v ↦ H.degree v = b
  have hcover {x y : V} (hxy : G.Adj x y) (hmiss : ¬ H.Adj x y) : x ∈ S ∨ y ∈ S := by
    by_contra! hh
    have hx : H.degree x < b := lt_of_le_of_ne (hc x) (fun h ↦ hh.1 (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hy : H.degree y < b := lt_of_le_of_ne (hc y) (fun h ↦ hh.2 (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hP : P (H ⊔ edge x y) := by
      refine ⟨sup_le hle ((G.edge_le_iff).mpr (.inr hxy)), ?_⟩
      intro v
      convert! sup_edge_degree_cap H hc hx hy v
    have hm := hmax (H ⊔ edge x y) (mem_filter.mpr ⟨mem_univ _, hP⟩)
    have ha := H.card_edgeFinset_sup_edge hmiss hxy.ne
    have hmm : (H ⊔ edge x y).edgeFinset.card ≤ H.edgeFinset.card := by convert! hm
    omega
  have hsub : G.edgeFinset \ H.edgeFinset ⊆ incidentEdges G S := by
    intro e he
    obtain ⟨x,y⟩ := e
    obtain ⟨hG,hH⟩ := mem_sdiff.mp he
    rcases hcover (mem_edgeFinset.mp hG) (fun h ↦ hH (mem_edgeFinset.mpr h)) with hx | hy
    · exact mem_filter.mpr ⟨hG, x, hx, Sym2.mem_mk_left _ _⟩
    · exact mem_filter.mpr ⟨hG, y, hy, Sym2.mem_mk_right _ _⟩
  have hs : S.card * b ≤ 2 * H.edgeFinset.card := calc
    _ = ∑ v ∈ S, H.degree v := by
      rw [← sum_const_nat (m := b) (s := S) (f := fun v ↦ H.degree v) (fun v hv ↦ (mem_filter.mp hv).2)]
    _ ≤ ∑ v, H.degree v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := H.sum_degrees_eq_twice_card_edges
  have hcount := card_sdiff_add_card_eq_card (edgeFinset_mono hle)
  have hmiss := (card_le_card hsub).trans (incidence_sandwich G S).1
  have hm : (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + S.card * Δ := by
    have h₁ : G.edgeFinset.card ≤ H.edgeFinset.card + ∑ v ∈ S, G.degree v := by omega
    have h₂ : (∑ v ∈ S, (G.degree v : ℝ)) ≤ S.card * Δ := calc
      _ ≤ ∑ _v ∈ S, Δ := sum_le_sum fun v _ ↦ hg v
      _ = _ := by simp
    exact (show (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + ∑ v ∈ S, (G.degree v : ℝ) by
      exact_mod_cast h₁).trans (add_le_add_right h₂ _)
  have hs' : (S.card : ℝ) * b ≤ 2 * H.edgeFinset.card := by exact_mod_cast hs
  calc
    _ ≤ (b : ℝ) * (H.edgeFinset.card + S.card * Δ) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    _ = (b : ℝ) * H.edgeFinset.card + (S.card * b : ℝ) * Δ := by ring
    _ ≤ (b : ℝ) * H.edgeFinset.card + (2 * H.edgeFinset.card : ℝ) * Δ := by gcongr
    _ = _ := by ring

open scoped Classical in
/-- At an order *realizing* its hereditary ratio `q`, clip at `32q√n`, then
thin. The resulting cap is independent of `q`, not merely of the order. -/
theorem thin_record {D q : ℝ} (hD : 0 ≤ D) (hq : D+1 ≤ q) (hn : 0 < Fintype.card V)
    (h : Hereditary G q) (he : q * rate (Fintype.card V) ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, (H.degree v : ℝ) ≤ (D+1)*Real.sqrt (Fintype.card V)) ∧
      D * rate (Fintype.card V) ≤ 130 * H.edgeFinset.card := by
  let n := Fintype.card V
  let r := Real.sqrt n
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  let K := clip G (32*q*r)
  have hloss : (32*q) * ((G.edgeFinset.card : ℝ) - K.edgeFinset.card) ≤ 16*q^2*rate n :=
    clip_loss G hq0.le h (by positivity)
  have hl : 2*((G.edgeFinset.card : ℝ)-K.edgeFinset.card) ≤ q*rate n := by
    apply le_of_mul_le_mul_left (a := 16*q) _ (by positivity)
    nlinarith only [hloss]
  change q*rate n ≤ _ at he
  have hkeep : q*rate n ≤ 2*K.edgeFinset.card := by linarith only [hl,he]
  let b := ⌈D*r⌉₊
  have hceil : D*r ≤ (b : ℝ) := Nat.le_ceil _
  have hceil' : (b : ℝ) < D*r+1 := Nat.ceil_lt_add_one (mul_nonneg hD hr0.le)
  have hb : (b : ℝ) ≤ (D+1)*r := by linarith only [hr,hceil']
  have hbq := hb.trans (mul_le_mul_of_nonneg_right hq hr0.le)
  have hdeg : ∀ v, (K.degree v : ℝ) ≤ 32*q*r := clip_degree G (by positivity)
  obtain ⟨H, hHK, hcap, hthin⟩ := exists_thinning K b (by positivity) hdeg
  refine ⟨H, hHK.trans (clip_le G _), fun v ↦ (show (H.degree v : ℝ) ≤ b by
    exact_mod_cast hcap v).trans hb, ?_⟩
  have h₁ := mul_le_mul hceil hkeep (mul_nonneg hq0.le (rate_nonneg n)) (Nat.cast_nonneg _)
  have h₂ : (2*(32*q*r)+(b:ℝ))*H.edgeFinset.card ≤ (65*q*r)*H.edgeFinset.card :=
    mul_le_mul_of_nonneg_right (by linarith only [hbq]) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left (a := q*r) _ (mul_pos hq0 hr0)
  change q*r*(D*rate n) ≤ q*r*(130*H.edgeFinset.card)
  nlinarith only [h₁, hthin.trans h₂]

variable {W : Type*}

open scoped Classical in
/-- Uniform sharp upper bound at each *fixed* positive maximum-degree cap.
The large-order threshold may depend arbitrarily on both `A` and `ε`. -/
def CappedUpper (J : SimpleGraph W) (L : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    J.Free G → (∀ v, (G.degree v : ℝ) ≤ A*Real.sqrt n) →
      2*(G.edgeFinset.card : ℝ) ≤ (L+ε)*rate n

open scoped Classical in
private lemma extremal_zero (J : SimpleGraph W) : extremalNumber 0 J = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← Fintype.card_fin 0, extremalNumber_le_iff]
  intro G _ _
  simpa using G.card_edgeFinset_le_card_choose_two

open scoped Classical in
/-- Empty admissible families do not require a hypothesis on the forbidden graph:
a *positive* extremal number is always attained. -/
lemma exists_attaining_of_pos (J : SimpleGraph W) {n : ℕ} (hn : 0 < extremalNumber n J) :
    ∃ G : SimpleGraph (Fin n), J.Free G ∧ G.edgeFinset.card = extremalNumber n J := by
  have ht : extremalNumber n J - 1 < extremalNumber (Fintype.card (Fin n)) J := by
    rw [Fintype.card_fin]; omega
  obtain ⟨G, inst, hf, hgt⟩ := (lt_extremalNumber_iff _ _).mp ht
  refine ⟨G, hf, ?_⟩
  have hle := card_edgeFinset_le_extremalNumber hf
  rw [Fintype.card_fin] at hle
  have heq : G.edgeFinset.card = extremalNumber n J := by omega
  convert! heq

open scoped Classical in
/-- The fixed-cap bounds already imply a global hereditary three-halves upper
bound. Choose a record of the unrestricted extremal ratio on each finite initial
interval. Records before the fixed-cap threshold are absorbed by a finite sum;
any larger record would yield a forbidden density at one fixed cap. -/
theorem exists_global_bound (J : SimpleGraph W) {L : ℝ} (hL : 0 ≤ L) (hc : CappedUpper J L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (extremalNumber n J : ℝ) ≤ C * rate n := by
  let D : ℝ := 65*(L+2)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨N, hN⟩ := hc (D+1) (by positivity) 1 (by norm_num)
  let f := fun k ↦ (extremalNumber k J : ℝ) / rate k
  have hf (k : ℕ) : 0 ≤ f k := div_nonneg (Nat.cast_nonneg _) (rate_nonneg _)
  have hscale (k : ℕ) : f k * rate k = extremalNumber k J := by
    by_cases hk : k = 0
    · simp [f,hk,extremal_zero]
    exact div_mul_cancel₀ _ (rate_pos (Nat.pos_of_ne_zero hk)).ne'
  let C := (∑ i ∈ range (N+1), f i) + (D+1)
  have hC : D+1 ≤ C := le_add_of_nonneg_left (sum_nonneg fun i _ ↦ hf i)
  have hC0 : 0 < C := by linarith
  have hsmall (i : ℕ) (hi : i ≤ N) : f i ≤ C := by
    have hsum := single_le_sum (s := range (N+1)) (fun j _ ↦ hf j) (mem_range_succ_iff.mpr hi)
    dsimp [C]; linarith only [hsum,hD]
  refine ⟨C,hC0,fun n ↦ ?_⟩
  rw [← hscale n]
  apply mul_le_mul_of_nonneg_right _ (rate_nonneg _)
  obtain ⟨k, hk, hmax⟩ := (range (n+1)).exists_max_image f ⟨n, mem_range_succ_iff.mpr le_rfl⟩
  apply (hmax n (mem_range_succ_iff.mpr le_rfl)).trans
  by_contra! hbig
  have hkN : N < k := lt_of_not_ge fun hn ↦ hbig.not_ge (hsmall _ hn)
  have hk0 : 0 < k := by omega
  have hq : D+1 ≤ f k := hC.trans hbig.le
  have hpos : 0 < (extremalNumber k J : ℝ) := by
    rw [← hscale]; exact mul_pos (hC0.trans hbig) (rate_pos hk0)
  obtain ⟨G, hfree, heq⟩ := exists_attaining_of_pos J (n := k) (by exact_mod_cast hpos)
  have hh : Hereditary G (f k) := by
    apply hereditary_of_extremalNumber G hfree
    intro i hi
    rw [Fintype.card_fin] at hi
    rw [← hscale i]
    exact mul_le_mul_of_nonneg_right (hmax i (mem_range_succ_iff.mpr
      (hi.trans (mem_range_succ_iff.mp hk)))) (rate_nonneg i)
  have hreal : f k * rate (Fintype.card (Fin k)) ≤ G.edgeFinset.card := by
    rw [Fintype.card_fin, hscale, heq]
  obtain ⟨H, hle, hd, hl⟩ := thin_record G hD.le hq (by simpa) hh hreal
  simp only [Fintype.card_fin] at hd hl
  have hu := hN k hkN.le H (fun hj ↦ hfree (hj.trans_le hle)) hd
  dsimp only [D] at hl
  nlinarith only [hl,hu,rate_pos hk0]

open scoped Classical in
/-- A prescribed error budget for clipping, with a cap chosen before the host. -/
theorem clip_with_budget {C A δ : ℝ} (hC : 0 ≤ C) (h : Hereditary G C) (hA : 0 < A)
    (hδ : 16*C^2 ≤ A*δ) :
    (G.edgeFinset.card : ℝ) ≤ (clip G (A*Real.sqrt (Fintype.card V))).edgeFinset.card +
      δ*rate (Fintype.card V) := by
  have hl := clip_loss G hC h hA.le
  have he := mul_le_mul_of_nonneg_right hδ (rate_nonneg (Fintype.card V))
  apply le_of_mul_le_mul_left (a := A) _ hA
  nlinarith only [hl,he]

open scoped Classical in
/-- One fixed cap approximates *all* free graphs on *all* orders within an
arbitrarily prescribed additive unordered-edge error. -/
theorem exists_uniform_clip (J : SimpleGraph W) {C : ℝ} (hC : 0 < C)
    (hc : ∀ n, (extremalNumber n J : ℝ) ≤ C * rate n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), J.Free G →
      (G.edgeFinset.card : ℝ) ≤ (clip G (A*Real.sqrt n)).edgeFinset.card + δ*rate n := by
  let A := 16*C^2/δ
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A,hA,fun n G hf ↦ ?_⟩
  have hh := hereditary_of_extremalNumber G hf (q := C) (fun k _ ↦ hc k)
  have hu := clip_with_budget G hC.le hh hA
    (show 16*C^2 ≤ A*δ by rw [div_mul_cancel₀ _ hδ.ne'])
  have he : clip G (A*Real.sqrt (Fintype.card (Fin n))) = clip G (A*Real.sqrt n) := by
    rw [Fintype.card_fin]
  have hec := card_le_card (edgeFinset_mono he.le)
  have hec' : ((clip G (A*Real.sqrt (Fintype.card (Fin n)))).edgeFinset.card : ℝ) ≤
      (clip G (A*Real.sqrt n)).edgeFinset.card := by exact_mod_cast hec
  rw [show rate (Fintype.card (Fin n)) = rate n by rw [Fintype.card_fin]] at hu
  exact hu.trans (add_le_add_left hec' _)

open scoped Classical in
/-- The same leading ceiling holds without *any* degree restriction, expressed
in epsilon/threshold form rather than with a choice of little-o representative. -/
theorem uncapped_upper (J : SimpleGraph W) {L : ℝ} (hL : 0 ≤ L) (hc : CappedUpper J L) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      2 * (extremalNumber n J : ℝ) ≤ (L+ε)*rate n := by
  intro ε hε
  obtain ⟨C,hC,hglob⟩ := exists_global_bound J hL hc
  obtain ⟨A,hA,hclip⟩ := exists_uniform_clip J hC hglob (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := hc A hA (ε/2) (by positivity)
  refine ⟨N,fun n hn ↦ ?_⟩
  by_cases h0 : extremalNumber n J = 0
  · rw [h0,Nat.cast_zero,mul_zero]; exact mul_nonneg (by positivity) (rate_nonneg n)
  obtain ⟨G,hf,he⟩ := exists_attaining_of_pos J (Nat.pos_of_ne_zero h0)
  let H := clip G (A*Real.sqrt n)
  have hfree : J.Free H := fun hh ↦ hf (hh.trans_le (clip_le G _))
  have hcap : ∀ v, (H.degree v : ℝ) ≤ A*Real.sqrt n := clip_degree G (by positivity)
  have hu := hN n hn H hfree hcap
  have hl : (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + (ε/4)*rate n := hclip n G hf
  rw [← he]
  linarith only [hu,hl]

/-- Specialization to the `√8` ceiling for twice the edge count. -/
theorem uncapped_upper_sqrt_eight (J : SimpleGraph W) (hc : CappedUpper J (Real.sqrt 8)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      2 * (extremalNumber n J : ℝ) ≤ (Real.sqrt 8+ε)*rate n :=
  uncapped_upper J (Real.sqrt_nonneg _) hc

/-- Filter version phrased with the normalized extremal density. -/
theorem uncapped_upper_density (J : SimpleGraph W) {L : ℝ} (hL : 0 ≤ L) (hc : CappedUpper J L)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop,
      2*(extremalNumber n J : ℝ)/rate n ≤ L+ε := by
  obtain ⟨N,hN⟩ := uncapped_upper J hL hc ε hε
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_gt_atTop 0] with n hn hn0
  exact (div_le_iff₀ (rate_pos hn0)).mpr (hN n hn)

/- Near equality: a second clipping at a single fixed cap. -/

open scoped Classical in
/-- Raw degree-square sum. -/
def secondMoment : ℝ := ∑ v, (G.degree v : ℝ)^2

open scoped Classical in
/-- Unnormalized degree variance about an arbitrary target degree `m`. -/
def degreeVariance (m : ℝ) : ℝ := ∑ v, ((G.degree v : ℝ)-m)^2

open scoped Classical in
lemma degreeVariance_eq (m : ℝ) : degreeVariance G m =
    secondMoment G - 2*m*(2*G.edgeFinset.card) + Fintype.card V*m^2 := by
  have hh : ∑ v, (G.degree v : ℝ) = 2*G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [degreeVariance, secondMoment, sub_sq, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul]
  simp_rw [show ∀ v, 2*(G.degree v : ℝ)*m = (2*m)*(G.degree v : ℝ) by intro; ring,
    ← mul_sum, hh]

open scoped Classical in
/-- The finite near-equality implication of the cleaned capped energy estimate.
The square `((2e) - n*m)^2` yields the tangent for the second energy term. -/
theorem variance_of_energy {m err : ℝ} (hn : 0 < Fintype.card V)
    (h : secondMoment G + (2*(G.edgeFinset.card : ℝ))^2 / Fintype.card V ≤
      2 * Fintype.card V * m^2 + err) :
    degreeVariance G m ≤ err + 4*m*(Fintype.card V*m-2*G.edgeFinset.card) := by
  let n : ℝ := Fintype.card V
  let D : ℝ := 2*(G.edgeFinset.card : ℝ)
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  have ht : 2*m*D - n*m^2 ≤ D^2 / n := (le_div_iff₀ hn').mpr (by nlinarith only [sq_nonneg (D-n*m)])
  change secondMoment G + D^2/n ≤ 2*n*m^2+err at h
  rw [degreeVariance_eq]
  change secondMoment G - 2*m*D + n*m^2 ≤ err + 4*m*(n*m-D)
  linarith only [h,ht]

open scoped Classical in
/-- On `dᵥ > 2m` one has `m dᵥ ≤ 2(dᵥ-m)²`. Thus variance lets us
clip near-extremizers at the *fixed* multiple two of their target degree. -/
theorem clip_loss_of_variance {m : ℝ} (hm : 0 ≤ m) :
    m * ((G.edgeFinset.card : ℝ) - (clip G (2*m)).edgeFinset.card) ≤ 2 * degreeVariance G m := by
  let S := high G (2*m)
  have he : ((clip G (2*m)).edgeFinset.card : ℝ) + (incidentEdges G S).card = G.edgeFinset.card := by
    exact_mod_cast clip_edge_count G (2*m)
  have hrow : ((incidentEdges G S).card : ℝ) ≤ ∑ v ∈ S, (G.degree v : ℝ) := by
    exact_mod_cast (incidence_sandwich G S).1
  rw [show (G.edgeFinset.card : ℝ) - (clip G (2*m)).edgeFinset.card = (incidentEdges G S).card by
    linarith only [he]]
  calc
    _ ≤ m * (∑ v ∈ S, (G.degree v : ℝ)) := mul_le_mul_of_nonneg_left hrow hm
    _ = ∑ v ∈ S, m*(G.degree v : ℝ) := mul_sum ..
    _ ≤ ∑ v ∈ S, 2*((G.degree v : ℝ)-m)^2 := by
      apply sum_le_sum; intro v hv
      have hd : 2*m < (G.degree v : ℝ) := (mem_filter.mp hv).2
      nlinarith only [mul_nonneg (show 0 ≤ 2*(G.degree v : ℝ)-m by linarith)
        (sub_nonneg.mpr hd.le)]
    _ ≤ ∑ v, 2*((G.degree v : ℝ)-m)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by rw [← mul_sum,degreeVariance]

open scoped Classical in
/-- Hypothesis delivered by the capped energy argument (f45 §§2–3). The
cleanup and its threshold may depend on the cap. This hypothesis is NOT needed
for `uncapped_upper`. At `L=√8` the coefficient `2L²` here is 16. -/
def CappedEnergyCleanup (J : SimpleGraph W) (L : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    J.Free G → (∀ v, (G.degree v : ℝ) ≤ A*Real.sqrt n) →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧
        (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + δ*rate n ∧
        secondMoment H + (2*(H.edgeFinset.card : ℝ))^2 / n ≤ (2*L^2+δ)*(n:ℝ)^2

open scoped Classical in
/-- For every normalized edge-loss budget there is a near-equality tolerance
and a large-order threshold such that a subgraph at the single cap `2L√n`
attains the budget. Taking these quantifiers in order avoids applying a
nonuniform fixed-cap estimate with a growing cap. -/
theorem near_fixed_cap (J : SimpleGraph W) {L : ℝ} (hL : 0 < L) (hc : CappedUpper J L)
    (hclean : CappedEnergyCleanup J L) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      J.Free G → (L-δ)*rate n ≤ 2*G.edgeFinset.card →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ v, (H.degree v : ℝ) ≤ (2*L)*Real.sqrt n) ∧
          (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + ε*rate n := by
  let δ := L*ε / (42*L+2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : (42*L+2)*δ = L*ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨C,hC,hglob⟩ := exists_global_bound J hL.le hc
  obtain ⟨A,hA,hclip⟩ := exists_uniform_clip J hC hglob δ hδ
  obtain ⟨N,hN⟩ := hclean A hA δ hδ
  refine ⟨δ,hδ,max N 1,fun n hn G hf hnear ↦ ?_⟩
  let m := L*Real.sqrt n
  have hn0 : 0 < n := le_trans (le_max_right _ _) hn
  have hm : 0 < m := by dsimp [m]; positivity
  have hnm : (n:ℝ)*m = L*rate n := by unfold m rate; ring
  have hmr : m*rate n = L*(n:ℝ)^2 := by
    calc
      _ = L*n*(Real.sqrt n)^2 := by unfold m rate; ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hms : (n:ℝ)*m^2 = L^2*(n:ℝ)^2 := by
    dsimp only [m]; rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  let K := clip G (A*Real.sqrt n)
  have hK : K ≤ G := clip_le G _
  have hKdeg : ∀ v, (K.degree v : ℝ) ≤ A*Real.sqrt n := clip_degree G (by positivity)
  obtain ⟨F, hFK, hcost, hE⟩ := hN n ((le_max_left _ 1).trans hn) K (fun h ↦ hf (h.trans_le hK)) hKdeg
  have hcost₀ : (G.edgeFinset.card : ℝ) ≤ K.edgeFinset.card + δ*rate n := hclip n G hf
  have hloss : (G.edgeFinset.card : ℝ) - F.edgeFinset.card ≤ 2*δ*rate n := by linarith only [hcost₀,hcost]
  have hdef : (n:ℝ)*m - 2*F.edgeFinset.card ≤ 5*δ*rate n := by linarith only [hloss,hnear,hnm]
  have hv := variance_of_energy F (m := m) (err := δ*(n:ℝ)^2) (by simpa only [Fintype.card_fin])
    (by rw [Fintype.card_fin]; nlinarith only [hE,hms])
  rw [Fintype.card_fin] at hv
  have hv' : degreeVariance F m ≤ (1+20*L)*δ*(n:ℝ)^2 := calc
    _ ≤ δ*(n:ℝ)^2 + 4*m*(5*δ*rate n) := hv.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hdef (by positivity)) _)
    _ = _ := by linear_combination (20*δ)*hmr
  let H := clip F (2*m)
  refine ⟨H, (clip_le F _).trans (hFK.trans hK), fun v ↦ ?_, ?_⟩
  · have hu : (H.degree v : ℝ) ≤ 2*m := clip_degree F (by positivity) _
    simpa only [m,mul_assoc] using hu
  have htail : m*((F.edgeFinset.card : ℝ) - H.edgeFinset.card) ≤ 2*degreeVariance F m :=
    clip_loss_of_variance F hm.le
  have ht : m*((G.edgeFinset.card : ℝ)-H.edgeFinset.card) ≤ m*(ε*rate n) := calc
    _ = m*((G.edgeFinset.card : ℝ)-F.edgeFinset.card) + m*((F.edgeFinset.card : ℝ)-H.edgeFinset.card) := by ring
    _ ≤ m*(2*δ*rate n) + 2*((1+20*L)*δ*(n:ℝ)^2) := add_le_add
      (mul_le_mul_of_nonneg_left hloss hm.le) (htail.trans (by gcongr))
    _ = (42*L+2)*δ*(n:ℝ)^2 := by linear_combination (2*δ)*hmr
    _ = _ := by rw [hδε]; linear_combination -ε*hmr
  linarith only [le_of_mul_le_mul_left ht hm]

open scoped Classical in
/-- Best degree-capped spanning subgraph (only finiteness is used). -/
lemma exists_best_capped {d : ℝ} (hd : 0 ≤ d) : ∃ H : SimpleGraph V, H ≤ G ∧
    (∀ v, (H.degree v : ℝ) ≤ d) ∧ ∀ K : SimpleGraph V, K ≤ G →
      (∀ v, (K.degree v : ℝ) ≤ d) → K.edgeFinset.card ≤ H.edgeFinset.card := by
  let P := fun H : SimpleGraph V ↦ H ≤ G ∧ ∀ v, (H.degree v : ℝ) ≤ d
  let U := univ.filter P
  have hbot : (⊥ : SimpleGraph V) ∈ U := mem_filter.mpr ⟨mem_univ _, bot_le, fun v ↦ by simpa using hd⟩
  obtain ⟨H, hH, hmax⟩ := U.exists_max_image (fun K ↦ K.edgeFinset.card) ⟨⊥,hbot⟩
  obtain ⟨hle,hcap⟩ := (mem_filter.mp hH).2
  exact ⟨H,hle,hcap,fun K hKG hdK ↦ hmax K (mem_filter.mpr ⟨mem_univ _, hKG,hdK⟩)⟩

open Filter
open scoped Topology

open scoped Classical in
/-- A full sequence form of cap removal at near equality. The *same* choice of
`H i` works for every error budget: choose a maximum-size subgraph at the fixed
cap, then apply `near_fixed_cap` separately at each budget. -/
theorem near_sequence_fixed_cap (J : SimpleGraph W) {L : ℝ} (hL : 0 < L) (hc : CappedUpper J L)
    (hclean : CappedEnergyCleanup J L) (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hf : ∀ i, J.Free (G i))
    (hnear : Tendsto (fun i ↦ 2*((G i).edgeFinset.card : ℝ)/rate (n i)) atTop (𝓝 L)) :
    ∃ H : (i : ℕ) → SimpleGraph (Fin (n i)), (∀ i, H i ≤ G i) ∧
      (∀ i v, ((H i).degree v : ℝ) ≤ (2*L)*Real.sqrt (n i)) ∧
      Tendsto (fun i ↦ (((G i).edgeFinset.card : ℝ)-(H i).edgeFinset.card)/rate (n i)) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ 2*((H i).edgeFinset.card : ℝ)/rate (n i)) atTop (𝓝 L) := by
  choose H hH hcap hbest using fun i ↦ exists_best_capped (G i) (d := (2*L)*Real.sqrt (n i)) (by positivity)
  let loss := fun i ↦ (((G i).edgeFinset.card : ℝ)-(H i).edgeFinset.card)/rate (n i)
  have hnon (i : ℕ) : 0 ≤ loss i := div_nonneg (sub_nonneg.mpr (by
    exact_mod_cast card_le_card (edgeFinset_mono (hH i)))) (rate_nonneg _)
  have ht : Tendsto loss atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha ↦ Eventually.of_forall fun i ↦ ha.trans_le (hnon i), fun ε hε ↦ ?_⟩
    obtain ⟨δ,hδ,N,hN⟩ := near_fixed_cap J hL hc hclean (ε/2) (by positivity)
    have hnear' := (tendsto_order.mp hnear).1 (L-δ) (by linarith)
    filter_upwards [hn.eventually_ge_atTop N, hn.eventually_gt_atTop 0, hnear'] with i hi hi0 hdi
    have hrate := rate_pos hi0
    obtain ⟨F,hle,hd,hcst⟩ := hN (n i) hi (G i) (hf i) ((le_div_iff₀ hrate).mp hdi.le)
    have hmax : (F.edgeFinset.card : ℝ) ≤ (H i).edgeFinset.card := by exact_mod_cast hbest i F hle hd
    apply lt_of_le_of_lt (b := ε/2) _ (by linarith)
    apply (div_le_iff₀ hrate).mpr
    linarith only [hcst,hmax]
  refine ⟨H,hH,hcap,ht,?_⟩
  have hlim := hnear.sub ((tendsto_const_nhds (x := (2:ℝ))).mul ht)
  rw [mul_zero,sub_zero] at hlim
  apply Tendsto.congr _ hlim
  intro i; dsimp [loss]; ring

end E713.CapClip
