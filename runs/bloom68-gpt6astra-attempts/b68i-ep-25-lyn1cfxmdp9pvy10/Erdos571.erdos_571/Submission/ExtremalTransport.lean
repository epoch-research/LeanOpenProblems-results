import Submission.RootedGraph
import Submission.ExtremalBounds

/-!
# Relabelling and padding extremal constructions

Finite graphs can be relabelled on `Fin` without changing their extremal
numbers. Adding isolated vertices preserves freeness when the forbidden graph
has no isolated vertices. These facts let finite constructions on arbitrary
vertex types supply lower bounds at every larger order.
-/

namespace Erdos571Proof

open SimpleGraph Filter

section Relabelling

variable {V W : Type*} {H : SimpleGraph V} {J : SimpleGraph W} {β : ℝ}

/-- Extremal upper bounds are invariant under graph isomorphism. -/
theorem hasExtremalUpper_iff_of_iso (e : H ≃g J) :
    HasExtremalUpper H β ↔ HasExtremalUpper J β :=
  ⟨HasExtremalUpper.of_isContained ⟨e.symm.toCopy⟩,
    HasExtremalUpper.of_isContained ⟨e.toCopy⟩⟩

/-- Extremal lower bounds are invariant under graph isomorphism. -/
theorem hasExtremalLower_iff_of_iso (e : H ≃g J) :
    HasExtremalLower H β ↔ HasExtremalLower J β :=
  ⟨HasExtremalLower.of_isContained ⟨e.toCopy⟩,
    HasExtremalLower.of_isContained ⟨e.symm.toCopy⟩⟩

/-- Two-sided extremal asymptotics are invariant under graph isomorphism. -/
theorem isTheta_extremalNumber_iff_of_iso (e : H ≃g J) :
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ) ^ β) ↔
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n J : ℝ)) (fun n : ℕ => (n : ℝ) ^ β) := by
  simp only [extremalNumber_congr_right e]

variable [Fintype V]

/-- Relabel an arbitrary finite graph on the initial segment of the same size. -/
noncomputable def graphToFin (H : SimpleGraph V) : SimpleGraph (Fin (Fintype.card V)) :=
  H.map (Fintype.equivFin V)

/-- The canonical relabelling is a graph isomorphism. -/
noncomputable def graphToFinIso (H : SimpleGraph V) : H ≃g graphToFin H :=
  SimpleGraph.Iso.map (Fintype.equivFin V) H

@[simp]
theorem graphToFin_extremalNumber (H : SimpleGraph V) (n : ℕ) :
    extremalNumber n (graphToFin H) = extremalNumber n H :=
  extremalNumber_congr_right (graphToFinIso H).symm

@[simp]
theorem graphToFin_isBipartite_iff : (graphToFin H).IsBipartite ↔ H.IsBipartite :=
  ⟨fun h => h.of_hom (graphToFinIso H).toHom,
    fun h => h.of_hom (graphToFinIso H).symm.toHom⟩

theorem graphToFin_isBipartite (h : H.IsBipartite) : (graphToFin H).IsBipartite :=
  graphToFin_isBipartite_iff.mpr h

theorem HasExtremalUpper.toFin (h : HasExtremalUpper H β) :
    HasExtremalUpper (graphToFin H) β :=
  (hasExtremalUpper_iff_of_iso (graphToFinIso H)).mp h

theorem HasExtremalLower.toFin (h : HasExtremalLower H β) :
    HasExtremalLower (graphToFin H) β :=
  (hasExtremalLower_iff_of_iso (graphToFinIso H)).mp h

theorem isTheta_extremalNumber_toFin
    (h : Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ) ^ β)) :
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n (graphToFin H) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ β) := by
  simpa only [graphToFin_extremalNumber] using h

/-- Package arbitrary finite bipartite witnesses in the vertex convention of
Erdős 571. -/
theorem exists_fin_graph_of_isTheta (hB : H.IsBipartite)
    (hΘ : Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ) ^ β)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ β) :=
  ⟨Fintype.card V, graphToFin H, graphToFin_isBipartite hB,
    isTheta_extremalNumber_toFin hΘ⟩

/-- The upper/lower-bound version of finite-vertex transport. -/
theorem exists_fin_graph_of_extremal_bounds (hB : H.IsBipartite)
    (hU : HasExtremalUpper H β) (hL : HasExtremalLower H β) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ β) :=
  exists_fin_graph_of_isTheta hB (isTheta_of_extremal_bounds hU hL)

end Relabelling

section Padding

variable {A V W : Type*} {H : SimpleGraph A} {G : SimpleGraph V}

/-- Every vertex is incident with an edge. This is the precise hypothesis needed
when padding a host by isolated vertices. -/
def NoIsolates (H : SimpleGraph A) : Prop := ∀ v, ∃ w, H.Adj v w

theorem noIsolates_of_connected [Nontrivial A] (h : H.Connected) : NoIsolates H :=
  h.preconnected.exists_adj_of_nontrivial

/-- Connectedness and the presence of an edge also suffice. -/
theorem noIsolates_of_connected_of_ne_bot (h : H.Connected) (he : H ≠ ⊥) :
    NoIsolates H := by
  obtain ⟨v, w, hvw⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp he
  let : Nontrivial A := hvw.nontrivial
  exact noIsolates_of_connected h

/-- A connected rooted graph with both kinds of vertex has no isolated vertices. -/
theorem RootedGraph.noIsolates_of_connected {R U : Type*} [Nonempty R] [Nonempty U]
    (F : RootedGraph R U) (h : F.graph.Connected) : NoIsolates F.graph := by
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨u⟩ := ‹Nonempty U›
  let : Nontrivial (R ⊕ U) := ⟨⟨.inl r, .inr u, by simp⟩⟩
  exact Erdos571Proof.noIsolates_of_connected h

/-- Every positive power of a connected rooted graph with roots and nonroots
has no isolated vertices, as required by the padding theorem. -/
theorem RootedGraph.power_noIsolates {R U : Type*} [Nonempty R] [Nonempty U]
    (F : RootedGraph R U) {t : ℕ} (ht : 0 < t) (h : F.graph.Connected) :
    NoIsolates (F.power t).graph := by
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact (F.power t).noIsolates_of_connected (F.power_connected ht h)

/-- A copy of a graph without isolated vertices in a mapped graph lies entirely
in the image of the vertex injection. -/
theorem isContained_map_iff_of_noIsolates (hH : NoIsolates H) (f : V ↪ W) :
    H.IsContained (G.map f) ↔ H.IsContained G := by
  constructor
  · rintro ⟨c⟩
    have hrange : ∀ v, ∃ x, f x = c v := by
      intro v
      obtain ⟨w, hvw⟩ := hH v
      obtain ⟨x, y, hxy, hx, hy⟩ :=
        (SimpleGraph.map_adj f G _ _).mp (c.toHom.map_adj hvw)
      exact ⟨x, hx⟩
    choose g hg using hrange
    refine ⟨{
      toHom := { toFun := g, map_rel' := ?_ }
      injective' := ?_ }⟩
    · intro a b hab
      have h := c.toHom.map_adj hab
      change (G.map f).Adj (c a) (c b) at h
      rw [← hg a, ← hg b] at h
      exact SimpleGraph.map_adj_apply.mp h
    · intro a b hab
      change g a = g b at hab
      apply c.injective
      change c a = c b
      rw [← hg a, ← hg b, hab]
  · rintro ⟨c⟩
    exact ⟨(SimpleGraph.Embedding.map f G).toCopy.comp c⟩

/-- Adding isolated vertices preserves freeness for a forbidden graph with no
isolated vertices. -/
theorem free_map_iff_of_noIsolates (hH : NoIsolates H) (f : V ↪ W) :
    H.Free (G.map f) ↔ H.Free G :=
  not_congr (isContained_map_iff_of_noIsolates hH f)

open scoped Classical in
/-- Pad a finite free host to any larger order without changing its edge count. -/
theorem exists_free_graph_on_fin_of_card_le [Fintype V]
    (hH : NoIsolates H) (G : SimpleGraph V) (hfree : H.Free G)
    {n : ℕ} (hn : Fintype.card V ≤ n) :
    ∃ G' : SimpleGraph (Fin n), H.Free G' ∧ G'.edgeFinset.card = G.edgeFinset.card := by
  let f : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨G.map f, (free_map_iff_of_noIsolates hH f).mpr hfree, ?_⟩
  simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
    SimpleGraph.card_edgeFinset_map f G

/-- The resulting lower bound at an arbitrary larger order. -/
theorem card_edgeFinset_le_extremalNumber_of_card_le [Fintype V]
    (hH : NoIsolates H) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : H.Free G) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  classical
  obtain ⟨G', hfree', hcard⟩ := exists_free_graph_on_fin_of_card_le hH G hfree hn
  calc
    G.edgeFinset.card = G'.edgeFinset.card := by
      simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hcard.symm
    _ ≤ extremalNumber n H := by
      simpa only [Fintype.card_fin] using SimpleGraph.card_edgeFinset_le_extremalNumber hfree'

/-- Instance-independent padding, useful for finite algebraic constructions. -/
theorem exists_free_graph_on_fin_of_natCard_le [Finite V]
    (hH : NoIsolates H) (G : SimpleGraph V) (hfree : H.Free G)
    {n : ℕ} (hn : Nat.card V ≤ n) :
    ∃ G' : SimpleGraph (Fin n), H.Free G' ∧ Nat.card G'.edgeSet = Nat.card G.edgeSet := by
  classical
  let := Fintype.ofFinite V
  have hn' : Fintype.card V ≤ n := by simpa only [Nat.card_eq_fintype_card] using hn
  obtain ⟨G', hfree', hcard⟩ := exists_free_graph_on_fin_of_card_le hH G hfree hn'
  exact ⟨G', hfree', by simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using hcard⟩

/-- The instance-independent edge-count version of the padding lower bound. -/
theorem natCard_edges_le_extremalNumber_of_natCard_le [Finite V]
    (hH : NoIsolates H) (G : SimpleGraph V) (hfree : H.Free G)
    {n : ℕ} (hn : Nat.card V ≤ n) : Nat.card G.edgeSet ≤ extremalNumber n H := by
  classical
  let := Fintype.ofFinite V
  have hn' : Fintype.card V ≤ n := by simpa only [Nat.card_eq_fintype_card] using hn
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using
    card_edgeFinset_le_extremalNumber_of_card_le hH G hfree hn'

/-- For a forbidden graph without isolated vertices, extremal numbers are
monotone in the host order. -/
theorem extremalNumber_mono_of_noIsolates (hH : NoIsolates H) :
    Monotone (fun n => extremalNumber n H) := by
  intro m n hmn
  have h := (extremalNumber_le_iff (V := Fin m) H (extremalNumber n H)).mpr (by
    intro G instG hfree
    exact card_edgeFinset_le_extremalNumber_of_card_le hH G hfree (by simpa using hmn))
  simpa only [Fintype.card_fin] using h

end Padding

section LowerInterpolation

variable {A : Type*} {H : SimpleGraph A}

/-- Lower bounds on a geometric sequence of orders imply an eventual lower
bound at every order. Padding is encoded by extremal-number monotonicity; the
constant loses only the factor `r ^ β` between consecutive orders. -/
theorem HasExtremalLower.of_geometric_subsequence (hH : NoIsolates H)
    {s r : ℕ} (hs : 0 < s) (hr : 1 < r) {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (M : ℕ) (hbound : ∀ m : ℕ, M ≤ m →
      c * ((s * r ^ m : ℕ) : ℝ) ^ β ≤ (extremalNumber (s * r ^ m) H : ℝ)) :
    HasExtremalLower H β := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrpow : 0 < (r : ℝ) ^ β := Real.rpow_pos_of_pos hrpos β
  refine ⟨c / (r : ℝ) ^ β, div_pos hc hrpow, s * r ^ M, ?_⟩
  intro n hn
  have hM : r ^ M ≤ n / s :=
    (Nat.le_div_iff_mul_le hs).mpr (by simpa only [Nat.mul_comm] using hn)
  have hnpos : 0 < n / s := (pow_pos (by omega : 0 < r) M).trans_le hM
  let m := Nat.log r (n / s)
  have hm : M ≤ m := Nat.le_log_of_pow_le hr hM
  have hqn : s * r ^ m ≤ n := by
    have hpow := Nat.pow_log_le_self r hnpos.ne'
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hs).mp hpow
  have hnq : n ≤ r * (s * r ^ m) := by
    have hlt := Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self hr (n / s)) hs
    have hlt' : n < r * (s * r ^ m) := by
      simpa only [m, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hlt
    exact hlt'.le
  have hnq' : (n : ℝ) ≤ (r : ℝ) * ((s * r ^ m : ℕ) : ℝ) := by exact_mod_cast hnq
  have hpow : (n : ℝ) ^ β ≤ (r : ℝ) ^ β * ((s * r ^ m : ℕ) : ℝ) ^ β := by
    calc
      _ ≤ ((r : ℝ) * ((s * r ^ m : ℕ) : ℝ)) ^ β :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hnq' hβ
      _ = _ := Real.mul_rpow hrpos.le (Nat.cast_nonneg _)
  calc
    c / (r : ℝ) ^ β * (n : ℝ) ^ β ≤
        c / (r : ℝ) ^ β * ((r : ℝ) ^ β * ((s * r ^ m : ℕ) : ℝ) ^ β) :=
      mul_le_mul_of_nonneg_left hpow (div_pos hc hrpow).le
    _ = c * ((s * r ^ m : ℕ) : ℝ) ^ β := by field_simp
    _ ≤ (extremalNumber (s * r ^ m) H : ℝ) := hbound m hm
    _ ≤ (extremalNumber n H : ℝ) :=
      Nat.cast_le.mpr (extremalNumber_mono_of_noIsolates hH hqn)

/-- The sequence of host orders arising from binary finite fields. After
padding, lower bounds at `2 * (2 ^ m) ^ b` suffice for all sufficiently large
orders. -/
theorem HasExtremalLower.of_binary_subsequence (hH : NoIsolates H)
    {b : ℕ} (hb : 0 < b) {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (M : ℕ) (hbound : ∀ m : ℕ, M ≤ m →
      c * ((2 * (2 ^ m) ^ b : ℕ) : ℝ) ^ β ≤
        (extremalNumber (2 * (2 ^ m) ^ b) H : ℝ)) : HasExtremalLower H β := by
  apply HasExtremalLower.of_geometric_subsequence hH (s := 2) (r := 2 ^ b)
    (by decide) (Nat.one_lt_pow hb.ne' (by decide)) hβ hc M
  intro m hm
  have heq : 2 * (2 ^ b) ^ m = 2 * (2 ^ m) ^ b := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm b m]
  simpa only [heq] using hbound m hm

end LowerInterpolation

section ElementaryBounds

variable {A : Type*}

/-- A uniform quadratic bound, including orders zero and one. -/
theorem extremalNumber_le_sq (H : SimpleGraph A) (n : ℕ) :
    extremalNumber n H ≤ n ^ 2 := by
  classical
  have h := (extremalNumber_le_iff (V := Fin n) H (n ^ 2)).mpr (by
    intro G instG hfree
    exact G.card_edgeFinset_le_card_choose_two.trans (by simpa using Nat.choose_le_pow n 2))
  simpa only [Fintype.card_fin] using h

@[simp]
theorem extremalNumber_zero (H : SimpleGraph A) : extremalNumber 0 H = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using extremalNumber_le_sq H 0)

/-- An eventual upper bound at a positive exponent extends to every order.
The enlargement of the constant also covers the empty host. -/
theorem HasExtremalUpper.of_eventual_bound (H : SimpleGraph A) {β C : ℝ}
    (hβ : 0 < β) (hC : 0 < C) (N : ℕ)
    (hbound : ∀ n : ℕ, N ≤ n → (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ β) :
    HasExtremalUpper H β := by
  refine ⟨C + (N : ℝ) ^ 2 + 1, by positivity, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hbound n hn).trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (N : ℝ)])
      (Real.rpow_nonneg (Nat.cast_nonneg n) β))
  · by_cases hn0 : n = 0
    · subst n
      simp [Real.zero_rpow hβ.ne']
    · have he : (extremalNumber n H : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast extremalNumber_le_sq H n
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ.le
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      calc
        _ ≤ (n : ℝ) ^ 2 := he
        _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnN 2
        _ ≤ C + (N : ℝ) ^ 2 + 1 := by linarith
        _ ≤ (C + (N : ℝ) ^ 2 + 1) * (n : ℝ) ^ β :=
          le_mul_of_one_le_right (by positivity) hpow

end ElementaryBounds

end Erdos571Proof
