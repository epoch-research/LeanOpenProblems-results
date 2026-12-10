import Submission.Proof.CleanupPeeling
import Submission.Proof.CleanupForest
import Submission.Proof.SubdivisionForcing

/-! # Qualitative forcing without any host minimum-degree premise
The fixed linear peeling bill is absorbed before applying the locally rebuilt
R118 endpoint. The original carrier, original order, all isolates, named
covering shores, and original maximum-degree cap are retained throughout.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype
namespace Cleanup
universe u v w

/-- Branches have side true, subdivision witnesses have side false. -/
def branchSide {t : ℕ} : Fin t ⊕ Subdivision.ProperPair t → Bool
  | .inl _ => true
  | .inr _ => false

/-- Every vertex of the forced full one-subdivision is nonisolated. This also
puts isolated vertices of a smaller core into the high-degree host support. -/
lemma subdivision_no_isolates (t : ℕ) (ht : 2 ≤ t)
    (x : Fin t ⊕ Subdivision.ProperPair t) :
    ∃ y, (Subdivision.SubdivisionKt t).Adj x y := by
  classical
  cases x with
  | inl i =>
    have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
    obtain ⟨j, hj⟩ := exists_ne i
    let p : Subdivision.ProperPair t := ⟨{i,j}, by simp [hj.symm]⟩
    exact ⟨.inr p, by simp [p]⟩
  | inr p =>
    obtain ⟨i, hi⟩ := card_pos.mp (by rw [p.property]; decide : 0 < p.val.card)
    exact ⟨.inl i, hi⟩

/-- Explicit eventual absorption of any fixed linear bill. -/
lemma linear_bill_absorption (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (k : ℝ) * n ≤ (c / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨N, hN, hs⟩ := Subdivision.exists_order_sqrt_gt (2 * (k : ℝ) / c)
  refine ⟨N, hN, ?_⟩
  intro n hn
  have hk : (k : ℝ) ≤ (c / 2) * Real.sqrt n := by
    have := (div_lt_iff₀ hc).mp (hs n hn)
    nlinarith
  rw [Subdivision.rpow_three_halves (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hk (show (0 : ℝ) ≤ n by positivity)]

/-- **Generic mandatory endpoint.** The core may be ANY ordinary subgraph of
`S(K_t)`, even with isolated core vertices. A literal pendant plan is attached
at arbitrary core/earlier vertices. The threshold depends only on that fixed
finite data and `c,D`, never on the host. There is NO minimum-degree premise.
The core shore is pulled back from the actual subdivision embedding. -/
theorem core_forest_forcing {β : Type u} [Finite β]
    (H : SimpleGraph β) (t : ℕ) (ht : 3 ≤ t)
    (e : H.Copy (Subdivision.SubdivisionKt t)) {m : ℕ} (P : ForestPlan β m)
    (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ N : ℕ, ∀ (α : Type v) [Finite α] (G : SimpleGraph α) (U V : Set α),
      G.IsBipartiteWith U V → U ∪ V = Set.univ → N ≤ Nat.card α →
      c * (Nat.card α : ℝ) ^ (3 / 2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
      (∀ x, (Nat.card (G.neighborSet x) : ℝ) ≤ D * Real.sqrt (Nat.card α)) →
      ∃ f : (forestGraph H P).Copy G,
        Respects (forestSide (branchSide ∘ e) P) U V f := by
  classical
  let := Fintype.ofFinite β
  let k := Fintype.card β + m
  obtain ⟨N₀, hN₀⟩ := Subdivision.prescribed_shore_subdivision_forcing.{v}
    t ht (c/2) D (half_pos hc) hD
  obtain ⟨N₁, _hN₁, hN₁⟩ := linear_bill_absorption k c hc
  refine ⟨max N₀ N₁, ?_⟩
  intro α _ G U V hUV hcover hn hedge hcap
  let := Fintype.ofFinite α
  let J := peeled G k
  have hJG : J ≤ G := peeled_le G k
  have hJU : J.IsBipartiteWith U V :=
    ⟨hUV.disjoint, fun _ _ h => hUV.mem_of_adj (hJG h)⟩
  have hJcap : ∀ x, (Nat.card (J.neighborSet x) : ℝ) ≤ D * Real.sqrt (Nat.card α) := by
    intro x
    have hdeg : Nat.card (J.neighborSet x) ≤ Nat.card (G.neighborSet x) := by
      simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] using
        peeled_degree_le G k x
    exact (by exact_mod_cast hdeg : (Nat.card (J.neighborSet x) : ℝ) ≤
      Nat.card (G.neighborSet x)).trans (hcap x)
  have hlin := hN₁ (Nat.card α) ((le_max_right _ _).trans hn)
  have hlossN : Nat.card G.edgeSet ≤ Nat.card J.edgeSet + k * Nat.card α := by
    have hloss := (peeled_loss G k).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (Fintype.card α) (Nat.sub_le k 1)) _)
    simpa only [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card] using hloss
  have hlossR : (Nat.card G.edgeSet : ℝ) ≤ (Nat.card J.edgeSet : ℝ) + (k : ℝ) * Nat.card α := by
    exact_mod_cast hlossN
  have hJedge : (c/2) * (Nat.card α : ℝ) ^ (3/2 : ℝ) ≤ (Nat.card J.edgeSet : ℝ) := by
    linarith
  obtain ⟨b, hbU, hbV, _hbnot⟩ := hN₀ α J U V hJU hcover
    ((le_max_left _ _).trans hn) hJedge hJcap
  let f := b.comp e
  have hfs : Respects (branchSide ∘ e) U V f := by
    intro x
    cases he : e x with
    | inl i => simpa [f, Function.comp_def, he, branchSide] using hbU i
    | inr p => simpa [f, Function.comp_def, he, branchSide] using hbV p
  have hcore : ∀ x, f x ∈ J.support := by
    intro x
    obtain ⟨y, hy⟩ := subdivision_no_isolates t (by omega) (e x)
    exact (SimpleGraph.mem_support _).mpr ⟨b y, b.toHom.map_adj hy⟩
  have hmin : ∀ x ∈ J.support, Fintype.card β + m ≤ Nat.card (J.neighborSet x) := by
    intro x hx
    have hp : 0 < J.degree x := (J.degree_pos_iff_mem_support x).mpr hx
    have h : J.degree x = 0 ∨ k ≤ J.degree x := peeled_degree G k x
    have hk : k ≤ J.degree x := h.resolve_left (by omega)
    simpa only [Nat.card_eq_fintype_card, J.card_neighborSet_eq_degree] using hk
  obtain ⟨g, _hcoremap, _hgsupp, hgshore⟩ :=
    extend_pendant_forest H P J U V hJU (branchSide ∘ e) f hfs hcore hmin
  exact ⟨(SimpleGraph.Copy.ofLE J G hJG).comp g, hgshore⟩

/-- Full subdivision with arbitrary attached pendant forest. All branch vertices
lie in the prescribed shore, all subdivision witnesses in the opposite shore,
and the returned map is globally injective on the whole extended graph. -/
theorem prescribed_shore_forest_forcing (t : ℕ) (ht : 3 ≤ t) {m : ℕ}
    (P : ForestPlan (Fin t ⊕ Subdivision.ProperPair t) m)
    (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ N : ℕ, ∀ (α : Type v) [Finite α] (G : SimpleGraph α) (U V : Set α),
      G.IsBipartiteWith U V → U ∪ V = Set.univ → N ≤ Nat.card α →
      c * (Nat.card α : ℝ) ^ (3 / 2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
      (∀ x, (Nat.card (G.neighborSet x) : ℝ) ≤ D * Real.sqrt (Nat.card α)) →
      ∃ f : (forestGraph (Subdivision.SubdivisionKt t) P).Copy G,
        Respects (forestSide branchSide P) U V f ∧
        (∀ i, f (coreVertex m (.inl i)) ∈ U) ∧
        (∀ p, f (coreVertex m (.inr p)) ∈ V) ∧
        (∀ p, f (coreVertex m (.inr p)) ∉ U) := by
  obtain ⟨N, hN⟩ := core_forest_forcing.{0,v} (Subdivision.SubdivisionKt t) t ht
    (SimpleGraph.Copy.id _) P c D hc hD
  refine ⟨N, ?_⟩
  intro α _ G U V hUV hcover hn he hd
  obtain ⟨f, hf⟩ := hN α G U V hUV hcover hn he hd
  have hs : Respects (forestSide branchSide P) U V f := hf
  have hU : ∀ i, f (coreVertex m (.inl i)) ∈ U := by
    intro i
    simpa [forestSide_core, branchSide] using hs (coreVertex m (.inl i))
  have hV : ∀ p, f (coreVertex m (.inr p)) ∈ V := by
    intro p
    simpa [forestSide_core, branchSide] using hs (coreVertex m (.inr p))
  exact ⟨f, hs, hU, hV, fun p hp => Set.disjoint_left.mp hUV.disjoint hp (hV p)⟩

/-- Any fixed graph that actually embeds in a subdivision-with-pendants template
inherits fully quantified qualitative forcing. `q` is an ordinary globally
injective source embedding; no induced containment or complete blocks occur. -/
theorem embeddable_graph_forcing {γ : Type u} [Finite γ]
    (F : SimpleGraph γ) (t : ℕ) (ht : 3 ≤ t) {m : ℕ}
    (P : ForestPlan (Fin t ⊕ Subdivision.ProperPair t) m)
    (q : F.Copy (forestGraph (Subdivision.SubdivisionKt t) P))
    (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ N : ℕ, ∀ (α : Type v) [Finite α] (G : SimpleGraph α) (U V : Set α),
      G.IsBipartiteWith U V → U ∪ V = Set.univ → N ≤ Nat.card α →
      c * (Nat.card α : ℝ) ^ (3 / 2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
      (∀ x, (Nat.card (G.neighborSet x) : ℝ) ≤ D * Real.sqrt (Nat.card α)) →
      ∃ f : F.Copy G, Respects ((forestSide branchSide P) ∘ q) U V f := by
  obtain ⟨N, hN⟩ := prescribed_shore_forest_forcing.{v} t ht P c D hc hD
  refine ⟨N, ?_⟩
  intro α _ G U V hUV hcover hn he hd
  obtain ⟨f, hf, _, _, _⟩ := hN α G U V hUV hcover hn he hd
  exact ⟨f.comp q, fun x => hf (q x)⟩

/-- Literal maximum-degree formulation of the full forest endpoint. -/
theorem forest_forcing_maxDegree (t : ℕ) (ht : 3 ≤ t) {m : ℕ}
    (P : ForestPlan (Fin t ⊕ Subdivision.ProperPair t) m)
    (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ N : ℕ, ∀ (α : Type v) [Fintype α] [DecidableEq α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (U V : Set α),
      G.IsBipartiteWith U V → U ∪ V = Set.univ → N ≤ Fintype.card α →
      c * (Fintype.card α : ℝ) ^ (3 / 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) →
      (G.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card α) →
      ∃ f : (forestGraph (Subdivision.SubdivisionKt t) P).Copy G,
        Respects (forestSide branchSide P) U V f := by
  obtain ⟨N, hN⟩ := prescribed_shore_forest_forcing.{v} t ht P c D hc hD
  refine ⟨N, ?_⟩
  intro α _ _ G _ U V hUV hcover hn he hd
  have hdegree : ∀ x, (Nat.card (G.neighborSet x) : ℝ) ≤ D * Real.sqrt (Nat.card α) := by
    intro x
    simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] using
      (show (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card α) from
        (by exact_mod_cast G.degree_le_maxDegree x : (G.degree x : ℝ) ≤ G.maxDegree).trans hd)
  have he' : c * (Nat.card α : ℝ) ^ (3/2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) := by
    simpa only [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card] using he
  obtain ⟨f, hf, _, _, _⟩ := hN α G U V hUV hcover
    (by simpa only [Nat.card_eq_fintype_card] using hn) he' hdegree
  exact ⟨f, hf⟩

end Cleanup
