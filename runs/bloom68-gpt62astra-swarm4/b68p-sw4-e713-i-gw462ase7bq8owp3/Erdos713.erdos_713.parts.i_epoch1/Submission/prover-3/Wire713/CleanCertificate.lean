import Submission.Wire713.MarkedCut
import Submission.Wire713.ProductiveBook
import Submission.Wire713.BookMoment
import Submission.Wire713.FailedBooks
import Submission.Wire713.ReadyCut
import Submission.Wire713.StarCore

/-! # Uniform cleaning certificate

The finite cleaning estimate combines the losses from marked edges, degree truncation,
and erasing bad edges. The oriented cut threshold comes from the star criterion and applies
to every subgraph of the host. The resulting edge-loss coefficient is absolute; the partner
threshold and failed-wedge coefficient may depend on the parameters, but not on the host order.
-/

open Finset Filter SimpleGraph

namespace Wire713.Clean

open scoped Classical in
/-- Finite cleaning at cut threshold `L`, retaining both the degree and partner caps. -/
theorem finite_bridge {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r b t T M : ℕ} {L : ℝ} (hT : b + 2 * t ≤ T)
    (hn : (2 * b + 1) ^ 2 ≤ Fintype.card V)
    (hM : productiveCutoff T t b (2 * ((T : ℝ) + 1)) ≤ M)
    (hforce : ∀ H ≤ G, ∀ A₀ B₀ : Finset V, Disjoint A₀ B₀ → L < (cutCount H A₀ B₀ : ℝ) →
      ∃ A ⊆ A₀, ∃ B ⊆ B₀, Ready H A B r b)
    (hexcl : ∀ H ≤ G, ∀ A B : Finset V,
      (∀ x ∈ A, ∀ S : Finset V, S.card ≤ b → FreshBook H t x S) → ¬ Ready H A B r b) :
    ∃ H ≤ G, Blocked H T ∧
      (∀ x y, H.Adj x y → (partners H M x y).card ≤ t) ∧
      (∀ v, (H.degree v : ℝ) ≤ (2 * ((T : ℝ) + 1)) * Real.sqrt (Fintype.card V)) ∧
      (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 6 * L + (b : ℝ) * Fintype.card V +
        (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) +
        (⌈Real.sqrt (Fintype.card V)⌉₊ : ℝ) * Fintype.card V := by
  classical
  let n := Fintype.card V
  let K := ⌈Real.sqrt n⌉₊
  let U := looseGraph G T
  have hu : U ≤ G := looseGraph_le G T
  have hU : Blocked U T := blocked_looseGraph G T
  have mark := markedEdges_le_of_no_ready G T b (hforce G le_rfl) (by
    intro A B hs
    apply hexcl G le_rfl A B
    intro x hx S hS
    obtain ⟨y, hy, he, hstrong⟩ := hs x hx S hS
    exact freshBook_of_strong G hstrong he hy hS hT)
  have partition : (U.edgeFinset.card : ℝ) + (markedGraph G T).edgeFinset.card =
      G.edgeFinset.card := by
    exact_mod_cast loose_add_marked G T
  obtain ⟨D, hd, htrim, hdeg⟩ := blocked_truncate U hU
  have hdG : D ≤ G := hd.trans hu
  have hblock : Blocked D T := blocked_mono hd hU
  let P := univ.filter (productive D M t K)
  have hK : ∀ x ∉ P, (badChoices D M t x).card < K := by
    intro x hx
    exact Nat.lt_of_not_ge fun hp ↦ hx (mem_filter.mpr ⟨mem_univ _, hp⟩)
  have hclean := eraseBad_cost_of_no_ready D P M t K (hforce D hdG) (by
    intro A ha B _
    apply hexcl D hdG A B
    intro x hx S hS
    exact freshBook_of_productive_sqrt D hn hM hblock hdeg (mem_filter.mp (ha hx)).2 hS) hK
  let H := eraseBad D P M t
  have hH : H ≤ D := eraseBad_le D P M t
  have hdegH (v : V) : (H.degree v : ℝ) ≤ D.degree v := by
    exact_mod_cast degree_le_of_le (v := v) hH
  refine ⟨H, hH.trans hdG, blocked_mono hH hblock, fun _ _ hxy ↦ eraseBad_partner_cap D hxy,
    fun v ↦ (hdegH v).trans (hdeg v), ?_⟩
  change (D.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 4 * L + (K : ℝ) * Fintype.card V at hclean
  change (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 6 * L + (b : ℝ) * Fintype.card V +
    (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) + (K : ℝ) * Fintype.card V
  linarith only [partition, mark, htrim, hclean]

/-- At sufficiently large order the forbidden-set, truncation and rounding
costs in the finite cleaning argument are at most `4 n √n` in total. -/
private theorem extra_loss {b n : ℕ} (hn : (2 * b + 1) ^ 2 ≤ n) :
    (b : ℝ) * n + (n : ℝ) * Real.sqrt n + (⌈Real.sqrt n⌉₊ : ℝ) * n ≤
      4 * (n : ℝ) * Real.sqrt n := by
  have hroot : 2 * (b : ℝ) + 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hb0 : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hb : (b : ℝ) ≤ Real.sqrt n := by linarith only [hb0, hroot]
  have hone : 1 ≤ Real.sqrt n := by linarith only [hb0, hroot]
  have hceil : (⌈Real.sqrt n⌉₊ : ℝ) ≤ 2 * Real.sqrt n := by
    linarith only [Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ)), hone]
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hb hn0, mul_le_mul_of_nonneg_right hceil hn0]

open scoped Classical in
/-- A degree cutoff gives an oriented-edge bound without dividing by the order. -/
private theorem arcs_le_of_degree {V : Type*} [Fintype V] (H : SimpleGraph V)
    {d : ℝ} (hd : ∀ v, (H.degree v : ℝ) ≤ d) :
    2 * (H.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * d := by
  classical
  calc
    _ = ∑ v, (H.degree v : ℝ) := by exact_mod_cast H.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : V, d := sum_le_sum fun v _ ↦ hd v
    _ = _ := by simp

open scoped Classical in
/-- Every sufficiently large host with the stated exclusions has a subgraph
with a partner cap and few failed wedges, obtained at uniform edge cost. -/
theorem clean_certificate.{u} : ∃ K : ℝ, 0 < K ∧ ∀ r b t h : ℕ,
    1 ≤ r → 1 ≤ b → 1 ≤ h → ∃ M : ℕ, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      (completeBipartiteGraph (Fin h) (Fin h)).Free G →
      (∀ H ≤ G, ∀ A B : Finset V,
        (∀ x ∈ A, ∀ S : Finset V, S.card ≤ b → FreshBook H t x S) → ¬ Ready H A B r b) →
      ∃ H ≤ G, (∀ x y, H.Adj x y → (partners H M x y).card ≤ t) ∧
        (failedWedges H M : ℝ) ≤ B * (n : ℝ) * Real.sqrt n ∧
        (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + K * Real.sqrt ((r : ℝ) + 1) * n * Real.sqrt n := by
  classical
  obtain ⟨C, _, hs⟩ := stars_of_min_degree.{u}
  obtain ⟨k, hk, hcut⟩ := readyCut_of_stars.{u} C (fun G A B r D ha hd h₁ h₂ _ hsize ↦
    hs G A B r D ha hd h₁ h₂ hsize)
  refine ⟨6 * k + 4, by positivity, ?_⟩
  intro r b t h hr hb hh
  let T := b + 2 * t
  let D : ℝ := 2 * ((T : ℝ) + 1)
  let M := productiveCutoff T t b D
  let W : ℝ := (t + 2 * T * M : ℕ)
  refine ⟨M, W * D, ?_⟩
  filter_upwards [hcut r b h hr hb hh, eventually_ge_atTop ((2 * b + 1) ^ 2)] with n hcutn hn
  intro V _ G hcard hfree hexcl
  let L : ℝ := k * Real.sqrt ((r : ℝ) + 1) * n * Real.sqrt n
  have force : ∀ H ≤ G, ∀ A₀ B₀ : Finset V, Disjoint A₀ B₀ → L < (cutCount H A₀ B₀ : ℝ) →
      ∃ A ⊆ A₀, ∃ B ⊆ B₀, Ready H A B r b := fun H hHG ↦
    hcutn H hcard (fun hcopy ↦ hfree (hcopy.mono_right hHG))
  obtain ⟨H, hHG, hblock, hcap, hdeg, hloss⟩ := finite_bridge G
    (T := T) (M := M) (L := L) le_rfl (by simpa only [hcard] using hn) le_rfl force hexcl
  have harcs := arcs_le_of_degree H hdeg
  rw [hcard] at harcs hloss
  refine ⟨H, hHG, hcap, ?_, ?_⟩
  · have hfailed : (failedWedges H M : ℝ) ≤ W * (2 * H.edgeFinset.card) := by
      dsimp only [W]
      exact_mod_cast failedWedges_le_of_partner_cap H hblock hcap
    calc
      _ ≤ _ := hfailed
      _ ≤ W * ((n : ℝ) * (D * Real.sqrt n)) := mul_le_mul_of_nonneg_left harcs (Nat.cast_nonneg _)
      _ = _ := by ring
  · have hr1 : 1 ≤ Real.sqrt ((r : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) r])
    have hscaled := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ 4 * (n : ℝ) * Real.sqrt n by positivity)
    dsimp only [L] at hloss
    linarith only [hloss, extra_loss hn, hscaled]

end Wire713.Clean
