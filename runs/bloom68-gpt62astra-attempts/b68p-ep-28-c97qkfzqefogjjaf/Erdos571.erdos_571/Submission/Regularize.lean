import Submission.Frame

/-!
# Passing from almost regular hosts to arbitrary hosts

We count ordered adjacencies, so the internal edge count of a vertex set
is twice its usual number of edges. All restrictions are on vertices; in
particular the host does not need a specified bipartition.
-/

namespace E571
namespace Regularization

open Finset SimpleGraph
open scoped Classical

variable {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Ordered edges from `a` to `b`, including when the sets overlap. -/
private def arcs (a b : Finset W) : ℝ := (Rel.interedges G.Adj a b).card

private def degIn (b : Finset W) (v : W) : ℕ := (b.filter (G.Adj v)).card

private lemma arcs_rows (a b : Finset W) :
    arcs G a b = ∑ v ∈ a, (degIn G b v : ℝ) := by
  simp only [arcs, Rel.interedges, degIn, card_filter, sum_product, Nat.cast_sum]

private lemma arcs_comm (a b : Finset W) : arcs G a b = arcs G b a := by
  have := G.symm
  exact congrArg Nat.cast (Rel.card_interedges_comm (r := G.Adj) a b)

private lemma arcs_mono {a b c d : Finset W} (ha : a ⊆ c) (hb : b ⊆ d) :
    arcs G a b ≤ arcs G c d :=
  Nat.cast_le.mpr (card_le_card (Rel.interedges_mono ha hb))

/-- An edge lost when deleting `b` has at least one endpoint in `b`. -/
private lemma arcs_delete {a b : Finset W} (h : b ⊆ a) :
    arcs G a a ≤ arcs G (a \ b) (a \ b) + 2 * arcs G b a := by
  have split (t : Finset W) : arcs G (a \ b) t + arcs G b t = arcs G a t := by
    simpa only [arcs_rows] using (sum_sdiff (f := fun v => (degIn G t v : ℝ)) h)
  have h₁ := split a
  have h₂ := split (a \ b)
  rw [arcs_comm G a (a \ b)] at h₂
  have h₃ := arcs_mono G (Subset.rfl : b ⊆ b) (sdiff_subset : a \ b ⊆ a)
  linarith

private noncomputable def coeff (y : ℝ) (a : Finset W) : ℝ := arcs G a a / (a.card : ℝ) ^ (1+y)

private lemma coeff_spec (y : ℝ) (a : Finset W) :
    arcs G a a = coeff G y a * (a.card : ℝ) ^ (1+y) := by
  rcases a.eq_empty_or_nonempty with rfl | ha
  · simp [arcs_rows, coeff]
  · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha.card_pos) _).ne').symm

private lemma densest [Fintype W] (y : ℝ) :
    ∃ a : Finset W, ∀ b : Finset W, arcs G b b ≤ coeff G y a * (b.card : ℝ)^(1+y) := by
  obtain ⟨a, ha⟩ := Finite.exists_max (coeff G y)
  refine ⟨a, fun b => ?_⟩
  calc
    _ = _ := coeff_spec G y b
    _ ≤ _ := mul_le_mul_of_nonneg_right (ha b) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Choose the number of blocks so that even summing over all blocks loses
at most one quarter of the edge count. -/
private lemma choose_blocks {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    ∃ q : ℕ, 0 < q ∧ ∀ N : ℝ, 0 ≤ N →
      (q : ℝ) * (3 * N / q)^(1+y) ≤ N^(1+y) / 4 := by
  obtain ⟨q, hq⟩ := exists_nat_gt ((36 : ℝ) ^ y⁻¹)
  have hq' : 0 < (q : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans hq
  have hpow : (36 : ℝ) ≤ (q : ℝ)^y := by
    simpa only [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 36) hy.ne'] using
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 36) _) hq.le hy.le
  have hthree : (3 : ℝ)^(1+y) ≤ 9 := calc
    _ ≤ (3 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 9 := by norm_num
  refine ⟨q, Nat.cast_pos.mp hq', fun N hN => ?_⟩
  calc
    _ = (3 : ℝ)^(1+y) * N^(1+y) / (q : ℝ)^y := by
      rw [Real.div_rpow (by positivity) hq'.le, Real.mul_rpow (by norm_num) hN,
        Real.rpow_add hq', Real.rpow_one]
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hq' y)).mpr
      have h := mul_le_mul_of_nonneg_right (show 4 * (3 : ℝ)^(1+y) ≤ (q : ℝ)^y by linarith)
        (Real.rpow_nonneg hN (1+y))
      linarith

/-- In a set attaining the maximal coefficient `R`, a set of at most `N/q`
vertices sees at most a quarter of the ordered edges. Partition the second
endpoint into `q` blocks, and use the coefficient bound on each union. -/
private lemma small_incidence {a h : Finset W} {R y : ℝ} {q : ℕ}
    (hR : 0 ≤ R) (hy : 0 ≤ 1+y) (hq : 0 < q) (hqa : q ≤ a.card)
    (hsmall : (h.card : ℝ) ≤ a.card / (q : ℝ))
    (bound : ∀ b : Finset W, arcs G b b ≤ R * (b.card : ℝ)^(1+y))
    (scale : ∀ N : ℝ, 0 ≤ N → (q : ℝ) * (3 * N / q)^(1+y) ≤ N^(1+y) / 4) :
    arcs G h a ≤ R * (a.card : ℝ)^(1+y) / 4 := by
  classical
  obtain ⟨P, heq, hP⟩ := Finpartition.exists_equipartition_card_eq a hq.ne' hqa
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hone : 1 ≤ (a.card : ℝ) / q := (one_le_div hq').mpr (Nat.cast_le.mpr hqa)
  have block (b : Finset W) (hb : b ∈ P.parts) :
      arcs G h b ≤ R * (3 * (a.card : ℝ) / q)^(1+y) := by
    have hc := heq.card_part_le_average_add_one hb
    rw [hP] at hc
    have hc' : (b.card : ℝ) ≤ ((a.card / q : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    have hu : ((h ∪ b).card : ℝ) ≤ 3 * (a.card : ℝ) / q := by
      have hu' : ((h ∪ b).card : ℝ) ≤ h.card + (b.card : ℝ) := by exact_mod_cast card_union_le h b
      rw [mul_div_assoc]
      linarith [Nat.cast_div_le (α := ℝ) (m := a.card) (n := q)]
    exact (arcs_mono G subset_union_left subset_union_right).trans <|
      (bound (h ∪ b)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu hy) hR)
  calc
    arcs G h a = ∑ b ∈ P.parts, arcs G h b := by
      simp only [arcs, ← Nat.cast_sum]
      exact congrArg Nat.cast (Rel.card_interedges_finpartition_right G.Adj h P)
    _ ≤ ∑ _b ∈ P.parts, R * (3 * (a.card : ℝ) / q)^(1+y) := sum_le_sum block
    _ = R * ((q : ℝ) * (3 * (a.card : ℝ) / q)^(1+y)) := by simp [hP]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (scale _ (Nat.cast_nonneg a.card)) hR]

/-- Discard the vertices above `q` times the average degree. Their number
is at most `N/q` by the degree sum, so the small-set estimate applies. -/
private lemma discard_high {a : Finset W} {R y D : ℝ} {q : ℕ}
    (hR : 0 ≤ R) (hy : 0 ≤ 1+y) (hD : 0 < D) (hq : 0 < q) (hqa : q ≤ a.card)
    (havg : arcs G a a = D * a.card) (htight : arcs G a a = R * (a.card : ℝ)^(1+y))
    (bound : ∀ b : Finset W, arcs G b b ≤ R * (b.card : ℝ)^(1+y))
    (scale : ∀ N : ℝ, 0 ≤ N → (q : ℝ) * (3 * N / q)^(1+y) ≤ N^(1+y) / 4) :
    ∃ g ⊆ a, D / 4 * g.card < arcs G g g ∧ ∀ v ∈ g, (degIn G a v : ℝ) ≤ q * D := by
  classical
  let h := a.filter (fun v => (q : ℝ) * D < degIn G a v)
  have hs : h ⊆ a := filter_subset _ _
  have hm : (h.card : ℝ) * (q * D) ≤ D * a.card := calc
    _ = ∑ _v ∈ h, (q : ℝ) * D := by simp
    _ ≤ ∑ v ∈ h, (degIn G a v : ℝ) := sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
    _ = arcs G h a := (arcs_rows G h a).symm
    _ ≤ arcs G a a := arcs_mono G hs Subset.rfl
    _ = _ := havg
  have hsmall : (h.card : ℝ) ≤ a.card / (q : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr
    apply le_of_mul_le_mul_right _ hD
    linarith only [hm]
  have hi := small_incidence G hR hy hq hqa hsmall bound scale
  rw [← htight, havg] at hi
  refine ⟨a \ h, sdiff_subset, ?_, ?_⟩
  · have hdel := arcs_delete G hs
    rw [havg] at hdel
    have hc : ((a \ h).card : ℝ) ≤ a.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
    have hpos : 0 < (a.card : ℝ) := Nat.cast_pos.mpr (hq.trans_le hqa)
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ D/4 by positivity),
      mul_pos hD hpos, hdel, hi]
  · intro v hv
    obtain ⟨hva, hvh⟩ := mem_sdiff.mp hv
    exact le_of_not_gt fun hd => hvh (mem_filter.mpr ⟨hva, hd⟩)

/-- Maximize the edge count minus a linear vertex cost. The maximizer is
nonempty when the starting potential is positive; erasing a single vertex
shows that its internal degree is at least half the cost. -/
private lemma prune (g : Finset W) {c : ℝ} (hg : c * g.card < arcs G g g) :
    ∃ b ⊆ g, b.Nonempty ∧ ∀ v ∈ b, c ≤ 2 * (degIn G b v : ℝ) := by
  classical
  let pot (b : Finset W) := arcs G b b - c * b.card
  obtain ⟨b, hb, hmax⟩ := g.powerset.exists_max_image pot g.powerset_nonempty
  have hbg := mem_powerset.mp hb
  have hpos : 0 < pot b := (sub_pos.mpr hg).trans_le (hmax g g.mem_powerset_self)
  refine ⟨b, hbg, ?_, fun v hv => ?_⟩
  · rcases b.eq_empty_or_nonempty with rfl | h
    · simp [pot, arcs_rows] at hpos
    · exact h
  · have hm := hmax (b.erase v) (mem_powerset.mpr ((erase_subset v b).trans hbg))
    have hd := arcs_delete G (singleton_subset_iff.mpr hv)
    rw [sdiff_singleton_eq_erase, show arcs G {v} b = degIn G b v by simp [arcs_rows]] at hd
    have hc : ((b.erase v).card : ℝ) + 1 = b.card := by exact_mod_cast card_erase_add_one hv
    dsimp only [pot] at hm
    linarith only [hm, hd, congrArg (c * ·) hc]

private lemma degree_induced [Fintype W] (b : Finset W) (v : b) :
    (G.induce (b : Set W)).degree v = degIn G b v := by
  classical
  have h := congrArg card (SimpleGraph.map_neighborFinset_induce (G := G) (s := (b : Set W)) v)
  rw [card_map, card_neighborFinset_eq_degree, toFinset_coe] at h
  have heq : G.neighborFinset v ∩ b = b.filter (G.Adj v) := by ext x; simp [and_comm]
  rw [heq] at h
  convert! h using 1
  exact congrArg (fun i => @SimpleGraph.degree _ (G.induce (b : Set W)) v i) (Subsingleton.elim _ _)

/-- A nonempty induced host with minimum degree at least an eighth of the
original average and bounded degree ratio. -/
private lemma extract_regular [Fintype W] {a : Finset W} {R y D : ℝ} {q : ℕ}
    (hR : 0 ≤ R) (hy : 0 ≤ 1+y) (hD : 0 < D) (hq : 0 < q) (hqa : q ≤ a.card)
    (havg : arcs G a a = D * a.card) (htight : arcs G a a = R * (a.card : ℝ)^(1+y))
    (bound : ∀ b : Finset W, arcs G b b ≤ R * (b.card : ℝ)^(1+y))
    (scale : ∀ N : ℝ, 0 ≤ N → (q : ℝ) * (3 * N / q)^(1+y) ≤ N^(1+y) / 4) :
    ∃ (b : Finset W) (d : ℕ), b ⊆ a ∧ b.Nonempty ∧ D ≤ 8 * (d : ℝ) ∧
      ∀ v : b, d ≤ (G.induce (b : Set W)).degree v ∧ (G.induce (b : Set W)).degree v ≤ 8*q*d := by
  obtain ⟨g, hga, hg, hhigh⟩ := discard_high G hR hy hD hq hqa havg htight bound scale
  obtain ⟨b, hbg, hb, hlow⟩ := prune G g hg
  let d := ⌈D/8⌉₊
  have hcut : D ≤ 8 * (d : ℝ) := by linarith only [Nat.le_ceil (D/8)]
  refine ⟨b, d, hbg.trans hga, hb, hcut, fun v => ?_⟩
  rw [degree_induced]
  constructor
  · exact Nat.ceil_le.mpr (by linarith only [hlow v v.property])
  · have hm : degIn G b v ≤ degIn G a v := card_le_card (filter_subset_filter _ (hbg.trans hga))
    have hu := hhigh v (hbg v.property)
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [hu, (Nat.cast_le (α := ℝ)).mpr hm, mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg q)]

omit [DecidableRel G.Adj] in
private lemma free_induce (S : Shape) (k : ℕ) (b : Finset W) (hf : ¬ S.Anchored k G) :
    ¬ S.Anchored k (G.induce (b : Set W)) := by
  rintro ⟨f, hlink, hpath⟩
  exact hf ⟨f.trans (.subtype _), hlink, hpath⟩

private lemma edges_le_arcs [Fintype W] : (G.edgeFinset.card : ℝ) ≤ arcs G univ univ := by
  have h : 2 * G.edgeFinset.card = (Rel.interedges G.Adj univ univ).card := by
    simpa only [Rel.interedges, univ_product_univ] using G.two_mul_card_edgeFinset
  exact Nat.cast_le.mpr (by omega)

end Regularization

open Regularization Finset SimpleGraph in
/-- An almost-regular degree bound implies the edge bound on all hosts. -/
theorem regularize (S : Shape) (k : ℕ) {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    S.RegBound k y → S.AnchorUpper k y := by
  classical
  intro reg
  obtain ⟨q, hq, scale⟩ := choose_blocks hy hy'
  obtain ⟨C, d₀, hC, reg'⟩ := reg (8*q) (by omega)
  let M : ℝ := q + 8 * (d₀ + C)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro W _ G hfree
  obtain ⟨a, bound⟩ := densest G y
  let R := coeff G y a
  change ∀ b, arcs G b b ≤ R * (b.card : ℝ)^(1+y) at bound
  suffices h : R ≤ M by
    calc
      (G.edgeFinset.card : ℝ) ≤ arcs G univ univ := edges_le_arcs G
      _ ≤ R * (Fintype.card W : ℝ)^(1+y) := by simpa using bound univ
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- A coefficient exceeding M rules out the empty, small-order and
  -- small-minimum-degree cases before the regular bound is invoked.
  by_contra! hRM
  have hR : 0 < R := hM.trans hRM
  have ha : a.Nonempty := by
    rcases a.eq_empty_or_nonempty with he | hn
    · simp [R, he, coeff, arcs_rows] at hR
    · exact hn
  have hN : 0 < (a.card : ℝ) := Nat.cast_pos.mpr ha.card_pos
  let D := R * (a.card : ℝ)^y
  have hRD : R ≤ D := le_mul_of_one_le_right hR.le
    (Real.one_le_rpow (Nat.one_le_cast.mpr ha.card_pos) hy.le)
  have htight : arcs G a a = R * (a.card : ℝ)^(1+y) := coeff_spec G y a
  have havg : arcs G a a = D * a.card := by
    rw [htight, Real.rpow_add hN, Real.rpow_one]; dsimp only [D]; ring
  have hsize : D ≤ (a.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hN
    rw [← havg]
    unfold arcs
    exact_mod_cast Rel.card_interedges_le_mul G.Adj a a
  dsimp only [M] at hRM
  have hd₀ : 0 ≤ (d₀ : ℝ) := Nat.cast_nonneg _
  have hqa : q ≤ a.card := (Nat.cast_le (α := ℝ)).mp (by linarith)
  obtain ⟨b, d, hba, hb, hcut, hdeg⟩ := extract_regular G hR.le (by linarith : 0 ≤ 1+y)
    (hR.trans_le hRD) hq hqa havg htight bound scale
  let : Nonempty b := hb.coe_sort
  have hd : d₀ ≤ d := (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hd' := reg' b (G.induce (b : Set W)) d hd hdeg (free_induce G S k b hfree)
  rw [Fintype.card_coe] at hd'
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg b.card)
    (Nat.cast_le.mpr (card_le_card hba)) hy.le
  have hdC : (d : ℝ) ≤ C * (a.card : ℝ)^y := hd'.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have hRC : R ≤ 8*C := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hN y)
    dsimp only [D] at hcut
    linarith only [hcut, hdC]
  linarith

end E571
