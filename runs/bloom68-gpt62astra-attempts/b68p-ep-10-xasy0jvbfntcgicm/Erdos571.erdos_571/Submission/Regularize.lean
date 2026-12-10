import Submission.Defs

/-! # Almost-regular bipartite subgraphs of dense graphs

We count ordered edges on finite sets of vertices. Maximal density controls the
edges touching the high-degree set: average over the parts of an equipartition,
using just one small part at a time together with the high-degree vertices.
-/

namespace Erdos571
namespace Regularization

open Finset SimpleGraph

variable {X : Type} (G : SimpleGraph X) [DecidableRel G.Adj]

/-- The degree into `t`, viewed as a real number for use in density inequalities. -/
private def degTo (t : Finset X) (x : X) : ℝ := (t.filter (G.Adj x)).card

/-- Oriented edge count from `s` to `t`. -/
private def mass (s t : Finset X) : ℝ := ∑ x ∈ s, degTo G t x

private lemma degTo_nonneg (t : Finset X) (x : X) : 0 ≤ degTo G t x := Nat.cast_nonneg _

private lemma degTo_mono {t u : Finset X} (h : t ⊆ u) (x : X) : degTo G t x ≤ degTo G u x :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

private lemma mass_comm (s t : Finset X) : mass G s t = mass G t s := by
  simp only [mass, degTo, natCast_card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => by simp only [@adj_comm _ G v x]

private lemma mass_nonneg (s t : Finset X) : 0 ≤ mass G s t :=
  sum_nonneg fun x _ => degTo_nonneg G t x

private lemma mass_mono {s t s' t' : Finset X} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' :=
  (sum_le_sum fun x _ => degTo_mono G ht x).trans
    (sum_le_sum_of_subset_of_nonneg hs fun x _ _ => degTo_nonneg G t' x)

private lemma mass_le_mul (s t : Finset X) : mass G s t ≤ (s.card : ℝ) * t.card := by
  calc
    mass G s t ≤ ∑ _x ∈ s, (t.card : ℝ) := sum_le_sum fun x _ =>
      Nat.cast_le.mpr (card_le_card (filter_subset (G.Adj x) t))
    _ = _ := by simp

private lemma mass_univ [Fintype X] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  have hd (x : X) : degTo G univ x = (G.degree x : ℝ) := by
    simp only [degTo, degree, neighborFinset_eq_filter]
  simpa only [mass, hd, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → ℝ) G.sum_degrees_eq_twice_card_edges

/-- Maximize the number of ordered edges divided by the appropriate power of the order.
The coefficient lower bound also guarantees enough vertices for a `q`-part partition. -/
private lemma maximize_density [Fintype X] {q : ℕ} {y b : ℝ} (hy : 0 < y) (hb : 0 < b)
    (hqb : (q : ℝ) ≤ b)
    (hd : b * (Fintype.card X : ℝ) ^ (1 + y) < mass G univ univ) :
    ∃ (A : Finset X) (c : ℝ), b < c ∧ A.Nonempty ∧ q ≤ A.card ∧
      mass G A A = c * (A.card : ℝ) ^ (1 + y) ∧
      ∀ T : Finset X, mass G T T ≤ c * (T.card : ℝ) ^ (1 + y) := by
  classical
  let dens (T : Finset X) := mass G T T / (T.card : ℝ) ^ (1 + y)
  obtain ⟨A, hA⟩ := Finite.exists_max dens
  have hn : 0 < Fintype.card X := by
    by_contra! h
    have hn0 : Fintype.card X = 0 := Nat.eq_zero_of_le_zero h
    have bound := mass_le_mul G (univ : Finset X) univ
    simp only [card_univ, hn0, Nat.cast_zero, zero_mul] at bound
    rw [hn0, Nat.cast_zero, Real.zero_rpow (by linarith : 1 + y ≠ 0), mul_zero] at hd
    linarith
  have hc : b < dens A := by
    refine lt_of_lt_of_le ?_ (hA univ)
    dsimp [dens]
    rw [lt_div_iff₀ (by positivity)]
    exact hd
  have hne : A.Nonempty := by
    by_contra! he
    simp [he, dens, mass] at hc
    linarith
  have hm : 0 < (A.card : ℝ) := by exact_mod_cast hne.card_pos
  have hpow : 0 < (A.card : ℝ) ^ (1 + y) := Real.rpow_pos_of_pos hm _
  have heq : mass G A A = dens A * (A.card : ℝ) ^ (1 + y) :=
    (div_eq_iff hpow.ne').mp rfl
  refine ⟨A, dens A, hc, hne, ?_, heq, ?_⟩
  · have hm1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hne.card_pos
    have hmle : (A.card : ℝ) ≤ (A.card : ℝ) ^ (1 + y) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : (1 : ℝ) ≤ 1 + y)
    have h := calc
      (q : ℝ) * A.card ≤ dens A * (A.card : ℝ) ^ (1 + y) :=
        mul_le_mul (hqb.trans hc.le) hmle hm.le (hb.trans hc).le
      _ ≤ (A.card : ℝ) * A.card := heq ▸ mass_le_mul G A A
    exact_mod_cast (le_of_mul_le_mul_right h hm)
  · intro T
    by_cases ht : T.Nonempty
    · have htp : 0 < (T.card : ℝ) := by exact_mod_cast ht.card_pos
      exact (div_le_iff₀ (Real.rpow_pos_of_pos htp _)).mp (hA T)
    · simp [not_nonempty_iff_eq_empty.mp ht, mass, Real.zero_rpow (by linarith : 1 + y ≠ 0)]

private lemma sample_scale {y m c q : ℝ} (hm : 0 < m) (hc : 0 ≤ c) (hq : 0 < q)
    (hscale : 4 * (3 : ℝ) ^ (1+y) ≤ q ^ y) :
    q * (c * (3*m/q) ^ (1+y)) ≤ c * m ^ (1+y) / 4 := by
  calc
    q * (c * (3*m/q) ^ (1+y)) = c * m ^ (1+y) * 3 ^ (1+y) / q ^ y := by
      rw [Real.div_rpow (by positivity) hq.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hm.le,
        Real.rpow_add hq 1 y, Real.rpow_one]
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hq _)).mpr
      linarith only [mul_le_mul_of_nonneg_left hscale (mul_nonneg hc (Real.rpow_nonneg hm.le (1+y)))]

private lemma choose_scale {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    ∃ q : ℕ, 0 < q ∧ 4 * (3 : ℝ) ^ (1+y) ≤ (q : ℝ) ^ y := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((36 : ℝ) ^ y⁻¹)
  have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (3 : ℝ)) (by linarith : 1+y ≤ 2)
  norm_num at h3
  refine ⟨q, ?_, ?_⟩
  · have ht : 0 < (q : ℝ) := lt_trans (by positivity) hq
    exact_mod_cast ht
  · calc
      4 * (3 : ℝ) ^ (1+y) ≤ 36 := by linarith
      _ = ((36 : ℝ) ^ y⁻¹) ^ y := (Real.rpow_inv_rpow (by norm_num) hy.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hq.le hy.le

/-- Bound the mass from a small set to the maximizer by averaging over a `q`-part
partition of the latter. The union with any one part is small enough to apply maximality. -/
private lemma small_set_mass (A S : Finset X) {q : ℕ} {y c : ℝ}
    (hq : 0 < q) (hqA : q ≤ A.card) (hy : 0 < y) (hc : 0 ≤ c)
    (hscale : 4 * (3 : ℝ) ^ (1+y) ≤ (q : ℝ) ^ y)
    (hS : (S.card : ℝ) ≤ A.card / (q : ℝ))
    (hmax : ∀ T : Finset X, mass G T T ≤ c * (T.card : ℝ) ^ (1+y)) :
    mass G S A ≤ c * (A.card : ℝ) ^ (1+y) / 4 := by
  classical
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hmr : 0 < (A.card : ℝ) := by exact_mod_cast hq.trans_le hqA
  have hone : 1 ≤ (A.card : ℝ) / q := (one_le_div hqr).mpr (by exact_mod_cast hqA)
  obtain ⟨P, heq, hp⟩ := Finpartition.exists_equipartition_card_eq A hq.ne' hqA
  calc
    mass G S A = mass G A S := mass_comm G _ _
    _ = ∑ t ∈ P.parts, mass G t S :=
      (congrArg (fun U => mass G U S) P.biUnion_parts.symm).trans
        (sum_biUnion P.supIndep.pairwiseDisjoint)
    _ ≤ ∑ _t ∈ P.parts, c * (3*(A.card : ℝ)/q) ^ (1+y) := by
      apply sum_le_sum
      intro t ht
      have hcard := heq.card_part_le_average_add_one ht
      rw [hp] at hcard
      have ht' : (t.card : ℝ) ≤ (A.card / q : ℕ) + (1 : ℝ) := by exact_mod_cast hcard
      have hd : ((A.card / q : ℕ) : ℝ) ≤ (A.card : ℝ) / q := Nat.cast_div_le
      have hu : ((t ∪ S).card : ℝ) ≤ (t.card : ℝ) + S.card := by exact_mod_cast card_union_le t S
      have hsize : ((t ∪ S).card : ℝ) ≤ 3*(A.card : ℝ)/q := by
        rw [mul_div_assoc]; linarith only [hu, ht', hd, hS, hone]
      calc
        mass G t S ≤ mass G (t ∪ S) (t ∪ S) := mass_mono G subset_union_left subset_union_right
        _ ≤ _ := (hmax _).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize (by linarith)) hc)
    _ = (q : ℝ) * (c * (3*(A.card : ℝ)/q) ^ (1+y)) := by simp [hp]
    _ ≤ _ := sample_scale hmr hc hqr hscale

/-- Discard vertices of degree above `q` times the average. The small-set estimate
bounds their total degree, so at least half of the mass remains. -/
private lemma delete_high (A : Finset X) {q : ℕ} {a c y : ℝ}
    (hq : 0 < q) (hqA : q ≤ A.card) (hy : 0 < y) (hc : 0 ≤ c) (ha : 0 < a)
    (hscale : 4 * (3 : ℝ) ^ (1+y) ≤ (q : ℝ) ^ y)
    (havg : mass G A A = a * A.card) (hval : mass G A A = c * (A.card : ℝ) ^ (1+y))
    (hmax : ∀ T : Finset X, mass G T T ≤ c * (T.card : ℝ) ^ (1+y)) :
    ∃ L ⊆ A, mass G A A / 2 ≤ mass G L L ∧ ∀ x ∈ L, degTo G A x ≤ q * a := by
  classical
  let S := A.filter fun x => (q : ℝ) * a < degTo G A x
  let L := A \ S
  have hSA : S ⊆ A := filter_subset _ _
  have hLA : L ⊆ A := sdiff_subset
  have hcard : (S.card : ℝ) * ((q : ℝ) * a) ≤ mass G A A := calc
    (S.card : ℝ) * ((q : ℝ) * a) = ∑ _x ∈ S, ((q : ℝ) * a) := by simp
    _ ≤ mass G S A := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ mass G A A := mass_mono G hSA Subset.rfl
  have hsmall : (S.card : ℝ) ≤ A.card / (q : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
    apply le_of_mul_le_mul_right _ ha
    rwa [mul_assoc, ← mul_comm a (A.card : ℝ), ← havg]
  have hinc := small_set_mass G A S hq hqA hy hc hscale hsmall hmax
  rw [← hval] at hinc
  refine ⟨L, hLA, ?_, ?_⟩
  · have h₁ : mass G L A + mass G S A = mass G A A := sum_sdiff hSA
    have h₂ : mass G L L + mass G S L = mass G A L := sum_sdiff hSA
    rw [mass_comm G A L] at h₂
    linarith only [h₁, h₂, hinc, mass_mono G (Subset.rfl (s := S)) hLA]
  · intro x hx
    have hx' := mem_sdiff.mp hx
    exact le_of_not_gt fun h => hx'.2 (mem_filter.mpr ⟨hx'.1, h⟩)

private lemma degTo_insert_self [DecidableEq X] (s : Finset X) (x : X) :
    degTo G (insert x s) x = degTo G s x := by simp [degTo, filter_insert]

private lemma degTo_union [DecidableEq X] {s t : Finset X} (h : Disjoint s t) (x : X) :
    degTo G (s ∪ t) x = degTo G s x + degTo G t x := by
  simp only [degTo, filter_union, card_union_of_disjoint (disjoint_filter_filter h), Nat.cast_add]

private lemma mass_insert_left [DecidableEq X] {s : Finset X} {x : X} (hx : x ∉ s) (t : Finset X) :
    mass G (insert x s) t = degTo G t x + mass G s t := by simp [mass, hx]

private lemma mass_insert_right [DecidableEq X] {t : Finset X} {x : X} (hx : x ∉ t) (s : Finset X) :
    mass G s (insert x t) = degTo G s x + mass G s t := by
  rw [mass_comm G s, mass_insert_left G hx, mass_comm G t s]

private lemma mass_insert_diag [DecidableEq X] {s : Finset X} {x : X} (hx : x ∉ s) :
    mass G (insert x s) (insert x s) = mass G s s + 2 * degTo G s x := by
  rw [mass_insert_left G hx, degTo_insert_self, mass_insert_right G hx]; ring

/-- A greedy cut captures at least a quarter of the oriented edge count in a
single direction: insert each vertex on the side opposite its larger neighbor set. -/
private lemma cut [DecidableEq X] (s : Finset X) : ∃ u v : Finset X, Disjoint u v ∧ u ∪ v = s ∧
    mass G s s ≤ 4 * mass G u v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp [mass]⟩
  | @insert x s hx ih =>
    obtain ⟨u,v,huv,hus,hcut⟩ := ih
    have hxs : x ∉ u ∪ v := hus ▸ hx
    have hxu : x ∉ u := fun h => hxs (mem_union_left _ h)
    have hxv : x ∉ v := fun h => hxs (mem_union_right _ h)
    have hdeg : degTo G s x = degTo G u x + degTo G v x := hus ▸ degTo_union G huv x
    by_cases h : degTo G u x ≤ degTo G v x
    · refine ⟨insert x u, v, disjoint_insert_left.mpr ⟨hxv,huv⟩, by rw [insert_union, hus], ?_⟩
      rw [mass_insert_diag G hx, mass_insert_left G hxu]
      linarith only [hcut,hdeg,h]
    · refine ⟨u, insert x v, disjoint_insert_right.mpr ⟨hxu,huv⟩, by rw [union_insert, hus], ?_⟩
      rw [mass_insert_diag G hx, mass_insert_right G hxv]
      linarith only [hcut,hdeg, lt_of_not_ge h]

private lemma bipartite_mass [Fintype X] :
    ∃ (B : SimpleGraph X) (_ : DecidableRel B.Adj), B ≤ G ∧ B.IsBipartite ∧
      (G.edgeFinset.card : ℝ) ≤ 2 * mass B univ univ := by
  classical
  obtain ⟨u,v,huv,-,hcut⟩ := cut G univ
  let B := G.between (u : Set X) (v : Set X)
  have heq : mass B u v = mass G u v := by
    apply sum_congr rfl
    intro x hx
    unfold degTo
    congr 2
    exact filter_congr fun w hw => ⟨fun h => h.1, fun h => ⟨h, Or.inl ⟨hx,hw⟩⟩⟩
  refine ⟨B, inferInstance, between_le, between_isBipartite (disjoint_coe.mpr huv), ?_⟩
  rw [mass_univ G, ← heq] at hcut
  linarith only [hcut, mass_mono B (subset_univ u) (subset_univ v)]

/-- Prune low degrees by maximizing `mass - 2 * threshold * order`. A positive
value survives, and deleting any one remaining vertex cannot improve the score. -/
private lemma prune (L : Finset X) {t : ℝ} (hL : 2*t*L.card < mass G L L) :
    ∃ T ⊆ L, T.Nonempty ∧ ∀ x ∈ T, t ≤ degTo G T x := by
  classical
  let score (s : Finset X) := mass G s s - 2*t*s.card
  obtain ⟨T,hT,hopt⟩ := L.powerset.exists_max_image score L.powerset_nonempty
  have hsub := mem_powerset.mp hT
  have hpos : 0 < score T := (sub_pos.mpr hL).trans_le (hopt L (mem_powerset.mpr Subset.rfl))
  refine ⟨T, hsub, ?_, ?_⟩
  · by_contra! he
    simp [score, mass, he] at hpos
  · intro x hx
    have he := hopt (T.erase x) (mem_powerset.mpr ((erase_subset x T).trans hsub))
    have hdiag := mass_insert_diag G (notMem_erase x T)
    have hd := degTo_insert_self G (T.erase x) x
    rw [insert_erase hx] at hd hdiag
    rw [← hd] at hdiag
    have hcard : ((T.erase x).card : ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one hx
    dsimp only [score] at he
    rw [← hcard] at he
    linarith only [he,hdiag]

private lemma degree_induced [DecidableEq X] [Fintype X] (T : Finset X) (v : T) :
    ((G.induce (T : Set X)).degree v : ℝ) = degTo G T v.val := by
  unfold degTo degree
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply card_bij (fun (w : T) _ => w.val)
  · intro w hw
    exact mem_filter.mpr ⟨w.prop, ((G.induce (T : Set X)).mem_neighborFinset _ _).mp hw⟩
  · intro u _ w _ huw; exact Subtype.ext huw
  · intro w hw
    obtain ⟨hwT,hadj⟩ := mem_filter.mp hw
    exact ⟨⟨w, hwT⟩, ((G.induce (T : Set X)).mem_neighborFinset _ _).mpr hadj, rfl⟩

end Regularization
open Finset SimpleGraph Regularization

/-- Every sufficiently dense graph contains a bipartite almost-regular graph
at the same exponent `y`. The degree ratio `K` depends only on `y`, not on
the requested lower degree coefficient `D`. -/
theorem regularize (y : ℝ) (hy : 0 < y) (hy1 : y < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj],
        C * (Fintype.card X : ℝ) ^ (1+y) < G.edgeFinset.card →
        ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (H : SimpleGraph Y) (_ : DecidableRel H.Adj),
          H ⊑ G ∧ H.IsBipartite ∧ ∃ d : ℕ, D * (Fintype.card Y : ℝ) ^ y ≤ d ∧
            ∀ v, d ≤ H.degree v ∧ H.degree v ≤ K*d := by
  classical
  obtain ⟨q,hq,hscale⟩ := choose_scale hy hy1
  refine ⟨8*q, by omega, ?_⟩
  intro D hD
  let b : ℝ := q + 8*D
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨2*b, by positivity, ?_⟩
  intro X _ G _ hG
  obtain ⟨B,iB,hBG,hbip,hcut⟩ := bipartite_mass G
  have hd : b * (Fintype.card X : ℝ) ^ (1+y) < mass B univ univ := by linarith only [hG,hcut]
  have hqb : (q : ℝ) ≤ b := by dsimp [b]; linarith
  obtain ⟨A,c,hc,hA,hqn,hval,hmax⟩ := maximize_density B hy hb hqb hd
  have hc0 : 0 < c := hb.trans hc
  have hm : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  let a := c * (A.card : ℝ) ^ y
  have ha : 0 < a := mul_pos hc0 (Real.rpow_pos_of_pos hm _)
  have havg : mass B A A = a * A.card := by
    rw [hval, Real.rpow_add hm 1 y, Real.rpow_one]; dsimp [a]; ring
  obtain ⟨L,hLA,hlo,hcap⟩ := delete_high B A hq hqn hy hc0.le ha hscale havg hval hmax
  have hLC : (L.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hLA
  have hpr : 2*(a/8)*L.card < mass B L L := calc
    2*(a/8)*L.card ≤ 2*(a/8)*A.card := mul_le_mul_of_nonneg_left hLC (by positivity)
    _ < a * A.card / 2 := by linarith only [mul_pos ha hm]
    _ ≤ _ := havg ▸ hlo
  obtain ⟨T,hTL,hT,hmin⟩ := prune B L hpr
  let H := B.induce (T : Set X)
  let d := ⌈a/8⌉₊
  refine ⟨↥T, inferInstance, hT.to_subtype, H, inferInstance, ?_, ?_, d, ?_, ?_⟩
  · exact (show H ⊑ B from ⟨Copy.induce B _⟩).trans (IsContained.of_le hBG)
  · exact Colorable.of_hom (Copy.induce B _).toHom hbip
  · rw [Fintype.card_coe]
    have hsize := Real.rpow_le_rpow (Nat.cast_nonneg T.card)
      (Nat.cast_le.mpr (card_le_card (hTL.trans hLA))) hy.le
    have hDc : 8*D ≤ c := by dsimp [b] at hc; linarith only [hc, Nat.cast_nonneg (α := ℝ) q]
    calc
      D * (T.card : ℝ)^y ≤ D * (A.card : ℝ)^y := mul_le_mul_of_nonneg_left hsize hD.le
      _ ≤ a/8 := by dsimp [a]; linarith only [mul_le_mul_of_nonneg_right hDc (Real.rpow_nonneg hm.le y)]
      _ ≤ _ := Nat.le_ceil _
  · intro v
    have hdeg : (H.degree v : ℝ) = degTo B T v.val := degree_induced B T v
    have hhigh : degTo B T v.val ≤ (q : ℝ)*a :=
      (degTo_mono B (hTL.trans hLA) _).trans (hcap _ (hTL v.prop))
    refine ⟨Nat.ceil_le.mpr (hdeg ▸ hmin _ v.prop), ?_⟩
    have hbound : (H.degree v : ℝ) ≤ (8*(q : ℝ)) * (d : ℝ) := calc
      (H.degree v : ℝ) ≤ (q : ℝ)*a := hdeg ▸ hhigh
      _ = (8*(q : ℝ))*(a/8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    exact_mod_cast hbound

end Erdos571
