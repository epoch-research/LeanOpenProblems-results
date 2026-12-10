import Submission.Core

/-! # Retiring a light set using the dense marked-core input

Only the supporting set of the stars is charged for the final bipartite cut.
The marks in the core are vertices of the original light set, not arbitrary
vertices of its support.
-/

open SimpleGraph Finset Filter
open scoped Classical

namespace EGSolve
universe u

private noncomputable def scaleLog (s : ℕ) : ℝ := Real.log (3 * (s : ℝ) + 2)
private noncomputable def peelDegree (s : ℕ) : ℝ := s / (1000 * (scaleLog s)^2)

private lemma scaleLog_pos (s : ℕ) : 0 < scaleLog s :=
  Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) s; linarith)

private lemma peelDegree_pos {s : ℕ} (hs : 0 < s) : 0 < peelDegree s := by
  unfold peelDegree
  have := scaleLog_pos s
  positivity

private lemma peelDegree_spec (s : ℕ) : 1000 * peelDegree s * (scaleLog s)^2 = s := by
  unfold peelDegree
  field_simp [(scaleLog_pos s).ne']

/-- A single cutoff handles both the `+1` in the weight and the density
condition, uniformly for any eventual core order between `s/2` and `3s`. -/
private lemma local_scales (n₀ : ℕ) : ∃ b : ℕ, ∀ s : ℕ, b ≤ s →
    8 * (scaleLog s)^2 ≤ s ∧ ∀ N : ℕ, s ≤ 2*N → N ≤ 3*s →
      n₀ ≤ N ∧ (N : ℝ) ≤ peelDegree s * (Real.log (N : ℝ))^4 := by
  have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/32)
  obtain ⟨a, ha⟩ := eventually_atTop.mp hl
  obtain ⟨M, hM⟩ := exists_nat_ge (max a (Real.exp 120))
  refine ⟨2*(M+n₀+8), fun s hs => ?_⟩
  have hMs : (M : ℝ) ≤ s := by exact_mod_cast (show M ≤ s by omega)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
  constructor
  · have hx := ha (3*(s : ℝ)+2) ((le_max_left ..).trans (hM.trans (by linarith)))
    simp only [one_mul, add_zero] at hx
    have := (div_lt_iff₀ (by positivity : 0 < 3*(s : ℝ)+2)).mp hx
    unfold scaleLog
    linarith
  · intro N hsN hNs
    refine ⟨by omega, ?_⟩
    have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast (show 8 ≤ N by omega)
    have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
    have hsNr : (s : ℝ) ≤ 2*N := by exact_mod_cast hsN
    have hlog := (Real.le_log_iff_exp_le (by linarith : 0 < (N : ℝ))).2
      ((le_max_right ..).trans (hM.trans hMN))
    have hscale : scaleLog s ≤ 2 * Real.log (N : ℝ) := by
      have harg : 3*(s : ℝ)+2 ≤ (N : ℝ)^2 := by nlinarith [sq_nonneg ((N : ℝ)-8)]
      simpa [scaleLog, Real.log_pow] using Real.log_le_log (by positivity) harg
    have hsq : (scaleLog s)^2 ≤ (2 * Real.log (N : ℝ))^2 := by
      gcongr; exact (scaleLog_pos s).le
    have hlog2 : 12000 ≤ (Real.log (N : ℝ))^2 := by
      nlinarith [sq_nonneg (Real.log (N : ℝ) - 120)]
    have hlog4 : 3000 * (scaleLog s)^2 ≤ (Real.log (N : ℝ))^4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog2) (sq_nonneg (Real.log (N : ℝ)))]
    have ht := peelDegree_pos (show 0 < s by omega)
    calc (N : ℝ) ≤ 3*s := by exact_mod_cast hNs
         _ = peelDegree s * (3000 * (scaleLog s)^2) := by linarith [peelDegree_spec s]
         _ ≤ _ := mul_le_mul_of_nonneg_left hlog4 ht.le

variable {V : Type u} {G : SimpleGraph V}

/-- Counts with both endpoints still present; each undirected edge contributes
once from either end to `incidences G R R`. -/
private noncomputable def insideDegree (G : SimpleGraph V) (R : Finset V) (v : V) : ℕ :=
  (R.filter (G.Adj v)).card

private noncomputable def incidences (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ v ∈ A, insideDegree G B v

private lemma incidences_comm (G : SimpleGraph V) (A B : Finset V) :
    incidences G A B = incidences G B A := by
  classical
  simp only [incidences, insideDegree, card_filter]
  rw [sum_comm]
  simp_rw [@adj_comm _ G]

private lemma insideDegree_mono {A B : Finset V} (hab : A ⊆ B) (v : V) :
    insideDegree G A v ≤ insideDegree G B v :=
  card_le_card (filter_subset_filter _ hab)

private lemma incidences_erase {A : Finset V} {v : V} (hv : v ∈ A) :
    incidences G A A ≤ incidences G (A.erase v) (A.erase v) + 2 * insideDegree G A v := by
  classical
  have h₁ : incidences G (A.erase v) A + insideDegree G A v = incidences G A A :=
    sum_erase_add _ _ hv
  have h₂ : incidences G (A.erase v) (A.erase v) + insideDegree G (A.erase v) v =
      incidences G A (A.erase v) := sum_erase_add _ _ hv
  rw [incidences_comm G A (A.erase v)] at h₂
  have := insideDegree_mono (G := G) (erase_subset v A) v
  omega

/-- Peel vertices of degree below `t`.  The total loss, counted with both
orientations, is at most `2t` times the number of deleted vertices. -/
private lemma peel_core (G : SimpleGraph V) (X : Finset V) (t : ℝ) :
    ∃ R ⊆ X, (∀ v ∈ R, t ≤ insideDegree G R v) ∧
      (incidences G X X : ℝ) - 2*t*X.card ≤ (incidences G R R : ℝ) - 2*t*R.card := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : ∀ v ∈ X, t ≤ insideDegree G X v
    · exact ⟨X, Subset.rfl, h, le_rfl⟩
    push Not at h
    obtain ⟨v, hv, hlow⟩ := h
    obtain ⟨R, hR, hmin, hpaid⟩ := ih _ (erase_ssubset hv)
    refine ⟨R, hR.trans (erase_subset ..), hmin, le_trans ?_ hpaid⟩
    have hcard : ((X.erase v).card : ℝ) + 1 = X.card := by exact_mod_cast card_erase_add_one hv
    have hloss : (incidences G X X : ℝ) ≤
        (incidences G (X.erase v) (X.erase v) : ℝ) + 2 * insideDegree G X v := by
      exact_mod_cast incidences_erase (G := G) hv
    rw [← hcard]
    linarith

variable [Fintype V]

private lemma insideDegree_full {X : Finset V} {v : V} (hc : ∀ ⦃w⦄, G.Adj v w → w ∈ X) :
    insideDegree G X v = G.degree v := by
  classical
  change #(X.filter (G.Adj v)) = #(G.neighborFinset v)
  congr 1
  ext w
  simp only [mem_filter, mem_neighborFinset]
  exact ⟨And.right, fun h => ⟨hc h, h⟩⟩

private lemma degree_irrel {W : Type*} (K : SimpleGraph W) (v : W) (a b : Fintype (K.neighborSet v)) :
    @SimpleGraph.degree _ K v a = @SimpleGraph.degree _ K v b := by rw [Subsingleton.elim a b]

private lemma insideDegree_induce (G : SimpleGraph V) (R : Finset V) (v : R) :
    insideDegree G R v = (G.induce (R : Set V)).degree v := by
  classical
  have h := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := (R : Set V)) v)
  rw [card_map, card_neighborFinset_eq_degree, toFinset_coe] at h
  refine Eq.trans ?_ (h.symm.trans (degree_irrel _ _ _ _))
  unfold insideDegree
  congr 1
  ext w
  simp [and_comm]

/-- Fewer than a quarter of the light vertices have degree under `125t`,
where `125t = s / (8 log²(3s+2))`. -/
private lemma high_marks {S X : Finset V} (hs : S.Nonempty) (hsize : X.card ≤ 3*S.card)
    (hclose : ∀ ⦃v w⦄, v ∈ S → G.Adj v w → w ∈ X)
    (hlight : ∑ v ∈ S, weight (G.degree v) < 1)
    (hscale : 8 * (scaleLog S.card)^2 ≤ S.card) :
    ∃ H ⊆ S, 3*S.card ≤ 4*H.card ∧ ∀ v ∈ H, 125 * peelDegree S.card ≤ G.degree v := by
  classical
  let H := S.filter (fun v => 125 * peelDegree S.card ≤ G.degree v)
  have hH : H ⊆ S := filter_subset ..
  let A := S \ H
  have hA : A ⊆ S := sdiff_subset
  have hlow (v : V) (hv : v ∈ A) : 4 ≤ (S.card : ℝ) * weight (G.degree v) := by
    have hvS := hA hv
    have hd : (G.degree v : ℝ) < 125 * peelDegree S.card := by
      apply lt_of_not_ge
      intro h
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvS,h⟩)
    have hfull := insideDegree_full (fun {_} hw => hclose hvS hw)
    have hdX : G.degree v ≤ X.card := hfull ▸ card_filter_le _ _
    have hd3 : (G.degree v : ℝ) ≤ 3*S.card := by exact_mod_cast hdX.trans hsize
    have hdp : 0 < Real.log ((G.degree v : ℝ)+2) := Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) (G.degree v); linarith)
    have hll : Real.log ((G.degree v : ℝ)+2) ≤ scaleLog S.card :=
      Real.log_le_log (by positivity) (by linarith)
    rw [weight, mul_one_div, le_div_iff₀ (by positivity)]
    calc 4 * _ ≤ 4 * (((G.degree v : ℝ)+1) * (scaleLog S.card)^2) := by gcongr
         _ ≤ _ := by
            have hmul := mul_le_mul_of_nonneg_right hd.le (sq_nonneg (scaleLog S.card))
            linarith [peelDegree_spec S.card]
  have hsum := sum_le_sum hlow
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have hnonneg (v : V) : 0 ≤ weight (G.degree v) := by unfold weight; positivity
  have hlt := (sum_le_sum_of_subset_of_nonneg hA (fun v _ _ => hnonneg v)).trans_lt hlight
  have hspos : 0 < (S.card : ℝ) := by exact_mod_cast hs.card_pos
  have hfour : 4*A.card ≤ S.card := by
    exact_mod_cast (show 4*(A.card : ℝ) ≤ S.card by linarith [mul_lt_mul_of_pos_left hlt hspos])
  have hsplit : A.card + H.card = S.card := card_sdiff_add_card_eq_card hH
  exact ⟨H, hH, by omega, fun _ hv => (mem_filter.mp hv).2⟩

/-- At least half the original light set survives as high marks.  Indeed,
the full original stars of removed high marks are among the lost incidences. -/
private lemma marked_core {S X : Finset V} (hs : S.Nonempty) (hSX : S ⊆ X)
    (hsize : X.card ≤ 3*S.card) (hclose : ∀ ⦃v w⦄, v ∈ S → G.Adj v w → w ∈ X)
    (hlight : ∑ v ∈ S, weight (G.degree v) < 1) (hscale : 8 * (scaleLog S.card)^2 ≤ S.card) :
    ∃ R ⊆ X, ∃ U : Finset R, (∀ v ∈ U, (v : V) ∈ S) ∧ S.card ≤ 2*U.card ∧
      ∀ v : R, peelDegree S.card ≤ ((G.induce (R : Set V)).degree v : ℝ) := by
  classical
  obtain ⟨H, hHS, hmany, hhigh⟩ := high_marks hs hsize @hclose hlight hscale
  let t := peelDegree S.card
  have ht : 0 < t := peelDegree_pos hs.card_pos
  obtain ⟨R, hRX, hmin, hloss⟩ := peel_core G X t
  let B := H \ R
  have hBH : B ⊆ H := sdiff_subset
  have hdis : Disjoint B R := sdiff_disjoint
  have hBX : B ∪ R ⊆ X := union_subset ((hBH.trans hHS).trans hSX) hRX
  have he : incidences G B X + incidences G R R ≤ incidences G X X := by
    calc _ ≤ incidences G B X + incidences G R X := by
              apply Nat.add_le_add_left
              exact sum_le_sum (fun v _ => insideDegree_mono hRX v)
         _ = incidences G (B ∪ R) X := (sum_union hdis).symm
         _ ≤ _ := sum_le_sum_of_subset hBX
  have hsum (v : V) (hv : v ∈ B) : 125*t ≤ (insideDegree G X v : ℝ) := by
    rw [insideDegree_full (fun {_} hw => hclose (hHS (hBH hv)) hw)]
    exact hhigh v (hBH hv)
  have hB : (B.card : ℝ) * (125*t) ≤ incidences G B X := by
    simpa [incidences] using sum_le_sum hsum
  have her : (incidences G B X : ℝ) + incidences G R R ≤ incidences G X X := by exact_mod_cast he
  have hXr : (X.card : ℝ) ≤ 3*S.card := by exact_mod_cast hsize
  have hbudget : (125*(B.card : ℝ))*t ≤ (6*(S.card : ℝ))*t := by
    linarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) R.card),
      mul_le_mul_of_nonneg_left hXr ht.le]
  have hquarter : 4*B.card ≤ S.card := by
    have := (mul_le_mul_iff_left₀ ht).mp hbudget
    exact_mod_cast (show 4*(B.card : ℝ) ≤ S.card by linarith)
  let U : Finset R := H.subtype (· ∈ R)
  have hsplit : B.card + U.card = H.card := by
    simp [U, B, card_subtype, filter_mem_eq_inter]
  refine ⟨R, hRX, U, fun v hv => hHS (mem_subtype.mp hv), by omega, fun v => ?_⟩
  rw [← insideDegree_induce]
  exact hmin v v.property

private lemma local_budget_mono {a b : ℕ} (h : Budget G a) (hab : a ≤ b) : Budget G b := by
  obtain ⟨D, good, dec, hk⟩ := h
  exact ⟨D, good, dec, hk.trans hab⟩

private lemma piece_of_iso {W : Type*} [Fintype W] {K : SimpleGraph W} (e : G ≃g K)
    (hp : EG184Reduction.Piece G) : EG184Reduction.Piece K := by
  rcases hp with ⟨hc,hr⟩ | he
  · refine Or.inl ⟨e.connected_iff.mp hc, ?_⟩
    intro w
    obtain ⟨a,rfl⟩ := e.surjective w
    exact (e.degree_eq a).trans (hr a)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans he)

/-- Map the actual pieces: disjointness and the precise edge union are
preserved, not just a bound for the number of images. -/
private lemma pay_on_map {W : Type*} [Fintype W] {A : SimpleGraph W} {k : ℕ}
    (f : W ↪ V) (hl : A.map f ≤ G) (h : Budget A k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, EG184Reduction.Piece H.coe) ∧
      (D : Set G.Subgraph).PairwiseDisjoint (·.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (A.map f).edgeSet ∧ D.card ≤ k := by
  classical
  obtain ⟨E, good, dec, hk⟩ := h
  let F : A.Copy G := ⟨⟨f, fun h => hl (map_adj_apply.mpr h)⟩, f.injective⟩
  let up := Subgraph.map F.toHom
  refine ⟨E.image up, ?_, ?_, ?_, card_image_le.trans hk⟩
  · intro H hH
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hH
    exact piece_of_iso (F.isoSubgraphMap a) (good _ ha)
  · intro H hH J hJ hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (show H ∈ E.image up from hH)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (show J ∈ E.image up from hJ)
    change Disjoint (a.map F.toHom).edgeSet (b.map F.toHom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective F.injective)
      (dec.1 ha hb (fun e => hne (congrArg up e)))
  · rw [set_biUnion_finset_image, edgeSet_map, ← dec.2]
    simp only [up, Subgraph.edgeSet_map, Set.image_iUnion]
    rfl

/-- Glue two purchases, possibly made on different vertex types. -/
private lemma join_payments {W Z : Type*} [Fintype W] [Fintype Z]
    {A : SimpleGraph W} {B : SimpleGraph Z} (f : W ↪ V) (g : Z ↪ V)
    (hd : Disjoint (A.map f) (B.map g)) {a b : ℕ} (ha : Budget A a) (hb : Budget B b) :
    Budget (A.map f ⊔ B.map g) (a+b) := by
  classical
  obtain ⟨D, gd, dd, ud, kd⟩ := pay_on_map f (G := A.map f ⊔ B.map g) le_sup_left ha
  obtain ⟨E, ge, de, ue, ke⟩ := pay_on_map g (G := A.map f ⊔ B.map g) le_sup_right hb
  refine ⟨D ∪ E, ?_, ⟨?_, ?_⟩, (card_union_le ..).trans (Nat.add_le_add kd ke)⟩
  · intro H hH
    exact (mem_union.mp hH).elim (gd H) (ge H)
  · rw [coe_union, Set.pairwiseDisjoint_union]
    refine ⟨dd, de, fun H hH J hJ _ => (disjoint_edgeSet.mpr hd).mono ?_ ?_⟩
    · rw [← ud]; exact fun e he => Set.mem_iUnion₂.mpr ⟨H, hH, he⟩
    · rw [← ue]; exact fun e he => Set.mem_iUnion₂.mpr ⟨J, hJ, he⟩
  · rw [set_biUnion_union, ud, ue, edgeSet_sup]

/-- Lift the core purchase and buy precisely its *unpaid* crossing edges on
`X`, rather than buying a bipartite graph on all of `V`. -/
private lemma complete_stars {X R : Finset V} (hRX : R ⊆ X) {T : Finset R}
    (hT : T.Nonempty) (hclose : ∀ ⦃x : R⦄ ⦃y : V⦄, x ∈ T → G.Adj x.val y → y ∈ X)
    {P : SimpleGraph R} (hP : P ≤ G.induce (R : Set V))
    (hinner : ∀ ⦃x y : R⦄, x ∈ T → y ∈ T → G.Adj x.val y.val → P.Adj x y)
    {k c : ℕ} (hpaid : Budget P k) (hcost : k + 2*X.card ≤ c*T.card) : Retire G c := by
  classical
  let f : R ↪ V := Function.Embedding.subtype _
  let g : X ↪ V := Function.Embedding.subtype _
  let A := P.map f
  let T' := T.map f
  let L : Set X := {x | x.val ∈ T'}
  let B := ((G \ A).induce (X : Set V)).between L Lᶜ
  have hA : A ≤ G := (map_le_iff_le_comap f P G).mpr hP
  have hB : B.map g ≤ G \ A := (map_le_iff_le_comap g B (G \ A)).mpr between_le
  have hd : Disjoint A (B.map g) := disjoint_sdiff_self_right.mono_right hB
  have hbip : B.IsBipartite := between_isBipartite disjoint_compl_right
  obtain ⟨D, gd, dec, kd⟩ := EG184Winding.bipartite B hbip
  have hb : Budget B (2*X.card) := by
    refine ⟨D, gd, dec, kd.trans ?_⟩
    rw [Fintype.card_coe]
    omega
  have htotal := join_payments f g hd hpaid hb
  refine ⟨T', A ⊔ B.map g, hT.map, sup_le hA (hB.trans sdiff_le), ?_,
    local_budget_mono htotal (by simpa [T'] using hcost)⟩
  intro x y hx hxy
  obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
  by_cases hadj : A.Adj (f z) y
  · exact Or.inl hadj
  have hyX := hclose hz hxy
  have hyT : y ∉ T' := by
    intro hy
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    exact hadj (map_adj_apply.mpr (hinner hz hw hxy))
  let a : X := ⟨f z, hRX z.property⟩
  let b : X := ⟨y, hyX⟩
  have hab : B.Adj a b := ⟨⟨hxy,hadj⟩, Or.inl ⟨mem_map_of_mem f hz, hyT⟩⟩
  exact Or.inr ((map_adj g B _ _).mpr ⟨a,b,hab,rfl,rfl⟩)

/-- Single-edge payment, including the edgeless case. -/
private lemma pay_edges (G : SimpleGraph V) [Fintype G.edgeSet] : Budget G G.edgeFinset.card := by
  classical
  have hd : (G \ G).IsDecomposition ∅ := by simp [IsDecomposition]
  obtain ⟨D, good, dec, hk⟩ := EG184Reduction.extend_by_edges (F := G) le_rfl
    (D := ∅) (by simp) hd
  simp only [card_empty, zero_add] at hk
  have eqn (a b : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset _ G a).card =
      (@SimpleGraph.edgeFinset _ G b).card := by rw [Subsingleton.elim a b]
  exact ⟨D, good, dec, hk.trans_eq (eqn _ _)⟩

/-- For bounded support, retiring just one vertex costs at most `|X|` single
edges. In particular no hypothesis about the ambient order is needed. -/
private lemma retire_one {v : V} {X : Finset V} {c : ℕ} (hc : X.card ≤ c)
    (hclose : ∀ ⦃w⦄, G.Adj v w → w ∈ X) : Retire G c := by
  classical
  let T : Finset V := {v}
  let Y := X.erase v
  let P := G.between (T : Set V) (Y : Set V)
  have hb : P.IsBipartiteWith (T : Set V) (Y : Set V) :=
    between_isBipartiteWith (disjoint_coe.mpr (disjoint_singleton_left.mpr (notMem_erase v X)))
  have hcard := isBipartiteWith_sum_degrees_eq_card_edges hb
  have hdeg := isBipartiteWith_degree_le hb (show v ∈ T by simp [T])
  have hcost : P.edgeFinset.card ≤ c * T.card := by
    simp only [T, sum_singleton] at hcard
    simp only [T, card_singleton, mul_one]
    exact hcard ▸ hdeg.trans ((card_le_card (erase_subset ..)).trans hc)
  refine ⟨T, P, singleton_nonempty _, between_le, ?_, local_budget_mono (pay_edges P) hcost⟩
  intro x y hx hxy
  obtain rfl := mem_singleton.mp hx
  exact ⟨hxy, Or.inl ⟨mem_singleton_self _, mem_erase.mpr ⟨hxy.ne.symm, hclose hxy⟩⟩⟩

/-- A uniform dense marked-core purchase implies a uniform retirement price
for every light set, independent of the order of the ambient graph. -/
theorem local_of_dense (h : DenseInput.{u}) :
    ∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), LightSet G → Retire G c := by
  classical
  obtain ⟨C, n₀, _, dense⟩ := h
  obtain ⟨b, scales⟩ := local_scales n₀
  refine ⟨max (3*b) ((C+2)*(6*C)), ?_⟩
  intro V _ G hlight
  obtain ⟨S, X, hs, hSX, hsize, hclose, hw⟩ := hlight
  by_cases hbig : b ≤ S.card
  · obtain ⟨hscale, horders⟩ := scales S.card hbig
    obtain ⟨R, hRX, U, hUS, hmarks, hmin⟩ := marked_core hs hSX hsize @hclose hw hscale
    have hN := Fintype.card_coe R
    have hUN := card_le_univ U
    have hNX := card_le_card hRX
    obtain ⟨hn₀, hd⟩ := horders R.card (by omega) (hNX.trans hsize)
    have hdegree (v : R) (I : Fintype ((G.induce (R : Set V)).neighborSet v)) :
        (Fintype.card R : ℝ) ≤ (@SimpleGraph.degree _ _ v I : ℝ) * (Real.log (Fintype.card R : ℝ))^4 := by
      rw [hN]
      refine hd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (hmin v).trans_eq (congrArg Nat.cast (degree_irrel _ _ _ _))
    obtain ⟨T, P, hTU, hUT, hP, hinner, hpaid⟩ := dense (V := R) (G.induce (R : Set V)) U
      (by omega) (by omega) (fun v => hdegree v _)
    have hT : T.Nonempty := by
      apply card_pos.mp
      by_contra! hz
      have hz' : T.card = 0 := by omega
      rw [hz', mul_zero] at hUT
      have := hs.card_pos
      omega
    have hXT : X.card ≤ (6*C)*T.card := calc
      _ ≤ 6*U.card := by omega
      _ ≤ 6*(C*T.card) := Nat.mul_le_mul_left _ hUT
      _ = _ := (Nat.mul_assoc ..).symm
    have hcost : C*Fintype.card R + 2*X.card ≤ max (3*b) ((C+2)*(6*C)) * T.card := calc
      _ ≤ (C+2)*X.card := by rw [Nat.add_mul, hN]; gcongr
      _ ≤ (C+2)*((6*C)*T.card) := Nat.mul_le_mul_left _ hXT
      _ = ((C+2)*(6*C))*T.card := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)
    exact complete_stars hRX hT (fun {_} {_} hx hy => hclose (hUS _ (hTU hx)) hy)
      hP (fun {_} {_} hx hy hxy => hinner hx hy hxy) hpaid hcost
  · obtain ⟨v, hv⟩ := hs
    apply retire_one (v := v) (X := X) (hsize.trans ((by omega : 3*S.card ≤ 3*b).trans (le_max_left ..)))
    exact fun {_} ha => hclose hv ha

end EGSolve
