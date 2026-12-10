import Submission.Base

/-!
# Linear cycle-and-edge partitions of hereditarily sparse graphs

We take the bounded-circumference splitter as an explicit hypothesis. At circumference `t`
it covers the edges by graphs on at most `3*t` vertices, using at most `2*v.card` vertices
in total (counted with multiplicity). Hereditary sparsity then bounds the number of edges.
Peeling the cycles in decreasing dyadic length scales turns this into a linear parts bound.
-/

namespace E184

/-- The only input to the argument besides hereditary sparsity and the base definitions. -/
abbrev SparseSplitterHypothesis : Prop :=
  ∀ (v : Nodes) (e : Edges) (k t : ℕ), IsGraph v e →
    (∀ p : List ℕ, p.Nodup → 3 ≤ p.length → cedges p ⊆ e → p.length ≤ t) →
    0 < k → 2 ≤ t → ∃ l : List (Nodes × Edges), Tiles (l.map Prod.snd) e ∧
      (∀ z ∈ l, z.1 ⊆ v ∧ IsGraph z.1 z.2 ∧ z.1.card ≤ 2 * k + t) ∧
      k * (l.map (fun z => z.1.card)).sum ≤ (k + t) * v.card

/-- Every nonempty vertex set spans at most `A * |X|^(2-β)` edges. -/
abbrev HereditarySparse (β A : ℝ) (v : Nodes) (e : Edges) : Prop :=
  ∀ X ⊆ v, X.Nonempty → ((cut e X X).card : ℝ) ≤ A * (X.card : ℝ) ^ (2 - β)

private abbrev CircBound (e : Edges) (t : ℕ) : Prop :=
  ∀ p : List ℕ, p.Nodup → 3 ≤ p.length → cedges p ⊆ e → p.length ≤ t

private theorem endpoints_of_mem_pedges {p : List ℕ} {x y : ℕ} (h : s(x,y) ∈ pedges p) :
    x ∈ p ∧ y ∈ p := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    cases p with
    | nil => simp at h
    | cons b p =>
      rw [pedges_cons_cons, Finset.mem_insert] at h
      rcases h with he | hr
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih hr).1, List.mem_cons_of_mem _ (ih hr).2⟩

private theorem card_pedges_of_nodup {p : List ℕ} (h : p.Nodup) :
    (pedges p).card = p.length - 1 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      obtain ⟨ha, hn⟩ := List.nodup_cons.mp h
      have he : s(a,b) ∉ pedges (b :: p) := fun h' => ha (endpoints_of_mem_pedges h').1
      rw [pedges_cons_cons, Finset.card_insert_of_notMem he, ih hn]
      simp

/-- A simple cyclic word of length at least three encodes precisely that many edges. -/
theorem card_cedges_of_nodup {p : List ℕ} (hn : p.Nodup) (hl : 3 ≤ p.length) :
    (cedges p).card = p.length := by
  match p with
  | [] | [_] | [_, _] => simp at hl
  | a :: b :: c :: l =>
    have ha := (List.nodup_cons.mp hn).1
    have hb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    simp only [List.mem_cons, not_or] at ha hb
    have he : s(a,b) ∉ pedges (b :: c :: (l ++ [a])) := by
      rw [pedges_cons_cons, Finset.mem_insert]
      rintro (he | h')
      · rcases Sym2.eq_iff.mp he with h | h
        · exact ha.1 h.1
        · exact ha.2.1 h.1
      · have hbm := (endpoints_of_mem_pedges h').2
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hbm
        exact hbm.elim hb.1 (fun h => h.elim hb.2 (fun h' => ha.1 h'.symm))
    have hr : (b :: c :: (l ++ [a])).Nodup :=
      (List.perm_append_singleton a (b :: c :: l)).nodup_iff.mpr hn
    change (pedges (a :: b :: c :: (l ++ [a]))).card = _
    rw [pedges_cons_cons, Finset.card_insert_of_notMem he, card_pedges_of_nodup hr]
    simp

private theorem subset_cut_self {w : Nodes} {f e : Edges} (hg : IsGraph w f) (hsub : f ⊆ e) :
    f ⊆ cut e w w := by
  classical
  intro q hq
  induction q using Sym2.inductionOn with
  | _ x y =>
    exact Finset.mem_filter.mpr ⟨hsub hq, x, (hg hq).1, y, (hg hq).2.1, rfl⟩

private theorem card_union_le_scaled (l : List (Nodes × Edges)) (B : ℝ)
    (h : ∀ z ∈ l, (z.2.card : ℝ) ≤ B * z.1.card) :
    ((Union (l.map Prod.snd)).card : ℝ) ≤ B * (l.map (fun z => z.1.card)).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, union_cons, List.sum_cons, Nat.cast_add, mul_add]
    have hc : ((z.2 ∪ Union (l.map Prod.snd)).card : ℝ) ≤
        z.2.card + ((Union (l.map Prod.snd)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    exact hc.trans (add_le_add (h z (by simp)) (ih fun y hy => h y (by simp [hy])))

/-- The `k=t` case of the splitter bounds the edge density in terms of the circumference. -/
theorem hereditarySparse_card_le (split : SparseSplitterHypothesis) {β A : ℝ}
    (hβ : β < 1) (hA : 0 ≤ A) {v : Nodes} {e : Edges} {t : ℕ} (ht : 2 ≤ t)
    (hg : IsGraph v e) (hs : HereditarySparse β A v e)
    (hc : ∀ p : List ℕ, p.Nodup → 3 ≤ p.length → cedges p ⊆ e → p.length ≤ t) :
    (e.card : ℝ) ≤ (2 * A * (3 * (t : ℝ)) ^ (1 - β)) * v.card := by
  classical
  obtain ⟨l, htile, hz, hbudget⟩ := split v e t t hg hc (by omega) ht
  have hsum : (l.map (fun z => z.1.card)).sum ≤ 2 * v.card := by
    apply Nat.le_of_mul_le_mul_left (c := t) _ (by omega)
    convert hbudget using 1
    ring
  let B := A * (3 * (t : ℝ)) ^ (1 - β)
  have hB : 0 ≤ B := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hpiece (z) (hzmem : z ∈ l) : (z.2.card : ℝ) ≤ B * z.1.card := by
    obtain ⟨hsub, hgz, hsize⟩ := hz z hzmem
    have hze : z.2 ⊆ e := by
      intro q hq
      rw [← htile.2, mem_union_iff]
      exact ⟨z.2, List.mem_map_of_mem hzmem, hq⟩
    have hzc := subset_cut_self hgz hze
    by_cases hw : z.1.Nonempty
    · have hpos : 0 < (z.1.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hw
      have hsz : (z.1.card : ℝ) ≤ 3 * (t : ℝ) := by
        exact_mod_cast (show z.1.card ≤ 3 * t by omega)
      calc (z.2.card : ℝ) ≤ (cut e z.1 z.1).card := by exact_mod_cast Finset.card_le_card hzc
           _ ≤ A * (z.1.card : ℝ) ^ (2 - β) := hs z.1 hsub hw
           _ = A * (z.1.card : ℝ) ^ (1 - β) * z.1.card := by
             rw [show 2 - β = (1 - β) + 1 by ring, Real.rpow_add_one hpos.ne', mul_assoc]
           _ ≤ B * z.1.card := by
             apply mul_le_mul_of_nonneg_right _ hpos.le
             exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hsz (by linarith)) hA
    · have hw0 := Finset.not_nonempty_iff_eq_empty.mp hw
      have hf0 : z.2 = ∅ := by simpa [hw0, cut] using hzc
      simp [hw0, hf0]
  calc (e.card : ℝ) = (Union (l.map Prod.snd)).card := by rw [htile.2]
       _ ≤ B * (l.map (fun z => z.1.card)).sum := card_union_le_scaled l B hpiece
       _ ≤ B * (2 * (v.card : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hB
       _ = _ := by dsimp [B]; ring

/-- Hereditary sparsity passes to subgraphs, on the same or fewer vertices. -/
theorem HereditarySparse.mono {β A : ℝ} {v w : Nodes} {e f : Edges}
    (hs : HereditarySparse β A v e) (hw : w ⊆ v) (hf : f ⊆ e) : HereditarySparse β A w f := by
  classical
  intro X hX hne
  have hcut : cut f X X ⊆ cut e X X := by
    intro q hq
    obtain ⟨hqf, hx⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hf hqf, hx⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hcut) (hs X (hX.trans hw) hne)

private theorem one_part_of_piece {e : Edges} (h : Piece e) : HasParts e 1 :=
  ⟨[e], by simp [Tiles], by simpa using h, by simp⟩

private theorem all_singletons {v : Nodes} (e : Edges) (hg : IsGraph v e) : HasParts e e.card := by
  classical
  induction e using Finset.induction_on with
  | empty => exact ⟨[], by simp [Tiles], by simp, by simp⟩
  | insert q f hnot ih =>
    have hsingle : Piece {q} := by
      induction q using Sym2.inductionOn with
      | _ x y => exact Or.inr ⟨x, y, (hg (Finset.mem_insert_self ..)).2.2, rfl⟩
    have hgf : IsGraph v f := fun {_ _} hf => hg (Finset.mem_insert_of_mem hf)
    have hparts := hasParts_union (one_part_of_piece hsingle) (ih hgf)
      (Finset.disjoint_singleton_left.mpr hnot)
    simpa [Finset.card_insert_of_notMem hnot, Nat.add_comm] using hparts

/-- Peel cycles of length greater than `t`. The last conjunct glues them back onto
any partition of the remainder; thus no rounding of real-valued costs is needed. -/
private theorem peel_long_cycles (e : Edges) (t : ℕ) :
    ∃ (r : Edges) (k : ℕ), r ⊆ e ∧ CircBound r t ∧ k * t ≤ e.card ∧
      ∀ j, HasParts r j → HasParts e (k + j) := by
  classical
  by_cases hex : ∃ p : List ℕ, p.Nodup ∧ 3 ≤ p.length ∧ cedges p ⊆ e ∧ t < p.length
  · obtain ⟨p, hn, hl, he, hlong⟩ := hex
    have hcard := card_cedges_of_nodup hn hl
    have hsum := Finset.card_sdiff_add_card_eq_card he
    have hlt : (e \ cedges p).card < e.card := by omega
    obtain ⟨r, k, hr, hc, hcost, hglue⟩ := peel_long_cycles (e \ cedges p) t
    refine ⟨r, k + 1, hr.trans Finset.sdiff_subset, hc, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro j hj
      have hp : HasParts (cedges p) 1 := one_part_of_piece (Or.inl ⟨p, hn, hl, rfl⟩)
      have h := hasParts_union hp (hglue j hj) Finset.disjoint_sdiff
      rw [Finset.union_sdiff_of_subset he] at h
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  · exact ⟨e, 0, Finset.Subset.rfl, fun p hn hl he => le_of_not_gt (fun h =>
      hex ⟨p, hn, hl, he, h⟩), by simp, by simp⟩
termination_by e.card

private noncomputable abbrev scaleCost (β A : ℝ) : ℝ := 2 * A * (6 : ℝ) ^ (1 - β)
private noncomputable abbrev scaleRatio (β : ℝ) : ℝ := (2 : ℝ) ^ (1 - β) / 2

private theorem dyadic_charge {β A : ℝ} (i q n : ℕ)
    (h : (q : ℝ) * 2 ^ i ≤ (2 * A * (3 * (2 : ℝ) ^ (i + 1)) ^ (1 - β)) * n) :
    (q : ℝ) ≤ scaleCost β A * scaleRatio β ^ i * n := by
  have hcancel : scaleRatio β ^ i * (2 : ℝ) ^ i = ((2 : ℝ) ^ (1 - β)) ^ i := by
    rw [← mul_pow]
    congr 1
    dsimp only [scaleRatio]
    ring
  apply le_of_mul_le_mul_right (a := (2 : ℝ) ^ i) _ (by positivity)
  calc (q : ℝ) * 2 ^ i ≤ _ := h
       _ = scaleCost β A * ((2 : ℝ) ^ (1 - β)) ^ i * n := by
         rw [show 3 * (2 : ℝ) ^ (i + 1) = 6 * (2 : ℝ) ^ i by rw [pow_succ]; ring,
           Real.mul_rpow (by norm_num : 0 ≤ (6 : ℝ)) (by positivity),
           ← Real.rpow_pow_comm (by norm_num : 0 ≤ (2 : ℝ))]
         dsimp only [scaleCost]
         ring
       _ = _ := by rw [← hcancel]; ring

private theorem parts_at_scale (split : SparseSplitterHypothesis) {β A : ℝ} (hβ : β < 1)
    (hA : 0 ≤ A) (v : Nodes) (i : ℕ) (e : Edges) (hg : IsGraph v e)
    (hs : HereditarySparse β A v e) (hc : CircBound e (2 ^ i)) :
    ∃ k : ℕ, HasParts e k ∧ (k : ℝ) ≤
      scaleCost β A * (1 + ∑ j ∈ Finset.range i, scaleRatio β ^ j) * v.card := by
  induction i generalizing e with
  | zero =>
    have hc2 : CircBound e 2 := fun p hn hl he => (hc p hn hl he).trans (by decide)
    refine ⟨e.card, all_singletons e hg, ?_⟩
    have hden := hereditarySparse_card_le split hβ hA (by decide : 2 ≤ 2) hg hs hc2
    norm_num [scaleCost] at hden ⊢
    exact hden
  | succ i ih =>
    obtain ⟨r, q, hr, hrc, hq, hglue⟩ := peel_long_cycles e (2 ^ i)
    have hgr : IsGraph v r := fun {_ _} he => hg (hr he)
    obtain ⟨k, hk, hkle⟩ := ih r hgr (hs.mono Finset.Subset.rfl hr) hrc
    have ht : 2 ≤ (2 : ℕ) ^ (i + 1) := by
      have hi : 0 < (2 : ℕ) ^ i := by positivity
      rw [pow_succ]
      omega
    have hden := hereditarySparse_card_le split hβ hA ht hg hs hc
    have hqR : (q : ℝ) * (2 : ℝ) ^ i ≤ (e.card : ℝ) := by exact_mod_cast hq
    have hstep := dyadic_charge (β := β) (A := A) i q v.card (hqR.trans (by
      push_cast at hden; exact hden))
    refine ⟨q + k, hglue k hk, ?_⟩
    rw [Nat.cast_add, Finset.sum_range_succ]
    calc (q : ℝ) + k ≤ _ := add_le_add hstep hkle
         _ = _ := by ring

/-- An explicit admissible coefficient for the hereditary sparse upper bound. -/
noncomputable def hereditarySparseConstant (β A : ℝ) : ℕ :=
  ⌈(2 * A * (6 : ℝ) ^ (1 - β)) * (1 + (1 - (2 : ℝ) ^ (1 - β) / 2)⁻¹)⌉₊

/-- A uniform linear partition bound, with the displayed constant independent of the graph. -/
theorem hasParts_hereditarySparse_bound (split : SparseSplitterHypothesis) {β A : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 1 ≤ A) {v : Nodes} {e : Edges}
    (hg : IsGraph v e) (hs : HereditarySparse β A v e) :
    HasParts e (hereditarySparseConstant β A * v.card) := by
  have hA0 : 0 ≤ A := by linarith
  have hD : 0 ≤ scaleCost β A := by dsimp only [scaleCost]; positivity
  have hr : 0 ≤ scaleRatio β := by dsimp only [scaleRatio]; positivity
  have hr1 : scaleRatio β < 1 := by
    apply (div_lt_one (by norm_num : (0 : ℝ) < 2)).mpr
    calc (2 : ℝ) ^ (1 - β) < (2 : ℝ) ^ (1 : ℝ) :=
           Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
         _ = 2 := Real.rpow_one _
  have hc : CircBound e (2 ^ e.card) := by
    intro p hn hl he
    rw [← card_cedges_of_nodup hn hl]
    exact (Finset.card_le_card he).trans Nat.lt_two_pow_self.le
  obtain ⟨k, hk, hcost⟩ := parts_at_scale split hβ1 hA0 v e.card e hg hs hc
  have hgeom : (∑ i ∈ Finset.range e.card, scaleRatio β ^ i) ≤ (1 - scaleRatio β)⁻¹ := by
    simpa [one_div] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := e.card) hr hr1)
  have hC : scaleCost β A * (1 + (1 - scaleRatio β)⁻¹) ≤ (hereditarySparseConstant β A : ℝ) :=
    Nat.le_ceil _
  apply hasParts_mono hk
  have hreal : (k : ℝ) ≤ (hereditarySparseConstant β A : ℝ) * v.card := by
    apply hcost.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hgeom) hD).trans hC
  exact_mod_cast hreal

/-- The CFS14 hereditary sparse bound: for fixed `β ∈ (0,1)` and `A ≥ 1`, every graph in
this hereditary class has a partition into `O(v.card)` cycles and individual edges. -/
theorem hasParts_of_hereditarySparse (split : SparseSplitterHypothesis) {β A : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 1 ≤ A) :
    ∃ C : ℕ, ∀ (v : Nodes) (e : Edges), IsGraph v e → HereditarySparse β A v e →
      HasParts e (C * v.card) :=
  ⟨hereditarySparseConstant β A, fun _ _ hg hs =>
    hasParts_hereditarySparse_bound split hβ0 hβ1 hA hg hs⟩

end E184
