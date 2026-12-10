import Submission.Graph.Basic

/-!
# Dense-cluster extraction by nested sparse cuts

We charge a binary cut its smaller order. The potential of a part of order `a`
is `a * Nat.log 2 a`: the smaller child loses at least one unit of log per
vertex, and no vertex gains log. This pays for *all* cuts, including when the
expansion threshold is subsequently strengthened.

`Cluster.cut_hierarchy` gives the actual cut runs and the cumulative bounds
for arbitrary antitone thresholds. `Cluster.extract_at_scales` follows one
vertex of a large finest part through those partitions. `dense_cluster`
specializes the result to the logarithmic thresholds, with a sharper bound
and explicit comparison constant in `Cluster.dense_cluster_sharp`.
-/

namespace CyclePartition
namespace Cluster

/-- The potential available in a single part. -/
def mass (a : ℕ) : ℕ := a * Nat.log 2 a

theorem mass_le_logb (n : ℕ) : (mass n : ℝ) ≤ n * Real.logb 2 n := by
  rw [mass, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.natLog_le_logb n 2) (Nat.cast_nonneg _)

/-- The potential not yet spent by a partition. -/
def potential {S : Vertices} (P : Finpartition S) : ℕ := ∑ U ∈ P.parts, mass U.card

private theorem mass_split_aux {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    a + mass a + mass b ≤ mass (a + b) := by
  have h₁ : Nat.log 2 a + 1 ≤ Nat.log 2 (a + b) := by
    rw [← Nat.log_mul_base (b := 2) (by decide) ha.ne']
    exact Nat.log_mono_right (by omega)
  have h₂ : Nat.log 2 b ≤ Nat.log 2 (a + b) := Nat.log_mono_right (by omega)
  unfold mass
  calc a + a * Nat.log 2 a + b * Nat.log 2 b = a * (Nat.log 2 a + 1) + b * Nat.log 2 b := by ring
    _ ≤ a * Nat.log 2 (a + b) + b * Nat.log 2 (a + b) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ = _ := by ring

/-- The potential drop pays for the smaller side of the cut. -/
theorem mass_split {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    min a b + mass a + mass b ≤ mass (a + b) := by
  rcases le_total a b with h | h
  · simpa only [min_eq_left h] using mass_split_aux ha h
  · simpa only [min_eq_right h, add_comm, add_left_comm, add_assoc] using mass_split_aux hb h

/-- Edges whose ends are not in the same part (for `On S E`). -/
noncomputable def separated {S : Vertices} (E : Edges) (P : Finpartition S) : Edges :=
  E \ P.parts.biUnion (fun U => ins U E)

private theorem mem_ins_mk {U : Vertices} {E : Edges} {x y : ℕ} :
    s(x,y) ∈ ins U E ↔ s(x,y) ∈ E ∧ x ∈ U ∧ y ∈ U := by
  classical
  simp [ins, Sym2.mem_iff]

private theorem ins_subset (U : Vertices) (E : Edges) : ins U E ⊆ E := by
  classical
  exact Finset.filter_subset ..

private theorem ins_of_on {S : Vertices} {E : Edges} (hE : On S E) : ins S E = E := by
  apply Finset.Subset.antisymm (ins_subset ..)
  rintro ⟨x,y⟩ he
  exact mem_ins_mk.mpr ⟨he, (hE he).2⟩

/-- Internal edges are counted exactly once. -/
theorem separated_add_inside {S : Vertices} (E : Edges) (P : Finpartition S) :
    (separated E P).card + ∑ U ∈ P.parts, (ins U E).card = E.card := by
  classical
  have hd : (P.parts : Set Vertices).PairwiseDisjoint (fun U => ins U E) := by
    intro U hU V hV hUV
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ he hf
    exact hUV (P.eq_of_mem_parts hU hV (mem_ins_mk.mp he).2.1 (mem_ins_mk.mp hf).2.1)
  rw [← Finset.card_biUnion hd]
  exact Finset.card_sdiff_add_card_eq_card (Finset.biUnion_subset.mpr fun U _ => ins_subset U E)

/-- An entire exterior boundary is included in the separated edges. -/
theorem cross_subset_separated {S W : Vertices} (E : Edges) (P : Finpartition S)
    (hW : W ∈ P.parts) : cross W (S \ W) E ⊆ separated E P := by
  classical
  intro e he
  obtain ⟨he, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp he
  refine Finset.mem_sdiff.mpr ⟨he, fun hf => ?_⟩
  obtain ⟨V, hV, hv⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨_, hx', hy'⟩ := mem_ins_mk.mp hv
  obtain rfl := P.eq_of_mem_parts hV hW hx' hx
  exact (Finset.mem_sdiff.mp hy).2 hy'

private theorem card_ins_le_sq (U : Vertices) (E : Edges) : (ins U E).card ≤ U.card ^ 2 := by
  classical
  have hs : ins U E ⊆ U.sym2 := fun e he =>
    Finset.mem_sym2_iff.mpr (Finset.mem_filter.mp he).2
  calc (ins U E).card ≤ U.sym2.card := Finset.card_le_card hs
    _ ≤ _ := by
      rw [Finset.sym2_eq_image, pow_two, ← Finset.card_product]
      exact Finset.card_image_le

private theorem cut_edge_count {U A : Vertices} (E : Edges) :
    (ins U E).card ≤ (ins A E).card + (ins (U \ A) E).card + (cross A (U \ A) E).card := by
  classical
  have h : ins U E ⊆ (ins A E ∪ ins (U \ A) E) ∪ cross A (U \ A) E := by
    rintro ⟨x,y⟩ he
    obtain ⟨he, hx, hy⟩ := mem_ins_mk.mp he
    simp only [Finset.mem_union, mem_ins_mk]
    by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
    · exact Or.inl (Or.inl ⟨he, xa, ya⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he, x, xa, y, Finset.mem_sdiff.mpr ⟨hy, ya⟩, rfl⟩)
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨he, y, ya, x, Finset.mem_sdiff.mpr ⟨hx, xa⟩, Sym2.eq_swap⟩)
    · exact Or.inl (Or.inr ⟨he, Finset.mem_sdiff.mpr ⟨hx, xa⟩, Finset.mem_sdiff.mpr ⟨hy, ya⟩⟩)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))

/-- A run records the actual binary cuts and the sum of their smaller sides.
Only strict violations of expansion may be cut. -/
inductive CutRun {S : Vertices} (E : Edges) (s : ℝ) :
    Finpartition S → Finpartition S → ℕ → Prop where
  | done (P : Finpartition S) : CutRun E s P P 0
  | split {P R F : Finpartition S} {U A : Vertices} {c : ℕ} (hU : U ∈ P.parts) (hA : A ⊆ U)
      (bad : ((cross A (U \ A) E).card : ℝ) < s * (min A.card (U \ A).card : ℕ))
      (parts : R.parts = insert A (insert (U \ A) (P.parts.erase U))) (tail : CutRun E s R F c) :
      CutRun E s P F (min A.card (U \ A).card + c)

/-- Replace one part by the two nonempty sides of a cut. `hsum` (the final
conjunct) allows simultaneous accounting with different part weights. -/
private theorem split_part {S U A : Vertices} (P : Finpartition S) (hU : U ∈ P.parts)
    (hAU : A ⊆ U) (ha : A.Nonempty) (hb : (U \ A).Nonempty) :
    ∃ R : Finpartition S, R ≤ P ∧ R.parts = insert A (insert (U \ A) (P.parts.erase U)) ∧
      ∀ f : Vertices → ℕ, (∑ V ∈ R.parts, f V) + f U = (∑ V ∈ P.parts, f V) + f A + f (U \ A) := by
  classical
  let L := P.parts.erase U
  let B := U \ A
  have hD : Disjoint U (L.sup id) := P.supIndep (Finset.erase_subset ..) hU (Finset.notMem_erase U P.parts)
  have hBD : Disjoint B (L.sup id) := hD.mono_left (show B ⊆ U from Finset.sdiff_subset)
  have hAD : Disjoint A ((insert B L).sup id) := by
    rw [Finset.sup_insert, disjoint_sup_right]
    exact ⟨Finset.disjoint_sdiff, hD.mono_left hAU⟩
  let R : Finpartition S := {
    parts := insert A (insert B L)
    supIndep := (((P.supIndep.subset (Finset.erase_subset ..)).insert hBD).insert hAD)
    sup_parts := by
      simp only [Finset.sup_insert, id_eq, ← sup_assoc]
      rw [show A ⊔ B = U from Finset.union_sdiff_of_subset hAU]
      change id U ⊔ L.sup id = S
      rw [← Finset.sup_insert, Finset.insert_erase hU, P.sup_parts]
    bot_notMem := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨ha.ne_empty.symm, hb.ne_empty.symm, fun h => P.bot_notMem (Finset.mem_of_mem_erase h)⟩ }
  refine ⟨R, ?_, rfl, ?_⟩
  · intro V hV
    rcases Finset.mem_insert.mp hV with rfl | h
    · exact ⟨U, hU, hAU⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨U, hU, Finset.sdiff_subset⟩
    · exact ⟨V, Finset.mem_of_mem_erase h, le_rfl⟩
  · intro f
    have hb' : B ∉ L := fun h => hb.ne_empty (hBD.eq_bot_of_le (Finset.le_sup (f := id) h))
    have ha' : A ∉ insert B L := fun h => ha.ne_empty (hAD.eq_bot_of_le (Finset.le_sup (f := id) h))
    change (∑ V ∈ insert A (insert B L), f V) + f U = _
    rw [Finset.sum_insert ha', Finset.sum_insert hb', ← P.parts.sum_erase_add f hU]
    change _ = ((∑ V ∈ L, f V) + f U) + f A + f B
    omega

/-- Refine an arbitrary starting partition until its parts expand at `s`.
The returned charge pays for every newly separated edge, and is deducted from
the starting potential; there is no separate budget for each threshold. -/
theorem refine_expanding {S : Vertices} (E : Edges) (s : ℝ) (P : Finpartition S) :
    ∃ (R : Finpartition S) (c : ℕ), CutRun E s P R c ∧ R ≤ P ∧
      (∀ U ∈ R.parts, Expands U E s) ∧ c + potential R ≤ potential P ∧
      ((separated E R).card : ℝ) ≤ (separated E P).card + s * c := by
  classical
  by_cases good : ∀ U ∈ P.parts, Expands U E s
  · exact ⟨P, 0, .done _, le_rfl, good, by simp, by simp⟩
  push Not at good
  obtain ⟨U, hU, hbad⟩ := good
  unfold Expands at hbad
  push Not at hbad
  obtain ⟨A, hA, hbad⟩ := hbad
  rw [← Nat.cast_min] at hbad
  have hm : 0 < min A.card (U \ A).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hbad
    simp only [Nat.cast_zero, mul_zero] at hbad
    exact (not_lt_of_ge (Nat.cast_nonneg _) hbad)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hm
  obtain ⟨R, hRP, hparts, hsum⟩ := split_part P hU hA (Finset.card_pos.mp ha) (Finset.card_pos.mp hb)
  have hdrop : min A.card (U \ A).card + potential R ≤ potential P := by
    have h₁ := mass_split ha hb
    rw [add_comm A.card, Finset.card_sdiff_add_card_eq_card hA] at h₁
    have h₂ := hsum (fun V => mass V.card)
    change potential R + mass U.card = potential P + _ + _ at h₂
    omega
  have hsep : ((separated E R).card : ℝ) ≤ (separated E P).card + s * (min A.card (U \ A).card : ℕ) := by
    have h₁ := hsum (fun V => (ins V E).card)
    have h₂ := cut_edge_count (U := U) (A := A) E
    have h₃ := separated_add_inside E R
    have h₄ := separated_add_inside E P
    have h₅ : (separated E R).card ≤ (separated E P).card + (cross A (U \ A) E).card := by omega
    exact (show ((separated E R).card : ℝ) ≤ (separated E P).card + (cross A (U \ A) E).card by
      exact_mod_cast h₅).trans (add_le_add_right hbad.le _)
  have hlt : potential R < potential P := by omega
  obtain ⟨F,c,hrun,hFR,hgood,hbudget,hcost⟩ := refine_expanding E s R
  refine ⟨F, _, .split hU hA hbad hparts hrun, hFR.trans hRP, hgood, by omega, ?_⟩
  rw [Nat.cast_add, mul_add]
  linarith
termination_by potential P

/-- Levels `0,...,J` are numbered strongest first. `charge j` counts cuts
from the root *through* level `j`, not just those at level `j`. -/
structure Hierarchy (S : Vertices) (E : Edges) (s : ℕ → ℝ) (J : ℕ) where
  level : ℕ → Finpartition S
  charge : ℕ → ℕ
  first : ∃ root : Finpartition S, root.parts = {S} ∧ CutRun E (s J) root (level J) (charge J)
  cuts : ∀ j < J, ∃ c, CutRun E (s j) (level (j+1)) (level j) c ∧ charge j = charge (j+1) + c
  nested : ∀ j < J, level j ≤ level (j+1)
  expands : ∀ j ≤ J, ∀ U ∈ (level j).parts, Expands U E (s j)
  budget : ∀ j ≤ J, charge j + potential (level j) ≤ mass S.card
  lost : ∀ j ≤ J, ((separated E (level j)).card : ℝ) ≤ s j * charge j

/-- Construct a nested hierarchy by processing the thresholds in reverse.
The upper bound on `charge 0` is a single budget for the entire construction. -/
theorem cut_hierarchy {S : Vertices} {E : Edges} (hS : S.Nonempty) (hE : On S E)
    (s : ℕ → ℝ) (hs : Antitone s) (J : ℕ) : Nonempty (Hierarchy S E s J) := by
  classical
  induction J generalizing s with
  | zero =>
    let root : Finpartition S := Finpartition.indiscrete hS.ne_empty
    have hp : root.parts = {S} := rfl
    have hsep : separated E root = ∅ := by simp [separated, hp, ins_of_on hE]
    obtain ⟨R,c,hr,_,hex,hbudget,hlost⟩ := refine_expanding E (s 0) root
    exact ⟨{
      level := fun _ => R
      charge := fun _ => c
      first := ⟨root, hp, hr⟩
      cuts := by omega
      nested := by omega
      expands := by rintro _ (_ | ⟨⟩); exact hex
      budget := fun _ _ => by simpa only [potential, hp, Finset.sum_singleton] using hbudget
      lost := by rintro _ (_ | ⟨⟩); simpa only [hsep, Finset.card_empty, Nat.cast_zero, zero_add] using hlost }⟩
  | succ J ih =>
    obtain ⟨H⟩ := ih (fun j => s (j+1)) (fun _ _ h => hs (Nat.succ_le_succ h))
    obtain ⟨R,c,hr,hn,he,hbudget,hlost⟩ := refine_expanding E (s 0) (H.level 0)
    let P' : ℕ → Finpartition S | 0 => R | j+1 => H.level j
    let c' : ℕ → ℕ | 0 => H.charge 0 + c | j+1 => H.charge j
    refine ⟨⟨P', c', H.first, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro (_ | j) hj
      · exact ⟨c, hr, rfl⟩
      · exact H.cuts j (by omega)
    · rintro (_ | j) hj
      · exact hn
      · exact H.nested j (by omega)
    · rintro (_ | j) hj
      · exact he
      · exact H.expands j (by omega)
    · rintro (_ | j) hj
      · have := H.budget 0 (Nat.zero_le _)
        change H.charge 0 + c + potential R ≤ _
        omega
      · exact H.budget j (by omega)
    · rintro (_ | j) hj
      · have hh : ((separated E (H.level 0)).card : ℝ) ≤ s 1 * H.charge 0 := H.lost 0 (Nat.zero_le _)
        have hc := mul_le_mul_of_nonneg_right (hs (show 0 ≤ 1 by decide)) (Nat.cast_nonneg (α := ℝ) (H.charge 0))
        change ((separated E R).card : ℝ) ≤ s 0 * (H.charge 0 + c : ℕ)
        rw [Nat.cast_add, mul_add]
        linarith
      · exact H.lost j (by omega)

/-- All edges separated through a given level satisfy the weak-threshold bound. -/
theorem Hierarchy.separated_le {S E s J} (H : Hierarchy S E s J) {j : ℕ} (hj : j ≤ J)
    (hs : 0 ≤ s j) : ((separated E (H.level j)).card : ℝ) ≤ s j * mass S.card := by
  have h := H.budget j hj
  have hc : H.charge j ≤ mass S.card := by omega
  exact (H.lost j hj).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hs)

/-- Real-log form of the cumulative min-side charge bound (in particular for `j = 0`). -/
theorem Hierarchy.charge_le_logb {S E s J} (H : Hierarchy S E s J) {j : ℕ} (hj : j ≤ J) :
    (H.charge j : ℝ) ≤ S.card * Real.logb 2 S.card := by
  have h := H.budget j hj
  exact (Nat.cast_le.mpr (show H.charge j ≤ mass S.card by omega)).trans (mass_le_logb _)

private theorem part_mono {S : Vertices} {P R : Finpartition S} (h : P ≤ R) {x : ℕ} (hx : x ∈ S) :
    P.part x ⊆ R.part x := by
  obtain ⟨A,hA,hsub⟩ := h (P.part_mem.mpr hx)
  rw [R.part_eq_of_mem hA (hsub (P.mem_part hx))]
  exact hsub

/-- If too many edges remain to fit in parts of order `t`, some part is larger. -/
theorem exists_large_part {S : Vertices} (E : Edges) (P : Finpartition S) {t : ℝ}
    (hbig : (S.card : ℝ) * t + (separated E P).card < E.card) : ∃ U ∈ P.parts, t < U.card := by
  by_contra! h
  have hsum : ((∑ U ∈ P.parts, (ins U E).card : ℕ) : ℝ) ≤ S.card * t := by
    rw [Nat.cast_sum]
    calc ∑ U ∈ P.parts, ((ins U E).card : ℝ) ≤ ∑ U ∈ P.parts, (U.card : ℝ) * t := by
          apply Finset.sum_le_sum
          intro U hU
          calc ((ins U E).card : ℝ) ≤ (U.card : ℝ)^2 := by exact_mod_cast card_ins_le_sq U E
            _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (h U hU) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, P.sum_card_parts]
  have he : ((separated E P).card : ℝ) + ((∑ U ∈ P.parts, (ins U E).card : ℕ) : ℝ) = E.card := by
    exact_mod_cast separated_add_inside E P
  linarith

/-- Multiplicative pigeonhole principle, with a strict lower bound at the first level. -/
theorem size_plateau {u : ℕ → ℝ} {B t n : ℝ} {J : ℕ} (hB : 0 < B) (h₀ : t < u 0)
    (hJ : u J ≤ n) (hcap : n ≤ B ^ J * t) : ∃ j < J, u (j+1) ≤ B * u j := by
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ J) : B ^ i * t < u i := by
    induction i with
    | zero => simpa only [pow_zero, one_mul] using h₀
    | succ i ih =>
      calc B ^ (i+1) * t = B * (B ^ i * t) := by rw [pow_succ]; ring
        _ < B * u i := mul_lt_mul_of_pos_left (ih (by omega)) hB
        _ < _ := h i (by omega)
  exact (not_lt_of_ge (hJ.trans hcap)) (grow J le_rfl)

/-- Parameterized extraction. `t` is the desired order in the finest
partition, `B` the permitted one-step growth. No graph hypothesis other
than the numerical density inequality is needed once the hierarchy is given. -/
theorem extract_at_scales {S E s J} (H : Hierarchy S E s J) (hs : ∀ j, 0 ≤ s j)
    {t B : ℝ} (hB : 0 < B) (hcap : (S.card : ℝ) ≤ B ^ J * t)
    (hdense : (S.card : ℝ) * t + s 0 * mass S.card < E.card) :
    ∃ j < J, ∃ Q W : Vertices, Q ⊆ W ∧ W ⊆ S ∧ t < Q.card ∧ (W.card : ℝ) ≤ B * Q.card ∧
      Expands Q E (s j) ∧ Expands W E (s (j+1)) ∧
      ((cross W (S \ W) E).card : ℝ) ≤ s (j+1) * mass S.card := by
  classical
  have h0 := H.separated_le (Nat.zero_le J) (hs 0)
  obtain ⟨U,hU,hbig⟩ := exists_large_part E (H.level 0) (t := t) (by linarith)
  obtain ⟨x,hx⟩ := (H.level 0).nonempty_of_mem_parts hU
  have hxs := (H.level 0).subset hU hx
  let f := fun j => (H.level j).part x
  have hf (i : ℕ) : f i ∈ (H.level i).parts := (H.level i).part_mem.mpr hxs
  have hstart : f 0 = U := (H.level 0).part_eq_of_mem hU hx
  have step (i : ℕ) (hi : i < J) : f i ⊆ f (i+1) := part_mono (H.nested i hi) hxs
  have sub (i : ℕ) (hi : i ≤ J) : U ⊆ f i := by
    induction i with
    | zero => rw [hstart]
    | succ i ih => exact (ih (by omega)).trans (step i (by omega))
  obtain ⟨j,hj,hsize⟩ := size_plateau (u := fun i => ((f i).card : ℝ)) hB
    (hstart ▸ hbig) (Nat.cast_le.mpr (Finset.card_le_card ((H.level J).subset (hf J)))) hcap
  refine ⟨j,hj,f j,f (j+1),step j hj,(H.level (j+1)).subset (hf _),
    hbig.trans_le (Nat.cast_le.mpr (Finset.card_le_card (sub j hj.le))),hsize,
    H.expands j hj.le _ (hf j), H.expands (j+1) hj _ (hf _), ?_⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card (cross_subset_separated E _ (hf _)))).trans
    (H.separated_le hj (hs _))

/- The logarithmic scale and the absolute growth factor -/

/-- `L = log n`. The threshold at level `j` is `n / scale L j`. -/
noncomputable def scale (L : ℝ) (j : ℕ) : ℝ := (L ^ 28) ^ (120 ^ j : ℕ)

@[simp] theorem scale_zero (L : ℝ) : scale L 0 = L ^ 28 := by simp [scale]

theorem scale_succ (L : ℝ) (j : ℕ) : scale L (j+1) = scale L j ^ 120 := by
  rw [scale, pow_succ (120 : ℕ), pow_mul]; rfl

theorem scale_mono {L : ℝ} (hL : 1 ≤ L) : Monotone (scale L) := fun _ _ h =>
  pow_le_pow_right₀ (one_le_pow₀ hL) (Nat.pow_le_pow_right (by decide : 0 < 120) h)

theorem scale_pos {L : ℝ} (hL : 0 < L) (j : ℕ) : 0 < scale L j := pow_pos (pow_pos hL _) _

/-- An absolute comparison factor; independent of the graph, the level and the order. -/
noncomputable def orderFactor : ℝ := 120 ^ 52

theorem orderFactor_pos : 0 < orderFactor := pow_pos (by norm_num : (0:ℝ) < 120) 52

open Filter in
/-- Pick `J` with `√L < 120^J ≤ 120√L`. This gives enough multiplicative
steps to recover `L^26`, while `28 * 120^J * log L ≤ L / 1000` eventually. -/
theorem eventually_scales : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log n ∧
    ∃ J : ℕ, (Real.log n)^26 ≤ orderFactor ^ J ∧ scale (Real.log n) J ≤ (n : ℝ)^(1/1000 : ℝ) := by
  have hto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ L : ℝ in atTop, Real.log L ≤ Real.sqrt L / 3360000 := by
    filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
      (by norm_num : (0:ℝ) < 1/3360000), eventually_ge_atTop (1:ℝ)] with L h hL
    change ‖Real.log L‖ ≤ (1/3360000 : ℝ) * ‖L ^ (1/2 : ℝ)‖ at h
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
      abs_of_nonneg (Real.sqrt_nonneg _)] at h
    linarith
  filter_upwards [hto.eventually_ge_atTop 2, hto.eventually hsmall, eventually_ge_atTop (1:ℕ)] with n hL hs hn
  let L := Real.log n
  change 2 ≤ L at hL
  change Real.log L ≤ Real.sqrt L / 3360000 at hs
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 1 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  obtain ⟨i, hlo, hhi⟩ := exists_nat_pow_near (Real.one_le_sqrt.mpr h1) (by norm_num : (1:ℝ) < 120)
  let J := i+1
  have hu : (120:ℝ)^J ≤ 120 * Real.sqrt L := by
    rw [show J = i+1 by rfl, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hlo (by norm_num)
  refine ⟨hL, J, ?_, ?_⟩
  · calc L ^ 26 = (Real.sqrt L)^52 := by rw [show 52 = 2*26 by decide, pow_mul, Real.sq_sqrt hpos.le]
      _ ≤ ((120:ℝ)^J)^52 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hhi.le _
      _ = orderFactor ^ J := by rw [orderFactor, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · apply (Real.log_le_log_iff (scale_pos hpos J) (Real.rpow_pos_of_pos hn' _)).mp
    rw [scale, Real.log_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_rpow hn']
    change (120:ℝ)^J * (28 * Real.log L) ≤ (1/1000) * L
    calc (120:ℝ)^J * (28 * Real.log L) ≤ (120 * Real.sqrt L) * (28 * (Real.sqrt L / 3360000)) :=
          mul_le_mul hu (mul_le_mul_of_nonneg_left hs (by norm_num))
            (mul_nonneg (by norm_num) (Real.log_nonneg h1)) (by positivity)
      _ = _ := by nlinarith [Real.sq_sqrt hpos.le]

private theorem strong_budget_le {n : ℝ} (hn : 0 ≤ n) (hL : 2 ≤ Real.log n) :
    n / (Real.log n)^28 * (n * Real.logb 2 n) ≤ n^2 / (Real.log n)^26 := by
  let L := Real.log n
  change 2 ≤ L at hL
  have hpos : 0 < L := by linarith
  have hlog : Real.logb 2 n ≤ L^2 := by
    calc Real.logb 2 n = L / Real.log 2 := rfl
      _ ≤ 2 * L := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr (by
        have half : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [mul_le_mul_of_nonneg_left half hpos.le])
      _ ≤ L^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hL hpos.le
  calc n / L^28 * (n * Real.logb 2 n) ≤ n / L^28 * (n * L^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hn) (by positivity)
    _ = n^2/L^26 := by field_simp

open Filter Asymptotics in
/-- The entire strongest-threshold cut budget is little-o of the dense edge count. -/
theorem strong_budget_isLittleO {e : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 / (Real.log n)^24 ≤ e n) :
    (fun n : ℕ => (n:ℝ) / (Real.log n)^28 * (n * Real.logb 2 n)) =o[atTop] e := by
  apply IsLittleO.of_bound
  intro c hc
  have hto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hto.eventually_ge_atTop 2, hto.eventually_ge_atTop (1/c), he] with n hL hLc he
  let L := Real.log n
  change 2 ≤ L at hL
  have hpos : 0 < L := by linarith
  have h₁ : 1 ≤ c * L := by linarith [(div_le_iff₀ hc).mp hLc]
  have h₂ : 1 ≤ c * L^2 := h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (L-2)]) hc.le)
  have hlog : 0 ≤ Real.logb 2 n := (Nat.cast_nonneg _).trans (Real.natLog_le_logb n 2)
  have he₀ : 0 ≤ e n := (show 0 ≤ (n:ℝ)^2/L^24 by positivity).trans he
  change ‖(n:ℝ)/L^28 * (n * Real.logb 2 n)‖ ≤ c * ‖e n‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/L^28 * (n * Real.logb 2 n)),
    abs_of_nonneg he₀]
  calc (n:ℝ)/L^28 * (n * Real.logb 2 n) ≤ (n:ℝ)^2/L^26 := strong_budget_le (Nat.cast_nonneg _) hL
    _ ≤ (c*L^2) * ((n:ℝ)^2/L^26) := le_mul_of_one_le_left (by positivity) h₂
    _ = c * ((n:ℝ)^2/L^24) := by field_simp
    _ ≤ c * e n := mul_le_mul_of_nonneg_left he hc.le

/-- At the strongest threshold, even the full cut budget leaves too many
edges for every part to have order at most `n / (log n)^26`. -/
theorem dense_budget (n : ℕ) (hL : 2 ≤ Real.log n) :
    (n:ℝ) * (n / (Real.log n)^26) + n / (Real.log n)^28 * mass n ≤ (n:ℝ)^2 / (Real.log n)^24 := by
  let L := Real.log n
  change 2 ≤ L at hL
  have hpos : 0 < L := by linarith
  have hcost : (n:ℝ)/L^28 * mass n ≤ (n:ℝ)^2/L^26 :=
    (mul_le_mul_of_nonneg_left (mass_le_logb n) (by positivity : 0 ≤ (n:ℝ)/L^28)).trans
      (strong_budget_le (Nat.cast_nonneg _) hL)
  calc (n:ℝ) * (n/L^26) + n/L^28 * mass n ≤ (n:ℝ) * (n/L^26) + n^2/L^26 := add_le_add_right hcost _
    _ = 2 * (n:ℝ)^2 / L^26 := by ring
    _ ≤ L^2 * (n:ℝ)^2 / L^26 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (L-2)] : 2 ≤ L^2) (sq_nonneg _)) (by positivity)
    _ = (n:ℝ)^2 / L^24 := by field_simp

/-- Sharp form with the explicit absolute factor `120^52`. In fact the chosen
part has order exceeding `n/L^26`, its parent expands at `n/h^120`, and the
boundary estimate does not need the extra factor `1 + log n`. -/
theorem dense_cluster_sharp : ∃ N : ℕ, ∀ (S : Vertices) (E : Edges), N ≤ S.card → On S E →
    let n : ℝ := S.card
    let L := Real.log n
    n^2 / L^24 < E.card → ∃ (Q W : Vertices) (h : ℝ), Q ⊆ W ∧ W ⊆ S ∧
      (W.card : ℝ) ≤ orderFactor * Q.card ∧ L^28 ≤ h ∧ h^120 ≤ n^(1/1000 : ℝ) ∧
      n/L^26 < Q.card ∧ n/h ≤ Q.card ∧ Expands Q E (n/h) ∧ Expands W E (n/h^120) ∧
      ((cross W (S \ W) E).card : ℝ) ≤ n^2 * Real.logb 2 n / h^120 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp eventually_scales
  refine ⟨max N 1, ?_⟩
  intro S E hn hE
  dsimp only
  intro hdense
  let n : ℝ := S.card
  let L := Real.log n
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨hL,J,hcover,hJ⟩ := hN S.card (by omega)
  change 2 ≤ L at hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  let s := fun j => n / scale L j
  have hs (j : ℕ) : 0 ≤ s j := div_nonneg hn0 (scale_pos hLpos j).le
  have hanti : Antitone s := fun _ _ h =>
    div_le_div_of_nonneg_left hn0 (scale_pos hLpos _) (scale_mono hL1 h)
  obtain ⟨H⟩ := cut_hierarchy hS hE s hanti J
  have hcap : n ≤ orderFactor ^ J * (n/L^26) := by
    calc n = L^26 * (n/L^26) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcover (div_nonneg hn0 (pow_nonneg hLpos.le _))
  have hd : n * (n/L^26) + s 0 * mass S.card < E.card := by
    simpa only [s, scale_zero] using (dense_budget S.card hL).trans_lt hdense
  obtain ⟨j,hj,Q,W,hQW,hWS,hlarge,hsize,heQ,heW,hcross⟩ :=
    extract_at_scales H hs orderFactor_pos hcap hd
  have hbase : L ^ 28 ≤ scale L j := by simpa only [scale_zero] using scale_mono hL1 (Nat.zero_le j)
  refine ⟨Q, W, scale L j, hQW, hWS, hsize, hbase, ?_, hlarge, ?_, heQ, ?_, ?_⟩
  · rw [← scale_succ]; exact (scale_mono hL1 hj).trans hJ
  · exact (div_le_div_of_nonneg_left hn0 (pow_pos hLpos 26)
      ((pow_le_pow_right₀ hL1 (by decide : 26 ≤ 28)).trans hbase)).trans hlarge.le
  · simpa only [s, scale_succ] using heW
  · calc ((cross W (S \ W) E).card : ℝ) ≤ s (j+1) * mass S.card := hcross
      _ ≤ s (j+1) * (n * Real.logb 2 n) := mul_le_mul_of_nonneg_left (mass_le_logb _) (hs _)
      _ = _ := by dsimp only [s]; rw [scale_succ]; ring

end Cluster

/-- Dense-cluster extraction. All logarithms are natural except for the
explicit `Real.logb 2` in the cut budget. The order cutoff and the comparison
constant are uniform over all graphs. -/
theorem dense_cluster : ∃ (B : ℝ) (N : ℕ), 0 < B ∧
    ∀ (S : Vertices) (E : Edges), N ≤ S.card → On S E →
      let n : ℝ := S.card
      let L := Real.log n
      n^2 / L^24 < E.card → ∃ (Q W : Vertices) (h : ℝ), Q ⊆ W ∧ W ⊆ S ∧
        (W.card : ℝ) ≤ B * Q.card ∧ L^28 ≤ h ∧ h^120 ≤ n^(1/1000 : ℝ) ∧
        n/h ≤ Q.card ∧ Expands Q E (n/h) ∧
        ((cross W (S \ W) E).card : ℝ) ≤ n^2 * Real.logb 2 n * (1 + L) / h^120 := by
  obtain ⟨N,hN⟩ := Cluster.dense_cluster_sharp
  refine ⟨Cluster.orderFactor, N, Cluster.orderFactor_pos, ?_⟩
  intro S E hn hE
  dsimp only
  intro hdense
  obtain ⟨Q,W,h,hQW,hWS,hsize,hbase,hgap,_,hk,hex,_,hcross⟩ := hN S E hn hE hdense
  refine ⟨Q,W,h,hQW,hWS,hsize,hbase,hgap,hk,hex,hcross.trans ?_⟩
  have hl : 0 ≤ Real.logb 2 S.card :=
    (Nat.cast_nonneg (Nat.log 2 S.card)).trans (Real.natLog_le_logb S.card 2)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hl)
    (le_add_of_nonneg_right (Real.log_natCast_nonneg _))) ((even_two_mul (60 : ℕ)).pow_nonneg h)

end CyclePartition
