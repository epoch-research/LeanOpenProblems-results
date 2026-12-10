import Submission.RainbowPartitionSampling

/-!
# Bounded partitions into even rainbow cyclic orderings

A properly edge-colored complete graph on a sufficiently large even finite
vertex set is partitioned into an absolute constant number of even rainbow
cyclic orderings. No finiteness assumption on the color type is used.

This is auxiliary infrastructure only, not a proof of Erdős–Gallai.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped BigOperators Classical
open Finset

namespace RainbowCliquePartition

open RainbowPartitionSampling

variable {V κ : Type*} [Fintype V]

/-- The unordered, non-loop edges of a fixed color. -/
noncomputable def colorClass (col : Sym2 V → κ) (c : κ) : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter (fun e => col e = c)

/-- Number of non-loop edges of a fixed color inside a vertex set. -/
noncomputable def edgeCount (col : Sym2 V → κ) (S : Finset V) (c : κ) : ℕ :=
  ((colorClass col c).filter (fun e => e.toFinset ⊆ S)).card

/-- A vertex part of a labeling. -/
noncomputable def part {A : Type*} (f : V → A) (a : A) : Finset V :=
  univ.filter (fun v => f v = a)

@[simp] theorem mem_part {A : Type*} (f : V → A) (a : A) (v : V) :
    v ∈ part f a ↔ f v = a := by simp [part]

/-- Properness makes every color class a matching. -/
theorem colorClass_disjoint (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (c : κ) : ((colorClass col c : Finset (Sym2 V)) : Set (Sym2 V)).PairwiseDisjoint
      Sym2.toFinset := by
  classical
  intro e he d hd hne
  apply Finset.disjoint_left.mpr
  intro v hve hvd
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hve)
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hvd)
  have he' : v ≠ a ∧ col s(v, a) = c := by simpa [colorClass] using he
  have hd' : v ≠ b ∧ col s(v, b) = c := by simpa [colorClass] using hd
  have hab := hp v a b he'.1.symm hd'.1.symm (he'.2.trans hd'.2.symm)
  exact hne (by rw [hab])

theorem colorClass_card_toFinset (col : Sym2 V → κ) (c : κ) :
    ∀ e ∈ colorClass col c, e.toFinset.card = 2 := by
  intro e he
  exact Sym2.card_toFinset_of_not_isDiag e
    (SimpleGraph.not_isDiag_of_mem_edgeFinset (mem_filter.mp he).1)

/-- A deliberately loose bound on the size of a matching. -/
theorem colorClass_card_le (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (c : κ) : (colorClass col c).card ≤ Fintype.card V := by
  classical
  have h := (colorClass col c).biUnion Sym2.toFinset |>.card_le_univ
  rw [card_biUnion (colorClass_disjoint col hp c)] at h
  have hs : (∑ e ∈ colorClass col c, e.toFinset.card) = 2 * (colorClass col c).card := by
    simp [sum_congr rfl (colorClass_card_toFinset col c), Nat.mul_comm]
  rw [hs] at h
  omega

/-- The finite palette of represented non-loop colors. -/
noncomputable def palette (col : Sym2 V → κ) : Finset κ :=
  (⊤ : SimpleGraph V).edgeFinset.image col

theorem palette_card_le (col : Sym2 V → κ) :
    (palette col).card ≤ (Fintype.card V) ^ 2 := by
  have hsym : Fintype.card (Sym2 V) ≤ Fintype.card (V × V) := by
    apply Fintype.card_le_of_surjective (fun p : V × V => s(p.1, p.2))
    intro e
    induction e using Sym2.inductionOn with
    | hf v w => exact ⟨(v, w), rfl⟩
  calc
    _ ≤ (⊤ : SimpleGraph V).edgeFinset.card := card_image_le
    _ ≤ Fintype.card (Sym2 V) := card_le_univ _
    _ ≤ Fintype.card (V × V) := hsym
    _ = _ := by simp [pow_two]

@[simp] theorem count_singletons {A : Type*} (f : V → A) (a : A) :
    count (univ : Finset V) (fun v => {v}) a f = (part f a).card := by
  simp [count, part]

@[simp] theorem count_colorClass {A : Type*} (col : Sym2 V → κ)
    (f : V → A) (a : A) (c : κ) :
    count (colorClass col c) Sym2.toFinset a f = edgeCount col (part f a) c := by
  simp [count, edgeCount, Finset.subset_iff]

/-- A uniform random labeling has simultaneously large parts and small
restricted color classes whenever the finite union bound is below one. -/
theorem exists_good_labeling (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (hprob : (partCount : ℝ) * ((Fintype.card V : ℝ) ^ 2 + 1) *
      decay (Fintype.card V) < 1) :
    ∃ f : V → Fin partCount, ∀ a,
      (Fintype.card V : ℝ) / 4194304 ≤ (part f a).card ∧
      ∀ c, (edgeCount col (part f a) c : ℝ) ≤ (Fintype.card V : ℝ) / 34359738368 := by
  classical
  let : Nonempty (Fin partCount) := ⟨⟨0, by decide⟩⟩
  let I := Fin partCount × Option (palette col)
  let P : I → (V → Fin partCount) → Prop := fun i f =>
    match i.2 with
    | none => ((part f i.1).card : ℝ) < (Fintype.card V : ℝ) / 4194304
    | some c => (Fintype.card V : ℝ) / 34359738368 < edgeCount col (part f i.1) c.1
  have hb (i : I) : (𝔼 f : V → Fin partCount, if P i f then (1 : ℝ) else 0) ≤
      decay (Fintype.card V) := by
    obtain ⟨a, c⟩ := i
    cases c with
    | none => simpa [P] using vertex_lower_tail (V := V) a
    | some c =>
        simpa [P] using matching_upper_tail (colorClass col c.1) Sym2.toFinset
          (colorClass_disjoint col hp c.1) (colorClass_card_toFinset col c.1)
          (colorClass_card_le col hp c.1) a
  have hcard : (Fintype.card I : ℝ) ≤ (partCount : ℝ) * ((Fintype.card V : ℝ) ^ 2 + 1) := by
    have hc := palette_card_le col
    simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_coe, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    gcongr
    exact_mod_cast hc
  obtain ⟨f, hf⟩ := RainbowPartitionSampling.exists_avoiding (univ : Finset I) P (by
    calc
      _ ≤ ∑ _i : I, decay (Fintype.card V) := sum_le_sum (fun i _ => hb i)
      _ = (Fintype.card I : ℝ) * decay (Fintype.card V) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (partCount : ℝ) * ((Fintype.card V : ℝ) ^ 2 + 1) * decay (Fintype.card V) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ < 1 := hprob)
  simp only [mem_univ, forall_true_left] at hf
  refine ⟨f, fun a => ⟨?_, fun c => ?_⟩⟩
  · exact le_of_not_gt (hf (a, none))
  · by_cases hc : c ∈ palette col
    · exact le_of_not_gt (hf (a, some ⟨c, hc⟩))
    · have hz : colorClass col c = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have he' := mem_filter.mp he
        exact hc (mem_image.mpr ⟨e, he'.1, he'.2⟩)
      simp only [edgeCount, hz, filter_empty, card_empty, Nat.cast_zero]
      positivity

/-- Restricting the vertex set never increases a color-class count. -/
theorem edgeCount_mono (col : Sym2 V → κ) {S T : Finset V} (hST : S ⊆ T) (c : κ) :
    edgeCount col S c ≤ edgeCount col T c := by
  apply card_mono
  intro e he
  obtain ⟨he, hS⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, hS.trans hST⟩

/-- Trim one vertex from each odd part. The color bound retains enough slack
to put all discarded vertices into one part later. -/
theorem exists_even_parts (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (hlarge : 72057594037927936 ≤ Fintype.card V)
    (hprob : (partCount : ℝ) * ((Fintype.card V : ℝ) ^ 2 + 1) *
      decay (Fintype.card V) < 1) :
    ∃ S : Fin partCount → Finset V,
      Pairwise (fun a b => Disjoint (S a) (S b)) ∧
      (∀ a, Even (S a).card ∧ 16 ≤ (S a).card ∧
        ∀ c, 4096 * (edgeCount col (S a) c + partCount) ≤ (S a).card) ∧
      (univ \ univ.biUnion S).card ≤ partCount := by
  classical
  obtain ⟨f, hf⟩ := exists_good_labeling col hp hprob
  have hex (a : Fin partCount) : ∃ T ⊆ part f a, T.card = 2 * ((part f a).card / 2) :=
    exists_subset_card_eq (Nat.mul_div_le (part f a).card 2)
  choose S hsub hcard using hex
  have hone (a : Fin partCount) : (part f a).card ≤ (S a).card + 1 := by
    rw [hcard]
    omega
  refine ⟨S, ?_, ?_, ?_⟩
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    exact hab ((mem_part f a v).mp (hsub a hva) |>.symm.trans
      ((mem_part f b v).mp (hsub b hvb)))
  · intro a
    have hsize := (hf a).1
    have hlarge' : (72057594037927936 : ℝ) ≤ Fintype.card V := by exact_mod_cast hlarge
    have hone' : ((part f a).card : ℝ) ≤ (S a).card + 1 := by exact_mod_cast hone a
    refine ⟨hcard a ▸ even_two_mul _, ?_, fun c => ?_⟩
    · have h : (16 : ℝ) ≤ (S a).card := by linarith
      exact_mod_cast h
    · have hmono : (edgeCount col (S a) c : ℝ) ≤ edgeCount col (part f a) c := by
        exact_mod_cast edgeCount_mono col (hsub a) c
      have hx := (hf a).2 c
      have h : (4096 : ℝ) * ((edgeCount col (S a) c : ℝ) + partCount) ≤ (S a).card := by
        norm_num [partCount]
        linarith
      exact_mod_cast h
  · have hcover : univ \ univ.biUnion S ⊆
        univ.biUnion (fun a : Fin partCount => part f a \ S a) := by
      intro v hv
      simp only [mem_sdiff, mem_univ, mem_biUnion, true_and] at hv ⊢
      exact ⟨f v, by simp, fun hs => hv ⟨f v, hs⟩⟩
    calc
      _ ≤ (univ.biUnion (fun a : Fin partCount => part f a \ S a)).card := card_mono hcover
      _ ≤ ∑ a : Fin partCount, (part f a \ S a).card := card_biUnion_le
      _ ≤ ∑ _a : Fin partCount, 1 := by
        apply sum_le_sum
        intro a ha
        rw [card_sdiff_of_subset (hsub a)]
        have := hone a
        omega
      _ = partCount := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Adding vertices to a properly colored clique adds at most one edge per
new vertex to any single color class. -/
theorem edgeCount_union_le (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (S T : Finset V) (c : κ) :
    edgeCount col (S ∪ T) c ≤ edgeCount col S c + T.card := by
  classical
  let A := (colorClass col c).filter (fun e => e.toFinset ⊆ S)
  let E := (colorClass col c).filter (fun e => e.toFinset ⊆ S ∪ T)
  let D := E \ A
  have hAE : A ⊆ E := by
    intro e he
    obtain ⟨he, hS⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, hS.trans subset_union_left⟩
  have hDsub : D ⊆ colorClass col c := fun e he => (mem_filter.mp (mem_sdiff.mp he).1).1
  have hmeet (e : Sym2 V) (he : e ∈ D) : (e.toFinset ∩ T).Nonempty := by
    obtain ⟨heE, heA⟩ := mem_sdiff.mp he
    have hec := (mem_filter.mp heE).1
    have hST := (mem_filter.mp heE).2
    have hnS : ¬e.toFinset ⊆ S := fun hS => heA (mem_filter.mpr ⟨hec, hS⟩)
    obtain ⟨v, hve, hvS⟩ := Finset.not_subset.mp hnS
    exact ⟨v, mem_inter.mpr ⟨hve, (mem_union.mp (hST hve)).resolve_left hvS⟩⟩
  have hdisj : (D : Set (Sym2 V)).PairwiseDisjoint (fun e => e.toFinset ∩ T) := by
    intro e he d hd hne
    exact (colorClass_disjoint col hp c (hDsub he) (hDsub hd) hne).mono
      inter_subset_left inter_subset_left
  have hD : D.card ≤ T.card := by
    calc
      _ = ∑ _e ∈ D, 1 := by simp
      _ ≤ ∑ e ∈ D, (e.toFinset ∩ T).card :=
        sum_le_sum (fun e he => one_le_card.mpr (hmeet e he))
      _ = (D.biUnion (fun e => e.toFinset ∩ T)).card := (card_biUnion hdisj).symm
      _ ≤ T.card := card_mono (biUnion_subset.mpr (fun _ _ => inter_subset_right))
  have hsum : D.card + A.card = E.card := card_sdiff_add_card_eq_card hAE
  change E.card ≤ A.card + T.card
  omega

/-- Absorb a bounded even leftover set into one part. The extra `B` in the
input color bound exactly pays for all new edges of each color. -/
theorem complete_even_partition {I : Type*} [Fintype I] [Nonempty I]
    (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (heven : Even (Fintype.card V)) (B : ℕ) (S : I → Finset V)
    (hdisj : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hS : ∀ a, Even (S a).card ∧ 16 ≤ (S a).card ∧
      ∀ c, 4096 * (edgeCount col (S a) c + B) ≤ (S a).card)
    (hleft : (univ \ univ.biUnion S).card ≤ B) :
    ∃ T : I → Finset V,
      Pairwise (fun a b => Disjoint (T a) (T b)) ∧
      (∀ a, Even (T a).card ∧ 16 ≤ (T a).card ∧
        ∀ c, 4096 * edgeCount col (T a) c ≤ (T a).card) ∧
      univ.biUnion T = univ := by
  classical
  let R := (univ : Finset V) \ univ.biUnion S
  let a0 : I := Classical.choice inferInstance
  have hR (a : I) : Disjoint R (S a) := by
    apply Finset.disjoint_left.mpr
    intro v hvR hvS
    have hn := (mem_sdiff.mp hvR).2
    exact hn (mem_biUnion.mpr ⟨a, mem_univ _, hvS⟩)
  have hReven : Even R.card := by
    have hu : Even (univ.biUnion S).card := by
      rw [card_biUnion (fun a _ b _ hab => hdisj hab)]
      exact Finset.even_sum _ (fun a _ => (hS a).1)
    rw [show R.card = Fintype.card V - (univ.biUnion S).card by
      simp [R, card_sdiff_of_subset (subset_univ _)]]
    exact (Nat.even_sub (card_le_univ _)).mpr ⟨fun _ => hu, fun _ => heven⟩
  let T : I → Finset V := fun a => if a = a0 then S a ∪ R else S a
  have hinc (a : I) : S a ⊆ T a := by
    dsimp [T]
    split_ifs <;> simp
  have hdisjT : Pairwise (fun a b => Disjoint (T a) (T b)) := by
    intro a b hab
    by_cases ha : a = a0 <;> by_cases hb : b = a0
    · exact (hab (ha.trans hb.symm)).elim
    · simpa only [T, if_pos ha, if_neg hb, disjoint_union_left] using
        And.intro (hdisj hab) (hR b)
    · simpa only [T, if_neg ha, if_pos hb, disjoint_union_right] using
        And.intro (hdisj hab) (hR a).symm
    · simpa only [T, if_neg ha, if_neg hb] using hdisj hab
  refine ⟨T, hdisjT, ?_, ?_⟩
  · intro a
    have hcard := card_mono (hinc a)
    refine ⟨?_, (hS a).2.1.trans hcard, fun c => ?_⟩
    · by_cases ha : a = a0
      · simpa only [T, if_pos ha, card_union_of_disjoint (hR a).symm] using
          (hS a).1.add hReven
      · simpa only [T, if_neg ha] using (hS a).1
    · have hbound : edgeCount col (T a) c ≤ edgeCount col (S a) c + B := by
        by_cases ha : a = a0
        · simp only [T, if_pos ha]
          exact (edgeCount_union_le col hp (S a) R c).trans
            (Nat.add_le_add_left hleft _)
        · simp only [T, if_neg ha]
          omega
      exact (Nat.mul_le_mul_left 4096 hbound).trans ((hS a).2.2 c |>.trans hcard)
  · apply eq_univ_iff_forall.mpr
    intro v
    by_cases hv : v ∈ univ.biUnion S
    · obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨a, ha, hinc a hva⟩
    · apply mem_biUnion.mpr
      refine ⟨a0, mem_univ _, ?_⟩
      simp only [T, if_pos rfl]
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hv⟩)

/-- For every sufficiently large even vertex set there is an exact partition
into a fixed number of even parts, each suitable for the rainbow Hamilton lemma. -/
theorem exists_even_colorbound_partition (col : Sym2 V → κ)
    (hp : RainbowHamilton.Proper col) (heven : Even (Fintype.card V))
    (hlarge : 72057594037927936 ≤ Fintype.card V)
    (hprob : (partCount : ℝ) * ((Fintype.card V : ℝ) ^ 2 + 1) *
      decay (Fintype.card V) < 1) :
    ∃ T : Fin partCount → Finset V,
      Pairwise (fun a b => Disjoint (T a) (T b)) ∧
      (∀ a, Even (T a).card ∧ 16 ≤ (T a).card ∧
        ∀ c, 4096 * edgeCount col (T a) c ≤ (T a).card) ∧
      univ.biUnion T = univ := by
  let : Nonempty (Fin partCount) := ⟨⟨0, by decide⟩⟩
  obtain ⟨S, hdisj, hS, hleft⟩ := exists_even_parts col hp hlarge hprob
  exact complete_even_partition col hp heven partCount S hdisj hS hleft

/-- Pullback along an injection preserves proper edge coloring. -/
theorem proper_pullback {W : Type*} (col : Sym2 V → κ)
    (hp : RainbowHamilton.Proper col) (f : W → V) (hf : Function.Injective f) :
    RainbowHamilton.Proper (fun e => col (Sym2.map f e)) := by
  intro v a b ha hb hab
  apply hf
  exact hp (f v) (f a) (f b) (hf.ne ha) (hf.ne hb) hab

/-- A restricted color class injects into the ambient class inside the image. -/
theorem colorClass_pullback_card_le {W : Type*} [Fintype W] [DecidableEq W]
    (col : Sym2 V → κ) (S : Finset V) (f : W → V)
    (hf : Function.Injective f) (hS : ∀ w, f w ∈ S) (c : κ) :
    ((⊤ : SimpleGraph W).edgeFinset.filter (fun e => col (Sym2.map f e) = c)).card ≤
      edgeCount col S c := by
  classical
  apply card_le_card_of_injOn (Sym2.map f)
  · intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
      have he' : a ≠ b ∧ col s(f a, f b) = c := by simpa using he
      apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        exact ⟨by simpa using hf.ne he'.1, he'.2⟩
      · simpa [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          And.intro (hS a) (hS b)
  · exact (Sym2.map.injective hf).injOn

/-- An even simple cyclic ordering, with all cyclic-edge colors distinct.
The embedding supplies simplicity, including at the cyclic wraparound. -/
structure EvenRainbowCycle (col : Sym2 V → κ) where
  length : ℕ
  even_length : Even length
  length_ge_four : 4 ≤ length
  vertex : Fin length ↪ V
  rainbow : Function.Injective
    (fun i : Fin length => col s(vertex i, vertex (finRotate length i)))

namespace EvenRainbowCycle

/-- Vertex support of a cyclic ordering. -/
noncomputable def support {col : Sym2 V → κ} (C : EvenRainbowCycle col) : Finset V :=
  univ.map C.vertex

@[simp] theorem card_support {col : Sym2 V → κ} (C : EvenRainbowCycle col) :
    C.support.card = C.length := by simp [support]

@[simp] theorem mem_support {col : Sym2 V → κ} (C : EvenRainbowCycle col) (v : V) :
    v ∈ C.support ↔ ∃ i, C.vertex i = v := by simp [support]

/-- Consecutive vertices of the cyclic ordering are distinct; therefore each
cyclic edge is an edge of the complete simple graph. -/
theorem vertex_ne_next {col : Sym2 V → κ} (C : EvenRainbowCycle col) (i : Fin C.length) :
    C.vertex i ≠ C.vertex (finRotate C.length i) := by
  let : NeZero C.length := ⟨by have := C.length_ge_four; omega⟩
  have h1 : (1 : Fin C.length) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    have hn : 1 < C.length := by have := C.length_ge_four; omega
    simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hn] at hh
    omega
  intro h
  apply h1
  apply add_left_cancel (a := i)
  simpa only [finRotate_apply, add_zero] using (C.vertex.injective h).symm

/-- Every cyclic edge belongs to the complete simple graph. -/
theorem adjacent {col : Sym2 V → κ} (C : EvenRainbowCycle col) (i : Fin C.length) :
    (⊤ : SimpleGraph V).Adj (C.vertex i) (C.vertex (finRotate C.length i)) :=
  C.vertex_ne_next i

end EvenRainbowCycle

/-- The Hamilton theorem produces an even rainbow cycle on any suitable
finite vertex part, with exactly that prescribed support. -/
theorem exists_cycle_on_set (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (S : Finset V) (heven : Even S.card) (hsize : 16 ≤ S.card)
    (hcolor : ∀ c, 4096 * edgeCount col S c ≤ S.card) :
    ∃ C : EvenRainbowCycle col, C.support = S := by
  classical
  let f : Fin S.card → V := fun i => (S.equivFin.symm i).1
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  have hS : ∀ i, f i ∈ S := fun i => (S.equivFin.symm i).2
  let col' : Sym2 (Fin S.card) → κ := fun e => col (Sym2.map f e)
  have hp' : RainbowHamilton.Proper col' := proper_pullback col hp f hf
  have hc' (c : κ) : ((⊤ : SimpleGraph (Fin S.card)).edgeFinset.filter
      (fun e => col' e = c)).card ≤ S.card / 4096 := by
    apply (colorClass_pullback_card_le col S f hf hS c).trans
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr
    simpa only [Nat.mul_comm] using hcolor c
  obtain ⟨π, hπ⟩ := RainbowHamilton.exists_rainbow_cyclic_order_of_card_le col' hsize hp' hc'
  let C : EvenRainbowCycle col := {
    length := S.card
    even_length := heven
    length_ge_four := by omega
    vertex := ⟨fun i => f (π i), hf.comp π.injective⟩
    rainbow := hπ }
  refine ⟨C, ?_⟩
  ext v
  rw [EvenRainbowCycle.mem_support]
  constructor
  · rintro ⟨i, rfl⟩
    exact hS (π i)
  · intro hv
    refine ⟨π.symm (S.equivFin ⟨v, hv⟩), ?_⟩
    simp [C, f]

/-- Absolute threshold. Its definition uses only exponential decay and fixed
integers, not the vertex type, coloring, or number of colors. -/
noncomputable def threshold : ℕ :=
  max (Classical.choose RainbowPartitionSampling.exists_threshold) 72057594037927936

theorem threshold_large {n : ℕ} (hn : threshold ≤ n) : 72057594037927936 ≤ n :=
  (le_max_right _ _).trans hn

theorem threshold_union_bound {n : ℕ} (hn : threshold ≤ n) :
    (partCount : ℝ) * ((n : ℝ) ^ 2 + 1) * decay n < 1 :=
  (Classical.choose_spec RainbowPartitionSampling.exists_threshold).2 n
    ((le_max_left _ _).trans hn)

/-- **Absolute even rainbow clique partition.** Every properly edge-colored
complete graph on a sufficiently large even finite vertex set is partitioned
into exactly `2^20` even simple rainbow cyclic orderings, all of length at least
four. In particular the number of cycles is bounded by an absolute constant.
No finiteness assumption on the color type is needed. -/
theorem exists_rainbow_partition (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (heven : Even (Fintype.card V)) (hn : threshold ≤ Fintype.card V) :
    ∃ C : Fin partCount → EvenRainbowCycle col,
      Pairwise (fun a b => Disjoint (C a).support (C b).support) ∧
      univ.biUnion (fun a => (C a).support) = univ := by
  classical
  obtain ⟨T, hdisj, hT, hcover⟩ := exists_even_colorbound_partition col hp heven
    (threshold_large hn) (threshold_union_bound hn)
  have hex (a : Fin partCount) : ∃ C : EvenRainbowCycle col, C.support = T a :=
    exists_cycle_on_set col hp (T a) (hT a).1 (hT a).2.1 (hT a).2.2
  choose C hC using hex
  refine ⟨C, ?_, ?_⟩
  · intro a b hab
    simpa only [hC] using hdisj hab
  · simpa only [hC] using hcover

/-- A direct `Fin n` version of the full partition theorem. -/
theorem exists_rainbow_partition_fin {n : ℕ} (col : Sym2 (Fin n) → κ)
    (hp : RainbowHamilton.Proper col) (heven : Even n) (hn : threshold ≤ n) :
    ∃ C : Fin partCount → EvenRainbowCycle col,
      Pairwise (fun a b => Disjoint (C a).support (C b).support) ∧
      univ.biUnion (fun a => (C a).support) = univ := by
  obtain ⟨C, hdisj, hcover⟩ := exists_rainbow_partition col hp
    (by simpa using heven) (by simpa using hn)
  refine ⟨C, hdisj, ?_⟩
  simpa only [Finset.ext_iff, mem_biUnion, mem_univ, true_and, iff_true] using hcover

/-- Disjoint supports and complete coverage certify the exact total length. -/
theorem sum_lengths_eq_card {I : Type*} [Fintype I]
    {col : Sym2 V → κ} (C : I → EvenRainbowCycle col)
    (hdisj : Pairwise (fun a b => Disjoint (C a).support (C b).support))
    (hcover : univ.biUnion (fun a => (C a).support) = univ) :
    ∑ a, (C a).length = Fintype.card V := by
  have hc := congrArg Finset.card hcover
  rw [card_biUnion (fun a _ b _ hab => hdisj hab)] at hc
  simpa only [EvenRainbowCycle.card_support, card_univ] using hc

/-- A support-free interface: finitely many even rainbow cyclic orderings,
and their flattened vertex map is bijective onto the entire vertex set. -/
theorem exists_rainbow_orderings (col : Sym2 V → κ) (hp : RainbowHamilton.Proper col)
    (heven : Even (Fintype.card V)) (hn : threshold ≤ Fintype.card V) :
    ∃ length : Fin partCount → ℕ, ∃ vertex : ∀ a, Fin (length a) → V,
      (∀ a, Even (length a) ∧ 4 ≤ length a ∧ Function.Injective (vertex a) ∧
        Function.Injective (fun i => col s(vertex a i, vertex a (finRotate (length a) i)))) ∧
      Function.Bijective (fun p : (a : Fin partCount) × Fin (length a) => vertex p.1 p.2) := by
  classical
  obtain ⟨C, hdisj, hcover⟩ := exists_rainbow_partition col hp heven hn
  refine ⟨fun a => (C a).length, fun a => (C a).vertex, ?_, ?_, ?_⟩
  · intro a
    exact ⟨(C a).even_length, (C a).length_ge_four, (C a).vertex.injective, (C a).rainbow⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ he
    have hab : a = b := by
      by_contra hn
      have hd := hdisj hn
      have hia : (C a).vertex i ∈ (C a).support :=
        (EvenRainbowCycle.mem_support _ _).mpr ⟨i, rfl⟩
      have hib : (C a).vertex i ∈ (C b).support :=
        (EvenRainbowCycle.mem_support _ _).mpr ⟨j, he.symm⟩
      exact Finset.disjoint_left.mp hd hia hib
    subst b
    have hij : i = j := (C a).vertex.injective he
    subst j
    rfl
  · intro v
    have hv : ∃ a, v ∈ (C a).support := by
      have h := hcover
      simp only [Finset.ext_iff, mem_biUnion, mem_univ, true_and, iff_true] at h
      exact h v
    obtain ⟨a, ha⟩ := hv
    obtain ⟨i, hi⟩ := (EvenRainbowCycle.mem_support _ _).mp ha
    exact ⟨⟨a, i⟩, hi⟩

/-- The literal absolute-constant formulation, uniformly for all cardinalities
and all (possibly infinite) color types. -/
theorem exists_absolute_constants : ∃ Q n0 : ℕ,
    ∀ (n : ℕ) (κ : Type*) (col : Sym2 (Fin n) → κ),
      RainbowHamilton.Proper col → Even n → n0 ≤ n →
      ∃ C : Fin Q → EvenRainbowCycle col,
        Pairwise (fun a b => Disjoint (C a).support (C b).support) ∧
        univ.biUnion (fun a => (C a).support) = univ := by
  refine ⟨partCount, threshold, ?_⟩
  intro n κ col hp heven hn
  exact exists_rainbow_partition_fin col hp heven hn

end RainbowCliquePartition
