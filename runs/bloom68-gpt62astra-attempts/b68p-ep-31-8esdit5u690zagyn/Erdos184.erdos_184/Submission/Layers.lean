import Submission.Interfaces

/-!
# Fixed neighborhood tests for a bank in an expanding cluster

`EG184.Layers.family G C` depends only on the original graph and cluster. For
one root at a time, start with its closed neighborhood in `C`. Repeatedly add a
vertex maximizing its degree into the current prefix, recording its neighbors
in that prefix. Also record the *open* neighborhood in `C` of every root.

`exists_next` is the cut estimate behind the construction. `family_card_le`
and `family_large` bound the number and the sizes of the tests, respectively.
`bank_degree` applies even to vertices outside the bank. `bank_reachable`
gives reachability on the surviving bank after both kinds of deletion.
`exists_family` packages the bounds and both bank guarantees together.
-/

open Finset SimpleGraph

namespace EG184.Layers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Once the prefix has size at least `d`, some outside vertex has many
neighbors in it. Count the cut from the outside, so that its size is a sum of
predecessor degrees. The two bounds in `le_min` handle the two possible smaller
sides; in particular the outside need not still have size `d`. -/
theorem exists_next {G : SimpleGraph V} [DecidableRel G.Adj] {C L : Finset V} {n s d : ℝ}
    (hn : (C.card : ℝ) ≤ n) (hs : 0 ≤ s) (hexp : CutExpands G C s)
    (hL : L ⊆ C) (hdL : d ≤ (L.card : ℝ)) (hout : (C \ L).Nonempty) :
    ∃ v ∈ C \ L, s * d / (2 * n) ≤ (degInto G L v : ℝ) := by
  let R := C \ L
  have hR : (R.card : ℝ) ≤ n := (show (R.card : ℝ) ≤ C.card by
    exact_mod_cast card_le_card (sdiff_subset : R ⊆ C)).trans hn
  have hn' : 0 < n := lt_of_lt_of_le (by exact_mod_cast hout.card_pos : (0 : ℝ) < R.card) hR
  have hdn : d ≤ n := hdL.trans ((show (L.card : ℝ) ≤ C.card by exact_mod_cast card_le_card hL).trans hn)
  have hden : 0 < 2 * n := by positivity
  have hscale : (R.card : ℝ) * d / (2 * n) ≤ min (R.card : ℝ) (L.card : ℝ) := by
    apply le_min <;> apply (div_le_iff₀ hden).mpr
    · exact mul_le_mul_of_nonneg_left (by linarith only [hdn, hn'] : d ≤ 2 * n) (Nat.cast_nonneg _)
    · calc
        (R.card : ℝ) * d ≤ R.card * (L.card : ℝ) := mul_le_mul_of_nonneg_left hdL (Nat.cast_nonneg _)
        _ ≤ (2 * n) * L.card := mul_le_mul_of_nonneg_right (by linarith only [hR, hn']) (Nat.cast_nonneg _)
        _ = _ := mul_comm ..
  have he := hexp R sdiff_subset
  rw [show C \ R = L from Finset.sdiff_sdiff_eq_self hL, card_interedges_eq_sum_degInto] at he
  apply exists_le_of_sum_le (s := R) (f := fun _ => s * d / (2 * n)) hout
  calc
    ∑ _v ∈ R, s * d / (2 * n) = s * ((R.card : ℝ) * d / (2 * n)) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale hs
    _ ≤ ∑ v ∈ R, (degInto G L v : ℝ) := by exact_mod_cast he

/-- A certificate of the choices made *before* the bank or any deletions are
specified. `L` is the current prefix; `A` collects the remaining tests. -/
private inductive Chain (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Finset V → Finset (Finset V) → Prop where
  | stop : Chain G C C ∅
  | step {L : Finset V} {A : Finset (Finset V)} {v : V} (hv : v ∈ C \ L)
      (best : ∀ y ∈ C \ L, degInto G L y ≤ degInto G L v) (tail : Chain G C (insert v L) A) :
      Chain G C L (insert (G.neighborFinset v ∩ L) A)

omit [Fintype V] in
private lemma remaining_insert {L C : Finset V} {v : V} (hv : v ∈ C \ L) :
    (C \ insert v L).card + 1 = (C \ L).card := by
  have he : C \ insert v L = (C \ L).erase v := by ext y; simp; tauto
  rw [he, card_erase_add_one hv]

private theorem exists_chain (G : SimpleGraph V) [DecidableRel G.Adj] (C L : Finset V) (hL : L ⊆ C) :
    ∃ A, Chain G C L A := by
  by_cases hout : (C \ L).Nonempty
  · obtain ⟨v, hv, best⟩ := (C \ L).exists_max_image (degInto G L) hout
    obtain ⟨A, tail⟩ := exists_chain G C (insert v L) (insert_subset (mem_sdiff.mp hv).1 hL)
    exact ⟨_, .step hv best tail⟩
  · have he : L = C := le_antisymm hL (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hout))
    subst L
    exact ⟨∅, .stop⟩
termination_by (C \ L).card
decreasing_by have := remaining_insert hv; omega

private theorem Chain.card_le {G : SimpleGraph V} [DecidableRel G.Adj] {C L A}
    (h : Chain G C L A) : A.card ≤ (C \ L).card := by
  induction h with
  | stop => simp
  | step hv _ _ ih => exact (card_insert_le ..).trans ((Nat.add_le_add_right ih 1).trans_eq (remaining_insert hv))

/-- Every recorded test is a neighborhood in a prefix between `L` and `C`. -/
private theorem Chain.tests {G : SimpleGraph V} [DecidableRel G.Adj] {C L A}
    (h : Chain G C L A) (hL : L ⊆ C) {P : Finset V → Prop}
    (good : ∀ M, L ⊆ M → M ⊆ C → ∀ v ∈ C \ M,
      (∀ y ∈ C \ M, degInto G M y ≤ degInto G M v) → P (G.neighborFinset v ∩ M)) :
    ∀ S ∈ A, P S := by
  induction h with
  | stop => simp
  | @step L A v hv best _ ih =>
    intro S hS
    rcases mem_insert.mp hS with rfl | hS
    · exact good L Subset.rfl hL v hv best
    · exact ih (insert_subset (mem_sdiff.mp hv).1 hL)
        (fun M hM => good M ((subset_insert v L).trans hM)) S hS

variable (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)

private def seed (x : C) : Finset V := insert (x : V) (G.neighborFinset x ∩ C)

private theorem seed_subset (x : C) : seed G C x ⊆ C := insert_subset x.property inter_subset_right

private noncomputable def row (x : C) : Finset (Finset V) :=
  (exists_chain G C (seed G C x) (seed_subset G C x)).choose

private theorem row_chain (x : C) : Chain G C (seed G C x) (row G C x) :=
  (exists_chain G C (seed G C x) (seed_subset G C x)).choose_spec

/-- All the ordinary neighbor tests and all the predecessor tests, for all
roots in the original cluster. Duplicate sets only have to be tested once. -/
noncomputable def family : Finset (Finset V) :=
  C.attach.biUnion fun x => insert (G.neighborFinset x ∩ C) (row G C x)

/-- Ordinary (open) neighbor tests also cover potential terminals outside the bank. -/
theorem neighbors_mem_family {v : V} (hv : v ∈ C) : G.neighborFinset v ∩ C ∈ family G C :=
  mem_biUnion.mpr ⟨⟨v, hv⟩, mem_attach .., mem_insert_self ..⟩

private theorem row_mem_family (x : C) {S} (hS : S ∈ row G C x) : S ∈ family G C :=
  mem_biUnion.mpr ⟨x, mem_attach .., mem_insert_of_mem hS⟩

/-- At most `|C|` tests per root, including its ordinary neighborhood. -/
theorem family_card_le : (family G C).card ≤ C.card ^ 2 := by
  calc
    _ ≤ C.attach.card * C.card := by
      apply card_biUnion_le_card_mul
      intro x _
      have h := (row_chain G C x).card_le
      have hn : 0 < (seed G C x).card := card_pos.mpr ⟨x, mem_insert_self ..⟩
      have hc := card_sdiff_add_card_eq_card (seed_subset G C x)
      exact (card_insert_le ..).trans (by omega)
    _ = _ := by simp [pow_two]

/-- All tests live in the original cluster. -/
theorem family_subset {S : Finset V} (hS : S ∈ family G C) : S ⊆ C := by
  obtain ⟨x, -, hx⟩ := mem_biUnion.mp hS
  rcases mem_insert.mp hx with rfl | hx
  · exact inter_subset_right
  · exact (row_chain G C x).tests (P := fun S => S ⊆ C) (seed_subset G C x)
      (fun _ _ hM _ _ _ => inter_subset_right.trans hM) S hx

/-- Ordinary tests have size at least `d`, and predecessor tests have size
at least `s*d/(2*n)`. No rounding, and no minimum size assumption on `C`. -/
theorem family_large {n s d : ℝ} (hn : (C.card : ℝ) ≤ n) (hs : 0 ≤ s) (hexp : CutExpands G C s)
    (hdeg : ∀ v ∈ C, d ≤ (degInto G C v : ℝ)) {S : Finset V} (hS : S ∈ family G C) :
    d ≤ (S.card : ℝ) ∨ s * d / (2 * n) ≤ (S.card : ℝ) := by
  obtain ⟨x, -, hx⟩ := mem_biUnion.mp hS
  have hd := hdeg x x.property
  rw [degInto_eq_card_inter] at hd
  rcases mem_insert.mp hx with rfl | hx
  · exact Or.inl hd
  right
  apply (row_chain G C x).tests (seed_subset G C x) _ S hx
  intro M hLM hMC v hv best
  have hdM : d ≤ (M.card : ℝ) := hd.trans (by exact_mod_cast card_le_card ((subset_insert ..).trans hLM))
  obtain ⟨y, hy, hcut⟩ := exists_next hn hs hexp hMC hdM ⟨v, hv⟩
  rw [← degInto_eq_card_inter]
  exact hcut.trans (by exact_mod_cast best y hy)

/-- At least `r` elements of each preselected test belong to the bank. -/
def Retains (A : Finset (Finset V)) (T : Finset V) (r : ℝ) : Prop :=
  ∀ S ∈ A, r ≤ ((S ∩ T).card : ℝ)

variable {G C}

/-- There are at least `r` original bank neighbors of *every* vertex of `C`,
without assuming that the vertex itself is in the bank. -/
theorem bank_degree {T : Finset V} {r : ℝ} (hit : Retains (family G C) T r) {v : V} (hv : v ∈ C) :
    r ≤ (degInto G (C ∩ T) v : ℝ) := by
  rw [degInto_eq_card_inter, ← inter_assoc]
  exact hit _ (neighbors_mem_family G C hv)

private theorem exists_fresh (F : SimpleGraph V) [DecidableRel F.Adj] (v : V) {B S : Finset V}
    (h : (B.card : ℝ) + F.degree v < S.card) : ∃ y ∈ S, y ∉ B ∧ ¬ F.Adj v y := by
  have hlt : (B ∪ F.neighborFinset v).card < S.card := (card_union_le ..).trans_lt (by exact_mod_cast h)
  obtain ⟨y, hy, hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨y, hy, by simpa [not_or] using hout⟩

/-- An outside terminal in `C` can enter the surviving bank on an unused edge.
Only its own forbidden degree and the number of forbidden vertices matter. -/
theorem exists_bank_entrance {T W : Finset V} {r : ℝ} (hit : Retains (family G C) T r)
    (F : SimpleGraph V) [DecidableRel F.Adj] {v : V} (hv : v ∈ C) (h : (W.card : ℝ) + F.degree v < r) :
    ∃ y ∈ (C ∩ T) \ W, (G \ F).Adj v y := by
  have hd := bank_degree hit hv
  rw [degInto_eq_card_inter] at hd
  obtain ⟨y, hy, hyW, hyF⟩ := exists_fresh F v (h.trans_le hd)
  obtain ⟨hvy, hyCT⟩ := mem_inter.mp hy
  exact ⟨y, mem_sdiff.mpr ⟨hyCT, hyW⟩, (G.mem_neighborFinset ..).mp hvy, hyF⟩

/-- Induct over the order certified by a chain. In the step for `v`, it is
enough to know the induction predicate on its one recorded predecessor test. -/
private theorem Chain.induct_vertices {L A} (h : Chain G C L A) {P : V → Prop}
    (base : ∀ y ∈ L, P y) (push : ∀ v ∈ C, ∀ S ∈ A, S ⊆ G.neighborFinset v → (∀ y ∈ S, P y) → P v) :
    ∀ v ∈ C, P v := by
  induction h with
  | stop => exact base
  | @step L A v hv _ _ ih =>
    apply ih
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact push _ (mem_sdiff.mp hv).1 _ (mem_insert_self ..) inter_subset_left
          (fun z hz => base z (mem_inter.mp hz).2)
      · exact base y hy
    · exact fun z hz S hS => push z hz S (mem_insert_of_mem hS)

/-- After removing `W` and the edges of `F`, any two surviving bank vertices
in the cluster can still reach each other. This version needs only vertexwise
bounds on forbidden degrees in `C` and does not need the extra `+2` slack. -/
theorem bank_preconnected {F : SimpleGraph V} [DecidableRel F.Adj] {T W : Finset V} {r D : ℝ}
    (hit : Retains (family G C) T r) (hF : ∀ v ∈ C, (F.degree v : ℝ) ≤ D)
    (hbudget : (W.card : ℝ) + 2 * D < r) : (Routing.residual G F (C ∩ T) W).Preconnected := by
  intro a b
  let U := (C ∩ T) \ W
  let H := Routing.residual G F (C ∩ T) W
  have toC {z : V} (hz : z ∈ U) : z ∈ C := (mem_inter.mp (mem_sdiff.mp hz).1).1
  let x : C := ⟨a, toC a.property⟩
  -- Temporarily exclude all forbidden neighbors of the root. This makes every
  -- surviving, nonexcluded vertex of the seed reachable on zero or one edge.
  let B := W ∪ F.neighborFinset (a : V)
  have hB : (B.card : ℝ) ≤ W.card + D := calc
    _ ≤ (W.card : ℝ) + F.degree (a : V) := by exact_mod_cast card_union_le W (F.neighborFinset (a : V))
    _ ≤ _ := add_le_add le_rfl (hF _ (toC a.property))
  let P (v : V) := ∀ hv : v ∈ U, ¬ F.Adj (a : V) v → H.Reachable a ⟨v, hv⟩
  -- Either a predecessor test or an ordinary neighbor test suffices: more
  -- bank members survived testing than can lie in B or on an F-edge from v.
  have extend {v : V} (hv : v ∈ U) {S : Finset V} (hS : S ∈ family G C) (hN : S ⊆ G.neighborFinset v)
      (hP : ∀ y ∈ S, P y) : H.Reachable a ⟨v, hv⟩ := by
    have hroom : (B.card : ℝ) + F.degree v < (S ∩ T).card := by
      linarith only [hB, hF v (toC hv), hbudget, hit S hS]
    obtain ⟨y, hy, hyB, hyF⟩ := exists_fresh F v hroom
    obtain ⟨hyS, hyT⟩ := mem_inter.mp hy
    have hyout : y ∉ W ∧ ¬ F.Adj (a : V) y := by simpa [B, not_or] using hyB
    have hyU : y ∈ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨family_subset G C hS hyS, hyT⟩, hyout.1⟩
    have he : H.Adj ⟨v, hv⟩ ⟨y, hyU⟩ := ⟨(G.mem_neighborFinset ..).mp (hN hyS), hyF⟩
    exact (hP y hyS hyU hyout.2).trans he.symm.reachable
  have allP : ∀ v ∈ C, P v := by
    refine (row_chain G C x).induct_vertices (P := P) ?_ ?_
    · intro v hv hvU hvF
      rcases mem_insert.mp hv with rfl | hv
      · exact .rfl
      · exact (show H.Adj a ⟨v, hvU⟩ from ⟨(G.mem_neighborFinset ..).mp (mem_inter.mp hv).1, hvF⟩).reachable
    · intro v _ S hS hN hP hvU _
      exact extend hvU (row_mem_family G C x hS) hN hP
  -- Now even an excluded target can be restored, using its full neighbor test.
  exact extend b.property (neighbors_mem_family G C (toC b.property)) inter_subset_left
    (fun y hy => allP y (mem_inter.mp hy).2)

/-- Maximum-degree version, explicitly on the graph induced by `(C ∩ T) \ W`
after deleting the edges of `F`. -/
theorem bank_reachable {F : SimpleGraph V} [DecidableRel F.Adj] {T W : Finset V} {r D : ℝ}
    (hit : Retains (family G C) T r) (hmax : (F.maxDegree : ℝ) ≤ D) (hbudget : (W.card : ℝ) + 2 * D < r)
    (a b : ↥((C ∩ T) \ W)) : (Routing.residual G F (C ∩ T) W).Reachable a b := by
  apply bank_preconnected hit _ hbudget a b
  exact fun v _ => (show (F.degree v : ℝ) ≤ F.maxDegree by exact_mod_cast F.degree_le_maxDegree v).trans hmax

/-- A single family, chosen before all banks and deletions, with its size,
original neighborhood, and fault-tolerant connectivity guarantees. -/
theorem exists_family (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) {n s d : ℝ}
    (hn : (C.card : ℝ) ≤ n) (hs : 0 ≤ s) (hexp : CutExpands G C s) (hdeg : ∀ v ∈ C, d ≤ (degInto G C v : ℝ)) :
    ∃ A : Finset (Finset V), (A.card : ℝ) ≤ n ^ 2 ∧
      (∀ S ∈ A, S ⊆ C ∧ (d ≤ (S.card : ℝ) ∨ s * d / (2 * n) ≤ (S.card : ℝ))) ∧
      ∀ (T : Finset V) (r : ℝ), Retains A T r → (∀ v ∈ C, r ≤ (degInto G (C ∩ T) v : ℝ)) ∧
        ∀ (F : SimpleGraph V) [DecidableRel F.Adj] (W : Finset V) (D : ℝ),
          (F.maxDegree : ℝ) ≤ D → (W.card : ℝ) + 2 * D + 2 < r →
          ∀ a b : ↥((C ∩ T) \ W), (Routing.residual G F (C ∩ T) W).Reachable a b := by
  refine ⟨family G C, ?_, fun _ hS => ⟨family_subset G C hS, family_large G C hn hs hexp hdeg hS⟩, ?_⟩
  · calc
      _ ≤ (C.card : ℝ) ^ 2 := by exact_mod_cast family_card_le G C
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hn _
  · intro T r hit
    refine ⟨fun _ hv => bank_degree hit hv, ?_⟩
    intro F _ W D hmax hbudget a b
    exact bank_reachable hit hmax (by linarith only [hbudget]) a b

end EG184.Layers
