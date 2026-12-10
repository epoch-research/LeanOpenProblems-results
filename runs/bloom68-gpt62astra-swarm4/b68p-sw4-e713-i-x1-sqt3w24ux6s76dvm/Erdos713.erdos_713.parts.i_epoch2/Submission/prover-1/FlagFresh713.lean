import Submission.FlagGraphDefs713

/-! # Fresh rooted books and the rich-clique obstruction

The danger estimate double-counts actual directed incidences. The two opposed partner
lists need not be disjoint. We pack roots, spine ends and partners first, and then take
simultaneously distinct representatives for the last vertex on every page.
-/

namespace FlagGraph713
open Finset SimpleGraph Function

/-- Ordinary common neighbors, with no shore restriction. -/
noncomputable def freshPool {V : Type*} [Fintype V] (G : SimpleGraph V) (x z : V) : Finset V := by
  classical exact univ.filter fun w => G.Adj x w ∧ G.Adj z w

/-- Restricted high partners `A_{x|v}` on the indicated orientation. -/
noncomputable def partners {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ) (x v : V) :
    Finset V := by
  classical exact univ.filter fun z => G.Adj v z ∧ z ≠ x ∧ L ≤ (freshPool G x z).card

/-- The union of opposed lists, not the sum of their cardinalities. -/
noncomputable def opposed {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ) (x v : V) : Finset V := by
  classical exact partners G L x v ∪ partners G L v x

/-- The choices of other endpoint of a strong spine incident to `u`, for a `p`-page book. -/
noncomputable def strongSpines {V : Type*} [Fintype V] (G : SimpleGraph V) (L p : ℕ) (u : V) :
    Finset V := by
  classical exact univ.filter fun v => G.Adj u v ∧ p ≤ (opposed G L u v).card

/-- Vertices having at least `s` strong incident spines. -/
noncomputable def goodRoots {V : Type*} [Fintype V] (G : SimpleGraph V) (L p s : ℕ) : Finset V := by
  classical exact univ.filter fun u => s ≤ (strongSpines G L p u).card

/-- Common neighbors of a label set among the specified possible roots. -/
noncomputable def commonRoots {V : Type*} (G : SimpleGraph V) (U S : Finset V) : Finset V := by
  classical exact U.filter fun u => ∀ x ∈ S, G.Adj x u

@[simp] theorem mem_commonRoots {V : Type*} {G : SimpleGraph V} {U S : Finset V} {u : V} :
    u ∈ commonRoots G U S ↔ u ∈ U ∧ ∀ x ∈ S, G.Adj x u := by
  classical simp [commonRoots]

/-- The richness condition tests exactly the five-subsets. -/
def RichClique {V : Type*} (G : SimpleGraph V) (U : Finset V) (b : ℕ) (Q : Finset V) : Prop :=
  ∀ S ⊆ Q, S.card = 5 → b ≤ (commonRoots G U S).card

/-- Number of ordinary source labels in the whole guarded graph. -/
def flagOrder (k : ℕ) :=
  Fintype.card (GP (CP k) (CL k) (pages k) ⊕ GLine (CL k) (pages k))

/-- A convenient, non-optimized constant depending only on the pattern. -/
def freshConstant (k : ℕ) := 100 * (flagOrder k + 1)^2

/-- All inequalities are integral. The last is `b ≥ N*(1+KD/s)` without rounding. -/
structure FreshThresholds (k L K D s b : ℕ) : Prop where
  largePool : freshConstant k ≤ L
  spineBudget : freshConstant k * (K+1) ≤ s
  dangerHigh : freshConstant k * L ≤ s
  rootBudget : freshConstant k * (s + K*D) ≤ b*s

/-- A direct sufficient integer choice of `b`, with at most one unit of rounding
above the division-free requirement. -/
theorem FreshThresholds.of_nat_div {k L K D s b : ℕ} (hL : freshConstant k ≤ L)
    (hK : freshConstant k * (K+1) ≤ s) (hs : freshConstant k * L ≤ s)
    (hb : freshConstant k + freshConstant k * (K*D) / s + 1 ≤ b) : FreshThresholds k L K D s b := by
  refine ⟨hL, hK, hs, ?_⟩
  have s0 : 0 < s := lt_of_lt_of_le (by dsimp [freshConstant]; positivity) hK
  let N := freshConstant k
  calc
    N * (s + K*D) = N*s + N*(K*D) := Nat.mul_add ..
    _ ≤ N*s + s*(N*(K*D)/s + 1) := Nat.add_le_add_left (Nat.lt_mul_div_succ _ s0).le _
    _ = (N + N*(K*D)/s + 1)*s := by ring
    _ ≤ b*s := Nat.mul_le_mul_right _ hb

theorem flagOrder_eq (k : ℕ) : flagOrder k =
    Fintype.card (CP k) + Fintype.card (CL k) * (2 + 2*pages k) := by
  simp only [flagOrder, GP, GLine, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin]
  ring

section Counting
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem mem_freshPool {x z w : V} : w ∈ freshPool G x z ↔ G.Adj x w ∧ G.Adj z w := by
  classical simp [freshPool]

theorem freshPool_comm (x z : V) : freshPool G x z = freshPool G z x := by
  ext w; simp only [mem_freshPool, and_comm]

theorem mem_partners {L : ℕ} {x v z : V} : z ∈ partners G L x v ↔
    G.Adj v z ∧ z ≠ x ∧ L ≤ (freshPool G x z).card := by
  classical simp [partners]

theorem mem_opposed {L : ℕ} {u v z : V} : z ∈ opposed G L u v ↔
    z ∈ partners G L u v ∨ z ∈ partners G L v u := by classical simp [opposed]

theorem mem_strongSpines {L p : ℕ} {u v : V} : v ∈ strongSpines G L p u ↔
    G.Adj u v ∧ p ≤ (opposed G L u v).card := by classical simp [strongSpines]

theorem mem_goodRoots {L p s : ℕ} {u : V} : u ∈ goodRoots G L p s ↔ s ≤ (strongSpines G L p u).card := by
  classical simp [goodRoots]

/-- Heavy off-diagonal row at the (multiplicative) danger cutoff. -/
noncomputable def dangerRow (c s : ℕ) (z : V) : Finset V := by
  classical exact univ.filter fun u => u ≠ z ∧ s ≤ (freshPool G z u).card * c

/-- Double-count the high wedges out of `z`; the list bound is used only on actual edges. -/
theorem card_dangerRow_mul_le [DecidableRel G.Adj] {L K D s c : ℕ} (hc : 0 < c) (hL : L*c ≤ s)
    (deg : ∀ z, G.degree z ≤ D) (lists : ∀ x v, G.Adj x v → (partners G L x v).card ≤ K) (z : V) :
    (dangerRow G c s z).card * s ≤ K*D*c := by
  classical
  let Z := dangerRow G c s z
  let N := G.neighborFinset z
  have hz {u : V} (hu : u ∈ Z) : u ≠ z ∧ s ≤ (freshPool G z u).card * c := by
    simpa [Z, dangerRow] using hu
  have above (u : V) : N.bipartiteAbove G.Adj u = freshPool G z u := by
    ext w; simp [N, mem_freshPool]
  have below (v : V) (hv : v ∈ N) : (Z.bipartiteBelow G.Adj v).card ≤ K := by
    apply le_trans (card_le_card (t := partners G L z v) ?_) (lists z v ((G.mem_neighborFinset z v).mp hv))
    intro u hu
    obtain ⟨hu, huv⟩ := (mem_bipartiteBelow G.Adj).mp hu
    exact (mem_partners G).mpr ⟨huv.symm, (hz hu).1,
      Nat.le_of_mul_le_mul_right (hL.trans (hz hu).2) hc⟩
  calc
    Z.card * s = ∑ _ ∈ Z, s := by simp
    _ ≤ ∑ u ∈ Z, (N.bipartiteAbove G.Adj u).card * c :=
      sum_le_sum fun u hu => (above u).symm ▸ (hz hu).2
    _ = (∑ v ∈ N, (Z.bipartiteBelow G.Adj v).card) * c := by
      rw [← sum_mul, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ (N.card * K) * c := Nat.mul_le_mul_right c (by simpa using N.sum_le_card_nsmul _ K below)
    _ ≤ K*D*c := by
      rw [show N.card = G.degree z from G.card_neighborFinset_eq_degree z, mul_comm K D]
      gcongr; exact deg z

omit [Fintype V] in
private theorem union_mul_bound {I : Type*} (T : Finset I) (B : I → Finset V) [DecidableEq V]
    (a m : ℕ) (h : ∀ z ∈ T, (B z).card * a ≤ m) : (T.biUnion B).card * a ≤ T.card * m := calc
  _ ≤ (∑ z ∈ T, (B z).card) * a := Nat.mul_le_mul_right a card_biUnion_le
  _ = ∑ z ∈ T, (B z).card * a := sum_mul ..
  _ ≤ T.card * m := by simpa using T.sum_le_card_nsmul _ m h

/-- First choose a common good root outside both the used labels and their danger sets. -/
private theorem choose_root [DecidableRel G.Adj] {k L K D s b : ℕ} (h : FreshThresholds k L K D s b)
    (deg : ∀ z, G.degree z ≤ D) (lists : ∀ x v, G.Adj x v → (partners G L x v).card ≤ K)
    (T W : Finset V) (hT : T.card ≤ flagOrder k) (hW : b ≤ W.card) :
    ∃ u ∈ W, u ∉ T ∧ ∀ z ∈ T, (freshPool G z u).card * (4*(flagOrder k + 1)) < s := by
  classical
  let c := 4*(flagOrder k+1)
  let N := freshConstant k
  have hc : 0 < c := by dsimp [c]; omega
  have cN : c ≤ N := by dsimp [c, N, freshConstant]; nlinarith
  have tn : T.card < N := by dsimp [N, freshConstant]; nlinarith
  have tcn : T.card*c ≤ N := by
    apply (Nat.mul_le_mul_right c hT).trans
    dsimp [c, N, freshConstant]; nlinarith
  have s0 : 0 < s := lt_of_lt_of_le (by dsimp [freshConstant]; positivity) h.spineBudget
  have bound := union_mul_bound T (dangerRow G c s) s (K*D*c) (fun z _ =>
    card_dangerRow_mul_le G hc ((Nat.mul_le_mul_left L cN).trans (mul_comm L N ▸ h.dangerHigh)) deg lists z)
  let B := T ∪ T.biUnion (dangerRow G c s)
  have small : B.card * s < b*s := calc
    _ ≤ (T.card + (T.biUnion (dangerRow G c s)).card)*s := Nat.mul_le_mul_right s (card_union_le ..)
    _ ≤ T.card*s + T.card*(K*D*c) := by rw [add_mul]; omega
    _ < N*s + N*(K*D) := by
      rw [show T.card*(K*D*c) = T.card*c*(K*D) by ring]
      exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right tn s0) (Nat.mul_le_mul_right _ tcn)
    _ ≤ b*s := by simpa only [N, Nat.mul_add] using h.rootBudget
  obtain ⟨u, hu, out⟩ := exists_mem_notMem_of_card_lt_card ((Nat.lt_of_mul_lt_mul_right small).trans_le hW)
  refine ⟨u, hu, fun ht => out (mem_union_left _ ht), ?_⟩
  intro z hz
  by_contra! high
  apply out (mem_union_right _ (mem_biUnion.mpr ⟨z, hz, ?_⟩))
  exact mem_filter.mpr ⟨mem_univ _, fun e => out (mem_union_left _ (e ▸ hz)), high⟩

/-- At the selected root a used label can block spines in either of two ways. The reverse
orientation costs at most `K`, not the ambient degree. -/
private theorem choose_spine {k L K D s b p : ℕ} (h : FreshThresholds k L K D s b)
    (lists : ∀ x v, G.Adj x v → (partners G L x v).card ≤ K) (T : Finset V)
    (hT : T.card ≤ flagOrder k) (u : V) (hu : u ∈ goodRoots G L p s)
    (safe : ∀ z ∈ T, (freshPool G z u).card * (4*(flagOrder k + 1)) < s) :
    ∃ v ∈ strongSpines G L p u, v ∉ T ∧ ∀ z ∈ T, z ∉ opposed G L u v := by
  classical
  let c := 4*(flagOrder k+1)
  let back (z : V) := if G.Adj z u then partners G L z u else ∅
  let F := T.biUnion fun z => freshPool G z u
  let R := T.biUnion back
  let B := T ∪ F ∪ R
  have rb : R.card ≤ T.card*K := by
    calc
      _ ≤ ∑ z ∈ T, (back z).card := card_biUnion_le
      _ ≤ T.card*K := by
        apply T.sum_le_card_nsmul _ K
        intro z _; dsimp only [back]; split <;> simp_all
  have hc : 0 < c := by dsimp [c]; omega
  have fb : F.card ≤ T.card * (s/c) := by
    calc
      _ ≤ ∑ z ∈ T, (freshPool G z u).card := card_biUnion_le
      _ ≤ T.card * (s/c) := T.sum_le_card_nsmul _ _ fun z hz =>
        (Nat.le_div_iff_mul_le hc).mpr (safe z hz).le
  have fourF : 4*F.card ≤ s := calc
    _ ≤ 4*(T.card*(s/c)) := Nat.mul_le_mul_left 4 fb
    _ = (s/c)*(4*T.card) := by ring
    _ ≤ (s/c)*c := Nat.mul_le_mul_left _ (by dsimp [c]; omega)
    _ ≤ s := Nat.div_mul_le_self ..
  have fourT : 4*(T.card + R.card) ≤ s := calc
    _ ≤ 4*(T.card + T.card*K) := by omega
    _ = (4*T.card)*(K+1) := by ring
    _ ≤ freshConstant k * (K+1) := Nat.mul_le_mul_right _ (by dsimp [freshConstant]; nlinarith)
    _ ≤ s := h.spineBudget
  have s0 : 0 < s := lt_of_lt_of_le (by dsimp [freshConstant]; positivity) h.spineBudget
  have small : B.card < s := by
    have h1 := card_union_le T F
    have h2 := card_union_le (T ∪ F) R
    dsimp only [B]; omega
  obtain ⟨v, hv, out⟩ := exists_mem_notMem_of_card_lt_card
    (small.trans_le (show s ≤ (strongSpines G L p u).card by simpa [goodRoots] using hu))
  have huv : G.Adj u v := (mem_filter.mp hv).2.1
  refine ⟨v, hv, fun ht => out (mem_union_left _ (mem_union_left _ ht)), ?_⟩
  intro z hz hit
  rcases mem_union.mp hit with hit|hit
  · have hp := (mem_partners G).mp hit
    exact out (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨z, hz, (mem_freshPool G).mpr ⟨hp.1.symm, huv⟩⟩)))
  · obtain ⟨huz, hzv, high⟩ := (mem_partners G).mp hit
    apply out (mem_union_right _ (mem_biUnion.mpr ⟨z, hz, ?_⟩))
    simp only [back, if_pos huz.symm]
    exact (mem_partners G).mpr ⟨huv, hzv.symm, (freshPool_comm G v z) ▸ high⟩

end Counting

/-- Greedily pack disjoint fixed-size tuples, starting with the full image of `old`.
The supply hypothesis does not require disjointness between pools for different indices. -/
private theorem pack_tuples {A I B V : Type*} [Fintype A] [Fintype I] [Fintype B]
    (old : A ↪ V) (ok : I → (B → V) → Prop) (M : ℕ)
    (size : Fintype.card A + Fintype.card I * Fintype.card B ≤ M)
    (supply : ∀ i (T : Finset V), T.card ≤ M → ∃ e : B ↪ V, ok i e ∧ ∀ j, e j ∉ T) :
    ∃ f : A ⊕ I × B ↪ V, (∀ a, f (.inl a) = old a) ∧ ∀ i, ok i (fun j => f (.inr (i,j))) := by
  classical
  let O := univ.map old
  have pack (S : Finset I) : ∃ E : I → B ↪ V,
      (∀ i ∈ S, ok i (E i) ∧ ∀ j, E i j ∉ O) ∧
      ∀ i ∈ S, ∀ l ∈ S, i ≠ l → ∀ j t, E i j ≠ E l t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun i => (supply i ∅ (by simp)).choose, by simp, by simp⟩
    | insert i S hi ih =>
      obtain ⟨E, valid, apart⟩ := ih
      let T := O ∪ S.biUnion (fun l => univ.map (E l))
      have count : T.card ≤ M := calc
        _ ≤ O.card + (S.biUnion (fun l => univ.map (E l))).card := card_union_le ..
        _ ≤ O.card + ∑ l ∈ S, (univ.map (E l)).card := Nat.add_le_add_left card_biUnion_le _
        _ = Fintype.card A + S.card*Fintype.card B := by simp [O]
        _ ≤ M := (Nat.add_le_add_left (Nat.mul_le_mul_right _ S.card_le_univ) _).trans size
      obtain ⟨e, good, out⟩ := supply i T count
      have newOld (j : B) {l} (hl : l ∈ S) (t : B) : e j ≠ E l t := by
        intro he
        exact out j (he ▸ mem_union_right _ (mem_biUnion.mpr ⟨l, hl, mem_map.mpr ⟨t, mem_univ _, rfl⟩⟩))
      refine ⟨Function.update E i e, ?_, ?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl|hl
        · simpa using And.intro good (fun j (hj : e j ∈ O) => out j (mem_union_left _ hj))
        · simpa only [update_of_ne (ne_of_mem_of_not_mem hl hi)] using valid l hl
      · intro a ha l hl hal j t
        rcases mem_insert.mp ha with rfl|haS <;> rcases mem_insert.mp hl with rfl|hlS
        · exact (hal rfl).elim
        · simpa only [update_self, update_of_ne hal.symm] using newOld j hlS t
        · simpa only [update_self, update_of_ne hal] using (newOld t haS j).symm
        · simpa only [update_of_ne (ne_of_mem_of_not_mem hlS hi), update_of_ne (ne_of_mem_of_not_mem haS hi)]
            using apart _ haS _ hlS hal j t
  obtain ⟨E, valid, apart⟩ := pack univ
  let f (t : I × B) := E t.1 t.2
  have inj : Injective f := by
    rintro ⟨i,j⟩ ⟨l,t⟩ he
    by_cases h : i = l
    · subst l; exact Prod.ext rfl ((E i).injective he)
    · exact (apart i (mem_univ i) l (mem_univ l) h j t he).elim
  have sep (a) (t : I × B) : old a ≠ f t := by
    intro he
    exact (valid t.1 (mem_univ _)).2 t.2 (mem_map.mpr ⟨a, mem_univ _, he⟩)
  exact ⟨⟨Sum.elim old f, old.injective.sumElim inj sep⟩, fun _ => rfl, fun i => (valid i (mem_univ i)).1⟩

/-- Hall's theorem in the simple large-pool regime, keeping all the old labels. -/
private theorem extend_pools {A I V : Type*} [Fintype A] [Fintype I] (old : A ↪ V)
    (pool : I → Finset V) (size : ∀ i, Fintype.card A + Fintype.card I ≤ (pool i).card) :
    ∃ e : A ⊕ I ↪ V, (∀ a, e (.inl a) = old a) ∧ ∀ i, e (.inr i) ∈ pool i := by
  classical
  let O := univ.map old
  let C (i : I) := pool i \ O
  have big (i : I) : Fintype.card I ≤ (C i).card := by
    have bo : O.card = Fintype.card A := by simp [O]
    have h := size i
    exact (show Fintype.card I ≤ (pool i).card - O.card by omega).trans (le_card_sdiff ..)
  have hall (S : Finset I) : S.card ≤ (S.biUnion C).card := by
    obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
    · simp
    · exact S.card_le_univ.trans ((big i).trans (card_le_card (subset_biUnion_of_mem C hi)))
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' C).mp hall
  have sep (a : A) (i : I) : old a ≠ f i := by
    intro he
    exact (mem_sdiff.mp (hm i)).2 (he ▸ mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  exact ⟨⟨Sum.elim old f, old.injective.sumElim hf sep⟩, fun _ => rfl, fun i => (mem_sdiff.mp (hm i)).1⟩

/-- A book seed consists of its root, the other spine end and one partner per page. -/
private abbrev Seed (p : ℕ) := Option (Option (Fin p))
private def seedFun {V : Type*} {p : ℕ} (u v : V) (a : Fin p → V) : Seed p → V
  | none => u
  | some none => v
  | some (some j) => a j

private theorem supply_seed {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k L K D s b p : ℕ} (h : FreshThresholds k L K D s b)
    (deg : ∀ z, G.degree z ≤ D) (lists : ∀ x v, G.Adj x v → (partners G L x v).card ≤ K)
    (W : Finset V) (hW : b ≤ W.card) (good : W ⊆ goodRoots G L p s)
    (T : Finset V) (hT : T.card ≤ flagOrder k) :
    ∃ e : Seed p ↪ V, (e none ∈ W ∧ G.Adj (e none) (e (some none)) ∧
      ∀ i, e (some (some i)) ∈ opposed G L (e none) (e (some none))) ∧ ∀ j, e j ∉ T := by
  classical
  obtain ⟨u, hu, ut, safe⟩ := choose_root G h deg lists T W hT hW
  obtain ⟨v, hv, vt, clean⟩ := choose_spine G h lists T hT u (good hu) safe
  let S := opposed G L u v
  have hs : G.Adj u v ∧ p ≤ S.card := by simpa [strongSpines, S] using hv
  let f : Fin p ↪ S := (Embedding.nonempty_of_card_le (by simpa using hs.2)).some
  let a (j : Fin p) := (f j).val
  have am (j) : a j ∈ S := (f j).property
  have ai : Injective a := Subtype.val_injective.comp f.injective
  have diff (j) : a j ≠ u ∧ a j ≠ v := by
    rcases mem_union.mp (am j) with h1|h2
    · obtain ⟨hv, hu, _⟩ := (mem_partners G).mp h1; exact ⟨hu, hv.ne'⟩
    · obtain ⟨hu, hv, _⟩ := (mem_partners G).mp h2; exact ⟨hu.ne', hv⟩
  have inj : Injective (seedFun u v a) := by
    rintro (_|(_|i)) (_|(_|j)) he <;> simp_all [seedFun, hs.1.ne, hs.1.ne', ai.eq_iff,
      (diff _).1, (diff _).2, (diff _).1.symm, (diff _).2.symm]
  refine ⟨⟨seedFun u v a, inj⟩, ⟨hu, hs.1, am⟩, ?_⟩
  rintro (_|(_|j))
  · exact ut
  · exact vt
  · exact fun ht => clean _ ht (am j)

private abbrev SeedNames (P I : Type*) (p : ℕ) := P ⊕ I × Seed p
private abbrev FullNames (P I : Type*) (p : ℕ) := SeedNames P I p ⊕ I × Fin p

/-- If a partner is on the root-high side, it occupies the page line; otherwise it
occupies the page point. This coding just swaps the two internal slots when needed. -/
private def bookCode {P I : Type*} {p : ℕ} (left : I × Fin p → Prop) [DecidablePred left] :
    GP P I p ⊕ GLine I p → FullNames P I p
  | .inl (.inl a) => .inl (.inl a)
  | .inr (.inl g) => .inl (.inr (g,none))
  | .inl (.inr (g,none)) => .inl (.inr (g,some none))
  | .inl (.inr (g,some i)) => if left (g,i) then .inr (g,i) else .inl (.inr (g,some (some i)))
  | .inr (.inr (g,i)) => if left (g,i) then .inl (.inr (g,some (some i))) else .inr (g,i)

private def bookDecode {P I : Type*} {p : ℕ} (left : I × Fin p → Prop) [DecidablePred left] :
    FullNames P I p → GP P I p ⊕ GLine I p
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr (g,none)) => .inr (.inl g)
  | .inl (.inr (g,some none)) => .inl (.inr (g,none))
  | .inl (.inr (g,some (some i))) => if left (g,i) then .inr (.inr (g,i)) else .inl (.inr (g,some i))
  | .inr (g,i) => if left (g,i) then .inl (.inr (g,some i)) else .inr (.inr (g,i))

private theorem bookCode_inj {P I : Type*} {p : ℕ} (left : I × Fin p → Prop) [DecidablePred left] :
    Injective (bookCode (P := P) left) := by
  apply LeftInverse.injective (g := bookDecode left)
  rintro ((a|⟨g,_|i⟩)|g|⟨g,i⟩) <;> first | rfl | by_cases h : left (g,i) <;> simp [bookCode, bookDecode, h]

/-- Complete all the private books in one Hall step. In particular the final vertices
avoid *all* chosen partners, including those on the opposite side of a book. -/
private theorem finish_books {P I V : Type*} [Fintype P] [Fintype I] [Fintype V] {p L : ℕ}
    (G : SimpleGraph V) (R : P → I → Prop) (old : SeedNames P I p ↪ V)
    (sz : Fintype.card (SeedNames P I p) + Fintype.card (I × Fin p) ≤ L)
    (coreInc : ∀ a g, R a g → G.Adj (old (.inl a)) (old (.inr (g,none))))
    (edge : ∀ g, G.Adj (old (.inr (g,none))) (old (.inr (g,some none))))
    (chosen : ∀ g i, old (.inr (g,some (some i))) ∈ opposed G L (old (.inr (g,none))) (old (.inr (g,some none)))) :
    ∃ f : (guarded R p).Copy G, ∀ a, f (.inl (.inl a)) = old (.inl a) := by
  classical
  let root (g : I) := old (.inr (g, none))
  let spine (g : I) := old (.inr (g, some none))
  let z (t : I × Fin p) := old (.inr (t.1, some (some t.2)))
  let left (t : I × Fin p) := z t ∈ partners G L (root t.1) (spine t.1)
  have right (t : I × Fin p) (ht : ¬left t) : z t ∈ partners G L (spine t.1) (root t.1) :=
    (mem_union.mp (chosen t.1 t.2)).resolve_left ht
  let anchor (t : I × Fin p) := if left t then root t.1 else spine t.1
  let pool (t : I × Fin p) := freshPool G (anchor t) (z t)
  have big (t) : L ≤ (pool t).card := by
    by_cases ht : left t
    · simpa only [pool, anchor, if_pos ht] using ((mem_partners G).mp ht).2.2
    · simpa only [pool, anchor, if_neg ht] using ((mem_partners G).mp (right t ht)).2.2
  obtain ⟨e, keep, final⟩ := extend_pools old pool (fun t => sz.trans (big t))
  let f := e ∘ bookCode (P := P) left
  have meet (t : I × Fin p) : G.Adj (anchor t) (e (.inr t)) ∧ G.Adj (z t) (e (.inr t)) :=
    (mem_freshPool G).mp (final t)
  have page (g : I) (i : Fin p) :
      G.Adj (f (.inl (.inr (g,some i)))) (root g) ∧
      G.Adj (spine g) (f (.inr (.inr (g,i)))) ∧
      G.Adj (f (.inl (.inr (g,some i)))) (f (.inr (.inr (g,i)))) := by
    by_cases ht : left (g,i)
    · have h : G.Adj (root g) (e (.inr (g,i))) := by simpa [anchor, ht] using (meet (g,i)).1
      simpa only [f, comp_apply, bookCode, if_pos ht, keep, z] using
        And.intro h.symm ⟨((mem_partners G).mp ht).1, (meet (g,i)).2.symm⟩
    · have h : G.Adj (spine g) (e (.inr (g,i))) := by simpa [anchor, ht] using (meet (g,i)).1
      simpa only [f, comp_apply, bookCode, if_neg ht, keep, z] using
        And.intro (((mem_partners G).mp (right (g,i) ht)).1.symm) ⟨h, (meet (g,i)).2⟩
  have cross (a : GP P I p) (b : GLine I p) (h : gRel R p a b) : G.Adj (f (.inl a)) (f (.inr b)) := by
    rcases a with a|⟨g,_|i⟩ <;> rcases b with l|⟨l,j⟩
    · simpa [f, bookCode, keep] using coreInc a l h
    · exact h.elim
    · change g=l at h; subst l; simpa [f, bookCode, keep] using (edge g).symm
    · change g=l at h; subst l
      exact (show f (.inl (.inr (g,none))) = spine g by simp [f, bookCode, keep, spine]) ▸ (page g j).2.1
    · change g=l at h; subst l
      exact (show f (.inr (.inl g)) = root g by simp [f, bookCode, keep, root]) ▸ (page g i).1
    · change g=l ∧ i=j at h; obtain ⟨rfl,rfl⟩ := h; exact (page g i).2.2
  refine ⟨⟨⟨f, ?_⟩, e.injective.comp (bookCode_inj left)⟩, fun a => keep (.inl a)⟩
  rintro (a|b) (a'|b') h
  · exact h.elim
  · exact cross a b' h
  · exact (cross a' b h).symm
  · exact h.elim

/-- The unguarded point slots incident to a line. -/
noncomputable def coreSlots (k : ℕ) (g : CL k) : Finset (CP k) := by
  classical exact univ.filter fun p => core k p g

/-- The line's ordinary point labels under the given injective assignment. -/
noncomputable def lineLabels {V : Type*} {k : ℕ} (a : CP k ↪ V) (g : CL k) : Finset V := (coreSlots k g).map a

/-- Fresh-root transfer, retaining the given labels of **all** core point slots. -/
theorem copy_of_fresh_common {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k L K D s b : ℕ} (h : FreshThresholds k L K D s b)
    (deg : ∀ z, G.degree z ≤ D) (lists : ∀ x v, G.Adj x v → (partners G L x v).card ≤ K)
    (a : CP k ↪ V) (rich : ∀ g, b ≤ (commonRoots G (goodRoots G L (pages k) s) (lineLabels a g)).card) :
    ∃ f : (H k).Copy G, ∀ p, f (.inl (.inl p)) = a p := by
  classical
  let W (g : CL k) := commonRoots G (goodRoots G L (pages k) s) (lineLabels a g)
  let ok (g : CL k) (e : Seed (pages k) → V) := e none ∈ W g ∧ G.Adj (e none) (e (some none)) ∧
    ∀ i, e (some (some i)) ∈ opposed G L (e none) (e (some none))
  have size : Fintype.card (SeedNames (CP k) (CL k) (pages k)) + Fintype.card (CL k × Fin (pages k)) = flagOrder k := by
    simp only [SeedNames, Seed, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, flagOrder_eq]
    ring
  have hpack : Fintype.card (CP k) + Fintype.card (CL k) * Fintype.card (Seed (pages k)) ≤ flagOrder k := by
    have count : Fintype.card (SeedNames (CP k) (CL k) (pages k)) =
        Fintype.card (CP k) + Fintype.card (CL k) * Fintype.card (Seed (pages k)) := by
      simp only [SeedNames, Fintype.card_sum, Fintype.card_prod]
    rw [← size, count]; omega
  obtain ⟨old, keep, ready⟩ := pack_tuples a ok _ hpack fun g => supply_seed G h deg lists
    (W g) (rich g) (fun _ hu => (mem_commonRoots.mp hu).1)
  have big : flagOrder k ≤ L := (by unfold freshConstant; nlinarith : flagOrder k ≤ freshConstant k).trans h.largePool
  have inc (p : CP k) (g : CL k) (hp : core k p g) : G.Adj (old (.inl p)) (old (.inr (g,none))) := by
    rw [keep]
    exact (mem_commonRoots.mp (ready g).1).2 _ (mem_map.mpr ⟨p, mem_filter.mpr ⟨mem_univ _,hp⟩, rfl⟩)
  obtain ⟨f, fixed⟩ := finish_books G (core k) old (size.le.trans big) inc
    (fun g => (ready g).2.1) (fun g => (ready g).2.2)
  exact ⟨f, fun p => (fixed p).trans (keep p)⟩

/-- Containment form of the fresh-root transfer. -/
theorem contained_of_fresh_common {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k L K D s b : ℕ} (h : FreshThresholds k L K D s b)
    (deg : ∀ z, G.degree z ≤ D) (lists : ∀ x v, G.Adj x v → (partners G L x v).card ≤ K)
    (a : CP k ↪ V) (rich : ∀ g, b ≤ (commonRoots G (goodRoots G L (pages k) s) (lineLabels a g)).card) :
    H k ⊑ G := ⟨(copy_of_fresh_common G h deg lists a rich).choose⟩

@[simp] theorem mem_coreSlots {k : ℕ} {p : CP k} {g : CL k} : p ∈ coreSlots k g ↔ core k p g := by
  classical simp [coreSlots]

private def incRow (i : Fin 7) := (univ : Finset Inc).filter fun e => e.val.1 = i
private def incCol (l : Fin 8) := (univ : Finset Inc).filter fun e => e.val.2 = l

-- These two constant-size kernel checks do not unfold the length parameter.
private theorem row_degree : ∀ i, (incRow i).card ≤ 4 := by decide +kernel
private theorem col_degree : ∀ l, (incCol l).card ≤ 3 := by decide +kernel

private theorem hinge_iff {k : ℕ} (p : CP k) (d : Fin 2) :
    core k p (.inr (.inr d)) ↔ p = none ∨ p = some (.inl 0) := by
  rcases p with _|(i|⟨e,j⟩) <;> simp [core]

/-- The only other point incident to a line at the hinge tail is the point at role A. -/
theorem core_of_tail {k : ℕ} {g : CL k} {p : CP k} (tail : core k none g) (hp : core k p g) :
    p = none ∨ p = some (.inl 0) := by
  rcases g with t|l|d
  · exact tail.elim
  · exact tail.elim
  · exact (hinge_iff p d).mp hp

/-- Every core line sees at most five core point slots, uniformly in the wire length. -/
theorem card_coreSlots_le_five (k : ℕ) (g : CL k) : (coreSlots k g).card ≤ 5 := by
  classical
  rcases g with (i|⟨e,j⟩)|l|d
  · let start (e : Inc) : CP k := some (.inr (e,0))
    let S := insert (some (.inl i)) ((incRow i).image start)
    have sub : coreSlots k (.inl (.inl i)) ⊆ S := by
      intro p hp
      have h := mem_coreSlots.mp hp
      rcases p with _|t
      · exact h.elim
      rcases h with rfl|h|h
      · exact mem_insert_self ..
      · rcases t with a|⟨e,j⟩ <;> exact h.elim
      · rcases t with a|⟨e,j⟩
        · exact h.elim
        · change i=e.val.1 ∧ j=0 at h
          obtain ⟨hi,rfl⟩ := h
          exact mem_insert_of_mem (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hi.symm⟩, rfl⟩)
    calc
      _ ≤ S.card := card_le_card sub
      _ ≤ ((incRow i).image start).card + 1 := card_insert_le ..
      _ ≤ (incRow i).card + 1 := Nat.add_le_add_right card_image_le _
      _ ≤ 5 := by have := row_degree i; omega
  · let prev : Fin (k+1) := ⟨j.val - 1, by omega⟩
    let next : Fin (k+1) := ⟨min (j.val+1) k, by omega⟩
    let slot (m : Fin (k+1)) : CP k := some (.inr (e,m))
    let S : Finset (CP k) := {some (.inl e.val.1), slot j, slot prev, slot next}
    have sub : coreSlots k (.inl (.inr (e,j))) ⊆ S := by
      intro p hp
      have h := mem_coreSlots.mp hp
      rcases p with _|t
      · exact h.elim
      rcases h with rfl|h|h
      · simp [S, slot]
      · rcases t with a|⟨f,m⟩
        · change a=e.val.1 ∧ j=0 at h; simp [S, h.1]
        · change f=e ∧ m.val+1=j.val at h
          obtain ⟨rfl, hm⟩ := h
          have he : m = prev := Fin.ext (by dsimp only [prev]; omega)
          simp [S, slot, he]
      · rcases t with a|⟨f,m⟩
        · exact h.elim
        · change e=f ∧ j.val+1=m.val at h
          obtain ⟨rfl, hm⟩ := h
          have he : m = next := Fin.ext (by dsimp only [next]; omega)
          simp [S, slot, he]
    exact (card_le_card sub).trans (card_le_four.trans (by decide))
  · let last (e : Inc) : CP k := some (.inr (e,Fin.last k))
    have sub : coreSlots k (.inr (.inl l)) ⊆ (incCol l).image last := by
      rintro (_|(a|⟨e,j⟩)) hp <;> have h := mem_coreSlots.mp hp
      · exact h.elim
      · exact h.elim
      · change e.val.2=l ∧ j=Fin.last k at h
        obtain ⟨he,rfl⟩ := h
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans ((col_degree l).trans (by decide)))
  · have sub : coreSlots k (.inr (.inr d)) ⊆ {none, some (.inl 0)} := by
      intro p hp; simpa using (hinge_iff p d).mp (mem_coreSlots.mp hp)
    exact (card_le_card sub).trans (card_le_two.trans (by decide))

/-- The exact-five definition extends to every smaller subset inside a set of size ≥5. -/
theorem RichClique.common_of_subset {V : Type*} {G : SimpleGraph V} {U S Q : Finset V} {b : ℕ}
    (rich : RichClique G U b Q) (enough : 5 ≤ Q.card) (sub : S ⊆ Q) (small : S.card ≤ 5) :
    b ≤ (commonRoots G U S).card := by
  obtain ⟨B, hS, hQ, size⟩ := exists_subsuperset_card_eq sub small enough
  exact (rich B hQ size).trans (card_le_card fun v hv => mem_commonRoots.mpr
    ⟨(mem_commonRoots.mp hv).1, fun x hx => (mem_commonRoots.mp hv).2 x (hS hx)⟩)

theorem five_le_cap (k : ℕ) : 5 ≤ cap k := by
  simp only [cap, Slot, Fintype.card_sum, Fintype.card_fin]; omega

section Obstruction
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {k L K D s b : ℕ} (h : FreshThresholds k L K D s b) (deg : ∀ z, G.degree z ≤ D)
  (lists : ∀ x v, G.Adj x v → (partners G L x v).card ≤ K) (free : (H k).Free G)
include h deg lists free

/-- There is no rich `(cap k + 1)`-set in an `H k`-free host. -/
theorem not_rich_succ {Q : Finset V} (sz : Q.card = cap k + 1) :
    ¬ RichClique G (goodRoots G L (pages k) s) b Q := by
  classical
  intro rich
  let e : CP k ≃ Q := Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_coe, sz]; rfl)
  let a : CP k ↪ V := e.toEmbedding.trans (Embedding.subtype _)
  refine free (contained_of_fresh_common G h deg lists a fun g => rich.common_of_subset ?_ ?_ ?_)
  · have := five_le_cap k; omega
  · intro z hz; obtain ⟨p, _, rfl⟩ := mem_map.mp hz; exact (e p).property
  · simpa only [lineLabels, card_map] using card_coreSlots_le_five k g

/-- The obstruction also bounds the order of every rich set, without a size assumption. -/
theorem RichClique.card_le_cap {Q : Finset V} (rich : RichClique G (goodRoots G L (pages k) s) b Q) :
    Q.card ≤ cap k := by
  by_contra! large
  obtain ⟨Q', sub, sz⟩ := exists_subset_card_eq large
  exact not_rich_succ G h deg lists free sz (fun S hS hsize => rich S (hS.trans sub) hsize)

/-- Distinct rich `cap k`-sets are disjoint. Use the common label at `p_A` and
put the private hinge tail at a label of the second set outside the first. -/
theorem disjoint_rich_cap {Q R : Finset V} (qSize : Q.card = cap k) (rSize : R.card = cap k)
    (qRich : RichClique G (goodRoots G L (pages k) s) b Q)
    (rRich : RichClique G (goodRoots G L (pages k) s) b R) (ne : Q ≠ R) : Disjoint Q R := by
  classical
  by_contra overlap
  obtain ⟨x, hxQ, hxR⟩ := not_disjoint_iff.mp overlap
  obtain ⟨y, hyR, hyQ⟩ := Finset.not_subset.mp (show ¬R ⊆ Q from fun sub =>
    ne (eq_of_subset_of_card_le sub (by omega)).symm)
  let e₀ : Slot k ≃ Q := Fintype.equivOfCardEq (by rw [Fintype.card_coe, qSize]; rfl)
  let e := e₀.trans (Equiv.swap (e₀ (.inl 0)) ⟨x,hxQ⟩)
  have eA : (e (.inl 0)).val = x := by simp [e]
  let f : CP k → V
    | none => y
    | some t => (e t).val
  have inj : Injective f := by
    rintro (_|t) (_|u) he
    · rfl
    · change y = (e u).val at he; exact (hyQ (he.symm ▸ (e u).property)).elim
    · change (e t).val = y at he; exact (hyQ (he ▸ (e t).property)).elim
    · exact congrArg some (e.injective (Subtype.ext he))
  let a : CP k ↪ V := ⟨f,inj⟩
  apply free (contained_of_fresh_common G h deg lists a ?_)
  intro g
  have small : (lineLabels a g).card ≤ 5 := by
    simpa only [lineLabels, card_map] using card_coreSlots_le_five k g
  by_cases tail : core k none g
  · refine rRich.common_of_subset (rSize ▸ five_le_cap k) ?_ small
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hz
    rcases core_of_tail tail (mem_coreSlots.mp hp) with rfl|rfl
    · exact hyR
    · change (e (.inl 0)).val ∈ R; rwa [eA]
  · refine qRich.common_of_subset (qSize ▸ five_le_cap k) ?_ small
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hz
    cases p with
    | none => exact (tail (mem_coreSlots.mp hp)).elim
    | some t => exact (e t).property

/-- Family form for reconstruction lemmas taking a pairwise-disjoint collection. -/
theorem pairwiseDisjoint_rich_cap (C : Finset (Finset V)) (size : ∀ Q ∈ C, Q.card = cap k)
    (rich : ∀ Q ∈ C, RichClique G (goodRoots G L (pages k) s) b Q) :
    (C : Set (Finset V)).PairwiseDisjoint id :=
  fun _ hQ _ hR ne => disjoint_rich_cap G h deg lists free (size _ hQ) (size _ hR) (rich _ hQ) (rich _ hR) ne

end Obstruction
end FlagGraph713
