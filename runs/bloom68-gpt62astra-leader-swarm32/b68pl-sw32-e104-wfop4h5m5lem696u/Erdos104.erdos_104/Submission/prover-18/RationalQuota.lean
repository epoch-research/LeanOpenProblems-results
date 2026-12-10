import Submission.MarkedTiles
import Submission.RationalProvider

/-!
# A uniform quota for bounded-multiplicity rational charts

`Static` is the role-2 static quota, written in terms of actual tiles. To use it
we first pass to a finite replica bound at fixed width and height. Thus none of
the types of an input row (not even its score field) enter the choice of the
threshold. When making the tiles we trim *marks*, not rosters: each tile keeps
both original moving images and the entire common control roster.
-/
namespace Erdos104.RationalQuota
open Finset StaticGerms MarkedTiles FieldRoster AnnularTiles
noncomputable section
universe u v w z

/-- The static quota consumed here; this is definitionally the role-2
`AdditiveStatic.StaticQuota`, without an import of the additive charts. -/
abbrev Static (R : Type u) [Field R] : Prop :=
  ∀ T : ℕ, ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ (h : ℕ) (Q : Tile R w h),
    Nonempty (Q.Realization (Scalar R) 2) → T * Q.centers.card ≤ w^2

/-- At fixed width and height, some finite number of disjoint replicas suffices
for at least one of the actual tiles in the row to have a germ realization. -/
theorem replica_bound (R : Type u) [Field R] (w h : ℕ) (c : Fin 3) :
    ∃ J : ℕ, ∀ Q : Fin J → Tile R w h,
      (∀ i j, (Q i).pts c = (Q j).pts c) →
      (∀ i j, i ≠ j → ∀ r, r ≠ c → Disjoint ((Q i).pts r) ((Q j).pts r)) →
      ∃ i, Nonempty ((Q i).Realization (Scalar R) c) := by
  classical
  by_contra! bad
  choose Q common fresh none using bad
  obtain ⟨m, i, _, hi⟩ := actual_tiles (fun m : ℕ => (univ : Finset (Fin m))) Q c
    (fun m => ⟨m, by simp⟩) (fun m i _ j _ => common m i j) (fun m i _ j _ => fresh m i j)
  exact (none m i).false hi.some

private def chart {P : Fin 3 → Type*} (a : P 0) (b : P 1) (c : P 2) : (r : Fin 3) → P r :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun j => j.elim0)))

open Classical in
private theorem tile_row {R E : Type*} [Field R] {I : Fin 3 → Type*}
    (F : Frame R E I) (X : Finset E) {w h J : ℕ}
    (roles : ∀ r s (i : I r) (j : I s), F.site r i = F.site s j → r = s)
    (units : ∀ e ∈ X, ∀ r, UnitPair (F.center e) (F.site r (F.mark e r)))
    (C : Finset (I 2)) (cw : C.card ≤ w) (S : Finset (Finset E)) (len : S.card = J)
    (good : ∀ V ∈ S, V ⊆ X ∧ V.image (F.mark · 2) ⊆ C ∧ h ≤ V.card ∧
      (V.image (F.mark · 0)).card ≤ w ∧ (V.image (F.mark · 1)).card ≤ w)
    (dis : ∀ V ∈ S, ∀ V' ∈ S, V ≠ V' →
      Disjoint (V.image (F.mark · 0)) (V'.image (F.mark · 0)) ∧
      Disjoint (V.image (F.mark · 1)) (V'.image (F.mark · 1))) :
    ∃ Q : Fin J → Tile R w h, (∀ i, (Q i).centers.card = h) ∧
      (∀ i j, (Q i).pts 2 = (Q j).pts 2) ∧
      ∀ i j, i ≠ j → ∀ r, r ≠ 2 → Disjoint ((Q i).pts r) ((Q j).pts r) := by
  let v := (equivFinOfCardEq len).symm
  let V (i : Fin J) := (v i).val
  have mem (i : Fin J) : V i ∈ S := (v i).prop
  have info (i : Fin J) := good _ (mem i)
  choose U sub size using fun i => exists_subset_card_eq (info i).2.2.1
  let G (i : Fin J) : (r : Fin 3) → Finset (I r) :=
    chart ((V i).image (F.mark · 0)) ((V i).image (F.mark · 1)) C
  let B (i : Fin J) : F.Block w h := {
    X := U i
    G := G i
    width := by
      intro r; fin_cases r
      · exact (info i).2.2.2.1
      · exact (info i).2.2.2.2
      · exact cw
    height := (size i).le
    covers := by
      intro e he r; have hv := sub i he
      fin_cases r
      · exact mem_image_of_mem _ hv
      · exact mem_image_of_mem _ hv
      · exact (info i).2.1 (mem_image_of_mem _ hv)
    units := fun e he => units e ((info i).1 (sub i he))
    roles := fun r s i _ j _ => roles r s i j }
  refine ⟨fun i => (B i).tile, fun i => (B i).tile_mass.trans (size i), fun _ _ => rfl, ?_⟩
  intro i j hij r hr
  change Disjoint (map (F.site r) (G i r)) (map (F.site r) (G j r))
  apply (disjoint_map _).mpr
  have hd := dis _ (mem i) _ (mem j) (fun e => hij (v.injective (Subtype.ext e)))
  fin_cases r
  · exact hd.1
  · exact hd.2
  · exact (hr rfl).elim

open Classical in
/-- Uniform sparsity of bounded-degree rational charts with bounded control
multiplicity on a proper marked scene. Only the source field is fixed. The
threshold precedes the role types, mark type, and characteristic-zero score
field; no bound on the ambient mark type or on the A/B pair fibers is needed. -/
theorem sparse (R : Type u) [Field R] (static : Static R) (d t μ q : ℕ) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ {E : Type v} {I : Fin 3 → Type w} [∀ r, Fintype (I r)]
      {K : Type z} [Field K] [CharZero K] (F : Frame R E I) (X : Finset E)
      (f : I 0 → Record K) (g : I 1 → Record K) (x : I 2 → K),
      (∀ r, Fintype.card (I r) ≤ n) →
      (∀ r s (i : I r) (j : I s), F.site r i = F.site s j → r = s) →
      (∀ e ∈ X, ∀ r, UnitPair (F.center e) (F.site r (F.mark e r))) →
      (∀ i j, (X.filter fun e => F.mark e 0 = i ∧ F.mark e 2 = j).card ≤ μ) →
      (∀ i j, (X.filter fun e => F.mark e 1 = i ∧ F.mark e 2 = j).card ≤ μ) →
      (∀ z, (univ.filter fun i => x i = z).card ≤ t) →
      (∀ i, (f i).bounded d) → (∀ i, (g i).bounded d) →
      (∀ e ∈ X, (f (F.mark e 0)).num (g (F.mark e 1)) ≠ 0 ∧
        (f (F.mark e 0)).atPt (x (F.mark e 2)) = (g (F.mark e 1)).atPt (x (F.mark e 2))) →
      q * X.card < n^2 := by
  classical
  let s := supply d
  let L := level_bound d s q (μ*t)
  let W := max (width L) (t*s*grain L)
  have hL : 0 < L := by dsimp only [L, level_bound]; omega
  have hw : 0 < width L := by
    change 0 < 2 * depth L * (cap L + 1) * ⌈max (1 : ℝ) _⌉₊
    apply Nat.mul_pos
    · dsimp only [depth, grain]; positivity
    · exact Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  have hW : 0 < W := hw.trans_le (le_max_left ..)
  obtain ⟨w₀, quota⟩ := static (W^2 + 1)
  let k := w₀ + 1
  have hk : 0 < k := Nat.succ_pos _
  have wide : w₀ ≤ W*k := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left k hW)
  obtain ⟨J, realize⟩ := replica_bound R (W*k) (k^2) 2
  refine ⟨(threshold L J + 2*q*(μ*t)*s*grain L)*k, ?_⟩
  intro n hn E I _ K _ _ F X f g x cards roles units am bm dup df dg hits
  by_contra! mass
  obtain ⟨C, hC, S, len, good, dis⟩ := field_tiles (supply_spec d).2 hk X
    (F.mark · 0) (F.mark · 1) (F.mark · 2) x f g df dg (cards 0) (cards 1) (cards 2)
    am bm dup hits mass hn
  have hab : width L*k ≤ W*k := Nat.mul_le_mul_right _ (le_max_left ..)
  have hc : C.card ≤ W*k := calc
    C.card ≤ t*(s*grain L*k) := hC
    _ = (t*s*grain L)*k := by ac_rfl
    _ ≤ W*k := Nat.mul_le_mul_right _ (le_max_right ..)
  obtain ⟨Q, card, common, fresh⟩ := tile_row F X roles units C hc S len
    (fun V hV => by
      obtain ⟨sub, cov, count, ha, hb⟩ := good V hV
      exact ⟨sub, cov, count, ha.trans hab, hb.trans hab⟩) dis
  obtain ⟨i, hi⟩ := realize Q common fresh
  have limit := quota (W*k) wide (k^2) (Q i) hi
  rw [card i, Nat.mul_pow, Nat.add_mul, one_mul] at limit
  have := Nat.pow_pos hk (n := 2)
  omega

private lemma pull_cap {α : Type*} (s : Finset α) {p : α → Prop} {p' : ↥s → Prop}
    [DecidablePred p] [DecidablePred p'] {m : ℕ} (cap : (s.filter p).card ≤ m)
    (maps : ∀ i : s, p' i → p i.val) : (univ.filter p').card ≤ m :=
  (card_le_card_of_injOn Subtype.val (fun i hi => mem_filter.mpr ⟨i.prop, maps i (mem_filter.mp hi).2⟩)
    Subtype.val_injective.injOn).trans cap

open Classical in
/-- Active-roster form of `sparse`. Inactive labels can be arbitrary, even
infinite. All roster, separation, multiplicity and degree bounds here concern
only the images of the actual retained marks. -/
theorem sparse_on (R : Type u) [Field R] (static : Static R) (d t μ q : ℕ) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ {E : Type v} {I : Fin 3 → Type w}
      {K : Type z} [Field K] [CharZero K] (F : Frame R E I) (X : Finset E)
      (f : I 0 → Record K) (g : I 1 → Record K) (x : I 2 → K),
      (∀ r, (X.image (F.mark · r)).card ≤ n) →
      (∀ r s, ∀ i ∈ X.image (F.mark · r), ∀ j ∈ X.image (F.mark · s),
        F.site r i = F.site s j → r = s) →
      (∀ e ∈ X, ∀ r, UnitPair (F.center e) (F.site r (F.mark e r))) →
      (∀ i j, (X.filter fun e => F.mark e 0 = i ∧ F.mark e 2 = j).card ≤ μ) →
      (∀ i j, (X.filter fun e => F.mark e 1 = i ∧ F.mark e 2 = j).card ≤ μ) →
      (∀ z, ((X.image (F.mark · 2)).filter fun i => x i = z).card ≤ t) →
      (∀ i ∈ X.image (F.mark · 0), (f i).bounded d) →
      (∀ i ∈ X.image (F.mark · 1), (g i).bounded d) →
      (∀ e ∈ X, (f (F.mark e 0)).num (g (F.mark e 1)) ≠ 0 ∧
        (f (F.mark e 0)).atPt (x (F.mark e 2)) = (g (F.mark e 1)).atPt (x (F.mark e 2))) →
      q * X.card < n^2 := by
  classical
  obtain ⟨N, bound⟩ := sparse.{u,v,w,z} R static d t μ q
  refine ⟨N, ?_⟩
  intro n hn E I K _ _ F X f g x cards roles units am bm dup df dg hits
  let A (r : Fin 3) := X.image (F.mark · r)
  let V (r : Fin 3) := ↥(A r)
  let F' : Frame R X V := {
    center := (Function.Embedding.subtype _).trans F.center
    site := fun r => (Function.Embedding.subtype _).trans (F.site r)
    mark := fun e r => ⟨F.mark e.val r, mem_image_of_mem _ e.prop⟩ }
  let inst (r : Fin 3) : Fintype (V r) := (A r).fintypeCoeSort
  -- Match the equality on abstract role labels used in the statement of `sparse`,
  -- rather than a `DecidableEq` computed through the subtype representation.
  let eqv (r : Fin 3) : DecidableEq (V r) := Classical.decEq _
  have small := bound n hn F' univ (fun i => f i.val) (fun j => g j.val) (fun l => x l.val)
    (fun r => (Fintype.card_coe (A r)).le.trans (cards r))
    (fun r s i j => roles r s i.val i.prop j.val j.prop)
    (fun e _ => units e.val e.prop)
    (fun i j => pull_cap X (am i.val j.val) (fun _ h =>
      ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩))
    (fun i j => pull_cap X (bm i.val j.val) (fun _ h =>
      ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩))
    (fun z => pull_cap (A 2) (dup z) (fun _ h => h))
    (fun i => df i.val i.prop) (fun j => dg j.val j.prop) (fun e _ => hits e.val e.prop)
  simpa only [card_univ, Fintype.card_coe] using small

end
end Erdos104.RationalQuota
