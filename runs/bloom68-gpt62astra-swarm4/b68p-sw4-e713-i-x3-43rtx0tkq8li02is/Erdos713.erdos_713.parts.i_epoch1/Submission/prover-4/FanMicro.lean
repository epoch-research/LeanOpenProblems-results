import Submission.FanLiftDefs
import Mathlib.Combinatorics.Hall.Finite

/-! # Lifting the fan from dense macro incidences

All capacities below are for the unpadded fan of `FanDefs`. The host estimates
are integer inequalities; a missing incidence is counted as an ordered pair.
-/
namespace Erdos713.Fan
open Finset SimpleGraph

/- Loads and endpoints in the canonical fan. -/

/-- Together with the bundle, this key recovers a clone. In particular, an even
slot need only store its row: its column is already determined by the bundle. -/
private abbrev CloneKey (r : ℕ) := Unit ⊕ OddSlot ⊕ (Row × Fin (t r)) ⊕
  (OddSlot × Fin 2 × Fin r) ⊕ (Row × Fin (t r) × Fin 3 × Fin r)

private def cloneKey {r} : Clone r → CloneKey r
  | .anchor _ => .inl ()
  | .odd o => .inr (.inl o)
  | .even e => .inr (.inr (.inl (rowOf e.1, e.2)))
  | .olayer o l i => .inr (.inr (.inr (.inl (o,l,i))))
  | .elayer e l i => .inr (.inr (.inr (.inr (rowOf e.1,e.2,l,i))))

private lemma evenSlot_ext {r} {e f : EvenSlot r} (hc : colOf e.1 = colOf f.1)
    (hr : rowOf e.1 = rowOf f.1) (hi : e.2 = f.2) : e = f :=
  Prod.ext (Subtype.ext (Prod.ext hr hc)) hi

private lemma cloneKey_separates {r} {a b : Clone r} (h : a.owner = b.owner)
    (k : cloneKey a = cloneKey b) : a = b := by
  cases a <;> cases b <;> simp_all [cloneKey, Clone.owner]
  · exact evenSlot_ext h k.1 k.2
  · exact evenSlot_ext h k.1 k.2.1

/-- No point cluster ever has to accommodate more than `3s/5` clones. -/
theorem clone_owner_capacity {r : ℕ} (hr : 100 ≤ r) (p : Bundle) :
    5 * Fintype.card {a : Clone r // a.owner = p} ≤ 3 * s r := by
  have hc := Fintype.card_le_of_injective
    (fun a : {a : Clone r // a.owner = p} ↦ cloneKey a.val)
    (fun a b he ↦ Subtype.ext (cloneKey_separates (a.property.trans b.property.symm) he))
  have ho : Fintype.card OddSlot = 32 := by decide
  have hrow : Fintype.card Row = 6 := by decide
  simp [CloneKey, ho, hrow] at hc
  dsimp [s, t] at hc ⊢
  nlinarith [Nat.mul_le_mul_left r hr, Nat.mul_le_mul_left (r*r) hr]

private lemma guardLine_inj : Function.Injective guardLine := by decide

private def extKey {r} : Ext r → Unit ⊕ (Fin (t r) × Fin (m₀ r))
  | .inl _ => .inl ()
  | .inr ((_,i),u) => .inr (i,u)

private lemma extKey_separates {r} {a b : Ext r} (hl : a.line = b.line)
    (hk : extKey a = extKey b) : a = b := by
  rcases a with l | ⟨⟨g,i⟩,u⟩ <;> rcases b with l' | ⟨⟨g',i'⟩,u'⟩ <;>
    simp_all [Ext.line, extKey, guardLine_inj.eq_iff]

/-- The ordinary `uvw` line can share a cluster with a fan packet; even
including that label, the load is at most `1 + h r`. -/
theorem ext_line_load (r : ℕ) (j : MLine) :
    Fintype.card {e : Ext r // e.line = j} ≤ 1 + h r := by
  simpa [h] using Fintype.card_le_of_injective
    (fun e : {e : Ext r // e.line = j} ↦ extKey e.val)
    (fun a b he ↦ Subtype.ext (extKey_separates (a.property.trans b.property.symm) he))

private lemma ext_line_capacity {r : ℕ} (hr : 100 ≤ r) (j : MLine) :
    5 * Fintype.card {e : Ext r // e.line = j} ≤ 3 * s r := by
  have he := ext_line_load r j
  dsimp [h, s, t, m₀] at he ⊢
  nlinarith [Nat.mul_le_mul_left (r*r) hr]

private lemma mrel_of_ext {r} {a : Clone r} {e : Ext r} (ha : rel a e.right) :
    mrel a.owner e.line := by
  rcases e with l | ⟨v,u⟩
  · rcases ha with ⟨f,rfl,rfl⟩ | ⟨hw,rfl⟩
    · exact Or.inl ⟨_, rfl, Or.inl ⟨_, rfl, f.property⟩⟩
    · exact Or.inl ⟨_, rfl, Or.inr ⟨rfl, hw⟩⟩
  · rcases ha with rfl | rfl
    · exact Or.inr ⟨_, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨_, rfl, Or.inr rfl⟩

private noncomputable def endpoints {r} (e : Ext r) : Finset (Clone r) := by
  classical exact univ.filter fun a ↦ rel a e.right

private lemma mem_endpoints {r} {a : Clone r} {e : Ext r} : a ∈ endpoints e ↔ rel a e.right := by
  classical simp [endpoints]

private lemma card_endpoints {r} (e : Ext r) : (endpoints e).card ≤ 17 := by
  classical
  rcases e with l | ⟨v,u⟩
  · let flags := univ.image (fun f : Flag ↦ (Clone.odd (.flag f) : Clone r))
    have hsub : endpoints (.inl l : Ext r) ⊆ insert (.odd .w₀) flags := by
      intro a ha
      rcases mem_endpoints.mp ha with ⟨f,_,rfl⟩ | ⟨_,rfl⟩
      · exact mem_insert_of_mem (mem_image.mpr ⟨f, mem_univ _, rfl⟩)
      · exact mem_insert_self ..
    have hf : flags.card ≤ 16 := card_image_le.trans_eq (by decide)
    exact (card_le_card hsub).trans ((card_insert_le ..).trans (by omega))
  · have hsub : endpoints (.inr (v,u) : Ext r) ⊆ {Clone.odd (.guard v.1), .even v} := by
      intro a ha
      rcases mem_endpoints.mp ha with rfl | rfl <;> simp
    exact (card_le_card hsub).trans ((card_le_two).trans (by decide))

/- Distinct representatives and union bounds. -/

private lemma abundant_choice {A W : Type*} [Fintype A] (T : A → Finset W)
    (h : ∀ a, Fintype.card A ≤ (T a).card) : ∃ f : A ↪ W, ∀ a, f a ∈ T a := by
  classical
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp (by
    intro u
    rcases u.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · exact (card_le_univ u).trans ((h a).trans (card_le_card (subset_biUnion_of_mem T ha))))
  exact ⟨⟨f,hi⟩,hf⟩

/-- Hall is applied separately in each cluster; only the number of labels in
that particular fiber, not the total number of labels, matters. -/
private lemma fiber_choice {A I W : Type*} [Fintype A] [DecidableEq I]
    (g : A → I) (C : I → Finset W) (T : A → Finset W)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hs : ∀ a, T a ⊆ C (g a))
    (hc : ∀ a, Fintype.card {b // g b = g a} ≤ (T a).card) :
    ∃ f : A ↪ W, ∀ a, f a ∈ T a := by
  classical
  have aux (i : I) : ∃ f : {a // g a = i} ↪ W, ∀ a, f a ∈ T a.val := by
    apply abundant_choice
    rintro ⟨a,rfl⟩
    exact hc a
  choose f hf using aux
  let F (a : A) := f (g a) ⟨a,rfl⟩
  have hF (a) : F a ∈ T a := hf _ _
  have key (i : I) (a : {a // g a = i}) : f i a = F a.val := by
    rcases a with ⟨a,rfl⟩; rfl
  refine ⟨⟨F, ?_⟩, hF⟩
  intro a b hab
  have he : g a = g b := by
    by_contra hn
    exact disjoint_left.mp (hd hn) (hs a (hF a)) (hab ▸ hs b (hF b))
  have he' : f (g b) ⟨a,he⟩ = f (g b) ⟨b,rfl⟩ := by simpa only [key] using hab
  exact congrArg Subtype.val ((f _).injective he')

private lemma scaled_union {I W : Type*} [DecidableEq W] (u : Finset I) (T : I → Finset W)
    (k n : ℕ) (h : ∀ i ∈ u, k * (T i).card ≤ n) :
    k * (u.biUnion T).card ≤ u.card * n := calc
  _ ≤ k * ∑ i ∈ u, (T i).card := Nat.mul_le_mul_left k card_biUnion_le
  _ = ∑ i ∈ u, k * (T i).card := mul_sum ..
  _ ≤ ∑ _ ∈ u, n := sum_le_sum h
  _ = _ := by simp

section Host
variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- Conversion for mask interfaces which give the *adjacent* ordered pair count
rather than the missing ordered pair count. No nonemptiness or rounding is needed. -/
theorem micro_density_iff_edges (A B : Finset W) :
    100000000 * (∑ x ∈ A, (B \ H.neighborFinset x).card) ≤ A.card * B.card ↔
      99999999 * (A.card * B.card) ≤ 100000000 * (∑ x ∈ A, (H.neighborFinset x ∩ B).card) := by
  have h : (∑ x ∈ A, (B \ H.neighborFinset x).card) +
      (∑ x ∈ A, (H.neighborFinset x ∩ B).card) = A.card * B.card := by
    rw [← sum_add_distrib]
    apply sum_const_nat
    intro x _
    rw [inter_comm (H.neighborFinset x) B, card_sdiff_add_card_inter]
  omega

private noncomputable def offenders (X Y : Finset W) (k : ℕ) : Finset W :=
  X.filter fun x ↦ Y.card < k * (Y \ H.neighborFinset x).card

/-- Integer Markov bound on rows with a large missing part of the opposite cluster. -/
private lemma offenders_mass (X Y : Finset W) (k : ℕ) :
    (offenders H X Y k).card * Y.card ≤ k * ∑ x ∈ X, (Y \ H.neighborFinset x).card := calc
  _ = ∑ _ ∈ offenders H X Y k, Y.card := by simp
  _ ≤ ∑ x ∈ offenders H X Y k, k * (Y \ H.neighborFinset x).card :=
    sum_le_sum fun _ hx ↦ (mem_filter.mp hx).2.le
  _ ≤ ∑ x ∈ X, k * (Y \ H.neighborFinset x).card := sum_le_sum_of_subset (filter_subset ..)
  _ = _ := (mul_sum ..).symm

private lemma missing_comm (X Y : Finset W) :
    ∑ x ∈ X, (Y \ H.neighborFinset x).card = ∑ y ∈ Y, (X \ H.neighborFinset y).card := by
  have cnt (Z : Finset W) (x : W) :
      (Z \ H.neighborFinset x).card = ∑ z ∈ Z, if ¬H.Adj x z then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext z
    simp
  simp_rw [cnt]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by
    by_cases h : H.Adj x y
    · simp [h,h.symm]
    · have h' : ¬H.Adj y x := fun h' ↦ h h'.symm
      simp [h,h']

private structure MicroBounds (S : MV → Finset W) (r d : ℕ) : Prop where
  disj : Pairwise fun i j ↦ Disjoint (S i) (S j)
  lo : ∀ i, 9 * s r ≤ 10 * (S i).card
  hi : ∀ i, 10 * (S i).card ≤ 11 * s r
  dense : ∀ p j, mrel p j →
    100000000 * (∑ x ∈ S (.inl p), (S (.inr j) \ H.neighborFinset x).card) ≤
      (S (.inl p)).card * (S (.inr j)).card
  deg : ∀ p ⦃x⦄, x ∈ S (.inl p) → d ≤ H.degree x
  diam : ∀ p ⦃x y⦄, x ∈ S (.inl p) → y ∈ S (.inl p) →
    1000000 * (H.neighborFinset x \ H.neighborFinset y).card ≤ d
  big : 100 * (Fintype.card (V r) + 100 * s r) ≤ d

variable {H} {S : MV → Finset W} {r d : ℕ}

private def cover (S : MV → Finset W) := univ.biUnion S

omit [Fintype W] in
private lemma in_cover {i} {x : W} (h : x ∈ S i) : x ∈ cover S :=
  mem_biUnion.mpr ⟨i,mem_univ _,h⟩

private lemma cover_bound (M : MicroBounds H S r d) : (cover S).card ≤ 40 * s r := by
  have h := scaled_union univ S 10 (11 * s r) (fun i _ ↦ M.hi i)
  have hn : (univ : Finset MV).card = 29 := by decide
  change 10 * (cover S).card ≤ _ at h
  rw [hn] at h
  omega

private lemma cluster_pos (M : MicroBounds H S r d) (i : MV) : 0 < (S i).card := by
  have h := M.lo i
  have : 0 < s r := by unfold s; omega
  omega

/-- Select nine different centers outside *all* the macro labels. In a
representative neighborhood, the sum of the numbers of missing point vertices
is small by transposition and the within-cluster diameter estimate. -/
private lemma pick_centers (M : MicroBounds H S r d) :
    ∃ c : Bundle ↪ W, ∀ p, c p ∉ cover S ∧
      100 * (S (.inl p) \ H.neighborFinset (c p)).card ≤ (S (.inl p)).card := by
  classical
  let A (p : Bundle) := S (.inl p)
  have hA (p) : 0 < (A p).card := cluster_pos M _
  choose x hx using fun p ↦ card_pos.mp (hA p)
  let N (p : Bundle) := H.neighborFinset (x p)
  let B p := offenders H (N p) (A p) 100
  let T p := (N p \ B p) \ cover S
  have hav (p) : Fintype.card Bundle ≤ (T p).card := by
    have hm : (B p).card * (A p).card ≤ 100 * ∑ v ∈ N p, (A p \ H.neighborFinset v).card :=
      offenders_mass ..
    have hsum : 1000000 * (∑ v ∈ N p, (A p \ H.neighborFinset v).card) ≤ (A p).card * d := by
      rw [missing_comm, mul_sum]
      calc _ ≤ ∑ _ ∈ A p, d := sum_le_sum fun a ha ↦ M.diam p (hx p) ha
           _ = _ := by simp
    have hbad : 10000 * (B p).card ≤ d := by
      apply Nat.le_of_mul_le_mul_right (c := (A p).card) _ (hA p)
      rw [mul_assoc, mul_comm d]; omega
    have hn : d ≤ (N p).card := (M.deg p (hx p)).trans_eq (H.card_neighborFinset_eq_degree _).symm
    have h₁ := card_le_card_sdiff_add_card (s := N p) (t := B p)
    have h₂ := card_le_card_sdiff_add_card (s := N p \ B p) (t := cover S)
    have hbig := M.big
    have hcov := cover_bound M
    have hs : 0 < s r := by unfold s; omega
    change (N p \ B p).card ≤ (T p).card + _ at h₂
    rw [show Fintype.card Bundle = 9 by decide]
    omega
  obtain ⟨c,hc⟩ := abundant_choice T hav
  refine ⟨c,fun p ↦ ?_⟩
  obtain ⟨hgood,hout⟩ := mem_sdiff.mp (hc p)
  obtain ⟨hn,hb⟩ := mem_sdiff.mp hgood
  refine ⟨hout,le_of_not_gt fun h ↦ hb (mem_filter.mpr ⟨hn,h⟩)⟩

/-- For a point bundle, discard the center's non-neighbors and *all* the
atypical rows on incident macro lines before allocating any of its clones. -/
private lemma pick_clones (M : MicroBounds H S r d) (hr : 100 ≤ r) (c : Bundle ↪ W)
    (hc : ∀ p, 100 * (S (.inl p) \ H.neighborFinset (c p)).card ≤ (S (.inl p)).card) :
    ∃ f : Clone r ↪ W, ∀ a, f a ∈ S (.inl a.owner) ∧ H.Adj (f a) (c a.owner) ∧
      ∀ j, mrel a.owner j → 500 * (S (.inr j) \ H.neighborFinset (f a)).card ≤ (S (.inr j)).card := by
  classical
  let A (p : Bundle) := S (.inl p)
  let Y (j : MLine) := S (.inr j)
  let J (p : Bundle) := univ.filter (mrel p)
  let B p := (J p).biUnion fun j ↦ offenders H (A p) (Y j) 500
  let T p := (A p ∩ H.neighborFinset (c p)) \ B p
  have bad (p j) (hj : j ∈ J p) : 1000 * (offenders H (A p) (Y j) 500).card ≤ (A p).card := by
    have hden : 100000000 * (∑ x ∈ A p, (Y j \ H.neighborFinset x).card) ≤ (A p).card * (Y j).card :=
      M.dense p j (mem_filter.mp hj).2
    have hm := offenders_mass H (A p) (Y j) 500
    apply Nat.le_of_mul_le_mul_right (c := (Y j).card) _ (cluster_pos M _)
    rw [mul_assoc]; omega
  have size (p) : 4 * s r ≤ 5 * (T p).card := by
    have hb : 1000 * (B p).card ≤ (J p).card * (A p).card := scaled_union _ _ _ _ (bad p)
    have hj : (J p).card ≤ 20 := (card_le_univ _).trans_eq (by decide)
    have hbad := hb.trans (Nat.mul_le_mul_right _ hj)
    have h₁ := card_sdiff_add_card_inter (A p) (H.neighborFinset (c p))
    have h₂ := card_le_card_sdiff_add_card (s := A p ∩ H.neighborFinset (c p)) (t := B p)
    have h₃ : 100 * (A p \ H.neighborFinset (c p)).card ≤ (A p).card := hc p
    have h₄ : 9 * s r ≤ 10 * (A p).card := M.lo _
    change _ ≤ (T p).card + _ at h₂
    omega
  have hcapa (a : Clone r) : Fintype.card {b : Clone r // b.owner = a.owner} ≤ (T a.owner).card := by
    have := clone_owner_capacity hr a.owner
    have := size a.owner
    omega
  obtain ⟨f,hf⟩ := fiber_choice Clone.owner A (fun a ↦ T a.owner)
    (fun _ _ hij ↦ M.disj (Sum.inl_injective.ne hij))
    (fun _ _ hx ↦ (mem_inter.mp (mem_sdiff.mp hx).1).1) hcapa
  refine ⟨f,fun a ↦ ?_⟩
  obtain ⟨hi,hn⟩ := mem_sdiff.mp (hf a)
  obtain ⟨hp,hadj⟩ := mem_inter.mp hi
  refine ⟨hp,((H.mem_neighborFinset _ _).mp hadj).symm, fun j hj ↦ le_of_not_gt fun h ↦ ?_⟩
  exact hn (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩, mem_filter.mpr ⟨hp,h⟩⟩)

/-- The intersection needed by one external vertex loses at most `17/500` of
its cluster. This bound is uniform in the choices made by all the other labels. -/
private lemma pick_ext (M : MicroBounds H S r d) (hr : 100 ≤ r) (f : Clone r ↪ W)
    (hf : ∀ a j, mrel a.owner j → 500 * (S (.inr j) \ H.neighborFinset (f a)).card ≤ (S (.inr j)).card) :
    ∃ g : Ext r ↪ W, ∀ e, g e ∈ S (.inr e.line) ∧ ∀ a, rel a e.right → H.Adj (f a) (g e) := by
  classical
  let Y (j : MLine) := S (.inr j)
  let B (e : Ext r) := (endpoints e).biUnion fun a ↦ Y e.line \ H.neighborFinset (f a)
  let T (e : Ext r) := Y e.line \ B e
  have size (e : Ext r) : 4 * s r ≤ 5 * (T e).card := by
    have hb : 500 * (B e).card ≤ (endpoints e).card * (Y e.line).card :=
      scaled_union _ _ _ _ fun a ha ↦ hf _ _ (mrel_of_ext (mem_endpoints.mp ha))
    have hbad := hb.trans (Nat.mul_le_mul_right _ (card_endpoints e))
    have h₁ := card_le_card_sdiff_add_card (s := Y e.line) (t := B e)
    have h₂ : 9 * s r ≤ 10 * (Y e.line).card := M.lo _
    change _ ≤ (T e).card + _ at h₁
    omega
  have hcapa (e : Ext r) : Fintype.card {e' : Ext r // e'.line = e.line} ≤ (T e).card := by
    have := size e
    have := ext_line_capacity hr e.line
    omega
  obtain ⟨g,hg⟩ := fiber_choice Ext.line Y T (fun _ _ hij ↦ M.disj (Sum.inr_injective.ne hij))
    (fun _ ↦ sdiff_subset) hcapa
  refine ⟨g,fun e ↦ ?_⟩
  obtain ⟨hp,hn⟩ := mem_sdiff.mp (hg e)
  refine ⟨hp,fun a ha ↦ ?_⟩
  by_contra h
  exact hn (mem_biUnion.mpr ⟨a, mem_endpoints.mpr ha,
    mem_sdiff.mpr ⟨hp,fun h' ↦ h ((H.mem_neighborFinset _ _).mp h')⟩⟩)

private abbrev LocLabels (r : ℕ) := Port r × Fin (m r)

private lemma loc_card (r : ℕ) : Fintype.card (LocLabels r) ≤ Fintype.card (V r) := by
  apply Fintype.card_le_of_injective (fun l : LocLabels r ↦ (Sum.inr (.loc l.1 l.2) : V r))
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  simpa using h

private lemma port_owner {r} (p : Port r) : p.src.owner = p.dst.owner := by cases p <;> rfl

/-- The two ends of a port are in the same point cluster. Unlike external
labels, its witnesses need not come from any prescribed cluster. -/
private lemma pick_loc (M : MicroBounds H S r d) (c : Bundle ↪ W) (f : Clone r ↪ W)
    (hf : ∀ a, f a ∈ S (.inl a.owner)) :
    ∃ u : LocLabels r ↪ W, ∀ l, u l ∉ cover S ∧ (∀ p, u l ≠ c p) ∧
      H.Adj (f l.1.src) (u l) ∧ H.Adj (f l.1.dst) (u l) := by
  classical
  let Z := cover S ∪ univ.image c
  have hzc : (univ.image c).card ≤ 9 := card_image_le.trans_eq (by decide)
  have hz : Z.card ≤ 40 * s r + 9 := (card_union_le ..).trans (Nat.add_le_add (cover_bound M) hzc)
  let X (l : LocLabels r) := H.neighborFinset (f l.1.src)
  let Y (l : LocLabels r) := H.neighborFinset (f l.1.dst)
  let T l := (X l ∩ Y l) \ Z
  have hsize (l : LocLabels r) : Fintype.card (LocLabels r) ≤ (T l).card := by
    have hn : d ≤ (X l).card := (M.deg _ (hf _)).trans_eq (H.card_neighborFinset_eq_degree _).symm
    have hd : 1000000 * (X l \ Y l).card ≤ d := M.diam _ (hf _) (port_owner l.1 ▸ hf _)
    have h₁ := card_sdiff_add_card_inter (X l) (Y l)
    have h₂ := card_le_card_sdiff_add_card (s := X l ∩ Y l) (t := Z)
    change _ ≤ (T l).card + _ at h₂
    have hb := M.big
    have hs : 0 < s r := by unfold s; omega
    have hc := loc_card r
    omega
  obtain ⟨u,hu⟩ := abundant_choice T hsize
  refine ⟨u,fun l ↦ ?_⟩
  obtain ⟨hi,hn⟩ := mem_sdiff.mp (hu l)
  obtain ⟨hx,hy⟩ := mem_inter.mp hi
  refine ⟨fun h ↦ hn (mem_union_left _ h),fun p h ↦ ?_,
    (H.mem_neighborFinset _ _).mp hx,(H.mem_neighborFinset _ _).mp hy⟩
  exact hn (mem_union_right _ (mem_image.mpr ⟨p,mem_univ _,h.symm⟩))

/-- Classify labels by the four independently allocated injections. -/
private def packVertex {r} : V r → (Clone r ⊕ Ext r) ⊕ (Bundle ⊕ LocLabels r)
  | .inl a => .inl (.inl a)
  | .inr (.center p) => .inr (.inl p)
  | .inr (.line l) => .inl (.inr (.inl l))
  | .inr (.fan e i) => .inl (.inr (.inr (e,i)))
  | .inr (.loc p i) => .inr (.inr (p,i))

private lemma packVertex_inj (r : ℕ) : Function.Injective (packVertex (r := r)) := by
  rintro (a|b) (a'|b') he
  · simpa [packVertex] using he
  · cases b' <;> simp [packVertex] at he
  · cases b <;> simp [packVertex] at he
  · cases b <;> cases b' <;> simp_all [packVertex]

end Host

/-- **Micro fan lift.** A dense realization of the canonical macro diagram
lifts to a (not necessarily induced) copy of the entire fan. Density counts
ordered missing pairs on the specified incidences only. The diameter bound
is directed, with both orders of `x,y` quantified; no degree or diameter
assumption on a line cluster is required. -/
theorem micro_lift {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r d : ℕ} (hr : 100 ≤ r) (S : MV → Finset W)
    (hdis : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hlo : ∀ i, 9 * s r ≤ 10 * (S i).card) (hhi : ∀ i, 10 * (S i).card ≤ 11 * s r)
    (hdense : ∀ p j, mrel p j →
      100000000 * (∑ x ∈ S (.inl p), (S (.inr j) \ H.neighborFinset x).card) ≤
        (S (.inl p)).card * (S (.inr j)).card)
    (hdeg : ∀ p ⦃x⦄, x ∈ S (.inl p) → d ≤ H.degree x)
    (hdiam : ∀ p ⦃x y⦄, x ∈ S (.inl p) → y ∈ S (.inl p) →
      1000000 * (H.neighborFinset x \ H.neighborFinset y).card ≤ d)
    (hbig : 100 * (Fintype.card (V r) + 100 * s r) ≤ d) : (G r).IsContained H := by
  classical
  let M : MicroBounds H S r d := ⟨hdis,hlo,hhi,hdense,hdeg,hdiam,hbig⟩
  obtain ⟨c,hc⟩ := pick_centers M
  obtain ⟨f,hf⟩ := pick_clones M hr c fun p ↦ (hc p).2
  obtain ⟨g,hg⟩ := pick_ext M hr f fun a ↦ (hf a).2.2
  obtain ⟨u,hu⟩ := pick_loc M c f fun a ↦ (hf a).1
  let onCluster := Sum.elim (⇑f) (⇑g)
  let outside := Sum.elim (⇑c) (⇑u)
  let F : V r → W := Sum.elim onCluster outside ∘ packVertex
  have hin : Function.Injective onCluster := f.injective.sumElim g.injective (by
    intro a e he
    have hd : Disjoint (S (.inl a.owner)) (S (.inr e.line)) := hdis (by simp)
    exact disjoint_left.mp hd (hf a).1 (he ▸ (hg e).1))
  have hout : Function.Injective outside := c.injective.sumElim u.injective fun p l h ↦ (hu l).2.1 p h.symm
  have h₁ : ∀ z, onCluster z ∈ cover S := by
    rintro (a|e)
    · exact in_cover (hf a).1
    · exact in_cover (hg e).1
  have h₂ : ∀ z, outside z ∉ cover S := by
    rintro (p|l)
    · exact (hc p).1
    · exact (hu l).1
  have inj : Function.Injective F :=
    (hin.sumElim hout (fun z w he ↦ h₂ w (he ▸ h₁ z))).comp (packVertex_inj r)
  have edge (a : Clone r) (b : Right r) (h : rel a b) : H.Adj (F (.inl a)) (F (.inr b)) := by
    cases b with
    | center p => change a.owner = p at h; subst p; exact (hf a).2.1
    | line l => exact (hg (.inl l)).2 a h
    | fan e i => exact (hg (.inr (e,i))).2 a h
    | loc p i =>
      rcases h with rfl | rfl
      · exact (hu (p,i)).2.2.1
      · exact (hu (p,i)).2.2.2
  refine ⟨⟨⟨F, ?_⟩, inj⟩⟩
  rintro (a|b) (a'|b') h
  · simp [G, SimpleGraph.fromRel] at h
  · exact edge _ _ ((adj_lr ..).mp h)
  · exact (edge _ _ ((adj_lr ..).mp h.symm)).symm
  · simp [G, SimpleGraph.fromRel] at h

end Erdos713.Fan
