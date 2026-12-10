import Submission.EG.Interface

/-! # Short paths through sampled levels of an expanding cluster

Both regimes of the expansion inequality bound the number of remaining vertices
by a fixed multiple of the next level increment. In a block of that many steps,
the remaining count halves. Only the first qualifying neighborhood for each
ordered pair of vertices needs to be sampled.
-/

namespace Research184
open Finset SimpleGraph Filter
open scoped Classical
universe u
variable {V : Type u}

private noncomputable def nbr (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

private noncomputable def fresh (G : SimpleGraph V) (C S : Finset V) (b : ℕ) : Finset V :=
  (C \ S).filter fun z => b ≤ (nbr G S z).card

private noncomputable def level (G : SimpleGraph V) (C : Finset V) (b : ℕ) (x : V) : ℕ → Finset V
  | 0 => insert x (nbr G C x)
  | n + 1 =>
    let S := level G C b x n
    S ∪ fresh G C S b

private theorem level_mono (G : SimpleGraph V) (C : Finset V) (b : ℕ) (x : V) :
    Monotone (level G C b x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem level_sub (G : SimpleGraph V) (C : Finset V) (b : ℕ) {x : V} (hx : x ∈ C) :
    ∀ n, level G C b x n ⊆ C
  | 0 => insert_subset hx (filter_subset ..)
  | n + 1 => union_subset (level_sub G C b hx n) ((filter_subset ..).trans sdiff_subset)

private theorem links_sum (G : SimpleGraph V) (S T : Finset V) :
    (links G S T).card = ∑ z ∈ S, (nbr G T z).card := by
  simp only [links, nbr, card_filter, sum_product]

private theorem nbr_large {G : SimpleGraph V} {C : Finset V} {σ : ℕ}
    (hE : Expands G C σ) (hC : 1 < C.card) {x : V} (hx : x ∈ C) :
    σ ≤ (nbr G C x).card := by
  have hs := singleton_subset_iff.mpr hx
  have heq := card_sdiff_add_card_eq_card hs
  rw [card_singleton] at heq
  have hr : 1 ≤ (C \ {x}).card := by omega
  calc
    σ ≤ (nbr G (C \ {x}) x).card := by
      simpa only [card_singleton, min_eq_left hr, Nat.mul_one, links_sum, sum_singleton]
        using hE {x} hs
    _ ≤ _ := card_le_card (filter_subset_filter _ sdiff_subset)

/-- Count from the outside of the cut. Each newly added vertex takes at most
`S.card` edges, and each other vertex takes at most `b`. -/
private theorem cut_upper (G : SimpleGraph V) (C S : Finset V) (b : ℕ) :
    (links G S (C \ S)).card ≤ (C \ S).card * b + (fresh G C S b).card * S.card := by
  let R := C \ S
  let D := fresh G C S b
  have hD : D ⊆ R := filter_subset ..
  have := G.symm
  calc
    _ = (links G R S).card := Rel.card_interedges_comm (r := G.Adj) S R
    _ = ∑ z ∈ R, (nbr G S z).card := links_sum ..
    _ = (∑ z ∈ R \ D, (nbr G S z).card) + ∑ z ∈ D, (nbr G S z).card := (sum_sdiff hD).symm
    _ ≤ (∑ _ ∈ R \ D, b) + ∑ _ ∈ D, S.card := by
      apply Nat.add_le_add (sum_le_sum ?_) (sum_le_sum ?_)
      · intro z hz
        obtain ⟨hzR, hzD⟩ := mem_sdiff.mp hz
        exact (lt_of_not_ge fun h => hzD (mem_filter.mpr ⟨hzR, h⟩)).le
      · intro z _
        exact card_filter_le ..
    _ = (R \ D).card * b + D.card * S.card := by simp
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right b (card_le_card sdiff_subset)) _

/-- Early levels add at least `σ / 2`; late levels add at least a
`σ / (2 * C.card)` fraction of the remaining vertices. The latter inequality
therefore holds throughout. -/
private theorem cut_progress {G : SimpleGraph V} {C S : Finset V} {σ b : ℕ}
    (hE : Expands G C σ) (hS : S ⊆ C) (hσ : 0 < σ) (ha : σ ≤ S.card)
    (hb : 2 * b ≤ σ) (hcost : 2 * b * C.card ≤ σ * σ) :
    σ * (C \ S).card ≤ 2 * C.card * (fresh G C S b).card := by
  let r := (C \ S).card
  let a := S.card
  let d := (fresh G C S b).card
  have hr : r ≤ C.card := card_le_card sdiff_subset
  have hac : a ≤ C.card := card_le_card hS
  have hcut : σ * min a r ≤ r * b + d * a := (hE S hS).trans (cut_upper G C S b)
  have hlight : 2 * (r * b) ≤ σ * min a r := by
    rw [show 2 * (r * b) = 2 * b * r by ac_rfl]
    rcases le_total a r with h | h
    · rw [min_eq_left h]
      exact ((Nat.mul_le_mul_left _ hr).trans hcost).trans (Nat.mul_le_mul_left _ ha)
    · rw [min_eq_right h]
      exact Nat.mul_le_mul_right _ hb
  have hheavy : σ * min a r ≤ 2 * (d * a) := by omega
  change σ * r ≤ 2 * C.card * d
  rcases le_total a r with h | h
  · rw [min_eq_left h, ← Nat.mul_assoc] at hheavy
    have hinc := Nat.le_of_mul_le_mul_right hheavy (hσ.trans_le ha)
    exact (Nat.mul_le_mul hinc hr).trans_eq (by ac_rfl)
  · rw [min_eq_right h] at hheavy
    exact (hheavy.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hac))).trans_eq (by ac_rfl)

/-- If the remaining count is at most `M` times its next decrement, it halves
in every block of `M` rounds. This uses no division or rounding. -/
private theorem exhaust_defect {r : ℕ → ℕ} {M : ℕ} (hM : 0 < M) (hr : Antitone r)
    (hdec : ∀ n, r n ≤ M * (r n - r (n + 1))) (k : ℕ) (hk : r 0 < 2 ^ k) :
    r (k * M) = 0 := by
  have block (i : ℕ) : 2 * r (i + M) ≤ r i := by
    have telesc (j : ℕ) (hj : j ≤ M) :
        j * r (i + M) + M * r (i + j) ≤ M * r i := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hle : r (i + M) ≤ r (i + j) := hr (by omega)
        have hstep : r (i + M) + M * r (i + j + 1) ≤ M * r (i + j) := calc
          _ ≤ M * (r (i + j) - r (i + j + 1)) + M * r (i + j + 1) :=
            Nat.add_le_add_right (hle.trans (hdec _)) _
          _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel (hr (Nat.le_succ _))]
        have hprev := ih (show j ≤ M by omega)
        rw [Nat.succ_mul, ← Nat.add_assoc i j 1]
        omega
    apply Nat.le_of_mul_le_mul_left (c := M) _ hM
    simpa only [two_mul, Nat.mul_add] using telesc M le_rfl
  have iter (j : ℕ) : 2 ^ j * r (j * M) ≤ r 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.succ_mul, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (block _)).trans ih
  by_contra! h
  exact hk.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans (iter k))

private theorem level_full {G : SimpleGraph V} {C : Finset V} {σ b M k : ℕ}
    (hE : Expands G C σ) (hC : 1 < C.card) (hσ : 0 < σ) (hb : 2 * b ≤ σ)
    (hcost : 2 * b * C.card ≤ σ * σ) (hM : 0 < M) (hscale : 2 * C.card ≤ σ * M)
    (hk : C.card < 2 ^ k) {x : V} (hx : x ∈ C) : level G C b x (k * M) = C := by
  let L := level G C b x
  let r (n : ℕ) := (C \ L n).card
  have hsub (n : ℕ) : L n ⊆ C := level_sub G C b hx n
  have hmono : Monotone L := level_mono ..
  have hr : Antitone r := by
    intro i j hij
    exact card_le_card (fun z hz => mem_sdiff.mpr
      ⟨(mem_sdiff.mp hz).1, fun hi => (mem_sdiff.mp hz).2 (hmono hij hi)⟩)
  have ha0 : σ ≤ (L 0).card := (nbr_large hE hC hx).trans (card_le_card (subset_insert ..))
  have eqn (n : ℕ) : r n + (L n).card = C.card := card_sdiff_add_card_eq_card (hsub n)
  have dec (n : ℕ) : r n ≤ M * (r n - r (n + 1)) := by
    let D := fresh G C (L n) b
    have hinc : (L (n + 1)).card = (L n).card + D.card :=
      card_union_of_disjoint (disjoint_sdiff.mono_right (filter_subset ..))
    have hdiff : r n - r (n + 1) = D.card := by
      have := eqn n
      have := eqn (n + 1)
      omega
    have ha := ha0.trans (card_le_card (hmono (Nat.zero_le n)))
    rw [hdiff]
    apply Nat.le_of_mul_le_mul_left (c := σ) _ hσ
    calc
      _ ≤ 2 * C.card * D.card := cut_progress hE (hsub n) hσ ha hb hcost
      _ ≤ σ * M * D.card := Nat.mul_le_mul_right _ hscale
      _ = _ := Nat.mul_assoc ..
  have hr0 : r 0 ≤ C.card := card_le_card sdiff_subset
  have hz := exhaust_defect hM hr dec k (hr0.trans_lt hk)
  have heq := eqn (k * M)
  rw [hz, zero_add] at heq
  exact eq_of_subset_of_card_le (hsub _) heq.ge

set_option exponentiation.threshold 2010

/-- `t^2` halving blocks of `t^52` rounds more than exhaust the cluster. -/
private theorem levels_cover {G : SimpleGraph V} {C : Finset V} {t : ℕ}
    (ht : 1002 ≤ t) (hh : C.card ≤ t ^ 1001) (hC : 1 < C.card) (hE : Expands G C (t ^ 950))
    {x : V} (hx : x ∈ C) : level G C (t ^ 890) x (t ^ 54) = C := by
  have ht0 : 0 < t := by omega
  have hb : 2 * t ^ 890 ≤ t ^ 891 := by
    rw [pow_succ' t 890]; exact Nat.mul_le_mul_right _ (show 2 ≤ t by omega)
  have hcost : 2 * t ^ 890 * C.card ≤ t ^ 950 * t ^ 950 := calc
    _ ≤ t ^ 891 * t ^ 1001 := Nat.mul_le_mul hb hh
    _ = t ^ 1892 := (Nat.pow_add t 891 1001).symm
    _ ≤ t ^ 1900 := Nat.pow_le_pow_right ht0 (by decide)
    _ = _ := Nat.pow_add t 950 950
  have hscale : 2 * C.card ≤ t ^ 950 * t ^ 52 := calc
    _ ≤ t * t ^ 1001 := Nat.mul_le_mul (by omega) hh
    _ = t ^ 1002 := (pow_succ' t 1001).symm
    _ = _ := Nat.pow_add t 950 52
  have hblocks : C.card < 2 ^ (t ^ 2) := calc
    _ ≤ t ^ 1001 := hh
    _ < (2 ^ t) ^ 1001 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    _ = 2 ^ (t * 1001) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega))
  rw [show t ^ 54 = t ^ 2 * t ^ 52 from Nat.pow_add t 2 52]
  exact level_full hE hC (Nat.pow_pos ht0) (hb.trans (Nat.pow_le_pow_right ht0 (by decide)))
    hcost (Nat.pow_pos ht0) hscale hblocks hx

/-- The predecessor neighborhood of `z` when it is first added from start `x`.
For vertices which never enter as fresh, reuse the ordinary neighborhood. -/
private noncomputable def preTest (G : SimpleGraph V) (C : Finset V) (b : ℕ) (x z : V) : Finset V :=
  if h : ∃ n, z ∈ fresh G C (level G C b x n) b then
    nbr G (level G C b x (Nat.find h)) z
  else nbr G C z

private theorem preTest_good {G : SimpleGraph V} {C : Finset V} {b : ℕ} {x z : V}
    (hx : x ∈ C) (hz : b ≤ (nbr G C z).card) :
    preTest G C b x z ⊆ C ∧ b ≤ (preTest G C b x z).card := by
  unfold preTest
  split
  next h =>
    exact ⟨(filter_subset ..).trans (level_sub G C b hx _), (mem_filter.mp (Nat.find_spec h)).2⟩
  next => exact ⟨filter_subset .., hz⟩

private theorem preTest_sub {G : SimpleGraph V} {C : Finset V} {b n : ℕ} {x z : V}
    (hz : z ∈ fresh G C (level G C b x n) b) :
    preTest G C b x z ⊆ nbr G (level G C b x n) z := by
  have h : ∃ i, z ∈ fresh G C (level G C b x i) b := ⟨n, hz⟩
  rw [preTest, dif_pos h]
  exact filter_subset_filter _ (level_mono G C b x (Nat.find_min' h hz))

private noncomputable def tests (G : SimpleGraph V) (C : Finset V) (b : ℕ) : Finset (Finset V) :=
  C.image (nbr G C) ∪ (C ×ˢ C).image (fun p => preTest G C b p.1 p.2)

private theorem tests_count (G : SimpleGraph V) (C : Finset V) (b : ℕ) :
    (tests G C b).card ≤ C.card + C.card * C.card :=
  (card_union_le ..).trans (Nat.add_le_add card_image_le (card_image_le.trans_eq (card_product ..)))

private theorem tests_good {G : SimpleGraph V} {C : Finset V} {σ b : ℕ}
    (hE : Expands G C σ) (hC : 1 < C.card) (hb : b ≤ σ) :
    ∀ X ∈ tests G C b, X ⊆ C ∧ b ≤ X.card := by
  intro X hX
  rcases mem_union.mp hX with h | h
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    exact ⟨filter_subset .., hb.trans (nbr_large hE hC hz)⟩
  · obtain ⟨⟨x, z⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨hx, hz⟩ := mem_product.mp hp
    exact preTest_good hx (hb.trans (nbr_large hE hC hz))

private theorem nbr_mem_tests (G : SimpleGraph V) (C : Finset V) (b : ℕ) {z : V} (hz : z ∈ C) :
    nbr G C z ∈ tests G C b := mem_union_left _ (mem_image_of_mem _ hz)

private theorem preTest_mem_tests (G : SimpleGraph V) (C : Finset V) (b : ℕ)
    {x z : V} (hx : x ∈ C) (hz : z ∈ C) : preTest G C b x z ∈ tests G C b := by
  unfold tests
  exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(x, z), mem_product.mpr ⟨hx, hz⟩, rfl⟩))

/-- Descend from an allowed hub in level `n`. Recording the level of the whole
support shows that adding a fresh hub cannot repeat a vertex of the path. -/
private theorem descend [Fintype V] {G used : SimpleGraph V} {C U bad : Finset V} {b k : ℕ}
    {x : V} (hxC : x ∈ C) (hxU : x ∉ U)
    (hsamp : ∀ X ∈ tests G C b, k ≤ (X ∩ U).card)
    (hload : ∀ z ∈ U \ bad, bad.card + used.degree z < k)
    (hport : ∀ z ∈ U \ bad, ¬ used.Adj x z) (n : ℕ) :
    ∀ z ∈ level G C b x n, z ∈ U \ bad →
      ∃ p : (G \ used).Walk x z, p.IsPath ∧ p.length ≤ n + 1 ∧
        ∀ v ∈ p.support, v = x ∨ v ∈ U ∧ v ∈ level G C b x n := by
  induction n with
  | zero =>
    intro z hz hzok
    have hzU := (mem_sdiff.mp hzok).1
    have hne : z ≠ x := fun h => hxU (h ▸ hzU)
    have hG := (mem_filter.mp ((mem_insert.mp hz).resolve_left hne)).2
    have hadj : (G \ used).Adj x z := ⟨hG, hport z hzok⟩
    refine ⟨hadj.toWalk, hadj.isPath_toWalk, by simp, ?_⟩
    intro v hv
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hv
    exact hv.elim Or.inl (fun h => Or.inr (h ▸ And.intro hzU hz))
  | succ n ih =>
    intro z hz hzok
    let L := level G C b x
    have hincl : L n ⊆ L (n + 1) := level_mono G C b x (Nat.le_succ n)
    have lift {v : V} : (v = x ∨ v ∈ U ∧ v ∈ L n) → (v = x ∨ v ∈ U ∧ v ∈ L (n + 1)) :=
      Or.imp_right fun h => ⟨h.1, hincl h.2⟩
    by_cases hold : z ∈ L n
    · obtain ⟨p, hp, hlen, hs⟩ := ih z hold hzok
      exact ⟨p, hp, hlen.trans (Nat.le_succ _), fun v hv => lift (hs v hv)⟩
    have hfresh : z ∈ fresh G C (L n) b := (mem_union.mp hz).resolve_left hold
    have hzC := level_sub G C b hxC _ hz
    have hit := hsamp _ (preTest_mem_tests G C b hxC hzC)
    have hforbid : (bad ∪ used.neighborFinset z).card < k :=
      (card_union_le ..).trans_lt (hload z hzok)
    obtain ⟨w, hw, hout⟩ := exists_mem_notMem_of_card_lt_card (hforbid.trans_le hit)
    obtain ⟨hwT, hwU⟩ := mem_inter.mp hw
    obtain ⟨hwL, hzw⟩ := mem_filter.mp (preTest_sub hfresh hwT)
    have hwok : w ∈ U \ bad := mem_sdiff.mpr ⟨hwU, fun h => hout (mem_union_left _ h)⟩
    have hadj : (G \ used).Adj z w :=
      ⟨hzw, fun h => hout (mem_union_right _ ((used.mem_neighborFinset z w).mpr h))⟩
    obtain ⟨p, hp, hlen, hs⟩ := ih w hwL hwok
    have hzU := (mem_sdiff.mp hzok).1
    have hnot : z ∉ p.support := fun h =>
      (hs z h).elim (fun e => hxU (e ▸ hzU)) (fun h' => hold h'.2)
    refine ⟨p.concat hadj.symm, hp.concat hnot _, ?_, ?_⟩
    · rw [Walk.length_concat]; omega
    · intro v hv
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      exact hv.elim (fun h => lift (hs v h)) (fun h => Or.inr (h ▸ And.intro hzU hz))

/-- Use a sampled neighbor of the other port to finish the path. It has a
nonempty interior because that neighbor is a hub and neither port is. -/
private theorem path_of_tests [Fintype V] {G used : SimpleGraph V} {C U bad : Finset V} {b k n : ℕ}
    {x y : V} (hx : x ∈ C \ U) (hy : y ∈ C \ U) (hxy : x ≠ y)
    (hfull : level G C b x n = C) (hsamp : ∀ X ∈ tests G C b, k ≤ (X ∩ U).card)
    (hbad : bad.card < k) (hload : ∀ z ∈ U \ bad, bad.card + used.degree z < k)
    (hport : ∀ z ∈ U \ bad, ¬ used.Adj x z ∧ ¬ used.Adj y z) :
    ∃ p : (G \ used).Walk x y, p.IsPath ∧ p.length ≤ n + 2 ∧
      (∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ U) ∧ 2 ≤ p.length := by
  obtain ⟨hxC, hxU⟩ := mem_sdiff.mp hx
  obtain ⟨hyC, hyU⟩ := mem_sdiff.mp hy
  have hit := hsamp _ (nbr_mem_tests G C b hyC)
  obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_le hit)
  obtain ⟨hzN, hzU⟩ := mem_inter.mp hz
  obtain ⟨hzC, hyz⟩ := mem_filter.mp hzN
  have hzok := mem_sdiff.mpr ⟨hzU, hn⟩
  have hadj : (G \ used).Adj y z := ⟨hyz, (hport z hzok).2⟩
  obtain ⟨p, hp, hlen, hs⟩ := descend hxC hxU hsamp hload (fun v hv => (hport v hv).1)
    n z (by rw [hfull]; exact hzC) hzok
  have hnot : y ∉ p.support := fun h => (hs y h).elim hxy.symm (fun h' => hyU h'.1)
  have hxz : x ≠ z := fun e => hxU (e.symm ▸ hzU)
  have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hxz)
  refine ⟨p.concat hadj.symm, hp.concat hnot _, ?_, ?_, ?_⟩
  · rw [Walk.length_concat]; omega
  · intro v hv
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    exact hv.elim (fun h => (hs v h).imp_right (fun h' => Or.inr h'.1)) (fun e => Or.inr (Or.inl e))
  · rw [Walk.length_concat]; omega

/-- Sample all level tests once. For any subsequent choice of ports, forbidden
vertices and used edges satisfying the load conditions, there is a short simple
path with a nonempty interior entirely in the sample. -/
theorem hub_levels : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (C : Finset V),
    C.card ≤ t^1001 → t^950 ≤ C.card → Expands G C (t^950) →
    ∃ A : Finset (Finset V), A.card ≤ t^2010 ∧ (∀ X ∈ A, X ⊆ C ∧ t^890 ≤ X.card) ∧
      ∀ U ⊆ C, (∀ X ∈ A, t^800 ≤ (X ∩ U).card) → ∀ (x y : V),
      x ∈ C \ U → y ∈ C \ U → x ≠ y → ∀ (bad : Finset V) (used : SimpleGraph V),
      bad.card ≤ t^600 → (∀ z ∈ U \ bad, used.degree z ≤ t^700) →
      (∀ z ∈ U \ bad, ¬ used.Adj x z ∧ ¬ used.Adj y z) →
      ∃ p : (G \ used).Walk x y, p.IsPath ∧ p.length ≤ t^100 ∧
        (∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ U) ∧ 2 ≤ p.length := by
  refine Filter.eventually_atTop.mpr ⟨1002, ?_⟩
  intro t ht V _ G C hmax hmin hE
  have ht0 : 0 < t := by omega
  have hC : 1 < C.card := calc
    1 < t := by omega
    _ ≤ t ^ 950 := Nat.le_self_pow (by decide) _
    _ ≤ _ := hmin
  have mono {i j : ℕ} (h : i ≤ j) : t ^ i ≤ t ^ j := Nat.pow_le_pow_right ht0 h
  have twice (i : ℕ) : 2 * t ^ i ≤ t ^ (i + 1) := by
    rw [pow_succ' t i]; exact Nat.mul_le_mul_right _ (show 2 ≤ t by omega)
  refine ⟨tests G C (t ^ 890), ?_, tests_good hE hC (mono (by decide)), ?_⟩
  · calc
      _ ≤ C.card + C.card * C.card := tests_count ..
      _ ≤ t ^ 2002 + t ^ 2002 := Nat.add_le_add (hmax.trans (mono (by decide)))
        ((Nat.mul_le_mul hmax hmax).trans_eq (Nat.pow_add t 1001 1001).symm)
      _ = 2 * t ^ 2002 := (two_mul _).symm
      _ ≤ t ^ 2003 := twice 2002
      _ ≤ _ := mono (by decide)
  · intro U _ hsamp x y hx hy hxy bad used hbad hdeg hport
    have hbudget : t ^ 600 + t ^ 700 < t ^ 800 := calc
      _ ≤ t ^ 700 + t ^ 700 := Nat.add_le_add_right (mono (by decide)) _
      _ = 2 * t ^ 700 := (two_mul _).symm
      _ < t ^ 701 := by
        rw [pow_succ' t 700]
        exact Nat.mul_lt_mul_of_pos_right (show 2 < t by omega) (Nat.pow_pos ht0)
      _ ≤ _ := mono (by decide)
    have hload (z : V) (hz : z ∈ U \ bad) : bad.card + used.degree z < t ^ 800 :=
      (Nat.add_le_add hbad (hdeg z hz)).trans_lt hbudget
    obtain ⟨p, hp, hlen, hs, hn⟩ := path_of_tests hx hy hxy
      (levels_cover ht hmax hC hE (mem_sdiff.mp hx).1) hsamp (by omega) hload hport
    refine ⟨p, hp, hlen.trans ?_, hs, hn⟩
    calc
      _ ≤ t ^ 54 + t ^ 54 := Nat.add_le_add_left
        ((show 2 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)) _
      _ = 2 * t ^ 54 := (two_mul _).symm
      _ ≤ t ^ 55 := twice 54
      _ ≤ _ := mono (by decide)

end Research184
