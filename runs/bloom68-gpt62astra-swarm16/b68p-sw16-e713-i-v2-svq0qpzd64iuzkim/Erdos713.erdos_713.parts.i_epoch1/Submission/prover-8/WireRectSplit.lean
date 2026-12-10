import Submission.WireRectArmBound

/-! # A high-rank split for rectangular three-edge arms

A bad arm can be charged at either end of the rectangle. On one shore, after
fixing the root, its high partner, and their common neighbor, only the last flag
remains to be chosen. The geometric bands below start at the *first integer
strictly above the cap*, so even their lower endpoints clear the cap.
-/

namespace Erdos713.WireRect

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Partners distinct from the root with strictly over-cap rank in this rectangle. -/
noncomputable def highPartners (P Q : Finset V) (c : ℝ) (u : V) : Finset V :=
  (P.erase u).filter fun x ↦ c < (rank G Q u x : ℝ)

/-- Number of wedges from this root to all of its high partners. -/
noncomputable def wedgeMass (P Q : Finset V) (c : ℝ) (u : V) : ℕ :=
  ∑ x ∈ highPartners G P Q c u, rank G Q u x

/-- Arms bad on the first shore only (no condition on the other rank). -/
noncomputable def overArms (P Q : Finset V) (c : ℝ) :=
  (arms G P Q).filter fun a ↦ c < (rank G Q a.1.1 a.2.1 : ℝ)

/-- One-sided counting before any degree or averaging inequality. -/
theorem card_overArms_le (P Q : Finset V) (c : ℝ) :
    (overArms G P Q c).card ≤ ∑ u ∈ P, ∑ x ∈ highPartners G P Q c u,
      (nb G Q x).card * rank G Q u x := by
  classical
  let H := overArms G P Q c
  have hroot : Set.MapsTo (fun a : (V × V) × (V × V) ↦ a.1.1) H P := by
    rintro ⟨⟨u,v⟩,x,y⟩ ha
    exact ((mem_arms G).mp (mem_filter.mp ha).1).1
  change H.card ≤ _
  rw [card_eq_sum_card_fiberwise hroot]
  refine sum_le_sum fun u _ ↦ ?_
  let F := H.filter fun a ↦ a.1.1 = u
  have hpart : Set.MapsTo (fun a : (V × V) × (V × V) ↦ a.2.1) F
      (highPartners G P Q c u) := by
    rintro ⟨⟨o,v⟩,x,y⟩ ha
    obtain ⟨hH, rfl : o = u⟩ := mem_filter.mp ha
    obtain ⟨h,hr⟩ := mem_filter.mp hH
    obtain ⟨_,_,hx,_,_,hox,_⟩ := (mem_arms G).mp h
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hox.symm,hx⟩,hr⟩
  change F.card ≤ _
  rw [card_eq_sum_card_fiberwise hpart]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← card_product]
  apply card_le_card_of_injOn (fun a : (V × V) × (V × V) ↦ (a.1.2, a.2.2))
  · rintro ⟨⟨o,v⟩,z,y⟩ ha
    obtain ⟨hF, rfl : z = x⟩ := mem_filter.mp ha
    obtain ⟨hH, rfl : o = u⟩ := mem_filter.mp hF
    obtain ⟨_,hv,_,hy,hzy,_,_,hoy,hzv⟩ := (mem_arms G).mp (mem_filter.mp hH).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hv,hzv⟩,
      mem_inter.mpr ⟨mem_filter.mpr ⟨hy,hoy⟩,mem_filter.mpr ⟨hy,hzy⟩⟩⟩
  · rintro ⟨⟨o,v⟩,z,y⟩ ha ⟨⟨o',v'⟩,z',y'⟩ hb heq
    obtain ⟨hF, rfl : z = x⟩ := mem_filter.mp ha
    obtain ⟨_, rfl : o = u⟩ := mem_filter.mp hF
    obtain ⟨hFb, rfl : z' = z⟩ := mem_filter.mp hb
    obtain ⟨_, rfl : o' = o⟩ := mem_filter.mp hFb
    simpa using heq

/-- Charge all arms bad on this shore to the total high wedge mass. -/
theorem overArms_charge {P Q : Finset V} (c : ℝ) {dp : ℝ}
    (hdeg : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) :
    ((overArms G P Q c).card : ℝ) ≤ dp * ∑ u ∈ P, (wedgeMass G P Q c u : ℝ) := by
  calc
    _ ≤ ∑ u ∈ P, ∑ x ∈ highPartners G P Q c u,
        ((nb G Q x).card : ℝ) * (rank G Q u x : ℝ) := by
      exact_mod_cast card_overArms_le G P Q c
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun u _ ↦ ?_
      rw [wedgeMass, Nat.cast_sum, mul_sum]
      exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right
        (hdeg x (mem_erase.mp (mem_filter.mp hx).1).2) (Nat.cast_nonneg _)

/-- Average over *this* shore, not the ambient vertex type. -/
theorem exists_root_of_overArms {P Q : Finset V} (c : ℝ) {dp : ℝ} (hdp : 0 ≤ dp)
    (hdeg : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) (h : (overArms G P Q c).Nonempty) :
    ∃ u ∈ P, ((overArms G P Q c).card : ℝ) ≤ P.card * dp * (wedgeMass G P Q c u : ℝ) := by
  obtain ⟨⟨⟨o,v⟩,x,y⟩,ha⟩ := h
  obtain ⟨u,hu,hmax⟩ := P.exists_max_image (wedgeMass G P Q c)
    ⟨o, ((mem_arms G).mp (mem_filter.mp ha).1).1⟩
  refine ⟨u,hu,(overArms_charge G c hdeg).trans ?_⟩
  calc
    _ ≤ dp * ∑ _ ∈ P, (wedgeMass G P Q c u : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hdp
      exact sum_le_sum fun z hz ↦ by exact_mod_cast hmax z hz
    _ = _ := by simp; ring

/-- Cover the bad arms by the two oriented one-sided exceptions. An arm above
both caps need not be assigned to a preferred shore. -/
theorem bad_arms_le_sides (P Q : Finset V) (cP cQ : ℝ) :
    (arms G P Q \ loArms G P Q cP cQ).card ≤
      (overArms G P Q cP).card + (overArms G Q P cQ).card := by
  classical
  let R := (arms G P Q).filter fun a ↦ cQ < (rank G P a.1.2 a.2.2 : ℝ)
  have hcov : arms G P Q \ loArms G P Q cP cQ ⊆ overArms G P Q cP ∪ R := by
    intro a ha
    obtain ⟨ha,hlo⟩ := mem_sdiff.mp ha
    by_cases hp : cP < (rank G Q a.1.1 a.2.1 : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,lt_of_not_ge fun hq ↦
        hlo (mem_filter.mpr ⟨ha,le_of_not_gt hp,hq⟩)⟩)
  have hswap : R.card ≤ (overArms G Q P cQ).card := by
    apply card_le_card_of_injOn (fun a : (V × V) × (V × V) ↦ (a.1.swap,a.2.swap))
    · rintro ⟨⟨u,v⟩,x,y⟩ ha
      obtain ⟨ha,hr⟩ := mem_filter.mp ha
      obtain ⟨hu,hv,hx,hy,hxy,hux,hvy,huy,hxv⟩ := (mem_arms G).mp ha
      exact mem_filter.mpr ⟨(mem_arms G).mpr ⟨hv,hu,hy,hx,hxy.symm,hvy,hux,hxv.symm,huy.symm⟩,hr⟩
    · rintro ⟨⟨u,v⟩,x,y⟩ _ ⟨⟨u',v'⟩,x',y'⟩ _ heq
      simpa [and_comm, and_left_comm, and_assoc] using heq
  exact (card_le_card hcov).trans ((card_union_le ..).trans (Nat.add_le_add_left hswap _))

/-- A real budget `S>0` of discarded arms gives a rooted high wedge mass,
with only the factor two for choosing a shore. -/
theorem bad_arms_split {P Q : Finset V} {cP cQ dp dq S : ℝ} (hS : 0 < S)
    (hbad : S ≤ ((arms G P Q \ loArms G P Q cP cQ).card : ℝ))
    (hdp : 0 ≤ dp) (hdq : 0 ≤ dq)
    (hP : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp)
    (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq) :
    (∃ u ∈ P, S ≤ 2 * (P.card : ℝ) * dp * (wedgeMass G P Q cP u : ℝ)) ∨
    (∃ v ∈ Q, S ≤ 2 * (Q.card : ℝ) * dq * (wedgeMass G Q P cQ v : ℝ)) := by
  have hcov : S ≤ (overArms G P Q cP).card + ((overArms G Q P cQ).card : ℝ) :=
    hbad.trans (by exact_mod_cast bad_arms_le_sides G P Q cP cQ)
  have side (A B : Finset V) (c d : ℝ) (hd : 0 ≤ d)
      (hdeg : ∀ x ∈ A, ((nb G B x).card : ℝ) ≤ d)
      (h : S ≤ 2 * ((overArms G A B c).card : ℝ)) :
      ∃ u ∈ A, S ≤ 2 * (A.card : ℝ) * d * (wedgeMass G A B c u : ℝ) := by
    have hp : 0 < ((overArms G A B c).card : ℝ) := by linarith
    obtain ⟨u,hu,hlarge⟩ := exists_root_of_overArms G c hd hdeg (card_pos.mp (by exact_mod_cast hp))
    exact ⟨u,hu,by linarith only [h, hlarge]⟩
  by_cases hp : S ≤ 2 * ((overArms G P Q cP).card : ℝ)
  · exact Or.inl (side P Q cP dp hdp hP hp)
  · exact Or.inr (side Q P cQ dq hdq hQ (by linarith))

/-- Left endpoint of the `i`-th geometric band. -/
noncomputable def bandStart (c r : ℝ) (i : ℕ) : ℝ := (⌊c⌋₊.succ : ℝ) * r^i

/-- All (not just some) distinct partners with rank in the half-open interval. -/
noncomputable def bandPartners (P Q : Finset V) (u : V) (t r : ℝ) : Finset V :=
  (P.erase u).filter fun x ↦ t ≤ (rank G Q u x : ℝ) ∧ (rank G Q u x : ℝ) < t*r

noncomputable def bandMass (P Q : Finset V) (u : V) (t r : ℝ) : ℕ :=
  ∑ x ∈ bandPartners G P Q u t r, rank G Q u x

private theorem start_mono (c : ℝ) {r : ℝ} (hr : 1 < r) : StrictMono (bandStart c r) :=
  (pow_right_strictMono₀ hr).const_mul (Nat.cast_pos.mpr (Nat.succ_pos _))

private theorem cap_lt_start (c : ℝ) {r : ℝ} (hr : 1 < r) (i : ℕ) : c < bandStart c r i := by
  have h : c < bandStart c r 0 := by simpa [bandStart] using Nat.lt_succ_floor c
  exact h.trans_le ((start_mono c hr).monotone (Nat.zero_le i))

/-- The bands exactly partition the high wedge mass. The caller can pick any
real ratio `r>1` and last index `k` whose upper edge clears the root degree. -/
theorem wedgeMass_eq_sum_bands (P Q : Finset V) (u : V) {c r : ℝ} (hc : 0 ≤ c)
    (hr : 1 < r) (k : ℕ) (htop : ((nb G Q u).card : ℝ) < bandStart c r (k+1)) :
    wedgeMass G P Q c u = ∑ i ∈ range (k+1), bandMass G P Q u (bandStart c r i) r := by
  classical
  let t := bandStart c r
  let B := fun i : ℕ ↦ bandPartners G P Q u (t i) r
  let a : ℝ := (⌊c⌋₊.succ : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos _)
  have step (i : ℕ) : t i * r = t (i+1) := by simp [t, bandStart, pow_succ, mul_assoc]
  have mono : StrictMono t := start_mono c hr
  have cover : highPartners G P Q c u = (range (k+1)).biUnion B := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hxhi⟩ := mem_filter.mp hx
      have hax : a ≤ (rank G Q u x : ℝ) := by
        dsimp only [a]
        exact_mod_cast (show ⌊c⌋₊.succ ≤ rank G Q u x from (Nat.floor_lt hc).mpr hxhi)
      obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div ha).mpr hax) hr
      have hl : t i ≤ (rank G Q u x : ℝ) := by
        simpa only [t, bandStart, a, mul_comm] using (le_div_iff₀ ha).mp hi
      have hh : (rank G Q u x : ℝ) < t (i+1) := by
        simpa only [t, bandStart, a, mul_comm] using (div_lt_iff₀ ha).mp hi'
      have hdeg : (rank G Q u x : ℝ) ≤ (nb G Q u).card := by
        exact_mod_cast (card_le_card (inter_subset_left : nb G Q u ∩ nb G Q x ⊆ nb G Q u))
      exact mem_biUnion.mpr ⟨i,mem_range.mpr (mono.lt_iff_lt.mp (hl.trans_lt (hdeg.trans_lt htop))),
        mem_filter.mpr ⟨hxP,hl,step i ▸ hh⟩⟩
    · intro hx
      obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hxP,hl,_⟩ := mem_filter.mp hxi
      exact mem_filter.mpr ⟨hxP,(cap_lt_start c hr i).trans_le hl⟩
  have dis : (↑(range (k+1)) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun _ hxi hxj ↦ ?_
    obtain ⟨_,hli,hhi⟩ := mem_filter.mp hxi
    obtain ⟨_,hlj,hhj⟩ := mem_filter.mp hxj
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hhi.not_ge ((step i).le.trans ((mono.monotone hij).trans hlj))
    · exact hhj.not_ge ((step j).le.trans ((mono.monotone hji).trans hli))
  rw [wedgeMass, cover, sum_biUnion dis]
  rfl

/-- Pigeonhole only *after weighting by rank*. -/
theorem exists_rank_band (P Q : Finset V) (u : V) {c r : ℝ} (hc : 0 ≤ c) (hr : 1 < r)
    (k : ℕ) (htop : ((nb G Q u).card : ℝ) < bandStart c r (k+1)) :
    ∃ i ≤ k, wedgeMass G P Q c u ≤ (k+1) * bandMass G P Q u (bandStart c r i) r := by
  let f := fun i : ℕ ↦ bandMass G P Q u (bandStart c r i) r
  obtain ⟨i,hi,hmax⟩ := (range (k+1)).exists_max_image f (by simp)
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),?_⟩
  rw [wedgeMass_eq_sum_bands G P Q u hc hr k htop]
  simpa [f] using (range (k+1)).sum_le_card_nsmul f (f i) hmax

/-- `log₂ n + 1` bands suffice, even without using the saving from starting above the cap. -/
theorem dyadic_band_top (c : ℝ) (n : ℕ) : (n : ℝ) < bandStart c 2 (n.log2+1) := by
  have h : (n : ℝ) < (2 : ℝ) ^ (n.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hone : (1 : ℝ) ≤ (⌊c⌋₊.succ : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  exact h.trans_le (le_mul_of_one_le_left (by positivity) hone)

/-- Specialization using the *actual* root degree, which is at most the opposite shore size. -/
theorem exists_dyadic_rank_band (P Q : Finset V) (u : V) {c : ℝ} (hc : 0 ≤ c) :
    ∃ i ≤ (nb G Q u).card.log2, wedgeMass G P Q c u ≤
      ((nb G Q u).card.log2 + 1) * bandMass G P Q u (bandStart c 2 i) 2 :=
  exists_rank_band G P Q u hc (by norm_num) _ (dyadic_band_top c _)

/-- Data certified about the selected subrectangle. The new first shore is on
the OLD SECOND shore. The weight `W` is that of the band, not of all high ranks. -/
structure IsBandRectangle (P Q : Finset V) (c d r : ℝ) (u : V) (t : ℝ)
    (A B : Finset V) (W : ℕ) : Prop where
  root_mem : u ∈ P
  cap_lt : c < t
  threshold_pos : 0 < t
  left_eq : A = nb G Q u
  right_eq : B = bandPartners G P Q u t r
  left_sub : A ⊆ Q
  right_sub : B ⊆ P.erase u
  disjoint : Disjoint A B
  oriented : e G A B ⊆ e G Q P
  left_size : (A.card : ℝ) ≤ d
  right_degree_eq : ∀ x ∈ B, (nb G A x).card = rank G Q u x
  right_degrees : ∀ x ∈ B, t ≤ ((nb G A x).card : ℝ) ∧ ((nb G A x).card : ℝ) < t*r
  weight_eq : W = ∑ x ∈ B, rank G Q u x
  edges_eq : (e G A B).card = W
  right_size : (W : ℝ) / (t*r) ≤ B.card ∧ (B.card : ℝ) ≤ W/t

/-- All first-shore degrees in the new rectangle also inherit their old upper bound. -/
theorem IsBandRectangle.left_degrees {P Q A B : Finset V} {u : V} {c d r t dq : ℝ} {W : ℕ}
    (H : IsBandRectangle G P Q c d r u t A B W)
    (hq : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq) :
    ∀ y ∈ A, ((nb G B y).card : ℝ) ≤ dq := by
  intro y hy
  refine le_trans ?_ (hq y (H.left_sub hy))
  exact_mod_cast card_le_card (filter_subset_filter (G.Adj y) (H.right_sub.trans (erase_subset ..)))

/-- A positive selected band starts no higher than the actual maximum possible
rank for this root. (The final interval may extend past that maximum.) -/
theorem IsBandRectangle.threshold_le_root_degree {P Q A B : Finset V} {u : V} {c d r t : ℝ} {W : ℕ}
    (H : IsBandRectangle G P Q c d r u t A B W) (hw : 0 < W) : t ≤ ((nb G Q u).card : ℝ) := by
  obtain ⟨b,hb⟩ := card_pos.mp (H.edges_eq ▸ hw)
  refine (H.right_degrees b.2 (G.mem_interedges_iff.mp hb).2.1).1.trans ?_
  rw [← H.left_eq]
  exact_mod_cast card_filter_le ..

/-- The band also has the useful upper budget `W ≤ dp*dq`. -/
theorem IsBandRectangle.weight_le {P Q A B : Finset V} {u : V} {c d r t dq : ℝ} {W : ℕ}
    (H : IsBandRectangle G P Q c d r u t A B W) (hdq : 0 ≤ dq)
    (hq : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq) : (W : ℝ) ≤ d*dq := by
  calc
    (W : ℝ) = (e G A B).card := by rw [H.edges_eq]
    _ = ∑ y ∈ A, ((nb G B y).card : ℝ) := by simpa using sum_flags_left G A B (fun _ ↦ 1)
    _ ≤ ∑ _ ∈ A, dq := sum_le_sum (H.left_degrees G hq)
    _ = A.card * dq := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right H.left_size hdq

/-- In the original orientation the local flags are literally a subset; no auxiliary
host graph or newly introduced edges are involved. -/
theorem IsBandRectangle.original_edges {P Q A B : Finset V} {u : V} {c d r t : ℝ} {W : ℕ}
    (H : IsBandRectangle G P Q c d r u t A B W) : e G B A ⊆ e G P Q :=
  G.interedges_mono (H.right_sub.trans (erase_subset ..)) H.left_sub

/-- Every hereditary rectangle cap survives the restriction and transposition. -/
theorem IsBandRectangle.capped {P Q A B : Finset V} {u : V} {c d r t C : ℝ} {W : ℕ}
    (H : IsBandRectangle G P Q c d r u t A B W) (hcap : IsCapped G C P Q) : IsCapped G C A B := by
  intro X hX Y hY
  have hh := hcap Y (hY.trans (H.right_sub.trans (erase_subset ..))) X (hX.trans H.left_sub)
  have := G.symm
  rw [show (e G X Y).card = (e G Y X).card from Rel.card_interedges_comm (r := G.Adj) X Y,
    max_comm (X.card : ℝ), min_comm (X.card : ℝ)]
  exact hh

/-- The rank of a partner is precisely its degree into the rooted neighborhood. -/
theorem card_nb_root_nb (Q : Finset V) (u x : V) : (nb G (nb G Q u) x).card = rank G Q u x := by
  apply congrArg Finset.card
  ext y
  simp [nb, and_assoc, and_left_comm]

/-- Geometry and sizes for any single geometric band, without a mass hypothesis. -/
theorem isBandRectangle_of_band {P Q : Finset V} (hdis : Disjoint P Q) {u : V} (hu : u ∈ P)
    {d c r : ℝ} (hd : ((nb G Q u).card : ℝ) ≤ d) (hc : 0 ≤ c) (hr : 1 < r) (i : ℕ) :
    IsBandRectangle G P Q c d r u (bandStart c r i) (nb G Q u)
      (bandPartners G P Q u (bandStart c r i) r) (bandMass G P Q u (bandStart c r i) r) := by
  let t := bandStart c r i
  let A := nb G Q u
  let B := bandPartners G P Q u t r
  let W := bandMass G P Q u t r
  have ha : A ⊆ Q := filter_subset ..
  have hb : B ⊆ P.erase u := filter_subset ..
  have hbP := hb.trans (erase_subset ..)
  have he : (e G A B).card = W := by
    have := G.symm
    calc
      _ = (e G B A).card := Rel.card_interedges_comm (r := G.Adj) A B
      _ = ∑ x ∈ B, (nb G A x).card := by
        simp only [e, SimpleGraph.interedges_def, card_filter, sum_product, nb]
      _ = W := sum_congr rfl fun x _ ↦ card_nb_root_nb G Q u x
  have ht := cap_lt_start c hr i
  have ht0 : 0 < t := hc.trans_lt ht
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hW : (W : ℝ) = ∑ x ∈ B, (rank G Q u x : ℝ) := Nat.cast_sum ..
  refine ⟨hu,ht,ht0,rfl,rfl,ha,hb,hdis.symm.mono ha hbP,G.interedges_mono ha hbP,hd,
    fun x _ ↦ card_nb_root_nb G Q u x,fun x hx ↦ ?_,rfl,he,?_⟩
  · rw [card_nb_root_nb]
    exact (mem_filter.mp hx).2
  · change (W : ℝ) / (t*r) ≤ B.card ∧ (B.card : ℝ) ≤ W/t
    rw [div_le_iff₀ (mul_pos ht0 hr0), le_div_iff₀ ht0, hW]
    constructor
    · calc
        _ ≤ ∑ _ ∈ B, t*r := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.2.le
        _ = _ := by simp
    · calc
        _ = ∑ _ ∈ B, t := by simp
        _ ≤ _ := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.1

/-- The heavy outcome on a specified shore, with an interval certificate and BOTH
mass inequalities exposed. There are `k+1` available bands. -/
def HeavyBand (P Q : Finset V) (c d r S : ℝ) (k : ℕ) : Prop :=
  ∃ (u : V) (i : ℕ) (A B : Finset V) (W : ℕ), i ≤ k ∧
    IsBandRectangle G P Q c d r u (bandStart c r i) A B W ∧ 0 < W ∧
    S ≤ 2 * (P.card : ℝ) * d * (wedgeMass G P Q c u : ℝ) ∧
    wedgeMass G P Q c u ≤ (k+1)*W ∧ S ≤ 2 * (P.card : ℝ) * d * (k+1 : ℕ) * W

/-- Configurable deterministic split. The cover tests are only against actual root
degrees (one may instead check the uniform bounds `dp,dq`). -/
theorem rank_band_split {P Q : Finset V} (hdis : Disjoint P Q) {cP cQ dp dq S r : ℝ}
    (hcP : 0 ≤ cP) (hcQ : 0 ≤ cQ) (hdp : 0 ≤ dp) (hdq : 0 ≤ dq) (hr : 1 < r)
    (hP : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq)
    (hS : 0 < S) (hbad : S ≤ ((arms G P Q \ loArms G P Q cP cQ).card : ℝ))
    (kP kQ : ℕ) (htP : ∀ u ∈ P, ((nb G Q u).card : ℝ) < bandStart cP r (kP+1))
    (htQ : ∀ v ∈ Q, ((nb G P v).card : ℝ) < bandStart cQ r (kQ+1)) :
    HeavyBand G P Q cP dp r S kP ∨ HeavyBand G Q P cQ dq r S kQ := by
  have extract (A B : Finset V) (hAB : Disjoint A B) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (k : ℕ) (hdeg : ∀ x ∈ A, ((nb G B x).card : ℝ) ≤ d)
      (ht : ∀ x ∈ A, ((nb G B x).card : ℝ) < bandStart c r (k+1))
      (h : ∃ u ∈ A, S ≤ 2 * (A.card : ℝ) * d * (wedgeMass G A B c u : ℝ)) :
      HeavyBand G A B c d r S k := by
    obtain ⟨u,hu,hlarge⟩ := h
    obtain ⟨i,hi,hm⟩ := exists_rank_band G A B u hc hr k (ht u hu)
    let W := bandMass G A B u (bandStart c r i) r
    have hreal : (wedgeMass G A B c u : ℝ) ≤ (k+1 : ℕ) * (W : ℝ) := by exact_mod_cast hm
    have hn := hlarge.trans (mul_le_mul_of_nonneg_left hreal (by positivity))
    rw [← mul_assoc] at hn
    have hw : 0 < W := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, hS.not_ge] at hn
    exact ⟨u,i,_,_,W,hi,isBandRectangle_of_band G hAB hu (hdeg u hu) hc hr i,hw,hlarge,hm,hn⟩
  exact (bad_arms_split G hS hbad hdp hdq hP hQ).imp
    (extract P Q hdis cP dp hcP hdp kP hP htP) (extract Q P hdis.symm cQ dq hcQ hdq kQ hQ htQ)

/-- No covering calculation needed in the dyadic case. Each possible orientation
uses at most `n.log2 + 1` bands, with degrees in `[t,2t)` on the partner shore. -/
theorem dyadic_split {P Q : Finset V} (hdis : Disjoint P Q) {n : ℕ}
    (hp : P.card ≤ n) (hq : Q.card ≤ n) {cP cQ dp dq S : ℝ}
    (hcP : 0 ≤ cP) (hcQ : 0 ≤ cQ) (hdp : 0 ≤ dp) (hdq : 0 ≤ dq)
    (hP : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq)
    (hS : 0 < S) (hbad : S ≤ ((arms G P Q \ loArms G P Q cP cQ).card : ℝ)) :
    HeavyBand G P Q cP dp 2 S n.log2 ∨ HeavyBand G Q P cQ dq 2 S n.log2 := by
  apply rank_band_split G hdis hcP hcQ hdp hdq (by norm_num) hP hQ hS hbad
  · exact fun _ _ ↦ (show (_ : ℝ) ≤ n by exact_mod_cast card_filter_le .. |>.trans hq).trans_lt
      (dyadic_band_top cP n)
  · exact fun _ _ ↦ (show (_ : ℝ) ≤ n by exact_mod_cast card_filter_le .. |>.trans hp).trans_lt
      (dyadic_band_top cQ n)

/-- Given a total arm budget of `2*S`, either keep `S` low arms, or return a
band paid for by a budget of `S` bad arms. -/
theorem low_or_dyadic_split {P Q : Finset V} (hdis : Disjoint P Q) {n : ℕ}
    (hp : P.card ≤ n) (hq : Q.card ≤ n) {cP cQ dp dq S : ℝ}
    (hcP : 0 ≤ cP) (hcQ : 0 ≤ cQ) (hdp : 0 ≤ dp) (hdq : 0 ≤ dq)
    (hP : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq)
    (hS : 0 < S) (hmass : 2*S ≤ ((arms G P Q).card : ℝ)) :
    S ≤ (loArms G P Q cP cQ).card ∨
      HeavyBand G P Q cP dp 2 S n.log2 ∨ HeavyBand G Q P cQ dq 2 S n.log2 := by
  by_cases hlo : S ≤ (loArms G P Q cP cQ).card
  · exact Or.inl hlo
  right
  apply dyadic_split G hdis hp hq hcP hcQ hdp hdq hP hQ hS
  have hcount : ((arms G P Q \ loArms G P Q cP cQ).card : ℝ) + (loArms G P Q cP cQ).card =
      (arms G P Q).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset .. : loArms G P Q cP cQ ⊆ arms G P Q)
  linarith only [hmass,hcount,hlo]

/-- End-to-end dense case, with a numerical budget rather than a premise about
arms. With `m` flags, either at least `m³/(4|P||Q|)` low arms remain, or this
same mass pays for a dyadic rectangle on one of the two shores. -/
theorem dense_low_or_dyadic_split {P Q : Finset V} (hdis : Disjoint P Q) {n : ℕ}
    (hp : P.card ≤ n) (hq : Q.card ≤ n) {cP cQ dp dq : ℝ}
    (hcP : 0 ≤ cP) (hcQ : 0 ≤ cQ) (hdp : 0 ≤ dp) (hdq : 0 ≤ dq)
    (hP : ∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ dp) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ dq)
    (hdense : 2*(P.card : ℝ)*Q.card*(dp+dq-1) ≤ ((e G P Q).card : ℝ)^2) :
    let S : ℝ := ((e G P Q).card : ℝ)^3 / (4*(P.card : ℝ)*Q.card)
    S ≤ (loArms G P Q cP cQ).card ∨
      HeavyBand G P Q cP dp 2 S n.log2 ∨ HeavyBand G Q P cQ dq 2 S n.log2 := by
  dsimp only
  rcases (e G P Q).eq_empty_or_nonempty with he | he
  · left; simp [he]
  have hm : 0 < ((e G P Q).card : ℝ) := Nat.cast_pos.mpr he.card_pos
  obtain ⟨b,hb⟩ := he
  obtain ⟨hx,hy,_⟩ := G.mem_interedges_iff.mp hb
  have hp0 : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hx⟩)
  have hq0 : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hy⟩)
  apply low_or_dyadic_split G hdis hp hq hcP hcQ hdp hdq hP hQ (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [arms_cubic_of_dense G hP hQ hdense]

end Erdos713.WireRect
