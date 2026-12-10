import FormalConjecturesUtil

/-! # Truncating high-incidence marks in the coordinate plane -/

open Finset EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos104.Trimming

abbrev Pt := ℝ × ℝ

/-- Coordinate-circle incidence (center first). -/
def Hit (q p : Pt) : Prop := (q.1-p.1)^2 + (q.2-p.2)^2 = 1

noncomputable def sites (P : Finset Pt) (q : Pt) : Finset Pt := by
  classical
  exact P.filter (Hit q)

@[simp] lemma mem_sites {P : Finset Pt} {q p : Pt} : p ∈ sites P q ↔ p ∈ P ∧ Hit q p := by
  classical
  exact mem_filter

/-- Map from coordinate pairs into the Euclidean, rather than sup-metric, plane. -/
def toEuclid (a : Pt) : ℝ² := WithLp.toLp 2 ![a.1,a.2]

lemma toEuclid_injective : Function.Injective toEuclid := by
  intro p q h
  exact Prod.ext (congrArg (fun v : ℝ² => v 0) h) (congrArg (fun v : ℝ² => v 1) h)

lemma dist_sq_toEuclid (p q : Pt) : dist (toEuclid p) (toEuclid q) ^ 2 =
    (p.1-q.1)^2 + (p.2-q.2)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [toEuclid, Real.dist_eq]

lemma hit_iff_dist {q p : Pt} : Hit q p ↔ dist (toEuclid q) (toEuclid p) = 1 := by
  rw [Hit, ← dist_sq_toEuclid]; constructor
  · intro h; nlinarith [dist_nonneg (x:=toEuclid q) (y:=toEuclid p)]
  · intro h; rw [h,one_pow]

/-- The geometric input: a fixed pair of sites determines at most two unit centers. -/
theorem pair_bound (Q : Finset Pt) {p r : Pt} (hpr : p ≠ r)
    (hQ : ∀ q ∈ Q, Hit q p ∧ Hit q r) : Q.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  have hh (q : Pt) (hq : q ∈ Q) := And.intro
    (hit_iff_dist.mp (hQ q hq).1) (hit_iff_dist.mp (hQ q hq).2)
  have he := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V:=ℝ²) finrank_euclideanSpace_fin
    (toEuclid_injective.ne hpr) (toEuclid_injective.ne hab)
    (hh a ha).1 (hh b hb).1 (hh c hc).1 (hh a ha).2 (hh b hb).2 (hh c hc).2
  exact he.elim (toEuclid_injective.ne hac).symm (toEuclid_injective.ne hbc).symm

/-- Exact tail estimate sufficient to trim bounded-degree marks. -/
theorem tail_bound {P Q : Finset Pt} {h : ℕ}
    (hrich : ∀ q ∈ Q, h < (sites P q).card) : Q.card * h^2 ≤ P.card^2 * 2 := by
  classical
  let R (q : Pt) (u : Pt × Pt) : Prop := Hit q u.1 ∧ Hit q u.2
  calc Q.card * h^2 ≤ P.offDiag.card * 2 := by
         apply card_mul_le_card_mul R
         · intro q hq
           have hle : h^2 ≤ (sites P q).offDiag.card := by
             have he (n : ℕ) : n*n - n = n*(n-1) := by simp [Nat.mul_sub_left_distrib]
             rw [offDiag_card, he, sq]
             exact Nat.mul_le_mul (Nat.le_of_lt (hrich q hq)) (by have := hrich q hq; omega)
           refine hle.trans (card_le_card ?_)
           intro u hu
           obtain ⟨hp,hr,hn⟩ := mem_offDiag.mp hu
           exact (mem_bipartiteAbove R).mpr ⟨mem_offDiag.mpr
             ⟨(mem_sites.mp hp).1,(mem_sites.mp hr).1,hn⟩,(mem_sites.mp hp).2,(mem_sites.mp hr).2⟩
         · intro u hu
           apply pair_bound _ (mem_offDiag.mp hu).2.2
           exact fun q hq => ((mem_bipartiteBelow R).mp hq).2
       _ ≤ P.card^2 * 2 := by rw [offDiag_card, sq]; omega

/-- Uniform trimming threshold at density `δ`. -/
noncomputable def cutoff (δ : ℝ) : ℕ := ⌈Real.sqrt (4/δ)⌉₊

/-- At least half the initial centers remain after deletion of those above the uniform
square-root cutoff. All prescribed lower degree bounds are preserved. -/
theorem trim {P Q : Finset Pt} {δ : ℝ} (hδ : 0 < δ) {d : ℕ}
    (hQ : δ * (P.card:ℝ)^2 ≤ Q.card) (hrich : ∀ q ∈ Q, d ≤ (sites P q).card) :
    ∃ Q' ⊆ Q, (δ/2) * (P.card:ℝ)^2 ≤ Q'.card ∧
      ∀ q ∈ Q', d ≤ (sites P q).card ∧ (sites P q).card ≤ cutoff δ := by
  classical
  let h := cutoff δ
  let good := Q.filter (fun q => (sites P q).card ≤ h)
  let bad := Q.filter (fun q => ¬ (sites P q).card ≤ h)
  have hsum : good.card + bad.card = Q.card := card_filter_add_card_filter_not _
  have hsum' : (good.card:ℝ) + bad.card = Q.card := by exact_mod_cast hsum
  have htail : (bad.card:ℝ) * (h:ℝ)^2 ≤ (P.card:ℝ)^2 * 2 := by
    exact_mod_cast tail_bound (P:=P) (Q:=bad) (h:=h)
      (fun q hq => lt_of_not_ge (mem_filter.mp hq).2)
  have hcut : 4 ≤ (h:ℝ)^2 * δ := by
    apply (div_le_iff₀ hδ).mp
    rw [← Real.sq_sqrt (show 0 ≤ 4/δ by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) _
  have hinter := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg bad.card : (0:ℝ) ≤ _)
  have hinter' := mul_le_mul_of_nonneg_right htail hδ.le
  refine ⟨good, filter_subset _ _, ?_, ?_⟩
  · nlinarith only [hinter, hinter', hsum', hQ]
  · intro q hq
    exact ⟨hrich q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩

private noncomputable def box (q : Pt) : ℤ × ℤ := (⌊q.1⌋,⌊q.2⌋)

private noncomputable def block (Q : Finset Pt) (u : ℤ × ℤ) : Finset Pt :=
  Q.filter (fun q => box q = u)

private noncomputable def nearBoxes (p : Pt) : Finset (ℤ × ℤ) :=
  Icc (⌊p.1⌋-1) (⌊p.1⌋+1) ×ˢ Icc (⌊p.2⌋-1) (⌊p.2⌋+1)

private noncomputable def expanded (P : Finset Pt) (u : ℤ × ℤ) : Finset Pt :=
  P.filter (fun p => u ∈ nearBoxes p)

private lemma nearBoxes_card (p : Pt) : (nearBoxes p).card = 9 := by
  simp [nearBoxes, Int.card_Icc]; ring_nf; rfl

private lemma near_of_hit {q p : Pt} (h : Hit q p) : box q ∈ nearBoxes p := by
  unfold Hit at h
  have aux {x y : ℝ} (hxy : (x-y)^2 ≤ 1) : ⌊y⌋-1 ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ ⌊y⌋+1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hxy)
    exact ⟨by simpa using Int.floor_le_floor (show y-1 ≤ x by linarith),
      by simpa using Int.floor_le_floor (show x ≤ y+1 by linarith)⟩
  exact mem_product.mpr ⟨mem_Icc.mpr (aux (by linarith [sq_nonneg (q.2-p.2)])),
    mem_Icc.mpr (aux (by linarith [sq_nonneg (q.1-p.1)]))⟩

private lemma sites_eq_in_box (P : Finset Pt) (q : Pt) :
    sites (expanded P (box q)) q = sites P q := by
  ext p
  simp only [mem_sites, expanded, mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,near_of_hit h.2⟩,h.2⟩⟩

/-- Some unit-box block of centers is dense relative to the whole original site set.
The expanded box contains ALL incidences of each center in the block. -/
private theorem localize_box {P Q : Finset Pt} (hQ : Q.Nonempty)
    (hrich : ∀ q ∈ Q, 3 ≤ (sites P q).card) : ∃ u : ℤ × ℤ,
    Q.card^2 ≤ 81 * P.card^2 * (block Q u).card := by
  classical
  let B := Q.image box
  obtain ⟨u, _, hm⟩ := exists_max_image B (fun u => (block Q u).card) (hQ.image box)
  let y := Real.sqrt ((block Q u).card:ℝ)
  have hy : y^2 = ((block Q u).card:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsum : ∑ v ∈ B, (expanded P v).card ≤ P.card * 9 := by
    let R (v : ℤ × ℤ) (p : Pt) := v ∈ nearBoxes p
    calc ∑ v ∈ B, (expanded P v).card = ∑ p ∈ P, (bipartiteBelow R B p).card :=
           sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
         _ ≤ _ := by
           simpa using sum_le_card_nsmul P (fun p => (bipartiteBelow R B p).card) 9 (by
             intro p hp
             rw [← nearBoxes_card p]
             exact card_le_card (fun v hv => ((mem_bipartiteBelow R).mp hv).2))
  have hsum' : (∑ v ∈ B, ((expanded P v).card:ℝ)) ≤ (P.card:ℝ) * 9 := by exact_mod_cast hsum
  have hf (v) (hv : v ∈ B) : ((block Q v).card:ℝ) ≤ y * (expanded P v).card := by
    have hrich' : ∀ q ∈ block Q v, 2 < (sites (expanded P v) q).card := by
      intro q hq
      obtain ⟨hq',hq''⟩ := mem_filter.mp hq
      rw [← hq'',sites_eq_in_box]
      exact hrich q hq'
    have hl₀ := tail_bound hrich'
    have hl : (block Q v).card ≤ (expanded P v).card^2 := by norm_num at hl₀; omega
    have hm' : Real.sqrt ((block Q v).card:ℝ) ≤ y := Real.sqrt_le_sqrt (by exact_mod_cast hm v hv)
    have hl' : Real.sqrt ((block Q v).card:ℝ) ≤ ((expanded P v).card:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hl⟩
    calc ((block Q v).card:ℝ) = Real.sqrt ((block Q v).card:ℝ) * Real.sqrt ((block Q v).card:ℝ) :=
           (Real.mul_self_sqrt (by positivity)).symm
         _ ≤ _ := mul_le_mul hm' hl' (by positivity) (Real.sqrt_nonneg _)
  have hpartition : Q.card = ∑ v ∈ B, (block Q v).card :=
    card_eq_sum_card_fiberwise (fun q hq => mem_image_of_mem box hq)
  have hpart' : (Q.card:ℝ) = ∑ v ∈ B, ((block Q v).card:ℝ) := by exact_mod_cast hpartition
  have hle : (Q.card:ℝ) ≤ y * ((P.card:ℝ)*9) := calc
     _ = _ := hpart'
     _ ≤ ∑ v ∈ B, y * ((expanded P v).card:ℝ) := sum_le_sum hf
     _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum' (Real.sqrt_nonneg _)
  have hle' := pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, hy] at hle'
  refine ⟨u, ?_⟩
  have hw : (Q.card:ℝ)^2 ≤ 81*(P.card:ℝ)^2*((block Q u).card:ℝ) := by nlinarith only [hle']
  exact_mod_cast hw

/-- Extraction of a dense bounded configuration, with an explicit bound on every
mark degree. Both families are subsets of the initial ones (no new circles are added).
The density conclusion is relative to the *original* site-count. -/
theorem trim_localize {P Q : Finset Pt} {δ : ℝ} (hδ : 0 < δ) (hP : P.Nonempty)
    (hQ : δ * (P.card:ℝ)^2 ≤ Q.card) (hrich : ∀ q ∈ Q, 3 ≤ (sites P q).card) :
    ∃ (o : Pt) (P' Q' : Finset Pt), P' ⊆ P ∧ Q' ⊆ Q ∧
      (δ^2/324) * (P.card:ℝ)^2 ≤ Q'.card ∧
      (∀ p ∈ P', |p.1-o.1| ≤ 2 ∧ |p.2-o.2| ≤ 2) ∧
      (∀ q ∈ Q', |q.1-o.1| ≤ 1 ∧ |q.2-o.2| ≤ 1) ∧
      ∀ q ∈ Q', sites P' q = sites P q ∧
        3 ≤ (sites P' q).card ∧ (sites P' q).card ≤ cutoff δ := by
  classical
  obtain ⟨Q₀, hsub, hsize, hdeg⟩ := trim hδ hQ hrich
  have hn : (0:ℝ) < P.card := Nat.cast_pos.mpr (card_pos.mpr hP)
  have hne : Q₀.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (show (0:ℝ) < δ/2 * (P.card:ℝ)^2 by positivity) hsize))
  obtain ⟨u, hu⟩ := localize_box hne (fun q hq => (hdeg q hq).1)
  refine ⟨((u.1:ℝ),(u.2:ℝ)), expanded P u, block Q₀ u, filter_subset _ _,
    (filter_subset _ _).trans hsub, ?_, ?_, ?_, ?_⟩
  · have hu' : (Q₀.card:ℝ)^2 ≤ 81*(P.card:ℝ)^2*((block Q₀ u).card:ℝ) := by exact_mod_cast hu
    have hh := pow_le_pow_left₀ (by positivity) hsize 2
    apply le_of_mul_le_mul_left (a := (P.card:ℝ)^2) _ (by positivity)
    nlinarith only [hh, hu']
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).2
    have aux {x : ℝ} {a : ℤ} (ha : a ∈ Icc (⌊x⌋-1) (⌊x⌋+1)) : |x-(a:ℝ)| ≤ 2 := by
      obtain ⟨hl,hu⟩ := mem_Icc.mp ha
      have hl' : (⌊x⌋:ℝ)-1 ≤ (a:ℝ) := by exact_mod_cast hl
      have hu' : (a:ℝ) ≤ (⌊x⌋:ℝ)+1 := by exact_mod_cast hu
      exact abs_le.mpr ⟨by linarith [Int.floor_le x],by linarith [Int.lt_floor_add_one x]⟩
    exact ⟨aux h1,aux h2⟩
  · intro q hq
    have he : box q = u := (mem_filter.mp hq).2
    rw [← he]
    have aux (x : ℝ) : |x-(⌊x⌋:ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Int.floor_le x],by linarith [Int.lt_floor_add_one x]⟩
    exact ⟨aux q.1,aux q.2⟩
  · intro q hq
    obtain ⟨hq', he⟩ := mem_filter.mp hq
    rw [← he,sites_eq_in_box]
    exact ⟨rfl, hdeg q hq'⟩

private def translate (o : Pt) : Pt ↪ Pt where
  toFun p := (p.1-o.1,p.2-o.2)
  inj' := by intro p q he; exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst he))
                                     (sub_left_inj.mp (congrArg Prod.snd he))

private lemma translate_hit {o p q : Pt} : Hit (translate o q) (translate o p) ↔ Hit q p := by
  change (q.1-o.1-(p.1-o.1))^2 + (q.2-o.2-(p.2-o.2))^2 = 1 ↔ _
  simp [Hit]

private lemma translate_sites (o : Pt) (P : Finset Pt) (q : Pt) :
    sites (P.map (translate o)) (translate o q) = (sites P q).map (translate o) := by
  ext p
  constructor
  · intro h
    obtain ⟨hp,hq⟩ := mem_sites.mp h
    obtain ⟨p',hp',rfl⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨p', mem_sites.mpr ⟨hp',translate_hit.mp hq⟩, rfl⟩
  · intro h
    obtain ⟨p',hp',rfl⟩ := mem_map.mp h
    exact mem_sites.mpr ⟨mem_map.mpr ⟨p', (mem_sites.mp hp').1, rfl⟩,
      translate_hit.mpr (mem_sites.mp hp').2⟩

/-- Translated version, with all sites in `[-2,2]²`, all marks in `[-1,1]²`, and both
size and degree controlled in terms of the original set size and density. -/
theorem bounded_configuration {P Q : Finset Pt} {δ : ℝ} (hδ : 0 < δ) (hP : P.Nonempty)
    (hQ : δ * (P.card:ℝ)^2 ≤ Q.card) (hrich : ∀ q ∈ Q, 3 ≤ (sites P q).card) :
    ∃ P' Q' : Finset Pt, (δ/18) * P.card ≤ P'.card ∧ P'.card ≤ P.card ∧
      (δ^2/324) * (P.card:ℝ)^2 ≤ Q'.card ∧
      (∀ p ∈ P', |p.1| ≤ 2 ∧ |p.2| ≤ 2) ∧ (∀ q ∈ Q', |q.1| ≤ 1 ∧ |q.2| ≤ 1) ∧
      ∀ q ∈ Q', 3 ≤ (sites P' q).card ∧ (sites P' q).card ≤ cutoff δ := by
  obtain ⟨o,S,T,hS,_,hsize,hSnear,hTnear,hdeg⟩ := trim_localize hδ hP hQ hrich
  have htail := tail_bound (h:=2) (fun q hq => (hdeg q hq).2.1)
  have hm : T.card ≤ S.card^2 := by norm_num at htail; omega
  have hm' : (T.card:ℝ) ≤ (S.card:ℝ)^2 := by exact_mod_cast hm
  refine ⟨S.map (translate o),T.map (translate o),?_⟩
  rw [card_map,card_map]
  refine ⟨?_,card_le_card hS,hsize,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hm',hsize]
  · intro p hp
    obtain ⟨p',hp',rfl⟩ := mem_map.mp hp
    exact hSnear p' hp'
  · intro q hq
    obtain ⟨q',hq',rfl⟩ := mem_map.mp hq
    exact hTnear q' hq'
  · intro q hq
    obtain ⟨q',hq',rfl⟩ := mem_map.mp hq
    rw [translate_sites, card_map]
    exact (hdeg q' hq').2

end Erdos104.Trimming
