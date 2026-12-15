import Submission.Trace
import Submission.Cyc

/-! A cycle of pure interfaces at `x` forces either a binary labeling of
regular palettes around `x`, or two diameters witnessing a clash. -/

open Set Filter Topology
noncomputable section
namespace HN
namespace Dichotomy

variable {S : Cover} {x : ℂ}

private lemma five (f : Equiv.Perm C) (i : C) :
    i = f 0 ∨ i = f 1 ∨ i = f 2 ∨ i = f 3 ∨ i = f 4 := by
  obtain ⟨k, rfl⟩ := f.surjective i
  fin_cases k <;> simp

private lemma cardC : Nat.card C = 5 := by simp [C]

private lemma pair_of_mem {A : Set C} {i j : C} (ha : A.ncard ≤ 2)
    (hi : i ∈ A) (hj : j ∈ A) (h : i ≠ j) : A = {i, j} :=
  (eq_of_subset_of_ncard_le (pair_subset hi hj) (ha.trans (ncard_pair h).ge)).symm

private lemma four_colors {A B : Set C} {e : C} (ha : A.ncard = 2) (hb : B.ncard = 2)
    (hd : Disjoint A B) (he : e ∉ A ∪ B) : A ∪ B = {e}ᶜ := by
  apply eq_of_subset_of_ncard_le (subset_compl_singleton_iff.mpr he)
  rw [ncard_compl, cardC, ncard_singleton, ncard_union_eq hd, ha, hb]

/-- Membership of `d` labels disjoint palettes differently if at least one
of any two such palettes contains `d`. -/
private lemma binary_of_color (d : C) (h : ∀ s t, Patch S x s → Patch S x t →
    Disjoint (pal S (rim x s)) (pal S (rim x t)) →
    d ∈ pal S (rim x s) ∪ pal S (rim x t)) : Binary S x := by
  classical
  refine ⟨fun A => decide (d ∈ A), fun s t hs ht hd => ?_⟩
  rcases h s t hs ht hd with ha | hb
  · simp [ha, disjoint_left.mp hd ha]
  · simp [hb, disjoint_left.mp hd.symm hb]

private lemma binary_of_two (d e : C) (h : ∀ t, Patch S x t →
    d ∈ pal S (rim x t) ∨ e ∈ pal S (rim x t)) : Binary S x := by
  apply binary_of_color d
  intro s t hs ht hd
  rcases h s hs with hds | hes
  · exact Or.inl hds
  · exact Or.inr ((h t ht).resolve_right (disjoint_left.mp hd hes))

/-- Four consecutive regular directions, from one end of a diameter to the other. -/
private structure Quartet (S : Cover) (x : ℂ) where
  t : ℝ
  p₀ : Patch S x t
  p₁ : Patch S x (t+1)
  p₂ : Patch S x (t+2)
  p₃ : Patch S x (t+3)

variable (P : Paint S) (small : ∀ t, Patch S x t → (pal S (rim x t)).ncard ≤ 2)

include P in
private lemma realize {s : ℝ} (hs : Patch S x s) :
    ∃ q : Quartet S x, pal S (rim x q.t) = pal S (rim x s) := by
  let U (n : ℕ) := (fun t : ℝ => t + n) ⁻¹' {u | Patch S x u}
  have ho (n) : IsOpen (U n) := (patch_open S x).preimage (by fun_prop)
  have hd (n) : Dense (U n) := (P.patch_dense x).preimage (isOpenMap_add_right (n : ℝ))
  obtain ⟨t, ht, he⟩ := (dense_iInter_of_isOpen ho hd).inter_nhds_nonempty hs
  have h (n : ℕ) : Patch S x (t+n) := mem_iInter.mp ht n
  exact ⟨⟨t, by simpa using h 0, by simpa using h 1, by simpa using h 2,
    by simpa using h 3⟩, he⟩

section
include P small

private lemma central_pair {t : ℝ} (ht : Patch S x t) (sub : pal S (rim x t) ⊆ pal S x) :
    (pal S (rim x t)).ncard = 2 := by
  obtain ⟨i, hi⟩ := P.covers (rim x t)
  obtain ⟨j, hj, hji⟩ := not_subset.mp (P.adj (sub hi) (dist_rim' x t))
  exact ncard_eq_two.mpr ⟨j, i, hji, pair_of_mem (small t ht) hj hi hji⟩

private lemma make_clash (q r : Quartet S x)
    (hit : ∀ i ∈ pal S x, ∃ u ∈ ({q.t,q.t+3,r.t,r.t+3} : Set ℝ),
      pal S (rim x u) ⊆ pal S x ∧ i ∈ pal S (rim x u)) : Clash S x := by
  refine ⟨q.t, r.t, q.p₀, q.p₃, r.p₀, r.p₃, ?_, hit⟩
  intro u hu
  by_cases sub : pal S (rim x u) ⊆ pal S x
  · refine .inl (central_pair P small ?_ sub)
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact q.p₀
    · exact q.p₃
    · exact r.p₀
    · exact r.p₃
  · exact .inr sub

/-- No regular palette can use only the three colors of a triangle. -/
private lemma triangle (f : Equiv.Perm C) (h01 : germ S x (f 0) (f 1))
    (h12 : germ S x (f 1) (f 2)) (h20 : germ S x (f 2) (f 0)) : Binary S x := by
  apply binary_of_two (f 3) (f 4)
  intro t ht
  by_contra! bad
  have mem (i : C) (hi : i ∈ pal S (rim x t)) : i = f 0 ∨ i = f 1 ∨ i = f 2 := by
    have := five f i
    grind
  have n01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have n12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  have n20 : f 2 ≠ f 0 := f.injective.ne (by decide)
  obtain ⟨i, hi, hi'⟩ := not_subset.mp (P.germ_excl h12 n12 (dist_rim x t))
  obtain ⟨j, hj, hj'⟩ := not_subset.mp (P.germ_excl h20 n20 (dist_rim x t))
  have h0 : i = f 0 := (mem i hi).resolve_right hi'
  have h1 : j = f 1 := by
    have := mem j hj
    grind
  apply P.germ_excl h01 n01 (dist_rim x t)
  exact (pair_of_mem (small t ht) (h0 ▸ hi) (h1 ▸ hj) n01).subset

/-- If a single color is missing at the center, either it gives the binary
label or two disjoint palettes avoiding it already cover the center. -/
private lemma four_at_center (e : C) (center : pal S x = {e}ᶜ) :
    Binary S x ∨ Clash S x := by
  by_cases hc : Clash S x
  · exact .inr hc
  left
  apply binary_of_color e
  intro s t hs ht hd
  by_contra he
  have sub : pal S (rim x s) ∪ pal S (rim x t) ⊆ pal S x := by
    rw [center]
    exact subset_compl_singleton_iff.mpr he
  have ss := subset_union_left.trans sub
  have st := subset_union_right.trans sub
  have eq := four_colors (central_pair P small hs ss) (central_pair P small ht st) hd he
  obtain ⟨q, hq⟩ := realize P hs
  obtain ⟨r, hr⟩ := realize P ht
  apply hc
  refine make_clash P small q r ?_
  intro i hi
  rw [center, ← eq] at hi
  rcases hi with hi | hi
  · exact ⟨q.t, by simp, by rw [hq]; exact ⟨ss, hi⟩⟩
  · exact ⟨r.t, by simp, by rw [hr]; exact ⟨st, hi⟩⟩

end

/-! When every color is central, consider the colors missed by both ends of
an arbitrary regular diameter. -/

private def missing (q : Quartet S x) : Set C :=
  (pal S (rim x q.t) ∪ pal S (rim x (q.t+3)))ᶜ

include P in
/-- A color shared by both ends is absent from *both* intermediate pairs,
which together use four colors. Thus the ends share at most one color. -/
private lemma missing_small (pairs : ∀ t, Patch S x t → (pal S (rim x t)).ncard = 2)
    (q : Quartet S x) : (missing q).ncard ≤ 2 := by
  have d01 := P.patch_next q.p₀
  have d12 := P.patch_next q.p₁
  have d23 := P.patch_next q.p₂
  rw [show q.t+1+1 = q.t+2 by ring] at d12
  rw [show q.t+2+1 = q.t+3 by ring] at d23
  have sub : pal S (rim x q.t) ∩ pal S (rim x (q.t+3)) ⊆
      (pal S (rim x (q.t+1)) ∪ pal S (rim x (q.t+2)))ᶜ := by
    intro i hi
    rintro (h | h)
    · exact disjoint_left.mp d01 hi.1 h
    · exact disjoint_left.mp d23 h hi.2
  have h := ncard_le_ncard sub
  rw [ncard_compl, cardC, ncard_union_eq d12, pairs _ q.p₁, pairs _ q.p₂] at h
  have sum := ncard_union_add_ncard_inter (pal S (rim x q.t)) (pal S (rim x (q.t+3)))
  rw [pairs _ q.p₀, pairs _ q.p₃] at sum
  rw [missing, ncard_compl, cardC]
  omega

include P small in
private lemma missing_meet (center : pal S x = univ) (hc : ¬ Clash S x) (q r : Quartet S x) :
    (missing q ∩ missing r).Nonempty := by
  by_contra he
  apply hc
  refine make_clash P small q r ?_
  intro i _
  have hit : i ∈ (pal S (rim x q.t) ∪ pal S (rim x (q.t+3))) ∪
      (pal S (rim x r.t) ∪ pal S (rim x (r.t+3))) := by
    by_contra hm
    exact he ⟨i, fun h => hm (Or.inl h), fun h => hm (Or.inr h)⟩
  rcases hit with (h | h) | (h | h)
  · exact ⟨q.t, by simp, by simp [center], h⟩
  · exact ⟨q.t+3, by simp, by simp [center], h⟩
  · exact ⟨r.t, by simp, by simp [center], h⟩
  · exact ⟨r.t+3, by simp, by simp [center], h⟩

/-- Pairwise intersecting sets of size at most two either have a common
point or are edges of a triangle, leaving two colors unused. -/
private lemma intersecting_pairs {ι : Type} (M : ι → Set C)
    (sm : ∀ i, (M i).ncard ≤ 2) (meet : ∀ i j, (M i ∩ M j).Nonempty) :
    (∃ a, ∀ i, a ∈ M i) ∨
    ∃ d e : C, d ≠ e ∧ ∀ i, (M i).ncard = 2 ∧ d ∉ M i ∧ e ∉ M i := by
  by_cases star : ∃ a, ∀ i, a ∈ M i
  · exact .inl star
  right
  push Not at star
  have pair (i : ι) : (M i).ncard = 2 := by
    obtain ⟨a, ha, _⟩ := meet i i
    obtain ⟨j, hj⟩ := star a
    obtain ⟨b, hb, hb'⟩ := meet i j
    have hba := ne_of_mem_of_not_mem hb' hj
    exact ncard_eq_two.mpr ⟨b, a, hba, pair_of_mem (sm i) hb ha hba⟩
  -- Choose one edge and two others missing its respective endpoints.
  obtain ⟨i, _⟩ := star 0
  obtain ⟨a, b, hab, hi⟩ := ncard_eq_two.mp (pair i)
  obtain ⟨j, ja⟩ := star a
  obtain ⟨k, kb⟩ := star b
  obtain ⟨u, hu, hu'⟩ := meet i j
  obtain ⟨v, hv, hv'⟩ := meet i k
  obtain ⟨c, cj, ck⟩ := meet j k
  have ca := ne_of_mem_of_not_mem cj ja
  have cb := ne_of_mem_of_not_mem ck kb
  have hj : M j = {c,b} := pair_of_mem (sm j) cj (by grind) cb
  have hk : M k = {c,a} := pair_of_mem (sm k) ck (by grind) ca
  have sub (l : ι) : M l ⊆ {c,a,b} := by
    obtain ⟨p, q, _, hl⟩ := ncard_eq_two.mp (pair l)
    obtain ⟨s, hs, hs'⟩ := meet l i
    obtain ⟨t, ht, ht'⟩ := meet l j
    obtain ⟨w, hw, hw'⟩ := meet l k
    intro z hz
    grind
  have outside : 1 < ({c,a,b} : Set C)ᶜ.ncard := by
    rw [ncard_compl, cardC, ncard_eq_three.mpr ⟨c,a,b,ca,cb,hab,rfl⟩]
    decide
  obtain ⟨d, hd, e, he, hde⟩ := one_lt_ncard_iff_nontrivial.mp outside
  exact ⟨d, e, hde, fun l => ⟨pair l, fun h => hd (sub l h), fun h => he (sub l h)⟩⟩

/-- If two pairs together use three colors including `d` and `e`, neither
pair can miss both `d` and `e`: that would make the pairs disjoint. -/
private lemma sees_one {A B : Set C} {d e : C} (ha : A.ncard = 2) (hb : B.ncard = 2)
    (hde : d ≠ e) (hm : (A ∪ B)ᶜ.ncard = 2) (hd : d ∉ (A ∪ B)ᶜ) (he : e ∉ (A ∪ B)ᶜ) :
    d ∈ A ∨ e ∈ A := by
  by_contra! h
  have db : d ∈ B := by simpa [h.1] using hd
  have eb : e ∈ B := by simpa [h.2] using he
  have dis : Disjoint A B := by
    rw [pair_of_mem hb.le db eb hde, disjoint_insert_right, disjoint_singleton_right]
    exact h
  rw [ncard_compl, cardC, ncard_union_eq dis, ha, hb] at hm
  norm_num at hm

include P small in
private lemma five_at_center (center : pal S x = univ) : Binary S x ∨ Clash S x := by
  by_cases hc : Clash S x
  · exact .inr hc
  left
  have pairs (t) (ht : Patch S x t) : (pal S (rim x t)).ncard = 2 :=
    central_pair P small ht (by simp [center])
  rcases intersecting_pairs missing (missing_small P pairs) (missing_meet P small center hc)
      with ⟨c, common⟩ | ⟨d, e, hde, outside⟩
  · -- All palettes avoid `c`, so disjoint pairs are complementary in four colors.
    have miss (t) (ht : Patch S x t) : c ∉ pal S (rim x t) := by
      obtain ⟨q, hq⟩ := realize P ht
      rw [← hq]
      exact fun h => common q (Or.inl h)
    obtain ⟨d, hd⟩ := exists_ne c
    apply binary_of_color d
    intro s t hs ht hst
    have h : c ∉ pal S (rim x s) ∪ pal S (rim x t) := fun h => h.elim (miss s hs) (miss t ht)
    rw [four_colors (pairs s hs) (pairs t ht) hst h]
    exact hd
  · apply binary_of_two d e
    intro t ht
    obtain ⟨q, hq⟩ := realize P ht
    rw [← hq]
    obtain ⟨hm, hd, he⟩ := outside q
    exact sees_one (pairs _ q.p₀) (pairs _ q.p₃) hde hm hd he

end Dichotomy

open Dichotomy in
/-- With at most two colors on each regular arc, a cycle in the germ either
allows a binary labeling of the regular palettes or gives a clash. -/
theorem dichotomy {S : Cover} (P : Paint S)
    (patchSize : ∀ x t, Patch S x t → (pal S (rim x t)).ncard ≤ 2)
    (x : ℂ) (h : ¬ Exact (germ S x)) : Binary S x ∨ Clash S x := by
  have hs (i j : C) : germ S x i j → germ S x j i := by
    rw [germ, germ, inter_comm (S i)]
    exact id
  obtain ⟨f, h01, h12, cyc⟩ := cycle_of_not_exact (germ S x) hs h
  rcases cyc with h20 | ⟨h23, _⟩
  · exact .inl (triangle P (patchSize x) f h01 h12 h20)
  -- A longer cycle already gives four distinct central colors.
  have rest (i : C) : i ∈ pal S x ∨ i = f 4 := by
    rcases five f i with rfl | rfl | rfl | rfl | he
    · exact .inl (P.germ_mem_left h01)
    · exact .inl (P.germ_mem_right h01)
    · exact .inl (P.germ_mem_right h12)
    · exact .inl (P.germ_mem_right h23)
    · exact .inr he
  by_cases h4 : f 4 ∈ pal S x
  · apply five_at_center P (patchSize x)
    exact eq_univ_of_forall fun i => (rest i).elim id fun he => he ▸ h4
  · apply four_at_center P (patchSize x) (f 4)
    exact (subset_compl_singleton_iff.mpr h4).antisymm fun i hi => (rest i).resolve_right hi

end HN
