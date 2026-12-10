import Submission.ClusterPacking
import Submission.ClusterMoments

/-!
# Clean candidates from exact codeighborhoods

The family `cleanCandidates J t rel Z` consists of all `t`-vertex `J`-cliques
outside `Z` which are pairwise `rel`.  The graph `J` controls their local
multiplicity; the common neighborhoods and wedge masses are measured in `G`.
`cleanCandidates_spec` packages the finite estimates. `pack_cleanCandidates`
passes them to packing once the caller has proved the numerical budgets.
-/

open Finset SimpleGraph

namespace E713.Cluster

variable {V : Type*} [Fintype V]

open Classical in
/-- The whole candidate family after excluding the vertices in `Z`. -/
noncomputable def cleanCandidates (J : SimpleGraph V) (t : ℕ) (rel : V → V → Prop)
    (Z : Finset V) : Finset (Finset V) :=
  (powersetCard t Zᶜ).filter fun F => (F : Set V).Pairwise J.Adj ∧ (F : Set V).Pairwise rel

@[simp] theorem mem_cleanCandidates {J : SimpleGraph V} {t : ℕ} {rel : V → V → Prop}
    {Z F : Finset V} : F ∈ cleanCandidates J t rel Z ↔
    F.card = t ∧ (F : Set V).Pairwise J.Adj ∧ (F : Set V).Pairwise rel ∧ ∀ u ∈ F, u ∉ Z := by
  classical
  simp only [cleanCandidates, mem_filter, mem_powersetCard, subset_iff, mem_compl]
  tauto

theorem cleanCandidates_subset_compl [DecidableEq V] {J : SimpleGraph V} {t : ℕ}
    {rel : V → V → Prop} {Z F : Finset V} (hF : F ∈ cleanCandidates J t rel Z) : F ⊆ Zᶜ :=
  fun u hu => mem_compl.mpr ((mem_cleanCandidates.mp hF).2.2.2 u hu)

/-- Enlarging the excluded finset is exactly filtering the old family to avoid
the additional vertices. -/
theorem cleanCandidates_union [DecidableEq V] (J : SimpleGraph V) (t : ℕ) (rel : V → V → Prop)
    (Z W : Finset V) : cleanCandidates J t rel (Z ∪ W) =
      (cleanCandidates J t rel Z).filter (fun F => ∀ u ∈ F, u ∉ W) := by
  ext F
  simp only [mem_filter, mem_cleanCandidates, mem_union]
  constructor
  · rintro ⟨he, hc, hs, hout⟩
    exact ⟨⟨he, hc, hs, fun u hu hz => hout u hu (.inl hz)⟩, fun u hu hw => hout u hu (.inr hw)⟩
  · rintro ⟨⟨he, hc, hs, hZ⟩, hW⟩
    exact ⟨he, hc, hs, fun u hu h => h.elim (hZ u hu) (hW u hu)⟩

omit [Fintype V] in
/-- Express `candidatesAt` using the caller's membership test. -/
theorem candidatesAt_eq_filter [DecidableEq V] (ℱ : Finset (Finset V)) (u : V) :
    candidatesAt ℱ u = ℱ.filter (fun F => u ∈ F) := by ext F; simp

/-- A candidate containing `u` is contained in the closed `J`-neighborhood of `u`.
Thus there is no dependence on `|V|` in the local multiplicity bound. -/
theorem cleanCandidates_count (J : SimpleGraph V) [∀ u, Fintype (J.neighborSet u)]
    (t : ℕ) (rel : V → V → Prop) (Z : Finset V) {L : ℕ} (hL : ∀ u, J.degree u ≤ L) (u : V) :
    (candidatesAt (cleanCandidates J t rel Z) u).card ≤ 2^(L + 1) := by
  classical
  have hsub : candidatesAt (cleanCandidates J t rel Z) u ⊆ (insert u (J.neighborFinset u)).powerset := by
    intro F hF
    obtain ⟨hF, hu⟩ := mem_candidatesAt.mp hF
    apply mem_powerset.mpr
    intro v hv
    by_cases he : u = v
    · exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert_of_mem ((J.mem_neighborFinset _ _).mpr ((mem_cleanCandidates.mp hF).2.1 hu hv he))
  calc
    _ ≤ ((insert u (J.neighborFinset u)).powerset).card := card_le_card hsub
    _ = 2^(insert u (J.neighborFinset u)).card := card_powerset _
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) ((card_insert_le ..).trans (Nat.add_le_add_right (hL u) 1))

section Mass

variable (G : SimpleGraph V)

/-- Mass indexed by a single finset of ordered endpoint pairs. -/
theorem failMass_eq_sum_pairs (bad : Finset V → Prop) [DecidablePred bad] :
    failMass G bad = ∑ p : V × V, if bad (pair G p.1 p.2) then ((pair G p.1 p.2).card : ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  unfold failMass
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : bad (pair G x y) <;> simp [h]

open Classical in
/-- The exact fiber of `pair`: these are ordered pairs, including the diagonal
only in the fiber of the empty finset. -/
noncomputable def pairFiber (F : Finset V) : Finset (V × V) :=
  univ.filter fun p => pair G p.1 p.2 = F

@[simp] theorem mem_pairFiber {F : Finset V} {p : V × V} :
    p ∈ pairFiber G F ↔ pair G p.1 p.2 = F := by simp [pairFiber]

/-- Both endpoints of a pair with codeighborhood `F` belong to `common G F`. -/
theorem pairFiber_subset (F : Finset V) : pairFiber G F ⊆ common G F ×ˢ common G F := by
  intro p hp
  rw [← (mem_pairFiber G).mp hp]
  exact mem_product.mpr ⟨(mem_common ..).mpr (fun _ hu => ((mem_pair_iff G).mp hu).2.1.symm),
    (mem_common ..).mpr (fun _ hu => ((mem_pair_iff G).mp hu).2.2.symm)⟩

theorem card_pairFiber_le (F : Finset V) : (pairFiber G F).card ≤ (common G F).card^2 := by
  simpa only [card_product, pow_two] using card_le_card (pairFiber_subset G F)

/-- Re-index the mass of the captured pairs by their exact codeighborhood. -/
theorem failMass_mem_eq_sum_pairFiber (ℱ : Finset (Finset V)) :
    failMass G (· ∈ ℱ) = ∑ F ∈ ℱ, (F.card : ℝ) * (pairFiber G F).card := by
  classical
  let f := fun p : V × V => pair G p.1 p.2
  calc
    _ = ∑ p : V × V with f p ∈ ℱ, ((f p).card : ℝ) := by
      rw [sum_filter]; exact failMass_eq_sum_pairs G (· ∈ ℱ)
    _ = ∑ F ∈ ℱ, ∑ _p : V × V with f _p = F, (F.card : ℝ) :=
      (sum_fiberwise_eq_sum_filter' univ ℱ f (fun F => (F.card : ℝ))).symm
    _ = _ := by simp [pairFiber, f, mul_comm]

theorem failMass_mem_le_common_mass (ℱ : Finset (Finset V)) :
    failMass G (· ∈ ℱ) ≤ ∑ F ∈ ℱ, (F.card : ℝ) * ((common G F).card : ℝ)^2 := by
  rw [failMass_mem_eq_sum_pairFiber]
  refine sum_le_sum fun F _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_pairFiber_le G F

/-- For a fixed vertex `u`, each ordered pair containing `u` in its
codeighborhood lies in `N(u) × N(u)`. -/
private theorem sum_pairs_through_le [DecidableEq V] [∀ u, Fintype (G.neighborSet u)] (u : V) :
    (∑ p : V × V, if u ∈ pair G p.1 p.2 then (1 : ℝ) else 0) ≤ (G.degree u : ℝ)^2 := by
  have hsub : (univ.filter fun p : V × V => u ∈ pair G p.1 p.2) ⊆
      G.neighborFinset u ×ˢ G.neighborFinset u := by
    intro p hp
    obtain ⟨_, h₁, h₂⟩ := (mem_pair_iff G).mp (mem_filter.mp hp).2
    exact mem_product.mpr ⟨(G.mem_neighborFinset ..).mpr h₁.symm, (G.mem_neighborFinset ..).mpr h₂.symm⟩
  rw [sum_boole]
  exact_mod_cast (card_le_card hsub).trans_eq (by simp [pow_two])

/-- An exact `t`-set lost to `Z` costs `t` units; charge it to its vertices in
`Z`, counting a pair more than once if necessary. -/
theorem failMass_exact_meets_le [∀ u, Fintype (G.neighborSet u)] (t : ℕ) (Z : Finset V) :
    failMass G (fun F => F.card = t ∧ ∃ u ∈ Z, u ∈ F) ≤
      (t : ℝ) * ∑ u ∈ Z, (G.degree u : ℝ)^2 := by
  classical
  let f := fun p : V × V => pair G p.1 p.2
  let bad := fun F : Finset V => F.card = t ∧ ∃ u ∈ Z, u ∈ F
  have hpt (p : V × V) : (if bad (f p) then ((f p).card : ℝ) else 0) ≤
      (t : ℝ) * ∑ u ∈ Z, if u ∈ f p then (1 : ℝ) else 0 := by
    by_cases h : bad (f p)
    · obtain ⟨he, u, hu, hmem⟩ := h
      have h₁ := single_le_sum (f := fun v => if v ∈ f p then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hu
      rw [if_pos hmem] at h₁
      simpa only [if_pos (show bad (f p) from ⟨he, u, hu, hmem⟩), he, mul_one] using
        (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) t))
    · rw [if_neg h]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by split <;> norm_num)
  calc
    _ = ∑ p : V × V, if bad (f p) then ((f p).card : ℝ) else 0 := failMass_eq_sum_pairs G bad
    _ ≤ ∑ p : V × V, (t : ℝ) * ∑ u ∈ Z, if u ∈ f p then (1 : ℝ) else 0 := sum_le_sum fun p _ => hpt p
    _ = (t : ℝ) * ∑ u ∈ Z, ∑ p : V × V, if u ∈ f p then (1 : ℝ) else 0 := by rw [← mul_sum, sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_pairs_through_le G u) (Nat.cast_nonneg _)

/-- The mass of a test and its complement is the entire off-diagonal wedge mass. -/
theorem failMass_add_not (p : Finset V → Prop) :
    failMass G p + failMass G (fun F => ¬ p F) = degreeSqSum G - volume G := by
  have h := sum_card_pair_add_volume G
  rw [← eq_sub_iff_add_eq] at h
  rw [← h]
  unfold failMass
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hp : p (pair G x y) <;> simp [hp]

/-- General capture inequality. A codeighborhood can be missed only by having
incorrect size, failing the given test, or meeting the excluded finset. The
last charge is made **only at size `t`**, hence its coefficient is exactly `t`. -/
theorem common_mass_of_capture [∀ u, Fintype (G.neighborSet u)] (ℱ : Finset (Finset V))
    (t : ℕ) (Z : Finset V) (bad : Finset V → Prop)
    (h : ∀ F : Finset V, F.card = t → ¬ bad F → (∀ u ∈ F, u ∉ Z) → F ∈ ℱ) :
    degreeSqSum G - volume G - failMass G (fun F => F.card < t) - failMass G (fun F => t < F.card) -
      failMass G bad - (t : ℝ) * (∑ u ∈ Z, (G.degree u : ℝ)^2) ≤
        ∑ F ∈ ℱ, (F.card : ℝ) * ((common G F).card : ℝ)^2 := by
  let lo := fun F : Finset V => F.card < t
  let hi := fun F : Finset V => t < F.card
  let hit := fun F : Finset V => F.card = t ∧ ∃ u ∈ Z, u ∈ F
  have miss (F : Finset V) (hn : F ∉ ℱ) : lo F ∨ hi F ∨ bad F ∨ hit F := by
    rcases lt_trichotomy F.card t with hl | he | hg
    · exact Or.inl hl
    · by_cases hb : bad F
      · exact Or.inr (.inr (.inl hb))
      by_cases hZ : ∃ u ∈ Z, u ∈ F
      · exact Or.inr (.inr (.inr ⟨he, hZ⟩))
      · exact False.elim (hn (h F he hb (fun u hu hz => hZ ⟨u, hz, hu⟩)))
    · exact Or.inr (.inl hg)
  have hmiss := failMass_mono G miss
  have h₁ := failMass_or_le G lo (fun F => hi F ∨ bad F ∨ hit F)
  have h₂ := failMass_or_le G hi (fun F => bad F ∨ hit F)
  have h₃ := failMass_or_le G bad hit
  linarith only [failMass_add_not G (· ∈ ℱ), hmiss, h₁, h₂, h₃, failMass_exact_meets_le G t Z,
    failMass_mem_le_common_mass G ℱ]

/-- Exact mass bound for the cleaned family. No separate `rel` failure budget
is needed if every surviving `J` edge certifies `rel`. -/
theorem cleanCandidates_mass [∀ u, Fintype (G.neighborSet u)] (J : SimpleGraph V)
    (t : ℕ) (rel : V → V → Prop) (Z : Finset V)
    (hrel : ∀ u ∉ Z, ∀ v ∉ Z, J.Adj u v → rel u v) :
    degreeSqSum G - volume G - failMass G (fun F => F.card < t) - failMass G (fun F => t < F.card) -
      failMass G (fun F => ¬ (F : Set V).Pairwise J.Adj) - (t : ℝ) * (∑ u ∈ Z, (G.degree u : ℝ)^2) ≤
        ∑ F ∈ cleanCandidates J t rel Z, (F.card : ℝ) * ((common G F).card : ℝ)^2 := by
  apply common_mass_of_capture
  intro F he hJ hout
  have hc := not_not.mp hJ
  exact mem_cleanCandidates.mpr ⟨he, hc, fun _ hu _ hv hne => hrel _ (hout _ hu) _ (hout _ hv) (hc hu hv hne), hout⟩

/-- Version without any implication from `J.Adj` to `rel`: pay the failure mass
of non-`rel` codeighborhoods in addition to that of non-cliques. -/
theorem cleanCandidates_mass_with_rel_loss [∀ u, Fintype (G.neighborSet u)] (J : SimpleGraph V)
    (t : ℕ) (rel : V → V → Prop) (Z : Finset V) :
    degreeSqSum G - volume G - failMass G (fun F => F.card < t) - failMass G (fun F => t < F.card) -
      failMass G (fun F => ¬ (F : Set V).Pairwise J.Adj) - failMass G (fun F => ¬ (F : Set V).Pairwise rel) -
      (t : ℝ) * (∑ u ∈ Z, (G.degree u : ℝ)^2) ≤
        ∑ F ∈ cleanCandidates J t rel Z, (F.card : ℝ) * ((common G F).card : ℝ)^2 := by
  let p := fun F : Finset V => ¬ (F : Set V).Pairwise J.Adj
  let q := fun F : Finset V => ¬ (F : Set V).Pairwise rel
  have hc := common_mass_of_capture G (cleanCandidates J t rel Z) t Z (fun F => p F ∨ q F)
    (fun F he hn hout => mem_cleanCandidates.mpr ⟨he, not_not.mp (fun hp => hn (.inl hp)),
      not_not.mp (fun hq => hn (.inr hq)), hout⟩)
  linarith only [hc, failMass_or_le G p q]

/-- Substitute bounds on low-codegree, high-codegree, and non-clique mass. -/
theorem cleanCandidates_mass_of_bounds [∀ u, Fintype (G.neighborSet u)] (J : SimpleGraph V)
    (t : ℕ) (rel : V → V → Prop) (Z : Finset V) {a b c : ℝ}
    (hrel : ∀ u ∉ Z, ∀ v ∉ Z, J.Adj u v → rel u v)
    (hlo : failMass G (fun F => F.card < t) ≤ a) (hhi : failMass G (fun F => t < F.card) ≤ b)
    (hcapt : failMass G (fun F => ¬ (F : Set V).Pairwise J.Adj) ≤ c) :
    degreeSqSum G - volume G - a - b - c - (t : ℝ) * (∑ u ∈ Z, (G.degree u : ℝ)^2) ≤
      ∑ F ∈ cleanCandidates J t rel Z, (F.card : ℝ) * ((common G F).card : ℝ)^2 := by
  linarith only [cleanCandidates_mass G J t rel Z hrel, hlo, hhi, hcapt]

end Mass

section Overlap

variable (G : SimpleGraph V)

/-- `localFail` counts exactly the off-diagonal pairs in the test whose
codeighborhood contains `u`. Diagonal pairs cannot pass the membership test. -/
theorem localFail_eq_card_pairs [DecidableEq V] (bad : Finset V → Prop) [DecidablePred bad] (u : V) :
    localFail G bad u = ((univ.filter fun p : V × V => u ∈ pair G p.1 p.2 ∧ bad (pair G p.1 p.2)).card : ℝ) := by
  classical
  unfold localFail
  rw [← sum_product']
  let b := fun p : V × V => p.1 ≠ p.2 ∧ bad (pair G p.1 p.2)
  let N := G.neighborFinset u
  calc
    _ = ∑ p ∈ N ×ˢ N, if b p then (1 : ℝ) else 0 := by
      apply sum_congr rfl; intro p _
      by_cases h : p.1 ≠ p.2 ∧ bad (pair G p.1 p.2) <;> simp [b, h]
    _ = (((N ×ˢ N).filter b).card : ℝ) := sum_boole b _
    _ = _ := by
      apply congrArg (fun S : Finset (V × V) => (S.card : ℝ))
      ext p
      simp only [N, b, mem_filter, mem_product, mem_univ, true_and, mem_neighborFinset, mem_pair_iff]
      exact ⟨fun ⟨⟨hx, hy⟩, hn, hb⟩ => ⟨⟨hn, hx.symm, hy.symm⟩, hb⟩,
        fun ⟨⟨hn, hx, hy⟩, hb⟩ => ⟨⟨hx.symm, hy.symm⟩, hn, hb⟩⟩

/-- Two different common neighbors of `F` have all of `F` in their codeighborhood. -/
theorem subset_pair_of_mem_common {F : Finset V} {x y : V} (hn : x ≠ y)
    (hx : x ∈ common G F) (hy : y ∈ common G F) : F ⊆ pair G x y :=
  fun u hu => (mem_pair_iff G).mpr ⟨hn, ((mem_common ..).mp hx u hu).symm, ((mem_common ..).mp hy u hu).symm⟩

omit [Fintype V] in
/-- Distinct equal-size sets have a strictly larger union. -/
private theorem lt_card_union_of_ne [DecidableEq V] {F H : Finset V} {t : ℕ}
    (hF : F.card = t) (hH : H.card = t) (hn : F ≠ H) : t < (F ∪ H).card := by
  by_contra! hle
  have h₁ : F = F ∪ H := eq_of_subset_of_card_le subset_union_left (hle.trans_eq hF.symm)
  have h₂ : H = F ∪ H := eq_of_subset_of_card_le subset_union_right (hle.trans_eq hH.symm)
  exact hn (h₁.trans h₂.symm)

/-- For two distinct `t`-sets through `u`, every off-diagonal pair in the
overlap incurs a local high-codegree failure; the diagonal costs at most `degree u`. -/
theorem common_inter_sq_le_localFail_add_degree [DecidableEq V] [∀ u, Fintype (G.neighborSet u)]
    {t : ℕ} {F H : Finset V} {u : V} (hF : F.card = t) (hH : H.card = t)
    (huF : u ∈ F) (huH : u ∈ H) (hn : F ≠ H) :
    ((common G F ∩ common G H).card : ℝ)^2 ≤ localFail G (fun S => t < S.card) u + G.degree u := by
  let I := common G F ∩ common G H
  have hN : I ⊆ G.neighborFinset u := fun x hx =>
    (G.mem_neighborFinset ..).mpr ((mem_common ..).mp (mem_inter.mp hx).2 u huH)
  have hd : (I.diag.card : ℝ) ≤ G.degree u := by rw [diag_card]; exact_mod_cast card_le_card hN
  have hoff : I.offDiag ⊆ univ.filter (fun p : V × V => u ∈ pair G p.1 p.2 ∧ t < (pair G p.1 p.2).card) := by
    intro p hp
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hp
    obtain ⟨hxF, hxH⟩ := mem_inter.mp hx
    obtain ⟨hyF, hyH⟩ := mem_inter.mp hy
    have h₁ := subset_pair_of_mem_common G hxy hxF hyF
    have h₂ := subset_pair_of_mem_common G hxy hxH hyH
    exact mem_filter.mpr ⟨mem_univ _, h₁ huF, (lt_card_union_of_ne hF hH hn).trans_le
      (card_le_card (union_subset h₁ h₂))⟩
  have hb : (I.offDiag.card : ℝ) ≤ localFail G (fun S => t < S.card) u := by
    rw [localFail_eq_card_pairs]; exact_mod_cast card_le_card hoff
  have he : I.diag.card + I.offDiag.card = I.card^2 := by
    rw [← card_union_of_disjoint (disjoint_diag_offDiag _), diag_union_offDiag, card_product, pow_two]
  calc
    _ = (I.diag.card : ℝ) + I.offDiag.card := by exact_mod_cast he.symm
    _ ≤ _ := (add_le_add hd hb).trans_eq (add_comm ..)

/-- Scaled overlap hypothesis in the form consumed by `pack_cleaned_candidates`.
Only vertices outside `Z` need bounds. The scalar test is division-free, and
`ε` may in particular be `ζ * d`. -/
theorem cleanCandidates_hpair [DecidableEq V] [∀ u, Fintype (G.neighborSet u)]
    (J : SimpleGraph V) (t : ℕ) (rel : V → V → Prop) (Z : Finset V) {K : ℕ} {a b ε : ℝ}
    (hε : 0 ≤ ε) (hlocal : ∀ u ∉ Z, localFail G (fun S => t < S.card) u ≤ a)
    (hdeg : ∀ u ∉ Z, (G.degree u : ℝ) ≤ b) (hscale : (K : ℝ)^4 * (a + b) ≤ ε^2)
    (u : V) (F : Finset V) (hF : F ∈ cleanCandidates J t rel Z)
    (H : Finset V) (hH : H ∈ cleanCandidates J t rel Z) (huF : u ∈ F) (huH : u ∈ H) (hn : F ≠ H) :
    (K : ℝ)^2 * ((common G F ∩ common G H).card : ℝ) ≤ ε := by
  have hs := common_inter_sq_le_localFail_add_degree G (mem_cleanCandidates.mp hF).1
    (mem_cleanCandidates.mp hH).1 huF huH hn
  have hu := (mem_cleanCandidates.mp hF).2.2.2 u huF
  apply le_of_sq_le_sq _ hε
  calc
    _ = (K : ℝ)^4 * ((common G F ∩ common G H).card : ℝ)^2 := by ring
    _ ≤ (K : ℝ)^4 * (a + b) := mul_le_mul_of_nonneg_left
      (hs.trans (add_le_add (hlocal u hu) (hdeg u hu))) (by positivity)
    _ ≤ _ := hscale

end Overlap

/-- Finite candidate construction, before any choice of thresholds. The four
outputs are the bag tests, the through-vertex count, the captured square mass,
and the local overlap inequality. All statements use the *same* post-clean `Z`. -/
theorem cleanCandidates_spec [DecidableEq V] (G J : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] [∀ u, Fintype (J.neighborSet u)]
    (t : ℕ) (rel : V → V → Prop) (Z : Finset V) {L : ℕ} {lo hi capt : ℝ}
    (hL : ∀ u, J.degree u ≤ L) (hrel : ∀ u ∉ Z, ∀ v ∉ Z, J.Adj u v → rel u v)
    (hlo : failMass G (fun F => F.card < t) ≤ lo) (hhi : failMass G (fun F => t < F.card) ≤ hi)
    (hcapt : failMass G (fun F => ¬ (F : Set V).Pairwise J.Adj) ≤ capt) :
    let ℱ := cleanCandidates J t rel Z
    (∀ F ∈ ℱ, F.card = t ∧ (F : Set V).Pairwise J.Adj ∧ (F : Set V).Pairwise rel ∧ F ⊆ Zᶜ) ∧
    (∀ u : V, (candidatesAt ℱ u).card ≤ 2^(L + 1)) ∧
    (degreeSqSum G - volume G - lo - hi - capt - (t : ℝ) * (∑ u ∈ Z, (G.degree u : ℝ)^2) ≤
      ∑ F ∈ ℱ, (F.card : ℝ) * ((common G F).card : ℝ)^2) ∧
    ∀ u : V, ∀ F ∈ ℱ, ∀ H ∈ ℱ, u ∈ F → u ∈ H → F ≠ H →
      ((common G F ∩ common G H).card : ℝ)^2 ≤ localFail G (fun S => t < S.card) u + G.degree u := by
  refine ⟨?_, cleanCandidates_count J t rel Z hL, cleanCandidates_mass_of_bounds G J t rel Z hrel hlo hhi hcapt, ?_⟩
  · intro F hF
    obtain ⟨he, hc, hs, _⟩ := mem_cleanCandidates.mp hF
    exact ⟨he, hc, hs, cleanCandidates_subset_compl hF⟩
  · intro u F hF H hH huF huH hn
    exact common_inter_sq_le_localFail_add_degree G (mem_cleanCandidates.mp hF).1 (mem_cleanCandidates.mp hH).1
      huF huH hn

/-- Apply packing directly to the explicit family. The caller supplies the
outside-`Z` estimates and the two scalar budgets; this makes no threshold or
parameter choices and needs no pointwise degree or local-failure cap in `G` on `Z`. -/
theorem pack_cleanCandidates (G J : SimpleGraph V)
    [iG : ∀ u, Fintype (G.neighborSet u)] [∀ u, Fintype (J.neighborSet u)]
    (t : ℕ) (rel : V → V → Prop) (Z : Finset V) {L : ℕ} {d ζ η lo hi capt a : ℝ}
    (hd : 0 < d) (hζ : 0 ≤ ζ) (hη : 0 < η) (hgap : 2 * η + 2 * ζ < 1)
    (hL : ∀ u, J.degree u ≤ L) (hrel : ∀ u ∉ Z, ∀ v ∉ Z, J.Adj u v → rel u v)
    (hlo : failMass G (fun F => F.card < t) ≤ lo) (hhi : failMass G (fun F => t < F.card) ≤ hi)
    (hcapt : failMass G (fun F => ¬ (F : Set V).Pairwise J.Adj) ≤ capt)
    (hmass : (1 - ζ) * nV V * d^2 ≤ degreeSqSum G - volume G - lo - hi - capt -
      (t : ℝ) * (∑ u ∈ Z, (G.degree u : ℝ)^2))
    (hdeg : ∀ u ∉ Z, (G.degree u : ℝ) ≤ (1 + ζ) * d)
    (hlocal : ∀ u ∉ Z, localFail G (fun S => t < S.card) u ≤ a)
    (hscale : ((2^(L + 1) : ℕ) : ℝ)^4 * (a + (1 + ζ) * d) ≤ (ζ * d)^2) :
    ∃ B : Bags G t rel, B.blocks = largeCandidates G (cleanCandidates J t rel Z) d η ∧
      (1 - 4 * ζ / η) * nV V ≤ (t : ℝ) * B.blocks.card ∧
      ∀ F ∈ B.blocks, (1 - η) * d ≤ ((common G F).card : ℝ) ∧
        ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + ζ) * d := by
  classical
  -- `pack_cleaned_candidates` uses a classical enumeration of each neighborhood.
  have hD (u : V) (hu : u ∉ Z) (i : Fintype (G.neighborSet u)) :
      (@SimpleGraph.degree V G u i : ℝ) ≤ (1 + ζ) * d := by
    rw [Subsingleton.elim i (iG u)]; exact hdeg u hu
  obtain ⟨B, hB, hcov, hlarge⟩ := pack_cleaned_candidates G (cleanCandidates J t rel Z) hd hζ hη hgap
    (K := 2^(L + 1)) (Nat.succ_le_of_lt (pow_pos (by decide) _))
    (fun _ hF => (mem_cleanCandidates.mp hF).1) (fun _ hF => (mem_cleanCandidates.mp hF).2.2.1)
    (fun _ hF u hu => hD u ((mem_cleanCandidates.mp hF).2.2.2 u hu) _)
    (hmass.trans (cleanCandidates_mass_of_bounds G J t rel Z hrel hlo hhi hcapt))
    (cleanCandidates_count J t rel Z hL)
    (cleanCandidates_hpair G J t rel Z (mul_nonneg hζ hd.le) hlocal hdeg hscale)
  refine ⟨B, hB, hcov, fun F hF => ⟨(hlarge F hF).1, fun u hu => ?_⟩⟩
  have hF' := (mem_largeCandidates.mp (hB ▸ hF)).1
  exact hdeg u ((mem_cleanCandidates.mp hF').2.2.2 u hu)

end E713.Cluster
