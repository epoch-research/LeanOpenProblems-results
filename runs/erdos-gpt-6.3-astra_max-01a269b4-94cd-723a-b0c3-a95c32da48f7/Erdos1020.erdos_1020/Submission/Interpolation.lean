import FormalConjecturesUtil

/-!
# Interpolation between complete levels

Use Kruskal–Katona on the missing sets. On the part of a colex segment between
successive complete levels, count incidences through the new vertex. Pascal's
identity then compares this local bound with the chord between the two given levels.
-/

namespace Erdos1020

open Finset Finset.Colex
open scoped FinsetFamily

/-- Sum a comparison of the increments of two binomial coefficients. -/
private lemma sum_increments {i k p q u v : ℕ} (huv : u ≤ v)
    (h : ∀ y, u ≤ y → y < v → y.choose i * p ≤ y.choose k * q) :
    v.choose (i+1) * p + u.choose (k+1) * q ≤
      u.choose (i+1) * p + v.choose (k+1) * q := by
  induction v, huv using Nat.le_induction with
  | base => exact le_rfl
  | succ v huv ih =>
    have hi := ih fun y h₁ h₂ => h y h₁ (by omega)
    have hs := h v huv (by omega)
    rw [Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.add_mul, Nat.add_mul]
    omega

/-- Given the slope bound `p / q` on the partial block, use the bounds on both
sides of it to compare the whole interval with the part above the cut. -/
private lemma join_slopes {p q u v U V c d a b G B : ℕ} (hq : 0 < q)
    (hU : u ≤ U) (hV : v ≤ V) (hB : B ≤ U - u)
    (hleft : c * p + v * q ≤ u * p + d * q)
    (hright : V * q + c * p ≤ d * q + U * p)
    (hstep : a * p ≤ b * q) (hupper : B + (a + c) = U) (hlower : G + (b + d) ≤ V) :
    G * (U - u) ≤ B * (V - v) := by
  have hu : (U - u - B) * p + B * p + u * p = U * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hB, ← Nat.add_mul, Nat.sub_add_cancel hU]
  have hv : (V - v) * q + v * q = V * q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hV]
  have hb := congrArg (· * p) hupper
  have hg := Nat.mul_le_mul_right q hlower
  simp only [Nat.add_mul] at hb hg
  have hs : G * q ≤ B * p := by omega
  have ht : G * q + (U - u - B) * p ≤ (V - v) * q := by omega
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = G * q * (U - u - B) + G * q * B := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hB]; ac_rfl
    _ ≤ B * p * (U - u - B) + G * q * B :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
    _ = B * (G * q + (U - u - B) * p) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ B * ((V - v) * q) := Nat.mul_le_mul_left _ ht
    _ = _ := by rw [Nat.mul_assoc]

/-- The slope from double counting at `x` is `l.choose j / (x-j).choose (l-j)`.
For smaller (larger) complete blocks the slope is larger (smaller). -/
private lemma compare_blocks {j l L x M a b G B : ℕ} (hjl : j ≤ l)
    (hlL : l ≤ L) (hLx : L ≤ x) (hxM : x ≤ M)
    (hB : B ≤ M.choose (l+1) - L.choose (l+1))
    (hstep : a * l.choose j ≤ b * (x-j).choose (l-j))
    (hupper : B + (a + x.choose (l+1)) = M.choose (l+1))
    (hlower : G + (b + x.choose (j+1)) ≤ M.choose (j+1)) :
    G * (M.choose (l+1) - L.choose (l+1)) ≤ B * (M.choose (j+1) - L.choose (j+1)) := by
  refine join_slopes (Nat.choose_pos (Nat.sub_le_sub_right (hlL.trans hLx) j))
    (Nat.choose_le_choose _ (hLx.trans hxM)) (Nat.choose_le_choose _ (hLx.trans hxM))
    hB ?_ ?_ hstep hupper hlower
  · refine sum_increments hLx fun y _ hy => ?_
    rw [Nat.choose_mul hjl]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right hy.le _))
  · refine sum_increments hxM fun y hy _ => ?_
    rw [Nat.choose_mul hjl]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right hy _))

/-- Extend an initial segment to any intermediate cardinality by successively
adjoining the first unused set in colex. -/
private lemma extend_colex {n r d : ℕ} {A F : Finset (Finset (Fin n))}
    (hA : IsInitSeg A r) (hF : IsInitSeg F r) (hAF : A ⊆ F) (h₁ : #A ≤ d) (h₂ : d ≤ #F) :
    ∃ C, IsInitSeg C r ∧ A ⊆ C ∧ C ⊆ F ∧ #C = d := by
  induction d, h₁ using Nat.le_induction with
  | base => exact ⟨A, hA, Subset.rfl, hAF, rfl⟩
  | succ d _ ih =>
    obtain ⟨C, hC, hAC, hCF, hc⟩ := ih (by omega)
    obtain ⟨s, hs, hmin⟩ := exists_min_image (F \ C) toColex
      (sdiff_nonempty_of_card_lt_card (by omega))
    obtain ⟨hsF, hsC⟩ := mem_sdiff.mp hs
    have hsub := insert_subset hsF hCF
    refine ⟨insert s C, ⟨?_, ?_⟩, hAC.trans (subset_insert ..), hsub, ?_⟩
    · exact fun _ ht => hF.1 (hsub ht)
    · intro t u ht hu
      apply mem_insert_of_mem
      rcases mem_insert.mp ht with rfl | ht
      · by_contra hn
        exact hu.1.not_ge (hmin u (mem_sdiff.mpr ⟨hF.2 hsF hu, hn⟩))
      · exact hC.2 ht hu
    · rw [card_insert_of_notMem hsC, hc]

/-- A colex segment between consecutive complete levels on `x` and `x+1` vertices. -/
private lemma colex_block {n x r d : ℕ} (hx : x < n)
    (h₁ : x.choose r ≤ d) (h₂ : d ≤ (x+1).choose r) :
    ∃ (z : Fin n) (C : Finset (Finset (Fin n))), z.val = x ∧ IsInitSeg C r ∧
      (Iio z).powersetCard r ⊆ C ∧ C ⊆ (Iic z).powersetCard r ∧ #C = d := by
  let z : Fin n := ⟨x, hx⟩
  refine ⟨z, ?_⟩
  have hlo : IsInitSeg ((Iio z).powersetCard r) r := by
    refine ⟨Set.sized_powersetCard _ _, ?_⟩
    intro s t hs ht
    refine mem_powersetCard.mpr ⟨fun i hi => mem_Iio.mpr ?_, ht.2⟩
    exact forall_lt_mono ht.1.le (fun _ ha => mem_Iio.mp ((mem_powersetCard.mp hs).1 ha)) i hi
  have hhi : IsInitSeg ((Iic z).powersetCard r) r := by
    refine ⟨Set.sized_powersetCard _ _, ?_⟩
    intro s t hs ht
    refine mem_powersetCard.mpr ⟨fun i hi => mem_Iic.mpr ?_, ht.2⟩
    exact forall_le_mono ht.1.le (fun _ ha => mem_Iic.mp ((mem_powersetCard.mp hs).1 ha)) i hi
  have hsub : Iio z ⊆ Iic z := fun _ hi => mem_Iic.mpr (mem_Iio.mp hi).le
  obtain ⟨C, hC⟩ := extend_colex (d := d) hlo hhi (powersetCard_mono hsub)
    (by rw [card_powersetCard, Fin.card_Iio]; exact h₁)
    (by rw [card_powersetCard, Fin.card_Iic]; exact h₂)
  exact ⟨C, rfl, hC⟩

private lemma shadow_level {n j l : ℕ} {Y : Finset (Fin n)} {C : Finset (Finset (Fin n))}
    (hjl : j ≤ l) (hC : C ⊆ Y.powersetCard l) : ∂^[l-j] C ⊆ Y.powersetCard j := by
  intro t ht
  obtain ⟨s, hs, hts, he⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp ht
  obtain ⟨hsY, hsl⟩ := mem_powersetCard.mp (hC hs)
  exact mem_powersetCard.mpr ⟨hts.trans hsY, by omega⟩

private lemma level_in_shadow {n j l : ℕ} {Y : Finset (Fin n)} {C : Finset (Finset (Fin n))}
    (hjl : j ≤ l) (hY : l ≤ #Y) (hC : Y.powersetCard l ⊆ C) :
    Y.powersetCard j ⊆ ∂^[l-j] C := by
  intro t ht
  obtain ⟨htY, htj⟩ := mem_powersetCard.mp ht
  obtain ⟨s, hts, hsY, hsl⟩ := exists_subsuperset_card_eq htY (htj.le.trans hjl) hY
  exact mem_shadow_iterate_iff_exists_mem_card_add.mpr
    ⟨s, hC (mem_powersetCard.mpr ⟨hsY, hsl⟩), hts, by omega⟩

/-- Count incidences between the extra sets and their subsets containing `z`.
This is the local LYM inequality on the link of the new vertex. -/
private lemma shadow_link_bound {n j l : ℕ} {z : Fin n} {C : Finset (Finset (Fin n))}
    (hjl : j+1 ≤ l+1) (hC : C ⊆ (Iic z).powersetCard (l+1)) :
    #(C \ (Iio z).powersetCard (l+1)) * l.choose j ≤
      #(∂^[l+1-(j+1)] C \ (Iio z).powersetCard (j+1)) * (z.val-j).choose (l-j) := by
  refine card_mul_le_card_mul (fun s t => t ⊆ s) (fun s hs => ?_) (fun t ht => ?_)
  · obtain ⟨hsC, hsnot⟩ := mem_sdiff.mp hs
    obtain ⟨hsz, hsl⟩ := mem_powersetCard.mp (hC hsC)
    have hz : z ∈ s := by
      by_contra hn
      refine hsnot (mem_powersetCard.mpr ⟨fun i hi => mem_Iio.mpr ?_, hsl⟩)
      exact lt_of_le_of_ne (mem_Iic.mp (hsz hi)) (fun he => hn (he ▸ hi))
    have he := card_filter_powersetCard_subset {z} s (j+1)
      (singleton_subset_iff.mpr hz) (by simp)
    rw [card_singleton, hsl, Nat.add_sub_cancel, Nat.add_sub_cancel] at he
    rw [← he]
    apply card_le_card
    intro t ht
    obtain ⟨hts', hzt⟩ := mem_filter.mp ht
    obtain ⟨hts, htj⟩ := mem_powersetCard.mp hts'
    refine (mem_bipartiteAbove _).mpr ⟨mem_sdiff.mpr ⟨?_, ?_⟩, hts⟩
    · exact mem_shadow_iterate_iff_exists_mem_card_add.mpr ⟨s, hsC, hts, by omega⟩
    · intro ht'
      exact lt_irrefl z (mem_Iio.mp ((mem_powersetCard.mp ht').1 (singleton_subset_iff.mp hzt)))
  · obtain ⟨htz, htj⟩ := mem_powersetCard.mp (shadow_level hjl hC (mem_sdiff.mp ht).1)
    have he := card_filter_powersetCard_subset t (Iic z) (l+1) htz (htj.le.trans hjl)
    rw [Fin.card_Iic, htj, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub] at he
    rw [← he]
    apply card_le_card
    intro s hs
    obtain ⟨hs', hts⟩ := (mem_bipartiteBelow _).mp hs
    exact mem_filter.mpr ⟨hC (mem_sdiff.mp hs').1, hts⟩

private lemma block_index {L M r d : ℕ} (hLM : L ≤ M)
    (hL : L.choose r ≤ d) (hM : d < M.choose r) :
    ∃ x, L ≤ x ∧ x < M ∧ x.choose r ≤ d ∧ d ≤ (x+1).choose r := by
  let x := Nat.findGreatest (fun y => y.choose r ≤ d) M
  have hLx : L ≤ x := Nat.le_findGreatest (P := fun y => y.choose r ≤ d) hLM hL
  have hx : x.choose r ≤ d := Nat.findGreatest_spec (P := fun y => y.choose r ≤ d) hLM hL
  have hxM : x < M := lt_of_le_of_ne (Nat.findGreatest_le _) (fun he => hM.not_ge (he ▸ hx))
  refine ⟨x, hLx, hxM, hx, le_of_not_ge ?_⟩
  exact Nat.findGreatest_is_greatest (P := fun y => y.choose r ≤ d) (Nat.lt_succ_self x) hxM

/-- Interpolate the iterated shadow of `D` between the complete levels on `L`
and `M` vertices, working with upper bounds on the complementary cardinalities. -/
private lemma shadow_chord {n j l L M G B : ℕ} {D : Finset (Finset (Fin n))}
    (hjl : j ≤ l) (hlL : l ≤ L) (hLM : L ≤ M) (hMn : M ≤ n)
    (hD : (D : Set (Finset (Fin n))).Sized l)
    (hcard : B ≤ M.choose l - L.choose l) (hB : B + #D = M.choose l)
    (hG : G + #(∂^[l-j] D) ≤ M.choose j) :
    G * (M.choose l - L.choose l) ≤ B * (M.choose j - L.choose j) := by
  by_cases hzero : G = 0
  · simp [hzero]
  have hd : L.choose l ≤ #D := by
    have := Nat.choose_le_choose l hLM
    omega
  -- A full shadow is impossible since `G` is positive. This also rules out `j = 0`.
  have hnotfull {k : ℕ} (hk : l ≤ k) (hkn : k ≤ n) (hkd : k.choose l ≤ #D) :
      k.choose j < M.choose j := by
    have hkK := kruskal_katona_lovasz_form (i := l-j) (Nat.sub_le _ _) hk hkn hD hkd
    rw [Nat.sub_sub_self hjl] at hkK
    omega
  have hlt : #D < M.choose l := by
    by_contra! h
    exact lt_irrefl _ (hnotfull (hlL.trans hLM) hMn h)
  obtain _ | j := j
  · simpa using hnotfull hlL (hLM.trans hMn) hd
  obtain _ | l := l
  · omega
  obtain ⟨x, hLx, hxM, hx, hx'⟩ := block_index hLM hd hlt
  obtain ⟨z, C, rfl, hC, hlo, hhi, hCD⟩ := colex_block (hxM.trans_le hMn) hx hx'
  have hsub := level_in_shadow hjl (by rw [Fin.card_Iio]; exact hlL.trans hLx) hlo
  refine compare_blocks (Nat.le_of_succ_le_succ hjl) (by omega) hLx hxM.le hcard
    (shadow_link_bound hjl hhi) ?_ ?_
  · rw [← Fin.card_Iio z, ← card_powersetCard, card_sdiff_add_card_eq_card hlo, hCD]
    exact hB
  · rw [← Fin.card_Iio z, ← card_powersetCard, card_sdiff_add_card_eq_card hsub]
    exact (Nat.add_le_add_left (iterated_kk hD hCD.le hC) G).trans hG

/-- Compare the relative sizes of two levels linked by containment, given the
stated bound on the upper level. -/
theorem sublevels_le {n s j l : ℕ} {S : Finset (Fin n)} {G B : Finset (Finset (Fin n))}
    (hsmall : j ≤ l) (hsize : l ≤ S.card - s) (hG : G ⊆ S.powersetCard j) (hB : B ⊆ S.powersetCard l)
    (hint : ∀ g ∈ G, ∀ b ∈ S.powersetCard l, g ⊆ b → b ∈ B)
    (hcard : B.card ≤ S.card.choose l - (S.card-s).choose l) :
    G.card * (S.card.choose l - (S.card-s).choose l) ≤ B.card * (S.card.choose j - (S.card-s).choose j) := by
  let D := S.powersetCard l \ B
  have hD : D ⊆ S.powersetCard l := sdiff_subset
  have hmiss : ∂^[l-j] D ⊆ S.powersetCard j \ G := by
    intro g hg
    refine mem_sdiff.mpr ⟨shadow_level hsmall hD hg, fun hgG => ?_⟩
    obtain ⟨b, hb, hgb, _⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hg
    exact (mem_sdiff.mp hb).2 (hint g hgG b (hD hb) hgb)
  refine shadow_chord (D := D) hsmall hsize (Nat.sub_le _ _)
    (by simpa using card_le_univ S) ?_ hcard ?_ ?_
  · exact fun _ ha => (mem_powersetCard.mp (hD ha)).2
  · rw [Nat.add_comm, ← card_powersetCard]
    exact card_sdiff_add_card_eq_card hB
  · rw [Nat.add_comm, ← card_powersetCard]
    exact (Nat.add_le_add_right (card_le_card hmiss) _).trans (card_sdiff_add_card_eq_card hG).le

end Erdos1020
