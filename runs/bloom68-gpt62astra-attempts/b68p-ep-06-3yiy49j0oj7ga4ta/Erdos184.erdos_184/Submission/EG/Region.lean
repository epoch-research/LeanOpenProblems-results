import Submission.EG.Contracts

/-!
# A dense seed and a region with a controlled boundary

All cuts and neighborhoods are taken in the original edge set. For the seed we
use a power-law threshold on the internal adjacency count `cut E T T`. For the
region we minimize the three-part cost over disjoint interior and exterior sets;
the unassigned vertices form the hub set.
-/

namespace EG
open Filter

section CutCalculus

private lemma cut_swap (E : Edges ℕ) (A B : Finset ℕ) : cut E A B = cut E B A := by
  classical
  have rep (P Q : Finset ℕ) : cut E P Q =
      ∑ x ∈ P, ∑ y ∈ Q, if s(x,y) ∈ E then 1 else 0 := by
    simp [cut, adjIn, Finset.sum_boole]
  rw [rep, rep, Finset.sum_comm]
  simp_rw [Sym2.eq_swap (a := _) (b := _)]

private lemma cut_union_l (E : Edges ℕ) {A B : Finset ℕ} (C : Finset ℕ)
    (hd : Disjoint A B) : cut E (A ∪ B) C = cut E A C + cut E B C :=
  Finset.sum_union hd

private lemma cut_union_r (E : Edges ℕ) (A : Finset ℕ) {B C : Finset ℕ}
    (hd : Disjoint B C) : cut E A (B ∪ C) = cut E A B + cut E A C := by
  rw [cut_swap E A, cut_union_l E A hd, cut_swap E B, cut_swap E C]

private lemma cut_mono_r (E : Edges ℕ) (A : Finset ℕ) {B C : Finset ℕ}
    (h : B ⊆ C) : cut E A B ≤ cut E A C :=
  Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma cut_le_product (E : Edges ℕ) (A B : Finset ℕ) :
    cut E A B ≤ A.card * B.card := by
  calc cut E A B ≤ ∑ _ ∈ A, B.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
       _ = _ := by simp

/-- Cover the edges by the images of the neighborhoods. An upper bound on the
multiplicity of this cover is not needed. -/
private lemma edges_le_internal {E : Edges ℕ} {S : Finset ℕ} (hs : On E S) :
    E.card ≤ cut E S S := by
  let F (x : ℕ) := (adjIn E x S).image fun y => s(x,y)
  have hsub : E ⊆ S.biUnion F := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      obtain ⟨hx, hy, _⟩ := hs x y he
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨hy, he⟩, rfl⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le))

/-- Orient a bipartition by any key, not necessarily by its cardinality. -/
private lemma expands_of_oriented {E : Edges ℕ} {T : Finset ℕ} {g : ℝ}
    (key : Finset ℕ → ℕ) (h : ∀ A B : Finset ℕ, Disjoint A B → A ∪ B = T →
      key A ≤ key B → g * (min A.card B.card : ℕ) ≤ (cut E A B : ℝ)) : Expands E T g := by
  intro A hA
  rcases le_total (key A) (key (T \ A)) with hl | hr
  · exact h _ _ Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hA) hl
  · simpa only [min_comm (T \ A).card A.card, cut_swap E (T \ A) A] using
      h _ _ Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hA) hr

end CutCalculus

private lemma eventually_scaled_le (a b c : ℝ) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop c), eventually_gt_atTop (0 : ℕ)] with N hc hN
  calc c * (N : ℝ) ^ a ≤ (N : ℝ) ^ (b - a) * (N : ℝ) ^ a :=
         mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg N.cast_nonneg _)
       _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hN), sub_add_cancel]

section Seed

/-- In splitting at `a ≤ b`, the power per vertex increases by at least
`2^p - 1` on the smaller side and does not decrease on the larger side. -/
private lemma split_threshold {a b t D p g : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (ht : t = a+b)
    (hp : 0 < p) (hD : 0 ≤ D) (hcharge : 2*g ≤ D*(2^p-1)) :
    D*a*a^p + D*b*b^p + 2*g*a ≤ D*t*t^p := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 := ha0.trans hab
  have hpow := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha0)
    (show 2*a ≤ t by linarith) hp.le
  rw [Real.mul_rpow (by norm_num) ha0] at hpow
  have hgap : a^p + (2^p-1) ≤ t^p := by
    nlinarith only [hpow, mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hp.le))
      (sub_nonneg.mpr (Real.one_le_rpow ha hp.le))]
  calc D*a*a^p + D*b*b^p + 2*g*a ≤ D*a*(a^p + (2^p-1)) + D*b*b^p := by
         linarith only [mul_le_mul_of_nonneg_right hcharge ha0]
       _ ≤ D*a*t^p + D*b*t^p := add_le_add (mul_le_mul_of_nonneg_left hgap (mul_nonneg hD ha0))
         (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb0 (by linarith : b ≤ t) hp.le)
           (mul_nonneg hD hb0))
       _ = _ := by rw [ht]; ring

/-- Pick a minimum-cardinality set beating the threshold. In a proper split
neither child beats it, so the threshold gap is paid for by the cut. -/
private lemma seed_of_threshold (E : Edges ℕ) (S : Finset ℕ) {D p g : ℝ}
    (hp : 0 < p) (hD : 0 ≤ D) (hcharge : 2*g ≤ D*(2^p-1))
    (hdense : D*S.card*(S.card:ℝ)^p < (cut E S S : ℝ)) :
    ∃ T ⊆ S, D ≤ (T.card:ℝ) ∧ Expands E T g := by
  classical
  let heavy (A : Finset ℕ) : Prop := D*A.card*(A.card:ℝ)^p < (cut E A A : ℝ)
  let parts := S.powerset.filter heavy
  have mem_parts (A : Finset ℕ) : A ∈ parts ↔ A ⊆ S ∧ heavy A := by simp [parts]
  obtain ⟨T, hT, hmin⟩ := parts.exists_min_image Finset.card ⟨S, (mem_parts S).2 ⟨by rfl, hdense⟩⟩
  obtain ⟨hTS, hheavy⟩ := (mem_parts T).1 hT
  change D*T.card*(T.card:ℝ)^p < (cut E T T : ℝ) at hheavy
  have hupper : (cut E T T : ℝ) ≤ (T.card:ℝ)*T.card := by exact_mod_cast cut_le_product E T T
  have hpos : 0 < T.card := by
    by_contra! hz
    have h0 : T.card = 0 := by omega
    simp [h0] at hupper hheavy
    linarith
  have hsize : D ≤ (T.card:ℝ) := by
    apply (le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hpos) : D ≤ (T.card:ℝ))
    calc D*T.card ≤ D*T.card*(T.card:ℝ)^p := le_mul_of_one_le_right (by positivity)
           (Real.one_le_rpow (by exact_mod_cast hpos : (1:ℝ) ≤ T.card) hp.le)
         _ ≤ _ := hheavy.le.trans hupper
  refine ⟨T, hTS, hsize, expands_of_oriented Finset.card ?_⟩
  have light (A : Finset ℕ) (hA : A ⊆ T) (hlt : A.card < T.card) :
      (cut E A A : ℝ) ≤ D*A.card*(A.card:ℝ)^p := by
    by_contra! h
    exact hlt.not_ge (hmin A ((mem_parts A).2 ⟨hA.trans hTS, h⟩))
  intro A B hd hu hab
  change A.card ≤ B.card at hab
  rw [min_eq_left hab]
  obtain hzero | hapos := Nat.eq_zero_or_pos A.card
  · simp [hzero]
  have hsum : A.card + B.card = T.card := by rw [← hu, Finset.card_union_of_disjoint hd]
  have ha := light A (hu ▸ Finset.subset_union_left) (by omega)
  have hb := light B (hu ▸ Finset.subset_union_right) (by omega)
  have hsplit : cut E T T = cut E A A + cut E B B + 2*cut E A B := by
    rw [← hu, cut_union_l E _ hd, cut_union_r E A hd, cut_union_r E B hd, cut_swap E B A]
    omega
  have hth := split_threshold (by exact_mod_cast hapos : (1:ℝ) ≤ A.card) (by exact_mod_cast hab)
    (by exact_mod_cast hsum.symm : (T.card:ℝ) = A.card + B.card) hp hD hcharge
  rw [hsplit] at hheavy
  push_cast at hheavy
  linarith only [ha, hb, hth, hheavy]

/-- A dense graph contains a seed of order and edge expansion at least `N^.999`. -/
theorem dense_seed : ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (E : Edges ℕ),
    S.card = N → On E S → (N:ℝ)^(2-eps) < (E.card:ℝ) →
    ∃ T ⊆ S, (N:ℝ)^((999:ℝ)/1000) ≤ (T.card:ℝ) ∧ Expands E T ((N:ℝ)^((999:ℝ)/1000)) := by
  let p := (1:ℝ)/10000
  let q := (1999:ℝ)/2000
  have hp : 0 < p := by norm_num [p]
  have hc : 0 < (2:ℝ)^p - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hp)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_scaled_le (999/1000) q (2/(2^p-1)) (by norm_num [q])] with N hN hscale
  intro S E hcard hOn he
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  have hcharge : 2*(N:ℝ)^(999/1000:ℝ) ≤ (N:ℝ)^q*(2^p-1) := by
    apply (div_le_iff₀ hc).mp
    calc 2*(N:ℝ)^(999/1000:ℝ)/(2^p-1) = 2/(2^p-1)*(N:ℝ)^(999/1000:ℝ) := by ring
         _ ≤ _ := hscale
  have hth : (N:ℝ)^q * S.card * (S.card:ℝ)^p < (cut E S S : ℝ) := by
    calc (N:ℝ)^q * S.card * (S.card:ℝ)^p = (N:ℝ)^((q+1)+p) := by
           rw [hcard, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one]
         _ ≤ (N:ℝ)^(2-eps) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eps, q, p])
         _ < _ := he.trans_le (by exact_mod_cast edges_le_internal hOn)
  obtain ⟨T, hT, ht, hex⟩ := seed_of_threshold E S hp (Real.rpow_nonneg N.cast_nonneg q) hcharge hth
  exact ⟨T, hT, (Real.rpow_le_rpow_of_exponent_le hn (by norm_num [q] : 999/1000 ≤ q)).trans ht, hex⟩

end Seed

section Minimizer

/-- For a feasible pair `(U,O)` the parenthesis is exactly the size of the hub
set. Using real subtraction makes each exchange a linear cost comparison. -/
private def regionCost (E : Edges ℕ) (S : Finset ℕ) (h K : ℝ) (U O : Finset ℕ) : ℝ :=
  h * U.card + K * ((S.card : ℝ) - U.card - O.card) + cut E U O

private structure RegionMin (E : Edges ℕ) (S T : Finset ℕ) (h K : ℝ) (U O : Finset ℕ) : Prop where
  us : U ⊆ S
  os : O ⊆ S
  uo : Disjoint U O
  to_ : Disjoint T O
  opt : ∀ A B : Finset ℕ, A ⊆ S → B ⊆ S → Disjoint A B → Disjoint T B →
    regionCost E S h K U O ≤ regionCost E S h K A B

private lemma exists_regionMin (E : Edges ℕ) (S T : Finset ℕ) (h K : ℝ) :
    ∃ U O, RegionMin E S T h K U O := by
  classical
  let pairs := (S.powerset ×ˢ S.powerset).filter fun c => Disjoint c.1 c.2 ∧ Disjoint T c.2
  have mem_pairs (A B : Finset ℕ) : (A,B) ∈ pairs ↔
      (A ⊆ S ∧ B ⊆ S) ∧ Disjoint A B ∧ Disjoint T B := by simp [pairs]
  have hall : (S, ∅) ∈ pairs := (mem_pairs _ _).mpr (by simp)
  obtain ⟨⟨U,O⟩, hm, hmin⟩ := pairs.exists_min_image (fun c => regionCost E S h K c.1 c.2) ⟨_,hall⟩
  obtain ⟨⟨hu, ho⟩, hd, ht⟩ := (mem_pairs U O).mp hm
  exact ⟨U, O, hu, ho, hd, ht, fun A B ha hb hab htb =>
    hmin (A,B) ((mem_pairs A B).mpr ⟨⟨ha, hb⟩, hab, htb⟩)⟩

private lemma card_split {A U : Finset ℕ} (hA : A ⊆ U) :
    (U.card : ℝ) = ((U \ A).card : ℝ) + A.card := by
  exact_mod_cast (Finset.card_sdiff_add_card_eq_card hA).symm

private lemma cut_split (E : Edges ℕ) (V : Finset ℕ) {A U : Finset ℕ} (hA : A ⊆ U) :
    cut E U V = cut E (U \ A) V + cut E A V := by
  simpa only [Finset.sdiff_union_of_subset hA] using
    cut_union_l E V (Finset.sdiff_disjoint : Disjoint (U \ A) A)

variable {E : Edges ℕ} {S T U O : Finset ℕ} {h K : ℝ}

/-- Moving interior vertices to the hub set. -/
private lemma RegionMin.demote_left (m : RegionMin E S T h K U O) {A : Finset ℕ} (hA : A ⊆ U) :
    (cut E A O : ℝ) ≤ (K-h)*A.card := by
  have hm := m.opt (U \ A) O (Finset.sdiff_subset.trans m.us) m.os
    (m.uo.mono_left Finset.sdiff_subset) m.to_
  simp only [regionCost, cut_split E O hA, Nat.cast_add, card_split hA] at hm
  linarith only [hm]

/-- Moving exterior vertices to the hub set. -/
private lemma RegionMin.demote_right (m : RegionMin E S T h K U O) {A : Finset ℕ} (hA : A ⊆ O) :
    (cut E A U : ℝ) ≤ K*A.card := by
  have hm := m.opt U (O \ A) m.us (Finset.sdiff_subset.trans m.os)
    (m.uo.mono_right Finset.sdiff_subset) (m.to_.mono_right Finset.sdiff_subset)
  simp only [regionCost, cut_swap E U O, cut_swap E U (O \ A), cut_split E U hA,
    Nat.cast_add, card_split hA] at hm
  linarith only [hm]

/-- Moving nonseed vertices from the interior to the exterior. -/
private lemma RegionMin.release (m : RegionMin E S T h K U O) {A : Finset ℕ}
    (hA : A ⊆ U) (hta : Disjoint T A) :
    h*A.card + (cut E A O : ℝ) ≤ (cut E A (U \ A) : ℝ) := by
  have hoa : Disjoint O A := m.uo.symm.mono_right hA
  have hm := m.opt (U \ A) (O ∪ A) (Finset.sdiff_subset.trans m.us)
    (Finset.union_subset m.os (hA.trans m.us))
    (Finset.disjoint_union_right.mpr ⟨m.uo.mono_left Finset.sdiff_subset, Finset.sdiff_disjoint⟩)
    (Finset.disjoint_union_right.mpr ⟨m.to_, hta⟩)
  simp only [regionCost, cut_split E O hA, cut_union_r E _ hoa, cut_swap E (U \ A) A,
    Finset.card_union_of_disjoint hoa, Nat.cast_add, card_split hA] at hm
  linarith only [hm]

end Minimizer

section Expansion

/-- Transfer expansion from the seed despite the missing hubs. The cut is
oriented by its intersection with the seed, *not* by its smaller side in `U`. -/
private lemma region_expands {E : Edges ℕ} {T U H : Finset ℕ} {g₀ h g : ℝ}
    (hcover : T ⊆ U ∪ H) (hUH : Disjoint U H) (hseed : Expands E T g₀)
    (hrelease : ∀ D ⊆ U, Disjoint T D → h*D.card ≤ (cut E D (U \ D) : ℝ))
    (hg : 0 ≤ g) (hsmall : 2*g ≤ h) (hg₀ : 2*g ≤ g₀) (hH : 2*(H.card:ℝ) ≤ g₀)
    (hlarge : 4*g*U.card ≤ h*g₀) : Expands E U g := by
  apply expands_of_oriented (fun A => (A ∩ T).card)
  intro A B hd hu horient
  let X := A ∩ T
  let D := A \ X
  have hXA : X ⊆ A := Finset.inter_subset_left
  have hXT : X ⊆ T := Finset.inter_subset_right
  have hAU : A ⊆ U := hu ▸ Finset.subset_union_left
  have hBU : B ⊆ U := hu ▸ Finset.subset_union_right
  have hDU : D ⊆ U := Finset.sdiff_subset.trans hAU
  have hmin : X.card ≤ (T \ X).card := by
    apply horient.trans (Finset.card_le_card ?_)
    intro v hv
    obtain ⟨hvB, hvT⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_sdiff.mpr ⟨hvT, fun hvX => Finset.disjoint_left.mp hd (hXA hvX) hvB⟩
  have hxexp := hseed X hXT
  rw [min_eq_left hmin] at hxexp
  have hrest : T \ X ⊆ B ∪ H := by
    intro v hv
    obtain ⟨hvT, hvX⟩ := Finset.mem_sdiff.mp hv
    have hv := hcover hvT
    rw [← hu] at hv
    simp only [Finset.mem_union] at hv ⊢
    change v ∉ A ∩ T at hvX
    simp only [Finset.mem_inter] at hvX
    tauto
  have hcutX := cut_mono_r E X hrest
  rw [cut_union_r E X (hUH.mono_left hBU)] at hcutX
  have hxloss : (cut E X (T \ X) : ℝ) ≤ (cut E X B : ℝ) + (X.card:ℝ)*H.card := by
    exact_mod_cast hcutX.trans (Nat.add_le_add_left (cut_le_product E X H) _)
  have hxB : g₀/2*X.card ≤ (cut E X B : ℝ) := by
    linarith only [hxexp, hxloss, mul_le_mul_of_nonneg_right hH X.card.cast_nonneg]
  have hacut : cut E A B = cut E D B + cut E X B := cut_split E B hXA
  by_cases hfew : (X.card:ℝ) ≤ h/2
  · -- The nonseed part pays too: at most `|X|` of its neighbors per vertex are on its own side.
    have htd : Disjoint T D := Finset.disjoint_left.mpr fun v hvT hvD =>
      (Finset.mem_sdiff.mp hvD).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hvD).1, hvT⟩)
    have hrestD : U \ D ⊆ B ∪ X := by
      intro v hv
      obtain ⟨hvU, hvD⟩ := Finset.mem_sdiff.mp hv
      rw [← hu, Finset.mem_union] at hvU
      simp only [D, Finset.mem_sdiff] at hvD
      rw [Finset.mem_union]
      tauto
    have hcutD := cut_mono_r E D hrestD
    rw [cut_union_r E D (hd.symm.mono_right hXA)] at hcutD
    have hdloss : (cut E D (U \ D) : ℝ) ≤ (cut E D B : ℝ) + (D.card:ℝ)*X.card := by
      exact_mod_cast hcutD.trans (Nat.add_le_add_left (cut_le_product E D X) _)
    have hdB : g*D.card ≤ (cut E D B : ℝ) := by
      have hh : g + X.card ≤ h := by linarith only [hsmall, hfew]
      linarith only [hrelease D hDU htd, hdloss, mul_le_mul_of_nonneg_right hh D.card.cast_nonneg]
    have hxB' : g*X.card ≤ (cut E X B : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hg₀] : g ≤ g₀/2) X.card.cast_nonneg).trans hxB
    calc g*(min A.card B.card : ℕ) ≤ g*A.card :=
           mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left A.card B.card) hg
         _ = g*D.card + g*X.card := by rw [card_split hXA, mul_add]
         _ ≤ (cut E D B : ℝ) + cut E X B := add_le_add hdB hxB'
         _ = _ := by exact_mod_cast hacut.symm
  · -- A large seed intersection already pays for even a cut of order `|U|`.
    have hminU := (min_le_left A.card B.card).trans (Finset.card_le_card hAU)
    have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hminU) hg
    have h2 := mul_le_mul_of_nonneg_left (le_of_not_ge hfew) (show 0 ≤ g₀ by linarith only [hg, hg₀])
    have h3 : (cut E X B : ℝ) ≤ cut E A B := by rw [hacut, Nat.cast_add]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    linarith only [h1, hlarge, h2, hxB, h3]

end Expansion

/-- The working region `U` and its exceptional exterior vertices `H`. Between
`U` and the ordinary exterior `S \ (U ∪ H)`, the degree bound holds on *both*
sides. The final bound includes neighbors in `H` as well. -/
structure RegionWithHubs (N : ℕ) (S : Finset ℕ) (E : Edges ℕ) (U H : Finset ℕ) : Prop where
  interior_subset : U ⊆ S
  hubs_subset : H ⊆ S \ U
  interior_size : (N:ℝ)^((998:ℝ)/1000) ≤ (U.card:ℝ)
  expands : Expands E U ((N:ℝ)^((98:ℝ)/100))
  hubs_size : (H.card:ℝ) ≤ (N:ℝ)^((995:ℝ)/1000)
  interior_to_outer : ∀ x ∈ U, ((adjIn E x (S \ (U ∪ H))).card:ℝ) ≤ (N:ℝ)^((995:ℝ)/1000)
  outer_to_interior : ∀ x ∈ S \ (U ∪ H), ((adjIn E x U).card:ℝ) ≤ (N:ℝ)^((995:ℝ)/1000)
  boundary : ∀ x ∈ U, (adjIn E x (S \ U)).card ≤ U.card

/-- Optimize starting with any supplied seed. It is covered by the region and
its hubs. We also retain the full cut comparison for releasing a nonseed set. -/
theorem region_of_seed : ∀ᶠ N : ℕ in atTop, ∀ (S T : Finset ℕ) (E : Edges ℕ),
    S.card = N → T ⊆ S → (N:ℝ)^((999:ℝ)/1000) ≤ (T.card:ℝ) →
    Expands E T ((N:ℝ)^((999:ℝ)/1000)) → ∃ U H : Finset ℕ,
      RegionWithHubs N S E U H ∧ T ⊆ U ∪ H ∧ ∀ A ⊆ U \ T,
        (N:ℝ)^((99:ℝ)/100)*A.card + (cut E A (S \ (U ∪ H)) : ℝ) ≤ (cut E A (U \ A) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_scaled_le (995/1000) (998/1000) 2 (by norm_num),
    eventually_scaled_le (998/1000) (999/1000) 2 (by norm_num),
    eventually_scaled_le (98/100) (99/100) 2 (by norm_num),
    eventually_scaled_le (98/100+1) (99/100+999/1000) 4 (by norm_num)] with N hN hKs hsg hgh hprod
  intro S T E hcard hTS hTsize hex
  let K := (N:ℝ)^((995:ℝ)/1000)
  let s₀ := (N:ℝ)^((998:ℝ)/1000)
  let g₀ := (N:ℝ)^((999:ℝ)/1000)
  let h := (N:ℝ)^((99:ℝ)/100)
  let g := (N:ℝ)^((98:ℝ)/100)
  change 2*K ≤ s₀ at hKs
  change 2*s₀ ≤ g₀ at hsg
  change 2*g ≤ h at hgh
  change g₀ ≤ (T.card:ℝ) at hTsize
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans_le hn
  have hK : 0 < K := Real.rpow_pos_of_pos hn0 _
  have hh : 0 ≤ h := Real.rpow_nonneg N.cast_nonneg _
  have hg : 0 ≤ g := Real.rpow_nonneg N.cast_nonneg _
  have hhg₀ : h ≤ g₀ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hprod' : 4*(g*N) ≤ h*g₀ := by simpa only [Real.rpow_add hn0, Real.rpow_one] using hprod
  have hsq : h*S.card = K*K := by
    rw [hcard]
    calc h*N = (N:ℝ)^((99/100:ℝ)+1) := by rw [Real.rpow_add hn0, Real.rpow_one]
         _ = (N:ℝ)^((995/1000:ℝ)+995/1000) := by norm_num
         _ = K*K := Real.rpow_add hn0 _ _
  obtain ⟨U, O, m⟩ := exists_regionMin E S T h K
  let H := S \ (U ∪ O)
  have hHS : H ⊆ S \ U := fun _ hv => Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hv).1, fun hu => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hu)⟩
  have hUH : Disjoint U H := Finset.disjoint_sdiff.mono_right hHS
  have hOH : Disjoint O H := Finset.disjoint_sdiff.mono_left (Finset.subset_union_right (s₁ := U))
  have hcover : T ⊆ U ∪ H := by
    intro v hv
    have hs := hTS hv
    have ho := Finset.disjoint_left.mp m.to_ hv
    simp only [H, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hparts : S \ (U ∪ H) = O ∧ S \ U = O ∪ H := by
    constructor <;> ext x <;> (
      have ho : x ∈ O → x ∈ S ∧ x ∉ U := fun hx => ⟨m.os hx, Finset.disjoint_left.mp m.uo.symm hx⟩
      simp only [H, Finset.mem_sdiff, Finset.mem_union]
      tauto)
  -- Compare the optimum with putting all vertices in the interior.
  have hcomp := m.opt S ∅ (by rfl) (Finset.empty_subset _) (by simp) (by simp)
  have hpart := card_split (Finset.union_subset m.us m.os)
  change (S.card:ℝ) = H.card + ((U ∪ O).card:ℝ) at hpart
  rw [Finset.card_union_of_disjoint m.uo, Nat.cast_add] at hpart
  have hcardH : (S.card:ℝ) - U.card - O.card = H.card := by linarith only [hpart]
  have hbudget : h*U.card + K*H.card + (cut E U O : ℝ) ≤ h*S.card := by
    simpa [regionCost, hcardH, cut, adjIn] using hcomp
  have hHK : (H.card:ℝ) ≤ K := by
    apply (mul_le_mul_iff_right₀ hK).mp
    rw [hsq] at hbudget
    linarith only [hbudget, mul_nonneg hh U.card.cast_nonneg, (cut E U O).cast_nonneg (α := ℝ)]
  have hTcap : (T.card:ℝ) ≤ (U.card:ℝ) + H.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hsU : s₀ ≤ (U.card:ℝ) := by linarith only [hTsize, hTcap, hHK, hKs, hsg, hK.le]
  have hlarge : 4*g*U.card ≤ h*g₀ := by
    have huN : (U.card:ℝ) ≤ N := by exact_mod_cast (Finset.card_le_card m.us).trans_eq hcard
    linarith only [mul_le_mul_of_nonneg_left huN (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hg), hprod']
  have hUE : Expands E U g := region_expands hcover hUH hex
    (fun A ha hta => (le_add_of_nonneg_right (Nat.cast_nonneg (cut E A O))).trans (m.release ha hta))
    hg hgh (hgh.trans hhg₀) (by linarith only [hHK, hKs, hsg, hK.le]) hlarge
  have huO (x : ℕ) (hx : x ∈ U) : ((adjIn E x O).card:ℝ) ≤ K := by
    have hx' := m.demote_left (Finset.singleton_subset_iff.mpr hx)
    simp only [cut, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at hx'
    linarith only [hx', hh]
  have hoU (x : ℕ) (hx : x ∈ O) : ((adjIn E x U).card:ℝ) ≤ K := by
    simpa only [cut, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one] using
      m.demote_right (Finset.singleton_subset_iff.mpr hx)
  refine ⟨U, H, ⟨m.us, hHS, hsU, hUE, hHK, ?_, ?_, ?_⟩, hcover, ?_⟩
  · rwa [hparts.1]
  · rwa [hparts.1]
  · intro x hx
    have hadd := cut_union_r E {x} hOH
    simp only [cut, Finset.sum_singleton] at hadd
    rw [hparts.2, hadd]
    have hhx : ((adjIn E x H).card:ℝ) ≤ H.card := by exact_mod_cast Finset.card_filter_le H _
    exact_mod_cast (show ((adjIn E x O).card:ℝ) + (adjIn E x H).card ≤ U.card by
      linarith only [huO x hx, hhx, hHK, hKs, hsU])
  · intro A ha
    rw [hparts.1]
    exact m.release (ha.trans Finset.sdiff_subset) (Finset.disjoint_sdiff.mono_right ha)

/-- Dense region extraction retaining the exceptional set and both ordinary
exterior degree bounds. -/
theorem dense_region_with_hubs : ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (E : Edges ℕ),
    S.card = N → On E S → (N:ℝ)^(2-eps) < (E.card:ℝ) →
    ∃ U H : Finset ℕ, RegionWithHubs N S E U H := by
  filter_upwards [dense_seed, region_of_seed] with N hseed hregion
  intro S E hN hon he
  obtain ⟨T, hT, ht, hex⟩ := hseed S E hN hon he
  obtain ⟨U, H, hU, _⟩ := hregion S T E hN hT ht hex
  exact ⟨U, H, hU⟩

/-- The working region alone, with a boundary degree bound on every interior vertex. -/
theorem dense_region : ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (E : Edges ℕ),
    S.card = N → On E S → (N:ℝ)^(2-eps) < (E.card:ℝ) → ∃ U : Finset ℕ,
      U ⊆ S ∧ (N:ℝ)^((998:ℝ)/1000) ≤ (U.card:ℝ) ∧ Expands E U ((N:ℝ)^((98:ℝ)/100)) ∧
      ∀ x ∈ U, (adjIn E x (S \ U)).card ≤ U.card := by
  filter_upwards [dense_region_with_hubs] with N hr
  intro S E hN hon he
  obtain ⟨U, H, hU⟩ := hr S E hN hon he
  exact ⟨U, hU.interior_subset, hU.interior_size, hU.expands, hU.boundary⟩

end EG
