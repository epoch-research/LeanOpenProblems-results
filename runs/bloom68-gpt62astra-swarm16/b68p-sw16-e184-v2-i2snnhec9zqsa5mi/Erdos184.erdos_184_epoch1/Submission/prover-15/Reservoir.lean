import FormalConjecturesUtil

/-! Finite reservoir sampling with simultaneous quotas, by counting colorings. -/
namespace Erdos184.Reservoir
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Colors : Type} [Fintype Colors] [DecidableEq Colors]

private def fixedOn (U : Finset V) (c : Colors) : Finset (V → Colors) :=
  Fintype.piFinset fun v ↦ if v ∈ U then {c} else univ

private lemma mem_fixedOn {U : Finset V} {c : Colors} {f : V → Colors} :
    f ∈ fixedOn U c ↔ ∀ v ∈ U, f v = c := by
  simp only [fixedOn, Fintype.mem_piFinset]
  constructor
  · intro h v hv
    simpa [hv] using h v
  · intro h v
    split_ifs with hv
    · simpa using h v hv
    · simp

private lemma card_fixedOn (U : Finset V) (c : Colors) (hC : Fintype.card Colors = 2^16) :
    (fixedOn U c).card = (2^16)^(Fintype.card V - U.card) := by
  rw [fixedOn, Fintype.card_piFinset]
  simp only [apply_ite card, card_singleton, card_univ, hC]
  rw [Finset.prod_ite]
  simp [← Finset.compl_eq_univ_sdiff, ← Finset.sdiff_eq_filter, Finset.card_compl]

private def bad (B : Finset V) (c : Colors) (t : ℕ) : Finset (V → Colors) :=
  univ.filter fun f ↦ B.card / 8 + t < (B.filter fun v ↦ f v = c).card

private lemma bad_bound (B : Finset V) (c : Colors) (t : ℕ) (hC : Fintype.card Colors = 2^16) :
    2^t * (bad B c t).card ≤ (2^16)^(Fintype.card V) := by
  let k := B.card / 8 + t + 1
  have hs : bad B c t ⊆ (B.powersetCard k).biUnion (fun U ↦ fixedOn U c) := by
    intro f hf
    have hk : k ≤ (B.filter fun v ↦ f v = c).card := (mem_filter.mp hf).2
    obtain ⟨U, hU, hUk⟩ := exists_subset_card_eq hk
    apply mem_biUnion.mpr
    exact ⟨U, mem_powersetCard.mpr ⟨hU.trans (filter_subset _ _), hUk⟩,
      mem_fixedOn.mpr fun v hv ↦ (mem_filter.mp (hU hv)).2⟩
  by_cases hk : k ≤ Fintype.card V
  · have hUB : (B.powersetCard k).card ≤ 2^B.card := by
      rw [← card_powerset]
      exact card_le_card fun U h ↦ mem_powerset.mpr (mem_powersetCard.mp h).1
    calc
      2^t * (bad B c t).card ≤
          2^t * (∑ U ∈ B.powersetCard k, (fixedOn U c).card) :=
        Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
      _ = 2^t * ((B.powersetCard k).card * (2^16)^(Fintype.card V - k)) := by
        congr 1
        trans ∑ _ ∈ B.powersetCard k, (2^16)^(Fintype.card V - k)
        · apply sum_congr rfl
          intro U hU
          simp [card_fixedOn _ _ hC, (mem_powersetCard.mp hU).2]
        · simp
      _ ≤ 2^t * (2^B.card * (2^16)^(Fintype.card V - k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hUB)
      _ ≤ _ := by
        simp only [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        dsimp [k] at *
        omega
  · have hzero : bad B c t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨U,hU,_⟩ := mem_biUnion.mp (hs hf)
      exact hk ((mem_powersetCard.mp hU).2 ▸ card_le_univ U)
    simp [hzero]

private theorem exists_sample_aux [Nonempty Colors] (hC : Fintype.card Colors = 2^16) (S : Finset V) (T : Finset (Finset V)) (t : ℕ)
    (ht : 2^16 * T.card < 2^t) :
    ∃ A ⊆ S, S.card ≤ 2^16 * A.card ∧ ∀ B ∈ T, (A ∩ B).card ≤ B.card / 8 + t := by
  classical
  let I := (univ : Finset Colors) ×ˢ T
  let F := I.biUnion fun p ↦ bad p.2 p.1 t
  have hsub (B : Finset V) (hB : B ∈ T) (c : Colors) : bad B c t ⊆ F := by
    have hi : (c,B) ∈ I := by simp only [I, mem_product, mem_univ, hB, and_self]
    exact Finset.subset_biUnion_of_mem (fun p : Colors × Finset V ↦ bad p.2 p.1 t) hi
  have hsum : 2^t * F.card ≤ I.card * (2^16)^(Fintype.card V) := by
    calc
      _ ≤ 2^t * (∑ p ∈ I, (bad p.2 p.1 t).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ I, 2^t * (bad p.2 p.1 t).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _p ∈ I, (2^16)^(Fintype.card V) := sum_le_sum fun p _ ↦ bad_bound _ _ _ hC
      _ = _ := by simp
  have hc : F.card < (univ : Finset (V → Colors)).card := by
    have hI : I.card < 2^t := by simpa [I, hC] using ht
    have hpos : 0 < (2^16:ℕ)^Fintype.card V := by positivity
    have hlt := hsum.trans_lt (Nat.mul_lt_mul_of_pos_right hI hpos)
    simpa [hC, Fintype.card_fun] using Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hgood (B : Finset V) (hB : B ∈ T) (c : Colors) :
      (B.filter fun v ↦ f v = c).card ≤ B.card / 8 + t := by
    by_contra! h
    have hh : f ∈ bad B c t := by simpa only [bad, mem_filter, mem_univ, true_and] using h
    exact hf (hsub _ hB c hh)
  let A (c : Colors) := S.filter fun v ↦ f v = c
  obtain ⟨c, -, hmax⟩ := (Finset.univ : Finset Colors).exists_max_image (fun c ↦ (A c).card) univ_nonempty
  refine ⟨A c, filter_subset _ _, ?_, fun B hB ↦ ?_⟩
  · calc
      S.card = ∑ i, (A i).card := Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
      _ ≤ ∑ _i : Colors, (A c).card := sum_le_sum hmax
      _ = _ := by simp [hC]
  · exact (card_le_card fun v hv ↦ mem_filter.mpr ⟨(mem_inter.mp hv).2,
      (mem_filter.mp (mem_inter.mp hv).1).2⟩).trans (hgood B hB c)

theorem exists_sample (S : Finset V) (T : Finset (Finset V)) (t : ℕ)
    (ht : 2^16 * T.card < 2^t) :
    ∃ A ⊆ S, S.card ≤ 2^16 * A.card ∧ ∀ B ∈ T, (A ∩ B).card ≤ B.card / 8 + t :=
  exists_sample_aux (Colors := Fin (2^16)) (Fintype.card_fin _) S T t ht

private lemma layer_sum (S : Finset V) (w : V → ℕ) {m : ℕ} (hw : ∀ v, w v ≤ m) :
    (∑ j ∈ range m, (S.filter (j < w ·)).card) = ∑ v ∈ S, w v := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← Finset.card_filter]
  suffices h : (range m).filter (· < w v) = range (w v) by simp [h]
  ext j
  simp only [mem_filter, mem_range, and_iff_right_iff_imp]
  exact (lt_of_lt_of_le · (hw v))

/-- Simultaneous samples for common-neighbor counts (weights 0 or 1) and degree weights of bridge families. -/
theorem exists_weighted_sample {ι : Type*} (S : Finset V) (s : Finset ι)
    (w : ι → V → ℕ) (m : ι → ℕ) (t : ℕ) (hm : ∀ i ∈ s, ∀ v, w i v ≤ m i)
    (ht : 2^16 * (∑ i ∈ s, m i) < 2^t) :
    ∃ A ⊆ S, S.card ≤ 2^16 * A.card ∧
        ∀ i ∈ s, 8 * (∑ v ∈ A, w i v) ≤ (∑ v, w i v) + m i * (8*t) := by
  classical
  let B (i : ι) (j : ℕ) : Finset V := univ.filter (j < w i ·)
  let T := s.biUnion fun i ↦ (range (m i)).image (B i)
  have hsize : T.card ≤ ∑ i ∈ s, m i := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    exact card_image_le.trans (le_of_eq (card_range _))
  obtain ⟨A,hAS,hA,quota⟩ := exists_sample S T t ((Nat.mul_le_mul_left _ hsize).trans_lt ht)
  refine ⟨A,hAS,hA,fun i hi ↦ ?_⟩
  have hq (j : ℕ) (hj : j ∈ range (m i)) :
      8 * (A.filter (j < w i ·)).card ≤ (B i j).card + 8*t := by
    have h := quota _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem (B i) hj⟩)
    simp only [B, inter_filter, inter_univ] at h
    change 8 * (A.filter (j < w i ·)).card ≤ (univ.filter (j < w i ·)).card + 8*t
    omega
  calc
    8 * (∑ v ∈ A, w i v) = ∑ j ∈ range (m i), 8 * (A.filter (j < w i ·)).card := by
      rw [← Finset.mul_sum, layer_sum _ _ (hm i hi)]
    _ ≤ ∑ j ∈ range (m i), ((B i j).card + 8*t) := sum_le_sum hq
    _ = _ := by simp [B, Finset.sum_add_distrib, layer_sum _ _ (hm i hi)]

end Erdos184.Reservoir