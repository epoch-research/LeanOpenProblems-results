import Submission.Proof713.Rich713.Defs

/-!
# Disjoint pools with thick primary fibers

Count global colorings of the tags, then prune the retained corners by
charging each deleted thin fiber to its primary label.
-/

open SimpleGraph Finset Filter Function Erdos713.Seq
open scoped Classical

noncomputable section
namespace Erdos713.Rich

section Coloring
variable {V : Type*} [Fintype V]

/-- Prescribing colors on an embedded pattern fixes exactly those coordinates. -/
private lemma count_extensions {J : Type*} [Fintype J] (e : J ↪ V) (f : J → Fin 3) :
    (univ.filter (fun c : V → Fin 3 => ∀ j, c (e j) = f j)).card * 3 ^ Fintype.card J =
      Fintype.card (V → Fin 3) := by
  let s := univ.map e
  let c₀ : V → Fin 3 := extend e f (fun _ => 0)
  let allowed (v : V) : Finset (Fin 3) := if v ∈ sᶜ then univ else {c₀ v}
  have hs (j : J) : e j ∈ s := mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hpi : (univ.filter (fun c : V → Fin 3 => ∀ j, c (e j) = f j)) =
      Fintype.piFinset allowed := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc v
      by_cases hv : v ∈ s
      · obtain ⟨j, -, rfl⟩ := mem_map.mp hv
        simp [allowed, hs, c₀, e.injective.extend_apply, hc]
      · simp [allowed, hv]
    · intro hc j
      simpa [allowed, hs, c₀, e.injective.extend_apply] using hc (e j)
  have hcard : (Fintype.piFinset allowed).card = 3 ^ sᶜ.card := calc
    _ = ∏ v, (allowed v).card := Fintype.card_piFinset _
    _ = ∏ v, (if v ∈ sᶜ then 3 else 1) := Fintype.prod_congr _ _ fun v => by
      by_cases hv : v ∈ s <;> simp [allowed, hv]
    _ = _ := by rw [Fintype.prod_ite_mem sᶜ (fun _ => 3)]; simp
  have hsCard : s.card = Fintype.card J := by simp [s]
  rw [hpi, hcard, ← hsCard, ← pow_add, card_compl_add_card, Fintype.card_fun, Fintype.card_fin]

/-- Double-count corner/coloring pairs. One common coloring works for at least
`3⁻²¹` of the corners, not just for a separately colored copy of each corner. -/
private lemma choose_coloring (R : Finset V) (z : I → Fin 3 → V → V)
    (hinj : ∀ p ∈ R, Injective (fun u : I × Fin 3 => z u.1 u.2 p)) :
    ∃ c : V → Fin 3, R.card ≤
      (R.filter (fun p => ∀ u : I × Fin 3, c (z u.1 u.2 p) = u.2)).card * 3 ^ 21 := by
  let hit (p : V) (c : V → Fin 3) := ∀ u : I × Fin 3, c (z u.1 u.2 p) = u.2
  have hcount (p) (hp : p ∈ R) : (univ.filter (hit p)).card * 3 ^ 21 = Fintype.card (V → Fin 3) := by
    let e : (I × Fin 3) ↪ V := ⟨_, hinj p hp⟩
    simpa [hit, e, I] using count_extensions e Prod.snd
  have hsum : (∑ c : V → Fin 3, (R.filter (fun p => hit p c)).card * 3 ^ 21) =
      ∑ _c : V → Fin 3, R.card := calc
    _ = (∑ p ∈ R, (univ.filter (hit p)).card) * 3 ^ 21 := by
      rw [← sum_mul]; congr 1
      exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hit).symm
    _ = ∑ _p ∈ R, Fintype.card (V → Fin 3) := by rw [sum_mul]; exact sum_congr rfl hcount
    _ = _ := by simp [Nat.mul_comm]
  obtain ⟨c, -, hc⟩ := exists_le_of_sum_le univ_nonempty hsum.ge
  exact ⟨c, hc⟩

/-- Build the net before peeling. `Raw.own` separates different anchors, and
color separates the three tags at the same anchor even across different corners. -/
private lemma colored_net {G : SimpleGraph V} {T : ℕ} (A : Raw G T) :
    ∃ B : Net G T, A.R.card ≤ B.R.card * 3 ^ 21 := by
  let triple (p : V) (hp : p ∈ A.R) (i : I) : Fin 3 ↪ common G (A.a i) p :=
    Classical.choice <| Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe, cd] using A.many p hp i)
  let z (i : I) (k : Fin 3) (p : V) : V :=
    if hp : p ∈ A.R then (triple p hp i k).val else p
  have hz (p) (hp : p ∈ A.R) (i) (k) : z i k p ∈ common G (A.a i) p := by
    simpa only [z, dif_pos hp] using (triple p hp i k).property
  have coord {p q} (hp : p ∈ A.R) (hq : q ∈ A.R) {i j k l} (he : z i k p = z j l q) : i = j := by
    by_contra hij
    apply A.own p hp i j hij _ (hz p hp i k)
    rw [he]
    exact (mem_common.mp (hz q hq j l)).1
  have hinj (p) (hp : p ∈ A.R) : Injective (fun u : I × Fin 3 => z u.1 u.2 p) := by
    rintro ⟨i, k⟩ ⟨j, l⟩ he
    change z i k p = z j l p at he
    obtain rfl := coord hp hp he
    have hkl : k = l := (triple p hp i).injective (Subtype.ext (by simpa only [z, dif_pos hp] using he))
    rw [hkl]
  obtain ⟨c, hc⟩ := choose_coloring A.R z hinj
  let R := A.R.filter fun p => ∀ u : I × Fin 3, c (z u.1 u.2 p) = u.2
  have sub : R ⊆ A.R := filter_subset _ _
  have color {p} (hp : p ∈ R) (i k) : c (z i k p) = k := (mem_filter.mp hp).2 (i, k)
  refine ⟨{ a := A.a, R := R, z := z, point_ne := fun p hp => A.point_ne p (sub hp),
            tag_ne_a := ?_, tag_ne_R := ?_, anchor_adj := ?_, corner_adj := ?_, pool := ?_, cap := ?_ }, hc⟩
  · intro p hp i j k he
    apply A.not_flag p (sub hp) j
    rw [← he]
    exact (mem_common.mp (hz p (sub hp) i k)).2.symm
  · intro p hp i k htag
    exact A.not_flag _ (sub htag) i (mem_common.mp (hz p (sub hp) i k)).1
  · exact fun p hp i k => (mem_common.mp (hz p (sub hp) i k)).1
  · exact fun p hp i k => (mem_common.mp (hz p (sub hp) i k)).2
  · intro p hp q hq i j k l he
    exact ⟨coord (sub hp) (sub hq) he, (color hp i k).symm.trans ((congrArg c he).trans (color hq j l))⟩
  · intro i j hij k l r s
    let F := R.filter fun p => z i k p = r ∧ z j l p = s
    change F.card ≤ T
    obtain hF | ⟨p, hp⟩ := F.eq_empty_or_nonempty
    · simp [hF]
    · obtain ⟨hp, hr, hs⟩ := mem_filter.mp hp
      have hcap := A.cap p (sub hp) i j hij _ (hz p (sub hp) i k) _ (hz p (sub hp) j l)
      rw [hr, hs] at hcap
      apply le_trans (card_le_card (t := common G r s) ?_) hcap
      intro q hq
      obtain ⟨hq, hqr, hqs⟩ := mem_filter.mp hq
      rw [← hqr, ← hqs]
      exact mem_common.mpr ⟨(mem_common.mp (hz q (sub hq) i k)).2.symm,
        (mem_common.mp (hz q (sub hq) j l)).2.symm⟩

end Coloring

section Pruning
variable {V : Type*} {G : SimpleGraph V} {T : ℕ}

private def restrictNet (B : Net G T) (S : Finset V) (hS : S ⊆ B.R) : Net G T where
  a := B.a
  R := S
  z := B.z
  point_ne p hp := B.point_ne p (hS hp)
  tag_ne_a p hp := B.tag_ne_a p (hS hp)
  tag_ne_R p hp i k h := B.tag_ne_R p (hS hp) i k (hS h)
  anchor_adj p hp := B.anchor_adj p (hS hp)
  corner_adj p hp := B.corner_adj p (hS hp)
  pool p hp q hq := B.pool p (hS hp) q (hS hq)
  cap i j hij k l r s := (card_le_card (filter_subset_filter _ hS)).trans (B.cap i j hij k l r s)

/-- Maximize `live corners - t * allowed labels`. If a used label has fewer
than `t` live corners in its fiber, deleting it strictly improves the score.
`pool` ensures a label cannot simultaneously be used at a different coordinate. -/
private lemma peel [DecidableEq V] (B : Net G T) (L : Finset V)
    (hL : ∀ p ∈ B.R, ∀ i, B.z i 0 p ∈ L) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S ⊆ B.R, (B.R.card : ℝ) - t * L.card ≤ S.card ∧
      ∀ i p, p ∈ S → t ≤ ((S.filter fun q => B.z i 0 q = B.z i 0 p).card : ℝ) := by
  let live (D : Finset V) := B.R.filter fun p => ∀ i, B.z i 0 p ∈ D
  let score (D : Finset V) : ℝ := (live D).card - t * D.card
  obtain ⟨D, hD, hmax⟩ := exists_max_image L.powerset score ⟨L, mem_powerset.mpr Subset.rfl⟩
  have hstart : live L = B.R := filter_true_of_mem hL
  refine ⟨live D, filter_subset _ _, ?_, ?_⟩
  · have h := hmax L (mem_powerset.mpr Subset.rfl)
    dsimp only [score] at h
    rw [hstart] at h
    exact h.trans (sub_le_self _ (mul_nonneg ht (Nat.cast_nonneg _)))
  · intro i p hp
    let v := B.z i 0 p
    have hv : v ∈ D := (mem_filter.mp hp).2 i
    have herase : live (D.erase v) = (live D).filter fun q => B.z i 0 q ≠ v := by
      ext q
      simp only [live, mem_filter, mem_erase]
      constructor
      · rintro ⟨hq, hall⟩
        exact ⟨⟨hq, fun j => (hall j).2⟩, (hall i).1⟩
      · rintro ⟨⟨hq, hall⟩, hqi⟩
        refine ⟨hq, fun j => ⟨?_, hall j⟩⟩
        intro he
        obtain rfl : j = i := (B.pool q hq p (mem_filter.mp hp).1 j i 0 0 he).1
        exact hqi he
    have hsplit : (((live D).filter fun q => B.z i 0 q = v).card : ℝ) +
        (live (D.erase v)).card = (live D).card := by
      rw [herase]
      exact_mod_cast card_filter_add_card_filter_not (s := live D) (fun q => B.z i 0 q = v)
    have hcardD : ((D.erase v).card : ℝ) + 1 = D.card := by exact_mod_cast card_erase_add_one hv
    have h := hmax (D.erase v) (mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hD)))
    dsimp only [score] at h
    rw [← hcardD] at h
    change t ≤ (((live D).filter fun q => B.z i 0 q = v).card : ℝ)
    linarith only [h, hsplit]

end Pruning

/-- From a positive density of raw corners, obtain a nonempty net in which
all occupied primary fibers have size at least `τ √n`. The same `τ` works for
every cap `T`. -/
theorem pools {M δ : ℝ} (hM : 0 < M) (hd : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (T : ℕ) (A : Raw G T),
      (∀ x, ((nbr G x).card : ℝ) ≤ M * Real.sqrt n) → δ * n ≤ (A.R.card : ℝ) →
      ∃ B : Net G T, B.R.Nonempty ∧ ∀ i p, p ∈ B.R →
        τ * Real.sqrt n ≤ ((B.R.filter fun x => B.z i 0 x = B.z i 0 p).card : ℝ) := by
  let d : ℝ := δ / 3 ^ 21
  let τ : ℝ := d / (14 * M)
  have hd' : 0 < d := div_pos hd (by positivity)
  have ht : 0 < τ := div_pos hd' (by positivity)
  refine ⟨τ, ht, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  intro G T A hdeg hraw
  obtain ⟨C, hC⟩ := colored_net A
  have hsize : d * n ≤ (C.R.card : ℝ) := calc
    _ = (δ * n) / 3 ^ 21 := by dsimp [d]; ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).2 (hraw.trans (by exact_mod_cast hC))
  let L := univ.biUnion fun i : I => nbr G (C.a i)
  have hL : ∀ p ∈ C.R, ∀ i, C.z i 0 p ∈ L := fun p hp i =>
    mem_biUnion.mpr ⟨i, mem_univ _, mem_nbr.mpr (C.anchor_adj p hp i 0)⟩
  have hlabels : (L.card : ℝ) ≤ 7 * (M * Real.sqrt n) := calc
    _ ≤ ∑ i : I, ((nbr G (C.a i)).card : ℝ) := by
      exact_mod_cast card_biUnion_le (s := univ) (t := fun i : I => nbr G (C.a i))
    _ ≤ ∑ _i : I, M * Real.sqrt n := sum_le_sum fun i _ => hdeg (C.a i)
    _ = _ := by simp [I, nsmul_eq_mul]
  have hcost : (τ * Real.sqrt n) * L.card ≤ (d / 2) * n := calc
    _ ≤ (τ * Real.sqrt n) * (7 * (M * Real.sqrt n)) := mul_le_mul_of_nonneg_left hlabels (by positivity)
    _ = ((τ * (14 * M)) / 2) * (Real.sqrt n) ^ 2 := by ring
    _ = _ := by rw [show τ * (14 * M) = d from div_mul_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
  obtain ⟨S, hS, hretain, hthick⟩ := peel C L hL (t := τ * Real.sqrt n) (by positivity)
  refine ⟨restrictNet C S hS, ?_, ?_⟩
  · change S.Nonempty
    apply card_pos.mp
    have hpos : 0 < d * (n : ℝ) := mul_pos hd' (by exact_mod_cast hn)
    have hScard : 0 < (S.card : ℝ) := by linarith only [hretain, hcost, hsize, hpos]
    exact_mod_cast hScard
  · intro i p hp
    convert hthick i p hp using 3
    exact filter_congr_decidable _ _ _

end Erdos713.Rich
