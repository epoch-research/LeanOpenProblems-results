import Submission.E713.PortProbeCount

/-! # Finite budgets for the total number of matched separator pairs

All rate, near-set, and degree constants are explicit parameters. The statements
remain valid in the presence of isolated labels and for an empty host. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem MatchingFamily.card_le_C (P : MatchingFamily G) (y z : V) : (P.M y z).card ≤ C G y z := by
  apply card_le_card_of_injOn (t := matchCommon G y z) Prod.fst
  · intro p hp
    obtain ⟨_,_,hya,hza,_,_,_⟩ := P.spec hp
    exact mem_matchCommon.mpr ⟨hya,hza⟩
  · intro p hp q hq he
    exact P.unique hp hq (Or.inl he)

theorem probe_C_le_degree (G : SimpleGraph V) (u v : V) : C G u v ≤ G.degree u :=
  card_le_card inter_subset_left

/-- On a retained primary and one matched pair, at most three labels are lost for
freshness and at most `2*B` more to the two secondary-near screens. -/
theorem probeRoots_many (P : MatchingFamily G) {t B : ℕ} {bad : V → Finset V}
    (hbad : ∀ v, (bad v).card ≤ B) (hcut : ∀ v x, v ≠ x → x ∉ bad v → C G v x ≤ t)
    {lo : ℝ} (hd : ∀ v, G.degree v = 0 ∨ lo ≤ (G.degree v : ℝ))
    {y z a b : V} (hp : (a,b) ∈ P.M y z) (hyz : C G y z ≤ t) :
    lo - 3 - 2*B ≤ ((probeRoots P t y z a b).card : ℝ) := by
  classical
  let W := [y,a,b].toFinset ∪ (bad a ∪ bad b)
  have hW : W.card ≤ 3 + 2*B := by
    have h1 := card_union_le [y,a,b].toFinset (bad a ∪ bad b)
    have h2 := card_union_le (bad a) (bad b)
    have h3 : [y,a,b].toFinset.card ≤ 3 := List.toFinset_card_le _
    have := hbad a
    have := hbad b
    dsimp only [W]
    omega
  have inc : G.neighborFinset z \ W ⊆ probeRoots P t y z a b := by
    intro x hx
    obtain ⟨hxn,hnot⟩ := mem_sdiff.mp hx
    obtain ⟨⟨hxy,hxa,hxb⟩,hna,hnb⟩ :
        (x ≠ y ∧ x ≠ a ∧ x ≠ b) ∧ x ∉ bad a ∧ x ∉ bad b := by
      simpa only [W,mem_union,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,not_or] using hnot
    exact mem_filter.mpr ⟨mem_univ _,⟨hp,((G.mem_neighborFinset ..).mp hxn).symm,hxy,hxa,hxb⟩,
      hyz,hcut _ _ hxa.symm hna,hcut _ _ hxb.symm hnb⟩
  have he : G.degree z ≤ (G.neighborFinset z \ W).card + W.card := card_le_card_sdiff_add_card
  have H : G.degree z ≤ (probeRoots P t y z a b).card + (3+2*B) :=
    he.trans (Nat.add_le_add (card_le_card inc) hW)
  obtain ⟨_,_,_,hza,_,_,_⟩ := P.spec hp
  have hlo := (hd z).resolve_left ((G.degree_pos_iff_exists_adj _).mpr ⟨_,hza⟩).ne'
  have H' : (G.degree z : ℝ) ≤ (probeRoots P t y z a b).card + (3+2*(B : ℝ)) := by exact_mod_cast H
  linarith

/-- Lower budget for unrestricted probes spent by a family. -/
theorem match_le_probeTotal (P : MatchingFamily G) (t : ℕ) {lo : ℝ}
    (hlo : ∀ v, G.degree v = 0 ∨ lo ≤ (G.degree v : ℝ)) (ht : ∀ v, G.degree v ≤ t) :
    (lo-3)*P.mass ≤ (probeTotal P t : ℝ) := by
  classical
  have hC (v x : V) := (probe_C_le_degree G v x).trans (ht v)
  have hloc {y z a b : V} (hp : (a,b) ∈ P.M y z) :
      lo-3 ≤ ((probeRoots P t y z a b).card : ℝ) := by
    simpa only [Nat.cast_zero,mul_zero,sub_zero] using
      (probeRoots_many P (B := 0) (bad := fun _ => ∅) (by simp) (fun v x _ _ => hC v x) hlo hp (hC y z))
  calc
    _ = ∑ yz ∈ (univ : Finset V).offDiag, ∑ _ ∈ P.M yz.1 yz.2, (lo-3) := by
      simp only [MatchingFamily.mass,Nat.cast_sum,mul_sum,sum_const,nsmul_eq_mul]
      apply sum_congr rfl
      intro _ _; ring
    _ ≤ ∑ yz ∈ (univ : Finset V).offDiag, ∑ ab ∈ P.M yz.1 yz.2,
        ((probeRoots P t yz.1 yz.2 ab.1 ab.2).card : ℝ) := by
      exact sum_le_sum fun yz _ => sum_le_sum fun ab hab => hloc hab
    _ ≤ _ := by exact_mod_cast probeRootSum_le P t

/-- Coarse matched-pair budget with no near-neighbor or codegree hypothesis. -/
theorem probe_budget_crude (P : MatchingFamily G) {L lo hi : ℝ}
    (hL : 0 ≤ L) (hhi : 0 ≤ hi) (hher : HereditaryBound G L) (hreg : SemiRegular G lo hi) :
    (lo-3)*P.mass ≤ 3*taboo*hi*(Fintype.card V : ℝ)^2 +
      arcCount G*(L*(2*hi)*Real.sqrt (2*hi)) := by
  have h := (match_le_probeTotal P ⌊hi⌋₊ hreg.1 (fun v => Nat.le_floor (hreg.2 v))).trans
    (probeTotal_le P _ hL hher hreg.2)
  exact h.trans (by gcongr; exact Nat.floor_le hhi)

/-- Near ordered primaries, where the primary matching is to be discarded in its entirety. -/
def probeNearPrimaries (G : SimpleGraph V) (t : ℕ) : Finset (V×V) :=
  (univ : Finset V).offDiag.filter fun q => q.2 ∈ nearF G q.1 t

theorem card_probeNearPrimaries_le (G : SimpleGraph V) (t B : ℕ)
    (hnear : ∀ v, (nearF G v t).card ≤ B) : (probeNearPrimaries G t).card ≤ Fintype.card V * B := by
  classical
  have h : (probeNearPrimaries G t).card ≤ B*(univ : Finset V).card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _) B
    intro y _
    refine (card_le_card_of_injOn (t := nearF G y t) Prod.snd ?_ ?_).trans (hnear y)
    · intro q hq
      obtain ⟨h,rfl⟩ := mem_filter.mp hq
      exact (mem_filter.mp h).2
    · intro q hq r hr he
      exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm) he
  simpa only [card_univ,mul_comm B] using h

/-- The matched mass discarded on near ordered primaries costs only `n*B*hi`. -/
theorem matched_near_primaries_le (P : MatchingFamily G) {t B : ℕ} {hi : ℝ}
    (hhi : 0 ≤ hi) (hd : ∀ v, (G.degree v : ℝ) ≤ hi) (hnear : ∀ v, (nearF G v t).card ≤ B) :
    (∑ q ∈ probeNearPrimaries G t, ((P.M q.1 q.2).card : ℝ)) ≤ Fintype.card V*(B : ℝ)*hi := by
  have hM (q : V×V) : ((P.M q.1 q.2).card : ℝ) ≤ hi :=
    (Nat.cast_le.mpr ((P.card_le_C ..).trans (probe_C_le_degree ..))).trans (hd _)
  have hs := sum_le_card_nsmul (probeNearPrimaries G t) (fun q => ((P.M q.1 q.2).card : ℝ))
    hi (fun q _ => hM q)
  rw [nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_probeNearPrimaries_le G t B hnear) hhi)

/-- Lower budget after all three cutoffs, including the cost of losing entire
near primaries. For the other primaries the near secondaries and freshness together
delete at most `2*B+3` choices of `x` per matched pair. -/
theorem match_le_screened_probes (P : MatchingFamily G) {t B : ℕ} {lo hi : ℝ}
    (hhi : 0 ≤ hi) (hreg : SemiRegular G lo hi) (hnear : ∀ v, (nearF G v t).card ≤ B) :
    (lo-3-2*B)*P.mass ≤ Fintype.card V*(B : ℝ)*hi^2 + probeTotal P t := by
  classical
  let D := (univ : Finset V).offDiag
  let k : ℝ := lo-3-2*B
  let r (q : V×V) : ℝ := ∑ ab ∈ P.M q.1 q.2, ((probeRoots P t q.1 q.2 ab.1 ab.2).card : ℝ)
  let w (q : V×V) : ℝ := k*(P.M q.1 q.2).card
  have hcut (v x : V) (hne : v ≠ x) (hn : x ∉ nearF G v t) : C G v x ≤ t :=
    (lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨mem_univ _,hne,hh⟩)).le
  have kept (q : V×V) (hq : q ∈ D) (hn : q.2 ∉ nearF G q.1 t) : w q ≤ r q := by
    have hC := hcut _ _ (mem_offDiag.mp hq).2.2 hn
    calc
      _ = ∑ _ ∈ P.M q.1 q.2, k := by simp [w,nsmul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun ab hab => probeRoots_many P hnear hcut hreg.1 hab hC
  have lost (q : V×V) : w q ≤ hi^2 := by
    rcases (P.M q.1 q.2).eq_empty_or_nonempty with he | ⟨⟨a,b⟩,hp⟩
    · simp [w,he,sq_nonneg]
    · obtain ⟨_,_,hya,_,_,_,_⟩ := P.spec hp
      have hl := (hreg.1 q.1).resolve_left ((G.degree_pos_iff_exists_adj _).mpr ⟨_,hya⟩).ne'
      have hk : k ≤ hi := by dsimp [k]; linarith [hreg.2 q.1, Nat.cast_nonneg (α := ℝ) B]
      have hm : ((P.M q.1 q.2).card : ℝ) ≤ hi :=
        (Nat.cast_le.mpr ((P.card_le_C ..).trans (probe_C_le_degree ..))).trans (hreg.2 _)
      exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hm hhi).trans_eq (sq hi).symm)
  calc
    _ = ∑ q ∈ D, w q := by simp only [MatchingFamily.mass,Nat.cast_sum,mul_sum,D,w,k]
    _ ≤ ∑ q ∈ D, ((if q.2 ∈ nearF G q.1 t then hi^2 else 0) + r q) := by
      apply sum_le_sum
      intro q hq
      by_cases hn : q.2 ∈ nearF G q.1 t
      · rw [if_pos hn]
        exact (lost q).trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
      · rw [if_neg hn,zero_add]; exact kept q hq hn
    _ = (probeNearPrimaries G t).card*hi^2 + ∑ q ∈ D, r q := by
      rw [sum_add_distrib, ← sum_filter]; simp only [D,probeNearPrimaries,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_probeNearPrimaries_le G t B hnear) (sq_nonneg hi)) (by
        dsimp only [D,r]; exact_mod_cast probeRootSum_le P t)

/-- Sharp finite matched-mass estimate. No choice of a slow threshold, limit,
rounding convention, or rate of growth of `B` is hidden in this inequality. -/
theorem probe_budget_sharp (P : MatchingFamily G) {L lo hi : ℝ} {t B : ℕ}
    (hL : 0 ≤ L) (hhi : 0 ≤ hi) (hher : HereditaryBound G L) (hreg : SemiRegular G lo hi)
    (hnear : ∀ v, (nearF G v t).card ≤ B) :
    (lo-3-2*B)*P.mass ≤ Fintype.card V*(B : ℝ)*hi^2 + 3*taboo*t*(Fintype.card V : ℝ)^2 +
      arcCount G*(L*(2*hi)*Real.sqrt (2*hi)) := by
  exact (match_le_screened_probes P hhi hreg hnear).trans
    ((add_le_add_right (probeTotal_le P t hL hher hreg.2) _).trans_eq (add_assoc ..).symm)

/-- Coarse budget with the DRC estimate substituted. -/
theorem probe_budget_crude_of_arcCount (P : MatchingFamily G) {L lo hi R : ℝ}
    (hL : 0 ≤ L) (hhi : 0 ≤ hi) (hher : HereditaryBound G L) (hreg : SemiRegular G lo hi)
    (hArc : (arcCount G : ℝ) ≤ R*(Fintype.card V : ℝ)^(5/3 : ℝ)) :
    (lo-3)*P.mass ≤ 3*taboo*hi*(Fintype.card V : ℝ)^2 +
      (R*(Fintype.card V : ℝ)^(5/3 : ℝ))*(L*(2*hi)*Real.sqrt (2*hi)) :=
  (probe_budget_crude P hL hhi hher hreg).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hArc (by positivity)) _)

/-- Screened budget with the DRC estimate substituted. -/
theorem probe_budget_sharp_of_arcCount (P : MatchingFamily G) {L lo hi R : ℝ} {t B : ℕ}
    (hL : 0 ≤ L) (hhi : 0 ≤ hi) (hher : HereditaryBound G L) (hreg : SemiRegular G lo hi)
    (hnear : ∀ v, (nearF G v t).card ≤ B) (hArc : (arcCount G : ℝ) ≤ R*(Fintype.card V : ℝ)^(5/3 : ℝ)) :
    (lo-3-2*B)*P.mass ≤ Fintype.card V*(B : ℝ)*hi^2 + 3*taboo*t*(Fintype.card V : ℝ)^2 +
      (R*(Fintype.card V : ℝ)^(5/3 : ℝ))*(L*(2*hi)*Real.sqrt (2*hi)) :=
  (probe_budget_sharp P hL hhi hher hreg hnear).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hArc (by positivity)) _)

end E713.Port
