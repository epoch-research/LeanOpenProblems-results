import Submission.ReservoirPaths

/-! Pruning by endpoint and by full prefix.  Distinct prefixes with the same
penultimate vertex are controlled by the proper-segment bound. -/
namespace Ex571.ResCount
open Finset SimpleGraph
open scoped Classical
noncomputable section

private theorem delete_fiber {α β γ : Type} [DecidableEq β] [DecidableEq γ] (F : Finset α) (f : α → β) (g : α → γ)
    (a b : ℕ) {v : β} (hv : v ∈ F.image f) (hsmall : (F.filter (f · = v)).card < a)
    (hdense : a*(F.image f).card + b*(F.image g).card < F.card) :
    ∃ T ⊂ F, a*(T.image f).card + b*(T.image g).card < T.card := by
  let T := F.filter (f · ≠ v)
  obtain ⟨p, hp, hvp⟩ := mem_image.mp hv
  have hT : T ⊂ F := filter_ssubset.mpr ⟨p, hp, not_ne_iff.mpr hvp⟩
  have hsub : T.image f ⊆ (F.image f).erase v := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2, mem_image_of_mem _ (mem_filter.mp hx).1⟩
  have hlt : (T.image f).card + 1 ≤ (F.image f).card := by
    have h := card_le_card hsub
    rw [card_erase_of_mem hv] at h
    have := card_ne_zero_of_mem hv
    omega
  have hle := card_le_card (image_subset_image (f := g) (ssubset_def.mp hT).1)
  have hcost := Nat.add_le_add (Nat.mul_le_mul_left a hlt) (Nat.mul_le_mul_left b hle)
  have hsum : (F.filter (f · = v)).card + T.card = F.card := card_filter_add_card_filter_not _
  rw [Nat.mul_add, Nat.mul_one] at hcost
  exact ⟨T, hT, by omega⟩

/-- In a minimal subfamily with positive excess, neither image has a low-mass fiber. -/
private theorem prune {α β γ : Type} [DecidableEq β] [DecidableEq γ] (F : Finset α) (f : α → β) (g : α → γ) (a b : ℕ)
    (hdense : a*(F.image f).card + b*(F.image g).card < F.card) :
    ∃ T ⊆ F, T.Nonempty ∧ (∀ v ∈ T.image f, a ≤ (T.filter (f · = v)).card) ∧
      ∀ u ∈ T.image g, b ≤ (T.filter (g · = u)).card := by
  let dense (s : Finset α) := a*(s.image f).card + b*(s.image g).card < s.card
  let pool := F.powerset.filter dense
  have hpool : pool.Nonempty := ⟨F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hdense⟩⟩
  obtain ⟨T, hT, hmin⟩ := pool.exists_min_image Finset.card hpool
  have hTF := mem_powerset.mp (mem_filter.mp hT).1
  have hTd : a*(T.image f).card + b*(T.image g).card < T.card := (mem_filter.mp hT).2
  have hminimal (s : Finset α) (hs : s ⊂ T) (hd : dense s) : False := by
    exact (card_lt_card hs).not_ge (hmin s (mem_filter.mpr
      ⟨mem_powerset.mpr ((ssubset_def.mp hs).1.trans hTF), hd⟩))
  refine ⟨T, hTF, card_pos.mp (Nat.zero_le _ |>.trans_lt hTd), ?_, ?_⟩
  · intro v hv
    by_contra! h
    obtain ⟨s, hs, hd⟩ := delete_fiber T f g a b hv h hTd
    exact hminimal s hs hd
  · intro u hu
    by_contra! h
    obtain ⟨s, hs, hd⟩ := delete_fiber T g f b a hu h (by simpa [add_comm] using hTd)
    exact hminimal s hs (by simpa [dense, add_comm] using hd)

variable {V : Type} [Inhabited V] {G : SimpleGraph V} {n B : ℕ} {A : Finset (List V)}

def penult (p : List V) : V := lastV p.dropLast

private theorem same_path {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (hpre : p.dropLast = q.dropLast) (hend : lastV p = lastV q) : p = q := by
  calc
    p = p.dropLast ++ [lastV p] := (append_last hp).symm
    _ = q.dropLast ++ [lastV q] := by rw [hpre, hend]
    _ = q := append_last hq

private theorem prefix_count [Fintype V] {F : Finset (List V)} {U : Finset V} {Δ : ℕ}
    (hFA : F ⊆ A) (hp : Paths G (n+1) A) (hd : ∀ x, G.degree x ≤ Δ)
    (hU : ∀ p ∈ F, firstV p ∈ U) : (F.image List.dropLast).card ≤ U.card*Δ^n := by
  apply le_trans _ (card_biUnion_le_card_mul U (chains G n) (Δ^n) (fun x _ => card_chains G hd n x))
  apply card_le_card
  intro q hq
  obtain ⟨p, hF, rfl⟩ := mem_image.mp hq
  obtain ⟨hl, _, hc⟩ := hp p (hFA hF)
  refine mem_biUnion.mpr ⟨firstV p, hU p hF, ?_⟩
  rw [← first_dropLast (p := p) (by omega)]
  exact mem_chains G (by simp [hl]) hc.dropLast

private theorem prefix_bound (hn : 1 ≤ n) (hp : Paths G (n+1) A) (hs : SegBound A (n+1) n B)
    {F : Finset (List V)} (hFA : F ⊆ A) {x z y : V}
    (hfix : ∀ p ∈ F, firstV p = x ∧ penult p = z ∧ lastV p = y) : F.card ≤ B := by
  apply le_trans _ (hs 0 n hn (by omega) le_rfl x z)
  apply card_le_card_of_injOn List.dropLast
  · intro p hF
    have hl := (hp p (hFA hF)).1
    have hne : p.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp [hl])
    obtain ⟨hx, hz, _⟩ := hfix p hF
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨p, hFA hF, seg_prefix hl⟩, ?_, ?_⟩
    · rw [first_some hne, first_dropLast (by omega), hx]
    · rw [last_some hne, ← hz]; rfl
  · intro p hF q hF' heq
    have hl := (hp p (hFA hF)).1
    have hl' := (hp q (hFA hF')).1
    exact same_path (List.ne_nil_of_length_pos (by omega)) (List.ne_nil_of_length_pos (by omega))
      heq ((hfix p hF).2.2.trans (hfix q hF').2.2.symm)

/-- Count a row by its distinct penultimate vertices.  After fixing a penultimate
vertex and a start, there are at most `B` prefixes and the end is already fixed. -/
private theorem row_bound (hn : 1 ≤ n) (hp : Paths G (n+1) A) (hs : SegBound A (n+1) n B)
    {F : Finset (List V)} {U : Finset V} (hFA : F ⊆ A) (hU : ∀ p ∈ F, firstV p ∈ U)
    (y : V) : (F.filter (lastV · = y)).card ≤
      (B*U.card)*((F.image penult).filter (G.Adj y)).card := by
  apply card_le_mul_card_image_of_maps_to (f := penult)
  · intro p hpF
    obtain ⟨hF, hy⟩ := mem_filter.mp hpF
    obtain ⟨hl, _, hc⟩ := hp p (hFA hF)
    refine mem_filter.mpr ⟨mem_image_of_mem _ hF, ?_⟩
    rw [← hy]; exact (adj_last hc (by omega)).symm
  · intro z _
    apply card_le_mul_card_image_of_maps_to (f := firstV)
    · intro p h
      exact hU p (mem_filter.mp (mem_filter.mp h).1).1
    · intro x _
      apply prefix_bound hn hp hs
      · intro p h
        exact hFA (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
      · intro p h
        obtain ⟨hz, hx⟩ := mem_filter.mp h
        obtain ⟨hy, hz⟩ := mem_filter.mp hz
        exact ⟨hx, hz, (mem_filter.mp hy).2⟩

/-- The two resources charged in pruning are the possible ends (at most `Δ^n`) and
possible prefixes (at most `|U| Δ^n`). The budget is independent of richness. -/
theorem last_edge_core [Fintype V] {Δ S : ℕ} (hΔ : 0 < Δ) (hn : 1 ≤ n)
    (c : V → Bool) (hc : Proper G c) (hd : ∀ x, G.degree x ≤ Δ) (hp : Paths G (n+1) A)
    (hs : SegBound A (n+1) n B) {F : Finset (List V)} {U : Finset V} (hFA : F ⊆ A)
    (hu : U.card ≤ Δ) (hU : ∀ p ∈ F, firstV p ∈ U) (hy : (F.image lastV).card ≤ Δ^n)
    {b : Bool} (hcol : ∀ p ∈ F, c (lastV p) = b) (hmass : S*(B+2)*Δ^(n+1) < F.card) :
    ∃ Y ⊆ F.image lastV, ∃ Z : Finset V, Y.Nonempty ∧ Z.Nonempty ∧ Disjoint Y Z ∧
      (∀ y ∈ Y, S ≤ (Z.filter (G.Adj y)).card) ∧ ∀ z ∈ Z, S ≤ (Y.filter (G.Adj z)).card := by
  let N := (B+1)*Δ
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos _) hΔ
  have hprefix : (F.image List.dropLast).card ≤ Δ*Δ^n :=
    (prefix_count hFA hp hd hU).trans (Nat.mul_le_mul_right _ hu)
  have hdense : (S*N)*(F.image lastV).card + S*(F.image List.dropLast).card < F.card := calc
    _ ≤ (S*N)*Δ^n + S*(Δ*Δ^n) := Nat.add_le_add (Nat.mul_le_mul_left _ hy) (Nat.mul_le_mul_left _ hprefix)
    _ = S*(B+2)*Δ^(n+1) := by dsimp [N]; rw [pow_succ]; ring
    _ < _ := hmass
  obtain ⟨T, hTF, hne, hrow, hpre⟩ := prune F lastV List.dropLast (S*N) S hdense
  have hTA := hTF.trans hFA
  have hadj (p : List V) (hT : p ∈ T) : G.Adj (penult p) (lastV p) := by
    obtain ⟨hl, _, hchain⟩ := hp p (hTA hT)
    exact adj_last hchain (by omega)
  refine ⟨T.image lastV, image_subset_image hTF, T.image penult, hne.image _, hne.image _, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hy hz
    obtain ⟨p, hpT, hpv⟩ := mem_image.mp hy
    obtain ⟨q, hqT, hqv⟩ := mem_image.mp hz
    apply hc (hadj q hqT)
    rw [hqv, ← hpv, hcol p (hTF hpT), hcol q (hTF hqT)]
  · intro y hyT
    apply Nat.le_of_mul_le_mul_right _ hN
    apply (hrow y hyT).trans
    apply (row_bound hn hp hs hTA (fun p h => hU p (hTF h)) y).trans
    have hcap : B*U.card ≤ N := Nat.mul_le_mul (Nat.le_succ B) hu
    exact (Nat.mul_le_mul_right _ hcap).trans_eq (Nat.mul_comm ..)
  · intro z hz
    obtain ⟨p, hpT, rfl⟩ := mem_image.mp hz
    apply (hpre p.dropLast (mem_image_of_mem _ hpT)).trans
    apply card_le_card_of_injOn lastV
    · intro q hq
      obtain ⟨hqT, heq⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨mem_image_of_mem _ hqT, ?_⟩
      have hzeq : penult q = penult p := congrArg lastV heq
      rw [← hzeq]; exact hadj q hqT
    · intro q hq r hr he
      obtain ⟨hqT, hqp⟩ := mem_filter.mp hq
      obtain ⟨hrT, hrp⟩ := mem_filter.mp hr
      have hlq := (hp q (hTA hqT)).1
      have hlr := (hp r (hTA hrT)).1
      exact same_path (List.ne_nil_of_length_pos (by omega)) (List.ne_nil_of_length_pos (by omega))
        (hqp.trans hrp.symm) he

end
end Ex571.ResCount
