import Submission.RepairTools

/-!
# Radius localization by bounded-support cut repair

A recursive finite radius bound is sufficient. Closed balls replace the unions of
root paths in the metric clustering argument; their intrinsic radii are proved
using walks in `RepairTools.rootBall_hasRadius`.
-/

namespace Erdos74Proof
open SimpleGraph RepairTools
universe u
variable {V : Type u}

/-- A deliberately generous radius recurrence, avoiding exponential asymptotics. -/
def radiusBound : ℕ → ℕ
  | 0 => 0
  | t + 1 => radiusBound t +
      2 * ((t + 1) * (radiusBound t + 4) * 8 ^ ((2 * (t + 1)) ^ 2))

@[simp] theorem radiusBound_zero : radiusBound 0 = 0 := rfl

theorem radiusBound_mono : Monotone radiusBound := by
  apply monotone_nat_of_le_succ
  intro t
  rw [radiusBound]
  omega

theorem radiusBound_step (t : ℕ) :
    2 * (t * (radiusBound (t - 1) + 4) * 8 ^ ((2 * t) ^ 2)) ≤ radiusBound t := by
  cases t with
  | zero => simp
  | succ t =>
    simp only [Nat.add_sub_cancel, radiusBound]
    omega

/-- An induced positive-frustration witness, bounded by its own frustration. -/
def RadiusWitness (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, HasRadius G S (radiusBound (tau (restrict G S))) ∧
    0 < tau (restrict G S)

/-- A repair changes only vertices near the errors of the supplied cut. -/
def LocalizedRepair (G : SimpleGraph V) (c : V → ℕ) (r : ℕ) : Prop :=
  ∃ phi : V → ℕ, (∀ v, phi v ≤ 2) ∧
    (∀ ⦃x y⦄, G.Adj x y → phi x ≠ phi y) ∧
    (∀ v, v ∉ near G (defects G c) r → phi v = c v)

theorem radiusWitness_mono [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (h : RadiusWitness G) : RadiusWitness H := by
  obtain ⟨S, hr, ht⟩ := h
  have hsub : restrict G S ≤ restrict H S := by
    intro x y hxy; exact ⟨hGH hxy.1, hxy.2⟩
  have hτ := tau_mono hsub
  exact ⟨S, hasRadius_mono hGH (radiusBound_mono hτ) hr, ht.trans_le hτ⟩

namespace Repair

/-- One cluster can be repaired inside its separated outer ball. The recursive
call uses an optimum cut on an outer plateau, not the original supplied cut. -/
theorem patch_at_root [Finite V] (G : SimpleGraph V) (c : V → ℕ)
    (hc : IsBit c) (t D : ℕ) (ht : 0 < t)
    (hD : t * (radiusBound (t - 1) + 4) ≤ D)
    (hrad : 2 * D ≤ radiusBound t)
    (hgap : ∀ x ∈ defects G c, ∀ y ∈ defects G c,
      G.edist x y ≤ ((8 * D : ℕ) : ℕ∞) → G.edist x y ≤ (D : ℕ∞))
    (hnw : ¬ RadiusWitness G)
    (hrec : ∀ (H : SimpleGraph V) (d : V → ℕ), IsBit d → cutCost H d < t →
      ¬ RadiusWitness H → LocalizedRepair H d (radiusBound (cutCost H d)))
    (z : V) (hz : z ∈ defects G c) :
    ∃ (U : Set V) (gamma : V → ℕ),
      rootBall G z D ⊆ U ∧ U ⊆ rootBall G z (2 * D) ∧
      (∀ v, gamma v ≤ 2) ∧
      (∀ ⦃x y⦄, G.Adj x y → gamma x = gamma y →
        x ∉ U ∧ y ∉ U ∧ c x = c y) ∧
      (∀ v, v ∉ rootBall G z (2 * D) → gamma v = c v) := by
  classical
  let b := radiusBound (t - 1)
  let W := b + 4
  let A : ℕ → Set V := fun j => rootBall G z (D + j * W)
  let H : ℕ → SimpleGraph V := fun j => restrict G (A j)
  have hW : W = b + 4 := rfl
  have hD' : t * W ≤ D := hD
  have hAm : Monotone A := by
    intro i j hij
    exact rootBall_mono G z (Nat.add_le_add_left (Nat.mul_le_mul_right W hij) D)
  have hHm : Monotone H := fun _ _ hij => restrict_mono G (hAm hij)
  have hτm : Monotone (fun j => tau (H j)) := fun _ _ hij => tau_mono (hHm hij)
  have hsmall : tau (H t) < t := by
    by_contra! hlarge
    apply hnw
    have hr : D + t * W ≤ radiusBound (tau (H t)) := by
      calc D + t * W ≤ 2 * D := by omega
           _ ≤ radiusBound t := hrad
           _ ≤ radiusBound (tau (H t)) := radiusBound_mono hlarge
    exact ⟨A t, hasRadius_mono le_rfl hr (rootBall_hasRadius G z (D + t * W)),
      ht.trans_le hlarge⟩
  obtain ⟨i, hi, hplateau⟩ := exists_plateau (fun j => tau (H j)) hτm hsmall
  have hi1 : i + 1 ≤ t := by omega
  have hlocal : tau (H (i + 1)) < t := (hτm hi1).trans_lt hsmall
  obtain ⟨d, hd, hdopt⟩ := exists_optimal (H (i + 1))
  have hdef : defects (H (i + 1)) d ⊆ A i :=
    plateau_defects (hAm (by omega)) hplateau hd hdopt
  have hcost : cutCost (H (i + 1)) d < t := hdopt ▸ hlocal
  have hnwlocal : ¬ RadiusWitness (H (i + 1)) :=
    fun hw => hnw (radiusWitness_mono (restrict_le G (A (i + 1))) hw)
  obtain ⟨psi, hpsibound, hpsiproper, hpsiagree⟩ :=
    hrec (H (i + 1)) d hd hcost hnwlocal
  have hrecbound : radiusBound (cutCost (H (i + 1)) d) ≤ b :=
    radiusBound_mono (by omega)
  let r := D + i * W + b
  let q := r + 2
  let U := rootBall G z q
  have hnear : near (H (i + 1)) (defects (H (i + 1)) d)
      (radiusBound (cutCost (H (i + 1)) d)) ⊆ rootBall G z r := by
    apply Set.Subset.trans (near_subset_rootBall (restrict_le G (A (i + 1))) hdef)
    exact rootBall_mono G z (by dsimp [r]; omega)
  have hpsibit : ∀ v, v ∉ rootBall G z r → psi v ≤ 1 := by
    intro v hv
    rw [hpsiagree v (fun hn => hv (hnear hn))]
    exact hd v
  have hq_outer : q + 1 ≤ D + (i + 1) * W := by
    dsimp [q, r]
    nlinarith
  have houter : D + (i + 1) * W ≤ 2 * D := by
    have := Nat.mul_le_mul_right W hi1
    omega
  have hU_outer : U ⊆ A (i + 1) := rootBall_mono G z (by omega)
  have hU_big : U ⊆ rootBall G z (2 * D) := rootBall_mono G z (by omega)
  have hboundary_outer : ∀ v, Splice.Boundary G.Adj (· ∈ U) v →
      v ∈ rootBall G z (2 * D) := by
    intro v hv
    exact rootBall_mono G z (hq_outer.trans houter) (boundary_rootBall_subset hv)
  have hboundary_clean : ∀ v, Splice.Boundary G.Adj (· ∈ U) v →
      v ∉ defects G c := by
    intro v hv hbad
    have hvD : v ∈ rootBall G z D := hgap z hz v hbad
      ((hboundary_outer v hv).trans (by exact_mod_cast (by omega : 2 * D ≤ 8 * D)))
    exact boundary_rootBall_not_inner (by dsimp [q, r]; omega : D + 1 ≤ q) hv hvD
  obtain ⟨gamma, hbound, hbad, hsupp⟩ := Splice.splice_exists G.Adj (· ∈ U) c psi
    (fun hxy => hxy.symm) hc (fun v _ => hpsibound v)
    (by
      intro x y hxy hb he
      rcases hb with hb | hb
      · exact hboundary_clean x hb ⟨y, hxy, he⟩
      · exact hboundary_clean y hb ⟨x, hxy.symm, he.symm⟩)
    (by
      intro x y hxy hx hy
      exact hpsiproper ⟨hxy, hU_outer hx, hU_outer hy⟩)
    (by
      intro v w hv hvw _
      exact hpsibit w (boundary_neighbor_not_inner (by dsimp [q]; omega) hv hvw))
  refine ⟨U, gamma, rootBall_mono G z (by dsimp [q,r]; omega), hU_big,
    hbound, @hbad, ?_⟩
  intro v hv
  exact hsupp v (fun h => hv (hU_big h)) (fun h => hv (hboundary_outer v h))


/-- In a witness-free graph, every bit cut can be repaired with bounded support. -/
theorem repair_of_no_witness [Finite V] (G : SimpleGraph V) (c : V → ℕ)
    (hc : IsBit c) (hnw : ¬ RadiusWitness G) :
    LocalizedRepair G c (radiusBound (cutCost G c)) := by
  classical
  suffices main : ∀ t : ℕ, ∀ (G : SimpleGraph V) (c : V → ℕ), IsBit c →
      cutCost G c = t → ¬ RadiusWitness G → LocalizedRepair G c (radiusBound t) by
    exact main _ G c hc rfl hnw
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro G c hc hct hnw
    by_cases ht0 : t = 0
    · rw [ht0] at hct ⊢
      refine ⟨c, fun v => (hc v).trans (by decide),
        (cutCost_eq_zero_iff G c).mp hct, fun _ _ => rfl⟩
    have ht : 0 < t := Nat.pos_of_ne_zero ht0
    let L := t * (radiusBound (t - 1) + 4)
    let N := (2 * t) ^ 2
    have hcount : (defects G c).ncard ^ 2 ≤ N := by
      have h := defects_ncard_le G c
      rw [hct] at h
      exact Nat.pow_le_pow_left h 2
    obtain ⟨D, hDL, hDU, hgap⟩ := exists_distance_gap G (defects G c) L N hcount
    have hDpos : 0 < D := (Nat.mul_pos ht (by omega : 0 < radiusBound (t - 1) + 4)).trans_le hDL
    have hrad : 2 * D ≤ radiusBound t := by
      calc 2 * D ≤ 2 * (L * 8 ^ N) := Nat.mul_le_mul_left 2 hDU
           _ ≤ radiusBound t := radiusBound_step t
    have hrec : ∀ (H : SimpleGraph V) (d : V → ℕ), IsBit d → cutCost H d < t →
        ¬ RadiusWitness H → LocalizedRepair H d (radiusBound (cutCost H d)) := by
      intro H d hd hcost hnH
      exact ih (cutCost H d) hcost H d hd rfl hnH
    obtain ⟨R, hR, hcover, hsep⟩ := separated_roots G (defects G c) D hgap
    have hp : ∀ z : R, ∃ (U : Set V) (gamma : V → ℕ),
        rootBall G z.val D ⊆ U ∧ U ⊆ rootBall G z.val (2 * D) ∧
        (∀ v, gamma v ≤ 2) ∧
        (∀ ⦃x y⦄, G.Adj x y → gamma x = gamma y →
          x ∉ U ∧ y ∉ U ∧ c x = c y) ∧
        (∀ v, v ∉ rootBall G z.val (2 * D) → gamma v = c v) := by
      intro z
      exact patch_at_root G c hc t D ht hDL hrad hgap hnw hrec z.val (hR z.property)
    choose U gamma hcore hU hbound hbad hsupp using hp
    obtain ⟨phi, hphi, hproper, hagree⟩ := assemble_patches G (Set.univ : Set R)
      (fun z => rootBall G z.val (2 * D)) U c gamma hc
      (fun z _ => hU z)
      (by
        intro z _ w _ x hx y hy hxy
        apply Subtype.ext
        by_contra hne
        have hd := interacting_rootBalls hx hy hxy
        apply hsep z.val z.property w.val w.property hne
        exact hd.trans (by exact_mod_cast (by omega : 2 * D + 1 + 2 * D ≤ 8 * D)))
      (fun z _ => hbound z)
      (fun z _ => @hbad z)
      (fun z _ => hsupp z)
      (by
        intro x y hxy he
        obtain ⟨z, hz, hx⟩ := hcover x ⟨y, hxy, he⟩
        exact ⟨⟨z,hz⟩, Set.mem_univ _, hcore ⟨z,hz⟩ hx⟩)
    refine ⟨phi, hphi, @hproper, ?_⟩
    intro v hv
    apply hagree v
    intro z _ hvz
    apply hv
    exact ⟨z.val, hR z.property,
      hvz.trans (by exact_mod_cast hrad : ((2 * D : ℕ) : ℕ∞) ≤ radiusBound t)⟩

end Repair

/-- The repair-or-witness dichotomy for any supplied (not necessarily optimal) cut. -/
theorem repair_or_witness [Finite V] (G : SimpleGraph V) (c : V → ℕ) (hc : IsBit c) :
    RadiusWitness G ∨ LocalizedRepair G c (radiusBound (cutCost G c)) := by
  by_cases h : RadiusWitness G
  · exact Or.inl h
  · exact Or.inr (Repair.repair_of_no_witness G c hc h)

/-- Every finite graph that is not three-colorable has an induced subgraph with
positive frustration and intrinsic radius controlled by its own frustration. -/
theorem not_three_radius [Finite V] (G : SimpleGraph V) (h : ¬ ThreeColorable G) :
    ∃ S : Set V, HasRadius G S (radiusBound (tau (restrict G S))) ∧
      0 < tau (restrict G S) := by
  rcases repair_or_witness G (fun _ => 0) (by intro v; exact Nat.zero_le 1) with hw | hr
  · exact hw
  · obtain ⟨phi, hbound, hproper, _⟩ := hr
    exact (h ⟨phi, hbound, @hproper⟩).elim

end Erdos74Proof

