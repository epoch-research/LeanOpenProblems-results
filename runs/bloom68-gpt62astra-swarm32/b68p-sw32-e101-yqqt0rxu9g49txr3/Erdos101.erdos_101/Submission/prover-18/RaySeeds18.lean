import Submission.EightRayAssembly5
import Submission.RankTrackBridge

/-!
# Finite four-role marks for the physical strict rank

`uniform_good_rank` chooses its constants before the line roster, marked pairs and roles.
Each retained Euclidean point has its original coordinate pair in the input roster. Both
ranks in its secant estimate use the same raw normals and strict test, even at ties.
-/

namespace Erdos101.RaySeeds18
noncomputable section

open Finset
open RankPotential (Plane)
open EightRayAssembly5 (plane rawDelta rawOffset)
open scoped InnerProductSpace Classical

/-- Actual slope, vertical intercept, and (unnormalized) upward normal of a roster entry. -/
abbrev mS (S : Finset (ℝ × ℝ)) (i : ↥S) : ℝ := i.val.1
abbrev bS (S : Finset (ℝ × ℝ)) (i : ↥S) : ℝ := i.val.2
abbrev nS (S : Finset (ℝ × ℝ)) (i : ↥S) : Plane := RankPotential.normal (mS S i)

/-- Reindexing the strict rank from the ambient finite sum to the line-roster subtype.
In particular, an incident line contributes zero, not half its normal. -/
theorem rawRank_eq_rank (S : Finset (ℝ × ℝ)) (z : Plane) :
    EightRayAssembly5.rawRank S Prod.fst Prod.snd z = RankPotential.rank (nS S) (bS S) 0 z := by
  have hw (d : ℝ) : RankPotential.weight 0 d = if 0 < d then 1 else 0 := by
    by_cases h : d = 0 <;> simp [RankPotential.weight, h]
  rw [EightRayAssembly5.rawRank_eq_filter, sum_filter, RankPotential.rank]
  symm
  calc
    _ = ∑ l ∈ S, RankPotential.weight 0 (⟪RankPotential.normal l.1, z⟫_ℝ - l.2) •
        RankPotential.normal l.1 := sum_coe_sort S _
    _ = _ := by
      refine sum_congr rfl fun l _ => ?_
      change _ = if l.2 < ⟪RankPotential.normal l.1, z⟫_ℝ then RankPotential.normal l.1 else 0
      by_cases h : l.2 < ⟪RankPotential.normal l.1, z⟫_ℝ <;> simp [hw, sub_pos, h]

/-- The graph-coordinate cap over *all* physical sites, with the same finite line roster. -/
theorem capFour_of_pairs {S : Finset (ℝ × ℝ)}
    (hcap : ∀ p : ℝ × ℝ, (S.filter fun l => p.2 = l.1 * p.1 + l.2).card ≤ 4) :
    RankTrackBridge.CapFour (mS S) (bS S) := by
  intro x y
  apply le_trans _ (hcap (x, y))
  apply le_of_eq
  simp only [card_filter]
  exact sum_coe_sort S (fun l => if y = l.1 * x + l.2 then 1 else 0)

theorem norm_nS_le {S : Finset (ℝ × ℝ)} {M0 : ℝ}
    (hm : ∀ l ∈ S, |l.1| ≤ M0) (i : ↥S) : ‖nS S i‖ ≤ M0 + 1 :=
  (RankPotential.normal_norm_le _).trans (add_le_add_left (hm i.val i.property) 1)

/-- Going back to coordinates recovers membership in the actual input roster, not merely
in a superset of all crossings. In particular one may look up named siblings at this pair. -/
theorem coords_mem_of_image {T : Finset (ℝ × ℝ)} {e : Plane} (he : e ∈ T.image plane) :
    (e 0, e 1) ∈ T := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  exact hp

/-- The four witnesses can be recovered as distinct actual line labels at the mark. -/
theorem siblings_of_coords_mem {S T : Finset (ℝ × ℝ)} {role : (ℝ × ℝ) → Fin 4}
    (hfour : ∀ p ∈ T, ∀ j : Fin 4, ∃ l ∈ S, role l = j ∧ p.2 = l.1 * p.1 + l.2)
    {e : Plane} (he : (e 0, e 1) ∈ T) :
    ∃ σ : Fin 4 → ↥S, Function.Injective σ ∧
      ∀ j, role (σ j).val = j ∧ e 1 = mS S (σ j) * e 0 + bS S (σ j) := by
  have hex (j : Fin 4) : ∃ i : ↥S, role i.val = j ∧ e 1 = mS S i * e 0 + bS S i := by
    obtain ⟨l, hl, hj, hon⟩ := hfour _ he j
    exact ⟨⟨l, hl⟩, hj, hon⟩
  let σ (j : Fin 4) := (hex j).choose
  have hs (j : Fin 4) : role (σ j).val = j ∧ e 1 = mS S (σ j) * e 0 + bS S (σ j) :=
    (hex j).choose_spec
  refine ⟨σ, ?_, hs⟩
  intro i j hij
  rw [← (hs i).1, ← (hs j).1, hij]

/-- The margin is available even before the frequency selection: two of the true roles
already have separated raw normals, and their heights at the actual mark vanish. -/
theorem margin_of_roles {M0 Δ : ℝ} {S : Finset (ℝ × ℝ)} {role : (ℝ × ℝ) → Fin 4}
    (hΔ : 0 < Δ) (hm : ∀ l ∈ S, |l.1| ≤ M0)
    (hgap : ∀ l ∈ S, ∀ k ∈ S, role l < role k → Δ ≤ k.1 - l.1) {p : ℝ × ℝ}
    (hfour : ∀ j : Fin 4, ∃ l ∈ S, role l = j ∧ p.2 = l.1 * p.1 + l.2) :
    RankPotential.Margin (nS S) (bS S) (plane p) (Δ / (2 * (Δ + M0 + 1))) := by
  obtain ⟨a, ha, h0, hpa⟩ := hfour 0
  obtain ⟨b, hb, h1, hpb⟩ := hfour 1
  have hsep : Δ ≤ b.1 - a.1 := hgap a ha b hb (by rw [h0, h1]; decide)
  have tie (l : ↥S) (hon : p.2 = mS S l * p.1 + bS S l) :
      RankPotential.height (fun i => (1 : ℝ) • nS S i) (bS S) l (plane p) = 0 := by
    rw [RankPotential.height, one_smul, nS, RankPotential.inner_normal]
    change p.2 - mS S l * p.1 - bS S l = 0
    linarith only [hon]
  simpa only [one_smul, one_mul] using
    RankPotential.margin_at_crossing (m := mS S) (w := fun _ => 1) (bS S)
      (i := ⟨b, hb⟩) (j := ⟨a, ha⟩) hΔ (hsep.trans (le_abs_self _)) (hm b hb)
      one_pos le_rfl le_rfl (tie _ hpb) (tie _ hpa)

/-- The actual aperture used by the eight rays is already small enough. There is no need
to weaken an angle inequality by changing a coefficient on a possibly negative factor. -/
theorem rawDelta_le_one {M0 Δ : ℝ} (hM : 0 ≤ M0) (hΔ : 0 < Δ) (C : ℕ) :
    rawDelta M0 Δ C ≤ 1 := by
  open EightRayAngle5 EightRayPropagation5 EightRayAssembly5 in
    have hη : aperture M0 Δ ≤ (1/4 : ℝ) := (aperture_le_speed hM hΔ).trans (min_le_left ..)
  have hB : 1 ≤ EightRayAngle5.cap 1 M0 := by
    unfold EightRayAngle5.cap
    norm_num
    linarith [abs_nonneg M0]
  have hK := EightRayAssembly5.countK_nonneg C
  have hden := one_le_mul_of_one_le_of_one_le hB (show 1 ≤ EightRayAssembly5.countK C + 1 by linarith)
  change 1 * EightRayPropagation5.aperture M0 Δ /
    (EightRayAngle5.cap 1 M0 * (EightRayAssembly5.countK C + 1)) ≤ 1
  apply (div_le_one₀ (zero_lt_one.trans_le hden)).mpr
  linarith only [hη, hden]

/-- **Physical seeds for finite rank estimates.** All four positive constants are uniform
in `S`, `T`, `role`, the mark, and the endpoint. The two cap/bound conclusions use the
entire roster `↥S`; only the set of marked *sites* is thinned. -/
theorem uniform_good_rank (M0 Δ ρ : ℝ) (hM : 0 ≤ M0) (hΔ : 0 < Δ) (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ k > (0 : ℝ), ∃ c > (0 : ℝ), ∃ ρgood > (0 : ℝ),
      ∀ (S T : Finset (ℝ × ℝ)) (role : (ℝ × ℝ) → Fin 4),
        (∀ l ∈ S, |l.1| ≤ M0) →
        (∀ l ∈ S, ∀ l' ∈ S, role l < role l' → Δ ≤ l'.1 - l.1) →
        (∀ p : ℝ × ℝ, (S.filter fun l => p.2 = l.1 * p.1 + l.2).card ≤ 4) →
        (∀ p ∈ T, ∀ j : Fin 4, ∃ l ∈ S, role l = j ∧ p.2 = l.1 * p.1 + l.2) →
        ρ * (S.card : ℝ)^2 ≤ T.card →
        ∃ G : Finset Plane, G ⊆ T.image (fun p => !₂[p.1, p.2]) ∧
          (∀ e ∈ G, (e 0, e 1) ∈ T) ∧ ρgood * (S.card : ℝ)^2 ≤ G.card ∧
          (∀ e ∈ G, RankPotential.Margin (nS S) (bS S) e c) ∧
          (∀ e ∈ G, ∀ w : Plane,
            δ * ‖w - e‖ * (‖RankPotential.rank (nS S) (bS S) 0 w - RankPotential.rank (nS S) (bS S) 0 e‖ - k) ≤
              ⟪w - e, RankPotential.rank (nS S) (bS S) 0 w - RankPotential.rank (nS S) (bS S) 0 e⟫_ℝ) ∧
          RankTrackBridge.CapFour (mS S) (bS S) ∧ ∀ i : ↥S, ‖nS S i‖ ≤ M0 + 1 := by
  obtain ⟨C, hC⟩ := exists_nat_gt (4 / ρ)
  have hCpos : 0 < C := by exact_mod_cast (div_pos (by norm_num : (0 : ℝ) < 4) hρ).trans hC
  have hmul : (4 : ℝ) ≤ (C : ℝ) * ρ := (div_le_iff₀ hρ).mp hC.le
  refine ⟨rawDelta M0 Δ C, EightRayAssembly5.rawDelta_pos hM hΔ C, rawDelta_le_one hM hΔ C,
    rawOffset M0 C, EightRayAssembly5.rawOffset_pos M0 C, Δ / (2 * (Δ + M0 + 1)), by positivity,
    ρ / 2, by positivity, ?_⟩
  intro S T role hm hgap hcap hfour hdense
  obtain ⟨H, hHT, hloss, hang⟩ := EightRayAssembly5.dense_raw_angle_pairs S T Prod.fst Prod.snd role
    hΔ hm hgap hfour (fun p _ => hcap p) C
  have hbudget : 4 * S.card^2 ≤ C * T.card := by
    exact_mod_cast (calc
      (4 : ℝ) * (S.card : ℝ)^2 ≤ ((C : ℝ) * ρ) * (S.card : ℝ)^2 := by gcongr
      _ = (C : ℝ) * (ρ * (S.card : ℝ)^2) := mul_assoc ..
      _ ≤ (C : ℝ) * T.card := mul_le_mul_of_nonneg_left hdense (Nat.cast_nonneg C))
  have hhalf := EightRayAssembly5.half_of_loss hCpos (card_le_card hHT) hloss hbudget
  have him : H.image plane ⊆ T.image plane := image_subset_image hHT
  refine ⟨H.image plane, him, fun e he => coords_mem_of_image (him he), ?_, ?_, ?_,
    capFour_of_pairs hcap, norm_nS_le hm⟩
  · rw [card_image_of_injective H EightRayAssembly5.plane_injective]
    have hhalf' : (T.card : ℝ) ≤ 2 * (H.card : ℝ) := by exact_mod_cast hhalf
    linarith only [hdense, hhalf']
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact margin_of_roles hΔ hm hgap (hfour p (hHT hp))
  · intro e he w
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    rw [real_inner_comm]
    simpa only [rawRank_eq_rank] using hang p hp w

end
end Erdos101.RaySeeds18
