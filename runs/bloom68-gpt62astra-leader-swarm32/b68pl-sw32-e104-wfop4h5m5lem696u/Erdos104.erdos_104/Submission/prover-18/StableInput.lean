import Submission.StablePattern
import Submission.CoalescentFrame

/-! # The actual selected stable pocket as an ordinary coalescent family

Sites and centers are the subtypes of the two *selected* rosters. Time `t` means the
`run.snap t` already in `Ready`; in the original frames it is exactly `run.cut t`.
The three slots are fixed across all these times. -/

noncomputable section
namespace Erdos104.StablePocket.Ready
open CircleJacobian Filter Finset Topology

variable {N m J c N₀ : ℕ} {A : Collapse.Pattern N m} {hpop : Collapse.Populated A}
  (P : Ready A hpop J c N₀)

/-- The original slot enumeration, restricted to the selected rosters. -/
abbrev tri : P.run.sel.O → Fin 3 → P.run.sel.U := P.run.sel.localSlot

/-- Marked incidence, not all geometric unit-distance hits. -/
abbrev inc (i : P.run.sel.U) (e : P.run.sel.O) : Prop := ∃ k, P.tri e k = i

lemma tri_injective (e : P.run.sel.O) : Function.Injective (P.tri e) := by
  simpa only [P.run.snap_idx] using (P.run.snap 0).idx_inj e

lemma tri_inc (e : P.run.sel.O) (k : Fin 3) : P.inc (P.tri e k) e := ⟨k, rfl⟩

lemma tri_val (e : P.run.sel.O) (k : Fin 3) : (P.tri e k : Fin A.1.val) = sl A hpop e k := rfl

lemma inc_iff_mem (i : P.run.sel.U) (e : P.run.sel.O) :
    P.inc i e ↔ (i : Fin A.1.val) ∈ A.2 (e : Fin m) := by
  rw [SnapshotCore.mem_roster A.2 hpop.1]
  exact ⟨fun ⟨k, h⟩ => ⟨k, congrArg Subtype.val h⟩, fun ⟨k, h⟩ => ⟨k, Subtype.ext h⟩⟩

lemma inc_iff_mem_rho (i : P.run.sel.U) (e : P.run.sel.O) :
    P.inc i e ↔ i ∈ (P.run.sel.rho e : Finset P.run.sel.U) := by
  rw [P.run.sel.rho_slots, MarkedPocket.mem_slots]

/-- The family uses the selected proper snapshots, without new choices of time,
coordinates or labels. -/
def family : CoalescentFrame.RealFamily P.inc where
  p t := pts (P.run.snap t).x
  q t := (P.run.snap t).o
  pi t := (P.run.snap t).sites_inj
  qi t := (P.run.snap t).centers_inj
  unit t _ e h := by
    obtain ⟨k, rfl⟩ := h
    simpa only [P.run.snap_idx, norm2, Collapse.circum, Prod.fst_sub, Prod.snd_sub] using
      (P.run.snap t).hit e k
  collapse := P.centers

lemma family_p (t : ℕ) (i : P.run.sel.U) : P.family.p t i = pts (P.run.snap t).x i := rfl
lemma family_q (t : ℕ) (e : P.run.sel.O) : P.family.q t e = (P.run.snap t).o e := rfl

lemma family_p_source (t : ℕ) (i : P.run.sel.U) :
    P.family.p t i = (P.source.f (P.run.cut t)).p (i : Fin A.1.val) := rfl
lemma family_q_source (t : ℕ) (e : P.run.sel.O) :
    P.family.q t e = (P.source.f (P.run.cut t)).o (e : Fin m) := rfl

lemma family_points : Tendsto P.family.p atTop (𝓝 (fun i : P.run.sel.U => P.source.u i)) :=
  P.points

lemma antiOpp (t : ℕ) (e : P.run.sel.O) (a b : Fin 3) (hab : a ≠ b) :
    P.family.p t (P.tri e a) - P.family.q t e ≠ -(P.family.p t (P.tri e b) - P.family.q t e) := by
  simpa only [family_p, family_q, P.run.snap_idx] using (P.run.snap t).notOpp e a b hab

lemma antiOpp_inc (t : ℕ) (e : P.run.sel.O) {i k : P.run.sel.U}
    (hi : P.inc i e) (hk : P.inc k e) (hne : i ≠ k) :
    P.family.p t i - P.family.q t e ≠ -(P.family.p t k - P.family.q t e) := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, rfl⟩ := hk
  exact P.antiOpp t e a b (fun h => hne (congrArg _ h))

/-- The finite star of any same-slot proper snapshot is exactly the marked center
roster of this site. This also applies to normalized coordinates. -/
lemma star_eq (S : Snapshot P.run.sel.O P.run.sel.U) (h : S.idx = P.tri) (i : P.run.sel.U) :
    S.star i = univ.filter (P.inc i) := by
  ext e
  simp only [Snapshot.mem_star, h, mem_filter, mem_univ, true_and, inc]

lemma minStar (i : P.run.sel.U) :
    2 * P.run.length + 2 ≤ (univ.filter (P.inc i)).card := by
  rw [← P.star_eq (P.run.snap 0) (P.run.snap_idx 0) i]
  exact P.stars 0 i

lemma minStar_sameSlots (S : Snapshot P.run.sel.O P.run.sel.U) (h : S.idx = P.tri)
    (i : P.run.sel.U) : 2 * P.run.length + 2 ≤ (S.star i).card := by
  rw [P.star_eq S h]
  exact P.minStar i

lemma minStar_subtype (i : P.run.sel.U) :
    2 * P.run.length + 2 ≤ Fintype.card {e : P.run.sel.O // P.inc i e} := by
  rw [Fintype.card_subtype]
  exact P.minStar i

/-- A true pinning spoke exists even when the requested threshold `N₀` is zero. -/
lemma exists_spoke : ∃ (e : P.run.sel.O) (i : P.run.sel.U), P.inc i e := by
  have hu : 0 < P.run.sel.U.card := P.length_pos.trans_le (Nat.div_le_self ..)
  obtain ⟨v, hv⟩ := card_pos.mp hu
  let i : P.run.sel.U := ⟨v, hv⟩
  have hs := P.minStar i
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (univ.filter (P.inc i)).card)
  exact ⟨e, i, (mem_filter.mp he).2⟩

lemma hsup : Fintype.card (↥P.run.sel.U) ≤ (8 * (12 * J)) * P.run.length := by
  simpa only [Fintype.card_coe] using P.scaled

lemma rank_loss : 48 * (Fintype.card (↥P.run.sel.U) : ℝ) / P.run.length ≤ 384 * (12 * (J : ℝ)) := by
  have hs : (Fintype.card (↥P.run.sel.U) : ℝ) ≤ 8 * (12 * (J : ℝ)) * P.run.length := by
    exact_mod_cast P.hsup
  apply (div_le_iff₀ (by exact_mod_cast P.length_pos : 0 < (P.run.length : ℝ))).mpr
  linarith

/-- Integer rank defect on *all* site scalar coordinates. For a proper pinned shot
constructed with `idx := P.tri`, the only argument after the shot is `rfl`. No
change-of-frame theorem for a Jacobian is needed. -/
theorem rank_sameSlots (S : Snapshot P.run.sel.O P.run.sel.U) (h : S.idx = P.tri) :
    Fintype.card ((↥P.run.sel.U) × Bool) ≤ S.Jac.rank + 384 * (12 * J) := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm]
  exact P.rank S h

end Erdos104.StablePocket.Ready
