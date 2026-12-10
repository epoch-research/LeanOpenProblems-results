import Submission.BipInterface

/-! Parity correction by counting the possible parity signatures. -/

namespace EG184.BI
open Finset

/-- Among subsets with all the prescribed incidences even, a maximum one omits
at most one element per parity constraint. -/
theorem parityCore {D I : Type*} [DecidableEq D] (F : Finset D) (sites : Finset I)
    (inc : I → D → Prop) [DecidableRel inc] :
    ∃ T ⊆ F, (∀ i ∈ sites, Even (T.filter (inc i)).card) ∧ (F \ T).card ≤ sites.card := by
  classical
  let cand := F.powerset.filter fun T => ∀ i ∈ sites, Even (T.filter (inc i)).card
  have h0 : ∅ ∈ cand := by simp [cand]
  obtain ⟨T, hT, hmax⟩ := cand.exists_max_image Finset.card ⟨_, h0⟩
  obtain ⟨hTF, heven⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp hTF
  refine ⟨T, hsub, heven, ?_⟩
  by_contra! hlarge
  let sig (U : Finset D) := sites.filter fun i => Even (U.filter (inc i)).card
  have hlt : sites.powerset.card < (F \ T).powerset.card := by
    simpa only [Finset.card_powerset] using Nat.pow_lt_pow_right (by decide : 1 < 2) hlarge
  obtain ⟨U, hU, Z, hZ, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := sig) (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset ..))
  replace hU := Finset.mem_powerset.mp hU
  replace hZ := Finset.mem_powerset.mp hZ
  let B := (U \ Z) ∪ (Z \ U)
  have hB : B ⊆ F \ T := Finset.union_subset
    (Finset.sdiff_subset.trans hU) (Finset.sdiff_subset.trans hZ)
  have hBpos : 0 < B.card := by
    apply Finset.card_pos.mpr
    by_contra! hempty
    apply hne
    ext x
    by_contra! hn
    have hx : x ∈ B := by simp [B]; tauto
    simp [hempty] at hx
  have hdis : Disjoint T B := Finset.disjoint_left.mpr fun x hx hb =>
    (Finset.mem_sdiff.mp (hB hb)).2 hx
  have hBig : T ∪ B ∈ cand := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.union_subset hsub (hB.trans Finset.sdiff_subset)), ?_⟩
    intro i hi
    have hsig : Even (U.filter (inc i)).card ↔ Even (Z.filter (inc i)).card := by
      have h := Finset.ext_iff.mp heq i
      simpa [sig, hi] using h
    let u := U.filter (inc i)
    let z := Z.filter (inc i)
    have hpart : B.filter (inc i) = (u \ z) ∪ (z \ u) := by
      ext x
      simp [B, u, z]; tauto
    have hd : Disjoint (u \ z) (z \ u) := by
      apply Finset.disjoint_left.mpr
      simp only [Finset.mem_sdiff]; tauto
    have hu := Finset.card_sdiff_add_card_inter u z
    have hz := Finset.card_sdiff_add_card_inter z u
    rw [Finset.inter_comm z u] at hz
    change Even u.card ↔ Even z.card at hsig
    rw [Nat.even_iff, Nat.even_iff] at hsig
    have hsmall : Even (B.filter (inc i)).card := by
      rw [hpart, Finset.card_union_of_disjoint hd, Nat.even_iff]; omega
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdis.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
    exact (heven i hi).add hsmall
  have h := hmax _ hBig
  rw [Finset.card_union_of_disjoint hdis] at h
  omega

end EG184.BI
