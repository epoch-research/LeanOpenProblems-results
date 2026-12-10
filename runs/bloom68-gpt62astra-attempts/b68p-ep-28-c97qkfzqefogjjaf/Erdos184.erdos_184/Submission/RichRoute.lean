import Submission.Stages
import Submission.RichRouteChoices

/-! # Routing along a short chain of rich classes

On the way down the chain, reserve an unused crossing edge for each link.
On the way back, join the resulting same-class pairs by fresh two-edge
paths. All choices in one request see the same used edge set `H`.
-/

namespace EG.Route

open Filter
universe u

namespace RichRouting

variable {V : Type*} [DecidableEq V]

private theorem card_insert_pair (x y : V) (B : Finset V) :
    (insert x (insert y B)).card ≤ B.card + 2 := by
  have := Finset.card_insert_le x (insert y B)
  have := Finset.card_insert_le y B
  omega

/-- `B` contains both endpoints and all sites that the suffix must avoid.
Charging three sites per remaining link leaves room also on the return
trip, when the entire constructed suffix must be avoided by the gap. -/
private theorem chain {n : ℕ} {U X R : Finset V} {E H : ES V} {P : Finset (Finset V)}
    (hn : Room n) (hU : U.card = n) (hG : Good U E) (hX : X ⊆ U)
    (hP : Classes.IsClassPartition n U E X P) (hR : Classes.IsReserve n U E P R)
    (hGH : Good U H) (hH : H.card ≤ scale n 1.031) {b : V} (hdb : deg H b ≤ scale n 0.79)
    (l : List (Finset V)) {B C : Finset V} {x : V}
    (hcap : B.card + 3*l.length ≤ allowance n P.card) (hC : C ∈ P)
    (hx : x ∈ C) (hb : b ∈ l.getLastD C) (hall : ∀ D ∈ l, D ∈ P)
    (hc : (C :: l).IsChain (Rich n E)) (hxB : x ∈ B) (hbB : b ∈ B)
    (hxb : x ≠ b) (hdx : deg H x ≤ scale n 0.79) :
    ∃ s : List V, s ≠ [] ∧ s.Nodup ∧ (∀ z ∈ s, z ∈ R \ B) ∧
      s.length ≤ 3*l.length + 1 ∧ (links (x :: (s ++ [b]))).toFinset ⊆ E \ H := by
  induction l generalizing B C x with
  | nil =>
    obtain ⟨z, hz, hxz, hzb⟩ := gap hn hGH hX hP hR (by simpa using hcap) hC hx hb hxb hdx hdb
    refine ⟨[z], by simp, by simp, by simpa using hz, by simp, ?_⟩
    simp [links, Finset.insert_subset_iff, hxz, hzb]
  | cons D l ih =>
    rw [List.getLastD_cons] at hb
    simp only [List.length_cons] at hcap
    obtain ⟨hrich, hc'⟩ := List.isChain_cons_cons.mp hc
    have hD := hall D (.head _)
    obtain ⟨u, hu, v, hv, huB, hvB, huv, hdu, hdv, huvE⟩ :=
      crossing hn hU hG hP.count_le hR hH (B := B) (by omega) hC hD hrich
    let B' := insert u (insert v B)
    have hsub : B ⊆ B' := (Finset.subset_insert v B).trans (Finset.subset_insert u _)
    have hu' : u ∈ B' := Finset.mem_insert_self ..
    have hv' : v ∈ B' := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    have hcard : B'.card ≤ B.card + 2 := card_insert_pair ..
    have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp huB).2 (h ▸ hxB)
    have hvb : v ≠ b := fun h => (Finset.mem_sdiff.mp hvB).2 (h.symm ▸ hbB)
    obtain ⟨s, _, hns, hs, hlen, hes⟩ := ih (B := B') (C := D) (x := v) (by omega)
      hD hv hb (fun L hL => hall L (.tail _ hL)) hc' hv' (hsub hbB) hvb hdv
    have hF : (B' ∪ s.toFinset).card ≤ allowance n P.card := by
      have := Finset.card_union_le B' s.toFinset
      have := s.toFinset_card_le
      omega
    obtain ⟨w, hw, hxw, hwu⟩ := gap hn hGH hX hP hR hF hC hx hu hxu hdx hdu
    have hwF := (Finset.mem_sdiff.mp hw).2
    have hwB' : w ∉ B' := fun h => hwF (Finset.mem_union_left _ h)
    have hws : w ∉ s := fun h => hwF (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    have hwu' : w ≠ u := fun h => hwB' (h.symm ▸ hu')
    have hwv : w ≠ v := fun h => hwB' (h.symm ▸ hv')
    have hus : u ∉ s := fun h => (Finset.mem_sdiff.mp (hs u h)).2 hu'
    have hvs : v ∉ s := fun h => (Finset.mem_sdiff.mp (hs v h)).2 hv'
    refine ⟨w :: u :: v :: s, by simp, ?_, ?_, ?_, ?_⟩
    · simp [hwu', hwv, hws, huv, hus, hvs, hns]
    · simp only [List.forall_mem_cons]
      exact ⟨Finset.sdiff_subset_sdiff_right R (hsub.trans Finset.subset_union_left) hw, huB, hvB,
        fun z hz => Finset.sdiff_subset_sdiff_right R hsub (hs z hz)⟩
    · simp only [List.length_cons]; omega
    · change (s(x,w) :: s(w,u) :: s(u,v) :: links (v :: (s ++ [b]))).toFinset ⊆ E \ H
      simp only [List.toFinset_cons, Finset.insert_subset_iff]
      exact ⟨hxw, hwu, huvE, hes⟩

end RichRouting

/-- A uniformly available simple reserve connector for each rich-chain request. -/
theorem richOracle : RichOracle.{u} := by
  filter_upwards [RichRouting.eventually_room] with n hn
  intro V _ U E X R P hU hG hX hP hR H hHE hH A _ hA a _ b _ hab hlink hda hdb
  obtain ⟨C, hC, l, hl, ha, hb, hall, hc⟩ := hlink
  let B := insert a (insert b A)
  have hsub : A ⊆ B := (Finset.subset_insert b A).trans (Finset.subset_insert a _)
  have hcap : B.card + 3*l.length ≤ RichRouting.allowance n P.card := by
    have hcard : B.card ≤ A.card + 2 := RichRouting.card_insert_pair ..
    unfold RichRouting.allowance
    omega
  obtain ⟨s, hne, hns, hs, hlen, he⟩ := RichRouting.chain hn hU hG hX hP hR
    (Potential.good_subset hG hHE) hH (hdb.trans hn.endpoint) l hcap hC ha hb hall hc
    (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    hab (hda.trans hn.endpoint)
  exact ⟨s, hne, hns, fun z hz => Finset.sdiff_subset_sdiff_right R hsub (hs z hz), by omega, he⟩

end EG.Route
