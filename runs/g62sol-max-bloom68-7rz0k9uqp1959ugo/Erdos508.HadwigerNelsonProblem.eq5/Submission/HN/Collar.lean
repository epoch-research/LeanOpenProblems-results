import Submission.HN.CollarThin
import Submission.HN.CollarMenus

/-! # Exact contact-triangle obstruction for a five-label dense open paint

A common contact point and one further witness for each pair suffice.
The proof builds the radial collar using only these finite anchors. Its
exact odd cycle survives a common translation into the actual open colours.
-/

open Set Metric Function Topology
open scoped Topology

namespace HN.Collar

noncomputable section

/-- The open joint strict shadow of three sets of anchors. -/
def jointShadow (K : Fin 3 → Set ℂ) : Set ℂ := {x | ∀ i, x ∈ HNOpenTopology.straddling (K i)}

theorem isOpen_jointShadow (K : Fin 3 → Set ℂ) : IsOpen (jointShadow K) := by
  have h : jointShadow K = ⋂ i, HNOpenTopology.straddling (K i) := by ext x; simp [jointShadow]
  rw [h]
  exact isOpen_iInter_of_finite (fun _ => HNOpenTopology.isOpen_straddling _)

private theorem next_two_ne : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
private theorem other_two : ∀ i j : Fin 3, i ≠ j → i = j + 1 ∨ i = j + 2 := by decide
private theorem third_index : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

/-- The common-point/contact hypotheses yield a centred, thin radial
collar in the joint strict shadow. Only the finite pair witnesses and
the common point are used to define its endpoints. -/
theorem common_point_contact_collar (K : Fin 3 → Set ℂ) (p : ℂ)
    (hp : ∀ i, p ∈ K i)
    (hpair : ∀ i j : Fin 3, i ≠ j → ∃ q ∈ K i ∩ K j, q ≠ p ∧ dist q p ≤ 1) :
    ∃ R : Radial, R.Centered ∧ R.pinches.Finite ∧
      (∀ a, ∃ j : Fin 6, slot j a ∉ R.pinches) ∧ ∀ x ∈ R.window, p + x ∈ jointShadow K := by
  classical
  choose q hq hqp hqdist using fun i : Fin 3 => hpair (i + 1) (i + 2) (next_two_ne i)
  let w := fun i => q i - p
  have hw (i) : w i ≠ 0 := sub_ne_zero.mpr (hqp i)
  have hw₁ (i) : ‖w i‖ ≤ 1 := by simpa only [dist_eq_norm] using hqdist i
  let S : Fin 3 → Finset ℂ := fun i => insert 0 ((Finset.univ.erase i).image w)
  have hzero (i) : (0 : ℂ) ∈ S i := Finset.mem_insert_self _ _
  have hmem (i j : Fin 3) (hij : j ≠ i) : w j ∈ S i :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩, rfl⟩)
  have hbound (i : Fin 3) (x : ℂ) (hx : x ∈ S i) : ‖x‖ ≤ 1 := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · norm_num
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact hw₁ j
  have hK (i : Fin 3) (x : ℂ) (hx : x ∈ S i) : p + x ∈ K i := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · simpa using hp i
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      have h := (Finset.mem_erase.mp hj).1
      have he : p + w j = q j := by dsimp [w]; abel
      rw [he]
      rcases other_two i j h.symm with h | h
      · rw [h]; exact (hq j).1
      · rw [h]; exact (hq j).2
  let A : Anchors := ⟨S, fun i => ⟨0, hzero i⟩, hbound, fun i j => ⟨0, hzero i, hzero j⟩⟩
  let R := A.centeredClip hzero
  have hmenu : R.pinches ⊆ ⋃ i, menu (w i) := by
    intro a ha
    obtain ⟨hl, hh⟩ := A.raw_eq_of_centered_pinch hzero ha
    obtain ⟨i, j, hij, hc⟩ := A.pair_on_circle_of_raw_pinch (by norm_num) hl hh
    obtain ⟨k, hki, hkj⟩ := third_index i j hij
    have hk : a ∈ menu (w k) := by
      have hl := hc (w k) (hmem i k hki) (hmem j k hkj)
      simpa only [menu, mem_ofPred_eq, polar_one] using hl
    exact mem_iUnion.mpr ⟨k, hk⟩
  have hE : R.pinches.Finite := (finite_iUnion (fun i => finite_menu (hw i))).subset hmenu
  refine ⟨R, A.centered_centeredClip hzero, hE, ?_, ?_⟩
  · intro a
    obtain ⟨j, hj⟩ := some_slot_outside_three_menus w hw hw₁ a
    exact ⟨j, fun h => hj (hmenu h)⟩
  · intro x hx
    exact A.straddles_of_mem_clip hK hx

/-- Map an exact odd collar cycle into an open shadow by translation.
The image retains distinct vertices as well as exact unit edges. -/
theorem odd_cycle_of_translated_window {W V : Set ℂ} {p : ℂ} (h : ∀ x ∈ W, p + x ∈ V)
    (hw : ∃ x : W, ∃ w : (unitGraph W).Walk x x, w.IsCycle ∧ Odd w.length) :
    ∃ x : V, ∃ w : (unitGraph V).Walk x x, w.IsCycle ∧ Odd w.length := by
  obtain ⟨x, w, hcycle, hodd⟩ := hw
  let T : unitGraph W →g unitGraph V := ⟨fun x => ⟨p + (x : ℂ), h _ x.property⟩, by
    intro a b hab
    change dist (a : ℂ) (b : ℂ) = 1 at hab
    change dist (p + (a : ℂ)) (p + (b : ℂ)) = 1
    simpa only [dist_add_left] using hab⟩
  have hi : Injective T := by
    intro x y hxy
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val hxy)
  exact ⟨T x, w.map T, hcycle.map hi, by simpa only [SimpleGraph.Walk.length_map] using hodd⟩

/-- The exact common-point contact-triangle geometry, independent of any paint. -/
theorem odd_cycle_joint_shadow_of_common_point (K : Fin 3 → Set ℂ) (p : ℂ)
    (hp : ∀ i, p ∈ K i)
    (hpair : ∀ i j : Fin 3, i ≠ j → ∃ q ∈ K i ∩ K j, q ≠ p ∧ dist q p ≤ 1) :
    ∃ x : jointShadow K, ∃ w : (unitGraph (jointShadow K)).Walk x x, w.IsCycle ∧ Odd w.length := by
  obtain ⟨R, hR, hE, hslot, hsub⟩ := common_point_contact_collar K p hp hpair
  exact odd_cycle_of_translated_window hsub (R.odd_cycle_of_no_full_orbit hR hE hslot)

/-- Three distinct common anchors for every pair in a small ball also
produce a thin collar. In this case there are at most three pinches;
the three pairs need not have a common point. -/
theorem small_contact_collar (K : Fin 3 → Set ℂ) (p : ℂ)
    (hpair : ∀ i j : Fin 3, i ≠ j → ∃ q : Fin 3 ↪ ℂ,
      ∀ m, q m ∈ K i ∩ K j ∧ dist (q m) p ≤ 1 / 10) :
    ∃ R : Radial, R.pinches.Finite ∧ R.pinches.ncard ≤ 3 ∧
      ∀ x ∈ R.window, p + x ∈ jointShadow K := by
  classical
  choose q hq using fun i : Fin 3 => hpair (i + 1) (i + 2) (next_two_ne i)
  let w := fun i m => q i m - p
  have hwinj (i : Fin 3) : Injective (w i) :=
    fun _ _ h => (q i).injective (sub_left_inj.mp h)
  have hw (i m : Fin 3) : ‖w i m‖ ≤ 1 / 10 := by simpa only [dist_eq_norm] using (hq i m).2
  let S : Fin 3 → Finset ℂ := fun i =>
    (Finset.univ.erase i).biUnion (fun j => Finset.univ.image (w j))
  have hs (i j : Fin 3) (hij : j ≠ i) (m : Fin 3) : w j m ∈ S i :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩,
      Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩
  have hsmall (i : Fin 3) (x : ℂ) (hx : x ∈ S i) : ‖x‖ ≤ 1 / 10 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hj
    exact hw j m
  have hK (i : Fin 3) (x : ℂ) (hx : x ∈ S i) : p + x ∈ K i := by
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h
    have he : p + w j m = q j m := by dsimp [w]; abel
    rw [he]
    rcases other_two i j (Finset.mem_erase.mp hj).1.symm with h | h
    · rw [h]; exact (hq j m).1.1
    · rw [h]; exact (hq j m).1.2
  have hne (i : Fin 3) : (S i).Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
    exact ⟨w j 0, hs i j hj 0⟩
  have hcommon (i j : Fin 3) : ∃ x, x ∈ S i ∧ x ∈ S j := by
    by_cases h : i = j
    · subst j
      obtain ⟨x, hx⟩ := hne i
      exact ⟨x, hx, hx⟩
    · obtain ⟨k, hki, hkj⟩ := third_index i j h
      exact ⟨w k 0, hs i k hki 0, hs j k hkj 0⟩
  let A : Anchors := ⟨S, hne, fun i x hx => (hsmall i x hx).trans (by norm_num), hcommon⟩
  let R := A.smallClip hsmall
  let C : Fin 3 → Set Circle := fun i => {a | ∀ m, dist (R.sectionPoint a) (w i m) = 1}
  have hCsub (i : Fin 3) : (C i).Subsingleton := by
    intro a ha b hb
    by_contra hne
    have hr : R.sectionPoint a ≠ R.sectionPoint b := R.injective_sectionPoint.ne hne
    have hd (m : Fin 3) : dist (w i m) (R.sectionPoint a) = 1 ∧
        dist (w i m) (R.sectionPoint b) = 1 :=
      ⟨(dist_comm _ _).trans (ha m), (dist_comm _ _).trans (hb m)⟩
    rcases two_centers hr ((hwinj i).ne (by decide : (0 : Fin 3) ≠ 1))
      (hd 0) (hd 1) (hd 2) with h | h
    · exact (by decide : (2 : Fin 3) ≠ 0) (hwinj i h)
    · exact (by decide : (2 : Fin 3) ≠ 1) (hwinj i h)
  have hC (i : Fin 3) : (C i).Finite := (hCsub i).finite
  have hsub : R.pinches ⊆ ⋃ i, C i := by
    intro a ha
    obtain ⟨hl, hh⟩ := A.raw_eq_of_small_pinch hsmall ha
    obtain ⟨i, j, hij, hc⟩ := A.pair_on_circle_of_raw_pinch (R.mid_pos a) hl hh
    obtain ⟨k, hki, hkj⟩ := third_index i j hij
    exact mem_iUnion.mpr ⟨k, fun m => hc _ (hs i k hki m) (hs j k hkj m)⟩
  have hE : R.pinches.Finite := (finite_iUnion hC).subset hsub
  let T := Finset.univ.biUnion (fun i => (hC i).toFinset)
  have hT : hE.toFinset ⊆ T := by
    intro a ha
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub (hE.mem_toFinset.mp ha))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hC i).mem_toFinset.mpr hi⟩
  have hcard : R.pinches.ncard ≤ 3 := calc
    _ = hE.toFinset.card := Set.ncard_eq_toFinset_card _ hE
    _ ≤ T.card := Finset.card_le_card hT
    _ ≤ ∑ i : Fin 3, (hC i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 3, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by
      rw [← Set.ncard_eq_toFinset_card _ (hC i)]
      exact (Set.ncard_le_one (hC i)).mpr (fun _ ha _ hb => hCsub i ha hb))
    _ = 3 := by simp
  exact ⟨R, hE, hcard, fun _ hx => A.straddles_of_mem_clip hK hx⟩

/-- Exact small-ball contact-triangle geometry. It only requires the
pair witnesses themselves (not the entirety of each set) to be small. -/
theorem odd_cycle_joint_shadow_of_small_contacts (K : Fin 3 → Set ℂ) (p : ℂ)
    (hpair : ∀ i j : Fin 3, i ≠ j → ∃ q : Fin 3 ↪ ℂ,
      ∀ m, q m ∈ K i ∩ K j ∧ dist (q m) p ≤ 1 / 10) :
    ∃ x : jointShadow K, ∃ w : (unitGraph (jointShadow K)).Walk x x, w.IsCycle ∧ Odd w.length := by
  obtain ⟨R, hE, hcard, hsub⟩ := small_contact_collar K p hpair
  exact odd_cycle_of_translated_window hsub (R.odd_cycle_of_ncard_pinches_le_three hE hcard)

end
end HN.Collar

namespace HN.Paint

/-- No common-point contact triangle on three distinct support labels.
The sets need only be preconnected, not compact. -/
theorem no_contact_triangle_fin (P : Paint) (labels : Fin 3 ↪ Label) (K : Fin 3 → Set ℂ) {p : ℂ}
    (hK : ∀ i, IsPreconnected (K i)) (hF : ∀ i, K i ⊆ P.F (labels i))
    (hp : ∀ i, p ∈ K i)
    (hpair : ∀ i j : Fin 3, i ≠ j → ∃ q ∈ K i ∩ K j, q ≠ p) : False := by
  have hpair' (i j : Fin 3) (hij : i ≠ j) : ∃ q ∈ K i ∩ K j, q ≠ p ∧ dist q p ≤ 1 := by
    obtain ⟨q, hq, hne⟩ := hpair i j hij
    exact ⟨q, hq, hne, P.support_dist_le_one (hK i) (hF i) hq.1 (hp i)⟩
  obtain ⟨x, w, -, hw⟩ := Collar.odd_cycle_joint_shadow_of_common_point K p hp hpair'
  exact Collar.paint_avoids_three_no_odd_walk P (Collar.isOpen_jointShadow K) 0 labels
    (fun z hz i => by simpa only [zero_add] using P.strict_no_F (hK i) (hF i) (hz i)) w hw

/-- A common point and one additional common point for each pair of
preconnected support sets on three distinct labels are impossible. -/
theorem no_contact_triangle (P : Paint) {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {Ki Kj Kk : Set ℂ} (hi : IsPreconnected Ki) (hj : IsPreconnected Kj) (hk : IsPreconnected Kk)
    (hFi : Ki ⊆ P.F i) (hFj : Kj ⊆ P.F j) (hFk : Kk ⊆ P.F k) {p : ℂ}
    (hpi : p ∈ Ki) (hpj : p ∈ Kj) (hpk : p ∈ Kk)
    (hij' : ∃ q ∈ Ki ∩ Kj, q ≠ p) (hik' : ∃ q ∈ Ki ∩ Kk, q ≠ p)
    (hjk' : ∃ q ∈ Kj ∩ Kk, q ≠ p) : False := by
  let L : Fin 3 → Label := ![i,j,k]
  have hL : Injective L := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [L, hij.symm, hik.symm, hjk.symm]
  let K : Fin 3 → Set ℂ := ![Ki,Kj,Kk]
  apply P.no_contact_triangle_fin ⟨L, hL⟩ K (p := p)
  · intro a
    fin_cases a <;> assumption
  · intro a
    fin_cases a <;> assumption
  · intro a
    fin_cases a <;> assumption
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [K, Set.inter_comm]

/-- Every preconnected subset common to three distinct closed supports
is a singleton or empty. In particular no nondegenerate compact
connected common continuum is possible. -/
theorem subsingleton_of_three_supports (P : Paint) {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {K : Set ℂ}
    (hK : IsPreconnected K) (hFi : K ⊆ P.F i) (hFj : K ⊆ P.F j) (hFk : K ⊆ P.F k) : K.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hy' : ∃ q ∈ K ∩ K, q ≠ x := ⟨y, ⟨hy, hy⟩, fun h => hxy h.symm⟩
  exact P.no_contact_triangle hij hik hjk hK hK hK hFi hFj hFk hx hx hx hy' hy' hy'

/-- The nondegenerate common-continuum obstruction in connected-set form.
Compactness is not needed. -/
theorem no_common_continuum (P : Paint) {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {K : Set ℂ}
    (hK : IsConnected K) (hFi : K ⊆ P.F i) (hFj : K ⊆ P.F j) (hFk : K ⊆ P.F k) : ¬ K.Nontrivial := by
  rintro ⟨x, hx, y, hy, hxy⟩
  exact hxy (P.subsingleton_of_three_supports hij hik hjk hK.isPreconnected hFi hFj hFk hx hy)

/-- Every intersection of three distinct supports is totally disconnected. -/
theorem isTotallyDisconnected_inter_three (P : Paint) {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsTotallyDisconnected (P.F i ∩ P.F j ∩ P.F k) := by
  intro K hsub hK
  exact P.subsingleton_of_three_supports hij hik hjk hK
    (fun _ hx => (hsub hx).1.1) (fun _ hx => (hsub hx).1.2) (fun _ hx => (hsub hx).2)

/-- No small-ball contact triangle with three distinct witnesses per
pair, even without a triple common point. Only the witnesses need to
lie in the small ball. -/
theorem no_small_contact_triangle (P : Paint) (labels : Fin 3 ↪ Label) (K : Fin 3 → Set ℂ) (p : ℂ)
    (hK : ∀ i, IsPreconnected (K i)) (hF : ∀ i, K i ⊆ P.F (labels i))
    (hpair : ∀ i j : Fin 3, i ≠ j → ∃ q : Fin 3 ↪ ℂ,
      ∀ m, q m ∈ K i ∩ K j ∧ dist (q m) p ≤ 1 / 10) : False := by
  obtain ⟨x, w, -, hw⟩ := Collar.odd_cycle_joint_shadow_of_small_contacts K p hpair
  exact Collar.paint_avoids_three_no_odd_walk P (Collar.isOpen_jointShadow K) 0 labels
    (fun z hz i => by simpa only [zero_add] using P.strict_no_F (hK i) (hF i) (hz i)) w hw

end HN.Paint
