import Submission.HN.CollarRadial
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Topology.Baire.Lemmas

/-! # Finite exact unit cycles and the dense-open painting -/

open Set Metric Function Topology
open scoped Topology

namespace HN.Collar

/-- The exact unit-distance graph of a subset of the plane. -/
def unitGraph (W : Set ℂ) : SimpleGraph W where
  Adj x y := dist (x : ℂ) (y : ℂ) = 1
  symm := ⟨fun x y h => (dist_comm (y : ℂ) (x : ℂ)).trans h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- A shortest odd closed walk is a cycle: an interior repeat would split
it into two shorter closed walks, one of them odd. -/
private theorem odd_cycle_of_odd_walk {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (hw : Odd w.length) :
    ∃ x, ∃ q : G.Walk x x, q.IsCycle ∧ Odd q.length := by
  classical
  let P := fun n => ∃ x, ∃ q : G.Walk x x, q.length = n ∧ Odd q.length
  have hP : ∃ n, P n := ⟨w.length, u, w, rfl, hw⟩
  obtain ⟨x, q, hlen, hodd⟩ := Nat.find_spec hP
  refine ⟨x, q, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, hodd⟩
  · rw [q.tail.isPath_iff_injective_get_support]
    intro i j hij
    have hlenTail := q.tail.length_support
    have hi : i.val ≤ q.tail.length := by have := i.isLt; omega
    have hj : j.val ≤ q.tail.length := by have := j.isLt; omega
    have hrepeat : q.getVert (i.val + 1) = q.getVert (j.val + 1) := by
      rw [← q.getVert_tail, ← q.getVert_tail, SimpleGraph.Walk.getVert_eq_support_getElem _ hi,
        SimpleGraph.Walk.getVert_eq_support_getElem _ hj]
      exact hij
    by_contra hn
    have hne : i.val ≠ j.val := fun h => hn (Fin.ext h)
    have hp : 0 < q.length := by have := Nat.odd_iff.mp hodd; omega
    have hli : i.val + 1 ≤ q.length := by rw [SimpleGraph.Walk.length_tail] at hi; omega
    have hlj : j.val + 1 ≤ q.length := by rw [SimpleGraph.Walk.length_tail] at hj; omega
    have split (a b : ℕ) (hab : a < b) (ha : 0 < a) (hb : b ≤ q.length)
        (h : q.getVert a = q.getVert b) : False := by
      have hm : (q.drop a).getVert (b - a) = q.getVert a := by
        rw [SimpleGraph.Walk.drop_getVert, show a + (b - a) = b by omega, h]
      let A := ((q.drop a).take (b - a)).copy rfl hm
      let B := (q.take a).append ((q.drop b).copy h.symm rfl)
      have hA : A.length = b - a := by
        simp [A, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length, min_eq_left (by omega : b - a ≤ q.length - a)]
      have hB : B.length = a + (q.length - b) := by
        simp [B, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length,
          min_eq_left (by omega : a ≤ q.length)]
      rw [Nat.odd_iff] at hodd
      by_cases ho : Odd A.length
      · have hmin := Nat.find_min' hP ⟨_, A, rfl, ho⟩
        omega
      · have ho' : Odd B.length := by
          have he := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
          rw [Nat.odd_iff]
          omega
        have hmin := Nat.find_min' hP ⟨_, B, rfl, ho'⟩
        omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact split (i.val + 1) (j.val + 1) (by omega) (by omega) hlj hrepeat
    · exact split (j.val + 1) (i.val + 1) (by omega) (by omega) hli hrepeat.symm
  · have hn : q.length ≠ 1 := fun h => G.irrefl (q.adj_of_length_eq_one h)
    rw [Nat.odd_iff] at hodd
    omega

/-- Non-bipartiteness in the exact unit graph yields a finite simple odd cycle. -/
theorem exists_odd_cycle {W : Set ℂ} (h : ¬ ∃ c : ℂ → Bool, ProperOn W c) :
    ∃ x : W, ∃ w : (unitGraph W).Walk x x, w.IsCycle ∧ Odd w.length := by
  classical
  have hn : ¬ (unitGraph W).Colorable 2 := by
    rintro ⟨C⟩
    let c := fun x : ℂ => if hx : x ∈ W then finTwoEquiv (C ⟨x, hx⟩) else false
    apply h
    refine ⟨c, fun {x y} hx hy hxy => ?_⟩
    simpa [c, hx, hy] using (fun he => C.valid (show (unitGraph W).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      (finTwoEquiv.injective he) : finTwoEquiv (C ⟨x, hx⟩) ≠ finTwoEquiv (C ⟨y, hy⟩))
  rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hn
  push Not at hn
  obtain ⟨x, w, hw⟩ := hn
  exact odd_cycle_of_odd_walk w (Nat.not_even_iff_odd.mp hw)

/-- The unit-centred collar contains a finite simple odd cycle whenever
its finite pinch set contains no full regular hexagon orbit. -/
theorem Radial.odd_cycle_of_no_full_orbit (R : Radial) (hR : R.Centered) (hE : R.pinches.Finite)
    (hslot : ∀ a, ∃ j : Fin 6, slot j a ∉ R.pinches) :
    ∃ x : R.window, ∃ w : (unitGraph R.window).Walk x x, w.IsCycle ∧ Odd w.length :=
  exists_odd_cycle (R.no_binary_of_no_full_orbit hR hE hslot)

/-- A thin collar with finitely many pinches and at most one pinch
of degree at least two contains a finite simple odd unit cycle. -/
theorem Radial.odd_cycle_of_subsingleton_branchingPinches (R : Radial)
    (hE : R.pinches.Finite) (hB : R.branchingPinches.Subsingleton) :
    ∃ x : R.window, ∃ w : (unitGraph R.window).Walk x x, w.IsCycle ∧ Odd w.length :=
  exists_odd_cycle (R.no_binary_of_subsingleton_branchingPinches hE hB)

/-- A finite set of sites in an open window can be moved by a *single*
translation, staying in that window and landing in actual open colours. -/
private theorem translate_sites (P : Paint) {V : Set ℂ} (hV : IsOpen V) {ι : Type*} [Finite ι]
    (site : ι → ℂ) (hsite : ∀ i, site i ∈ V) :
    ∃ t : ℂ, ∀ i, t + site i ∈ V ∧ ∃ k, t + site i ∈ P.openColor k := by
  let O := ⋃ k, P.openColor k
  have hO : IsOpen O := isOpen_iUnion P.isOpen_color
  let T := fun i : ι => Homeomorph.addRight (site i)
  let A := fun i => T i ⁻¹' V
  let B := fun i => T i ⁻¹' O
  have ha : IsOpen (⋂ i, A i) := isOpen_iInter_of_finite (fun i => hV.preimage (T i).continuous)
  have hzero : (0 : ℂ) ∈ ⋂ i, A i := mem_iInter.mpr (fun i => by simpa [A, T] using hsite i)
  have hd : Dense (⋂ i, B i) := dense_iInter_of_isOpen
    (fun i => hO.preimage (T i).continuous) (fun i => P.dense.preimage (T i).isOpenMap)
  obtain ⟨t, ht, ht'⟩ := hd.exists_mem_open ha ⟨0, hzero⟩
  refine ⟨t, fun i => ⟨mem_iInter.mp ht' i, ?_⟩⟩
  exact mem_iUnion.mp (mem_iInter.mp ht i)

/-- A finite exact odd unit walk in an open window must meet at least
one of any three prescribed supports of a five-label paint. The window
may be specified in coordinates relative to a centre `p`. -/
theorem paint_avoids_three_no_odd_walk (P : Paint) {W : Set ℂ} (hW : IsOpen W) (p : ℂ)
    (labels : Fin 3 ↪ Label) (havoid : ∀ x ∈ W, ∀ i, p + x ∉ P.F (labels i))
    {u : W} (w : (unitGraph W).Walk u u) : ¬ Odd w.length := by
  classical
  let S : Set W := (↑w.support.toFinset : Set W)
  let V := (Homeomorph.addLeft p).symm ⁻¹' (W : Set ℂ)
  have hV : IsOpen V := hW.preimage (Homeomorph.addLeft p).symm.continuous
  have hs (x : W) : p + (x : ℂ) ∈ V := by
    change -p + (p + (x : ℂ)) ∈ W
    simpa only [neg_add_cancel_left] using x.property
  obtain ⟨t, ht⟩ := translate_sites P hV (fun x : S => p + (x.1 : ℂ)) (fun x => hs x.1)
  choose k hk using fun x : S => (ht x).2
  let A : Finset Label := Finset.univ.image labels
  have hA : A.card = 3 := by simp [A, Finset.card_image_of_injective _ labels.injective]
  have hAc : Aᶜ.card = 2 := by rw [Finset.card_compl, hA]; decide
  let e := Finset.equivFinOfCardEq hAc
  have hkc (x : S) : k x ∈ Aᶜ := by
    apply Finset.mem_compl.mpr
    rintro h
    obtain ⟨i, -, heq⟩ := Finset.mem_image.mp h
    have hxV := (ht x).1
    change -p + (t + (p + (x.1 : ℂ))) ∈ W at hxV
    rw [show -p + (t + (p + (x.1 : ℂ))) = t + (x.1 : ℂ) by abel] at hxV
    have hf : p + (t + (x.1 : ℂ)) ∈ P.F (labels i) := by
      rw [heq, show p + (t + (x.1 : ℂ)) = t + (p + (x.1 : ℂ)) by abel]
      exact P.openColor_subset_F _ (hk x)
    exact havoid _ hxV i hf
  let C : ((unitGraph W).induce S).Coloring Bool := ⟨fun x => finTwoEquiv (e ⟨k x, hkc x⟩), by
    intro x y hxy he
    have hke : k x = k y := congrArg Subtype.val (e.injective (finTwoEquiv.injective he))
    have hx := hk x
    rw [hke] at hx
    apply P.independent _ hx (hk y)
    change dist (x.1 : ℂ) (y.1 : ℂ) = 1 at hxy
    rwa [dist_add_left, dist_add_left]⟩
  let q := w.induce S (fun x hx => List.mem_toFinset.mpr hx)
  have heven : Even q.length := (C.even_length_iff_congr q).mpr Iff.rfl
  have hlen : q.length = w.length := by
    rw [← SimpleGraph.Walk.length_map (SimpleGraph.Embedding.induce S).toHom q]
    simp [q]
  exact Nat.not_odd_iff_even.mpr (hlen ▸ heven)

end HN.Collar
