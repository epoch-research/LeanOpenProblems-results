import Submission.Fivefold.Certificate

/-! # Fivefold exclusion at one common pose

`no_lists` uses addresses relative to the center and turn. `no_lists_at`
uses the actual plane points on a translated, rotated chart. They do not
assume any particular word, winding of a word, or names on either rim.
Regularity enters only through the stated hypotheses about whole lists.
This is **not** an ordinary chromatic-number obstruction on the unit graph.
-/

namespace Erdos508.Fivefold
open Chart

/-- The deterministic fivefold test in address coordinates. `A 0` is never
queried. The zero-determinant bars only have the singleton exclusion. -/
theorem no_lists (A : ℂ → Mask)
    (small : ∀ p ∈ V, (A p).Nonempty ∧ (A p).card ≤ 2)
    (transverse : ∀ p ∈ V, ∀ q ∈ V, dist p q = 1 → (star p * q).im ≠ 0 → Disjoint (A p) (A q))
    (pin : ∀ p ∈ V, ∀ q ∈ V, dist p q = 1 → (A p).card = 1 ∨ (A q).card = 1 → Disjoint (A p) (A q))
    (rim : ∀ p ∈ V, ‖p‖ = 1 → (A p).card = 2 ∧ 2 ≤ (Finset.univ \ (A p ∪ A (-p))).card) :
    False := by
  let L (i : Site) := A (address i)
  have size (i : Site) : 1 ≤ (L i).card ∧ (L i).card ≤ 2 :=
    ⟨Finset.card_pos.mpr (small _ (address_mem i)).1, (small _ (address_mem i)).2⟩
  have unit (i : Site) (hu : (site i).UnitTest) :=
    rim _ (address_mem i) ((Coord.unit_iff _).mpr hu)
  apply Rules.impossible (L := L)
  refine ⟨size, fun i hi => (unit i hi).1, ?_⟩
  intro i j
  unfold relation; split_ifs with hbar hpar hopp
  · have hd := (Coord.dist_iff ..).mpr hbar
    by_cases h : (L i).card = 1 ∨ (L j).card = 1
    · exact Or.inl (pin _ (address_mem i) _ (address_mem j) hd h)
    · have hi := size i; have hj := size j; exact Or.inr ⟨by omega, by omega⟩
  · exact transverse _ (address_mem i) _ (address_mem j) ((Coord.dist_iff ..).mpr hbar)
      (fun he => hpar ((Coord.parallel_iff ..).mp he))
  · have he : address j = -address i := by rw [address, ← hopp.2, Coord.point_neg, address]
    simpa only [Rel.Allows, L, he] using (unit i hopp.1).2
  · trivial

/-- Apply one common turn and translation to the whole chart. -/
noncomputable def place (x u p : ℂ) : ℂ := x + u*p
noncomputable def chartAt (x u : ℂ) : Finset ℂ := V.image (place x u)

theorem place_mem {p : ℂ} (hp : p ∈ V) (x u : ℂ) : place x u p ∈ chartAt x u :=
  Finset.mem_image_of_mem _ hp

theorem center_notMem_chartAt (x : ℂ) {u : ℂ} (hu : ‖u‖ = 1) : x ∉ chartAt x u := by
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  rintro hx; obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hx
  have hz : u * p = 0 := add_eq_left.mp he
  exact zero_notMem_V ((mul_eq_zero.mp hz).resolve_left hne ▸ hp)

theorem place_dist (x : ℂ) {u : ℂ} (hu : ‖u‖ = 1) (p q : ℂ) :
    dist (place x u p) (place x u q) = dist p q := by
  simp only [place, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hu, one_mul]

theorem place_det (x : ℂ) {u : ℂ} (hu : ‖u‖ = 1) (p q : ℂ) :
    (star (place x u p - x) * (place x u q - x)).im = (star p * q).im := by
  have h : star u * u = 1 := by rw [Complex.star_def, Complex.conj_mul', hu]; norm_num
  simp only [place, add_sub_cancel_left, star_mul]
  rw [show star p * star u * (u*q) = (star u * u) * (star p*q) by ring, h, one_mul]

theorem place_opposite (x u p : ℂ) : 2*x - place x u p = place x u (-p) := by unfold place; ring

theorem opposite_mem_chartAt {x u y : ℂ} (hy : y ∈ chartAt x u) : 2*x-y ∈ chartAt x u := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  rw [place_opposite]; exact place_mem (neg_mem_V hp) x u

/-- Usable at an arbitrary center `x` and unit turn `u`, after choosing a
single pose on which all required lists are regular. Both the unit bars
and the transversality test here are in the *actual* geometry. The
antipode `2*x-y` is also on the finite chart (`opposite_mem_chartAt`). -/
theorem no_lists_at (x u : ℂ) (hu : ‖u‖ = 1) (A : ℂ → Mask)
    (small : ∀ y ∈ chartAt x u, (A y).Nonempty ∧ (A y).card ≤ 2)
    (transverse : ∀ y ∈ chartAt x u, ∀ z ∈ chartAt x u, dist y z = 1 →
      (star (y-x) * (z-x)).im ≠ 0 → Disjoint (A y) (A z))
    (pin : ∀ y ∈ chartAt x u, ∀ z ∈ chartAt x u, dist y z = 1 →
      (A y).card = 1 ∨ (A z).card = 1 → Disjoint (A y) (A z))
    (rim : ∀ y ∈ chartAt x u, dist y x = 1 →
      (A y).card = 2 ∧ 2 ≤ (Finset.univ \ (A y ∪ A (2*x-y))).card) : False := by
  apply no_lists (fun p => A (place x u p)) (fun p hp => small _ (place_mem hp x u))
  · intro p hp q hq hd ht
    exact transverse _ (place_mem hp x u) _ (place_mem hq x u) ((place_dist x hu p q).trans hd)
      (by rwa [place_det x hu])
  · intro p hp q hq hd hs
    exact pin _ (place_mem hp x u) _ (place_mem hq x u) ((place_dist x hu p q).trans hd) hs
  · intro p hp hunit
    have hd : dist (place x u p) x = 1 := by
      simpa only [place, mul_zero, add_zero] using (place_dist x hu p 0).trans ((dist_zero_right p).trans hunit)
    simpa only [place_opposite] using rim _ (place_mem hp x u) hd

end Erdos508.Fivefold
