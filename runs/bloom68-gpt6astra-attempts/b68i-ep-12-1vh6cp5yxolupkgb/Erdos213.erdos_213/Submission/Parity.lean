import Submission.ConfigCertificates

/-! Four planar points cannot have six odd integral distances. -/

namespace Erdos213.Parity

open EuclideanGeometry ConfigCertificates

def gramRelation {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  4 * a * b * c + (a + b - d) * (a + c - e) * (b + c - f) -
    a * (b + c - f)^2 - b * (a + c - e)^2 - c * (a + b - d)^2

set_option maxHeartbeats 4000000 in
theorem planar_gram_relation (p q r s : Plane) :
    gramRelation (dist p q ^ 2) (dist p r ^ 2) (dist p s ^ 2)
      (dist q r ^ 2) (dist q s ^ 2) (dist r s ^ 2) = 0 := by
  simp only [gramRelation, dist_sq_eq]
  ring

theorem odd_sq_mod_four {z : ℤ} (h : Odd z) : (z : ZMod 4)^2 = 1 := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  have heval : ∀ k : ZMod 4, (2 * k + 1)^2 = 1 := by decide +kernel
  exact heval (k : ZMod 4)

set_option maxHeartbeats 4000000 in
theorem not_six_odd_distances (p q r s : Plane) (a b c d e f : ℤ)
    (ha : dist p q = a) (hb : dist p r = b) (hc : dist p s = c)
    (hd : dist q r = d) (he : dist q s = e) (hf : dist r s = f)
    (hoa : Odd a) (hob : Odd b) (hoc : Odd c) (hod : Odd d) (hoe : Odd e) (hof : Odd f) :
    False := by
  have hreal := planar_gram_relation p q r s
  rw [ha, hb, hc, hd, he, hf] at hreal
  have hint : gramRelation (a^2) (b^2) (c^2) (d^2) (e^2) (f^2) = 0 := by
    unfold gramRelation at hreal ⊢
    exact_mod_cast hreal
  have hmod : gramRelation ((a : ZMod 4)^2) ((b : ZMod 4)^2) ((c : ZMod 4)^2)
      ((d : ZMod 4)^2) ((e : ZMod 4)^2) ((f : ZMod 4)^2) = 0 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod 4) hint
    simpa only [gramRelation, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_zero] using hcast
  rw [odd_sq_mod_four hoa, odd_sq_mod_four hob, odd_sq_mod_four hoc,
    odd_sq_mod_four hod, odd_sq_mod_four hoe, odd_sq_mod_four hof] at hmod
  norm_num [gramRelation] at hmod
  exact (by decide : (2 : ZMod 4) ≠ 0) hmod

theorem no_four_pairwise_odd_integer_distances (p : Fin 4 → Plane) :
    ¬ ∀ i j : Fin 4, i ≠ j → ∃ z : ℤ, Odd z ∧ dist (p i) (p j) = z := by
  intro h
  obtain ⟨a, hoa, ha⟩ := h 0 1 (by decide)
  obtain ⟨b, hob, hb⟩ := h 0 2 (by decide)
  obtain ⟨c, hoc, hc⟩ := h 0 3 (by decide)
  obtain ⟨d, hod, hd⟩ := h 1 2 (by decide)
  obtain ⟨e, hoe, he⟩ := h 1 3 (by decide)
  obtain ⟨f, hof, hf⟩ := h 2 3 (by decide)
  exact not_six_odd_distances (p 0) (p 1) (p 2) (p 3) a b c d e f
    ha hb hc hd he hf hoa hob hoc hod hoe hof

/-- A planar set whose distinct-point distances are odd integers has at most three points. -/
theorem ncard_le_three_of_pairwise_odd (S : Set Plane)
    (h : S.Pairwise (fun p q => ∃ z : ℤ, Odd z ∧ dist p q = z)) : S.ncard ≤ 3 := by
  by_contra hlarge
  obtain ⟨T, hTS, hcard⟩ := Set.exists_subset_card_eq (show 4 ≤ S.ncard by omega)
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := Set.ncard_eq_four.mp hcard
  have hp : p ∈ S := hTS (by simp)
  have hq : q ∈ S := hTS (by simp)
  have hr : r ∈ S := hTS (by simp)
  have hs : s ∈ S := hTS (by simp)
  obtain ⟨a, hoa, ha⟩ := h hp hq hpq
  obtain ⟨b, hob, hb⟩ := h hp hr hpr
  obtain ⟨c, hoc, hc⟩ := h hp hs hps
  obtain ⟨d, hod, hd⟩ := h hq hr hqr
  obtain ⟨e, hoe, he⟩ := h hq hs hqs
  obtain ⟨f, hof, hf⟩ := h hr hs hrs
  exact not_six_odd_distances p q r s a b c d e f ha hb hc hd he hf
    hoa hob hoc hod hoe hof

/-- Every planar integral-distance set with at least four points contains an even distance. -/
theorem exists_even_distance (S : Set Plane) (hlarge : 4 ≤ S.ncard)
    (h : S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ z : ℤ, Even z ∧ dist p q = z := by
  classical
  by_contra heven
  have hodd : S.Pairwise (fun p q => ∃ z : ℤ, Odd z ∧ dist p q = z) := by
    intro p hp q hq hpq
    obtain ⟨z, hz⟩ := h hp hq hpq
    by_cases he : Even z
    · exact (heven ⟨p, hp, q, hq, hpq, z, he, hz.symm⟩).elim
    · exact ⟨z, Int.not_even_iff_odd.mp he, hz.symm⟩
  have hsmall := ncard_le_three_of_pairwise_odd S hodd
  omega

end Erdos213.Parity

