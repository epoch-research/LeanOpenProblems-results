import Submission.SparseHalf.Greedy

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

/-- A fractional substitute for the set D in the source proof. -/
theorem low_capacity (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : mass w = 1)
    (a : ℝ) (ha : a < 1 / 2)
    (hmax : ∀ C : Finset V, G.IsIndepSet (C : Set V) → mass (restrict w C) ≤ a)
    (B : Finset V) (hb : mass (restrict w B) < 1 / 2)
    (hstop : ∀ v, v ∉ B → 1 / 2 - a < degree G (restrict w B) v) :
    ∃ D : V → ℝ, (∀ v, 0 ≤ D v) ∧ (∀ v, restrict w B v + D v ≤ w v) ∧
      mass D = 1 - a - mass (restrict w B) ∧
      ∀ v, D v ≠ 0 → 1 / 2 - a ≤ degree G (restrict w B) v ∧
        degree G (restrict w B) v ≤ mass (restrict w B) / 2 := by
  classical
  let b := mass (restrict w B)
  let C := univ.filter (fun v ↦ b / 2 < degree G (restrict w B) v)
  have hC : G.IsIndepSet (C : Set V) := by
    intro u hu v hv huv hadj
    have hu' : b / 2 < degree G (restrict w B) u := (mem_filter.mp hu).2
    have hv' : b / 2 < degree G (restrict w B) v := (mem_filter.mp hv).2
    have := adjacent_degrees_le G hG (restrict_nonneg hw B) hadj
    change degree G (restrict w B) u + degree G (restrict w B) v ≤ b at this
    linarith
  have hCa := hmax C hC
  let L := univ.filter (fun v ↦ v ∉ B ∧ degree G (restrict w B) v ≤ b / 2)
  let l := restrict w L
  let d := 1 - a - b
  have hd : 0 < d := by dsimp [d, b]; linarith
  have hl : ∀ v, 0 ≤ l v := restrict_nonneg hw L
  have hcover : ∀ v, w v ≤ restrict w B v + restrict w C v + l v := by
    intro v
    by_cases hvB : v ∈ B
    · rw [show restrict w B v = w v by simp [restrict, hvB]]
      linarith [restrict_nonneg hw C v, hl v]
    · by_cases hvC : b / 2 < degree G (restrict w B) v
      · have hc : v ∈ C := by simp [C, hvC]
        rw [show restrict w C v = w v by simp [restrict, hc]]
        linarith [restrict_nonneg hw B v, hl v]
      · have hvL : v ∈ L := by simp [L, hvB, le_of_not_gt hvC]
        rw [show l v = w v by simp [l, restrict, hvL]]
        linarith [restrict_nonneg hw B v, restrict_nonneg hw C v]
  have hml : d ≤ mass l := by
    have hh := mass_mono hcover
    rw [mass_add, mass_add, hw1] at hh
    dsimp [d, b]
    linarith
  have hmlpos : 0 < mass l := hd.trans_le hml
  let c := d / mass l
  have hc0 : 0 ≤ c := div_nonneg hd.le hmlpos.le
  have hc1 : c ≤ 1 := (div_le_one hmlpos).mpr hml
  refine ⟨fun v ↦ c * l v, (fun v ↦ mul_nonneg hc0 (hl v)), ?_, ?_, ?_⟩
  · intro v
    have hcl : c * l v ≤ l v := by nlinarith [hl v]
    by_cases hvB : v ∈ B
    · have hlv : l v = 0 := by simp [l, restrict, L, hvB]
      simp [restrict, hvB, hlv]
    · have hlw : l v ≤ w v := restrict_le hw L v
      simp only [restrict, hvB, ↓reduceIte, zero_add]
      linarith
  · rw [mass_smul]
    change d / mass l * mass l = d
    exact div_mul_cancel₀ _ (ne_of_gt hmlpos)
  · intro v hv
    have hlv : l v ≠ 0 := fun hz ↦ hv (by simp [hz])
    have hvL : v ∈ L := by
      by_contra hn
      exact hlv (by simp [l, restrict, hn])
    have hh := (mem_filter.mp hvL).2
    exact ⟨(hstop v hh.1).le, hh.2⟩

lemma support_degree_bound (G : SimpleGraph V) (B D y : V → ℝ) (c : ℝ)
    (hy : ∀ v, 0 ≤ y v) (hyD : ∀ v, y v ≤ D v)
    (hD : ∀ v, D v ≠ 0 → degree G B v ≤ c) :
    bilin G B y ≤ c * mass y := by
  apply bilin_degree_le G hy
  intro v hv
  apply hD v
  intro hz
  have := hyD v
  rw [hz] at this
  exact hv (le_antisymm this (hy v))

/-- The first case: fill from an independent neighborhood. -/
theorem high_neighbor_completion (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w B D : V → ℝ) (hB : ∀ v, 0 ≤ B v) (hD : ∀ v, 0 ≤ D v)
    (hbox : ∀ v, B v + D v ≤ w v) (hb : mass B < 1 / 2)
    (hdeg : ∀ v, D v ≠ 0 → degree G B v ≤ mass B / 2)
    (v : V) (hv : 1 / 2 - mass B ≤ degree G D v) :
    ∃ x, Half w x ∧ energy G x ≤ energy G B + mass B / 2 * (1 / 2 - mass B) := by
  let t := 1 / 2 - mass B
  let z := degree G D v
  have ht : 0 < t := by dsimp [t]; linarith
  have hz : 0 < z := ht.trans_le hv
  let c := t / z
  let e := fun u ↦ c * neighbors G D v u
  have hc0 : 0 ≤ c := div_nonneg ht.le hz.le
  have hc1 : c ≤ 1 := (div_le_one hz).mpr hv
  have he0 : ∀ u, 0 ≤ e u := fun u ↦ mul_nonneg hc0 (neighbors_nonneg G hD v u)
  have heD : ∀ u, e u ≤ D u := by
    intro u
    have h1 := neighbors_nonneg G hD v u
    have h2 := neighbors_le G hD v u
    dsimp [e]
    nlinarith
  have hem : mass e = t := by
    rw [show e = fun u ↦ c * neighbors G D v u from rfl, mass_smul, neighbors_mass]
    exact div_mul_cancel₀ _ (ne_of_gt hz)
  have hee : energy G e = 0 := by
    dsimp [e]
    rw [energy_smul, neighbors_energy G hG]
    ring
  refine ⟨fun u ↦ B u + e u, ⟨?_, ?_⟩, ?_⟩
  · intro u
    exact ⟨add_nonneg (hB u) (he0 u), by linarith [heD u, hbox u]⟩
  · change mass (fun u ↦ B u + e u) = 1 / 2
    rw [mass_add, hem]
    dsimp [t]
    ring
  · rw [energy_add, hee, add_zero]
    have hh := support_degree_bound G B D e (mass B / 2) he0 heD hdeg
    rw [hem] at hh
    dsimp [t] at hh
    linarith

/-- A single half in the second case, before averaging over its pivot. -/
theorem low_neighbor_completion (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w B D : V → ℝ) (hB : ∀ v, 0 ≤ B v) (hD : ∀ v, 0 ≤ D v)
    (hbox : ∀ v, B v + D v ≤ w v)
    (_ht : 0 ≤ 1 / 2 - mass B) (hd : 1 / 2 - mass B < mass D)
    (hdeg : ∀ v, D v ≠ 0 → degree G B v ≤ mass B / 2)
    (v : V) (hv : degree G D v ≤ 1 / 2 - mass B) :
    ∃ x, Half w x ∧ energy G x ≤ energy G B + bilin G B (neighbors G D v) +
      mass B / 2 * (1 / 2 - mass B - degree G D v) +
      degree G D v * (1 / 2 - mass B - degree G D v) +
      (1 / 2 - mass B - degree G D v)^2 / 4 := by
  let E := neighbors G D v
  let F := fun u ↦ D u - E u
  let t := 1 / 2 - mass B
  let z := degree G D v
  have hE : ∀ u, 0 ≤ E u := neighbors_nonneg G hD v
  have hED : ∀ u, E u ≤ D u := neighbors_le G hD v
  have hF : ∀ u, 0 ≤ F u := fun u ↦ sub_nonneg.mpr (hED u)
  have hFD : ∀ u, F u ≤ D u := fun u ↦ sub_le_self _ (hE u)
  have hFm : mass F = mass D - z := by simp [F, mass, sum_sub_distrib, E, degree, neighbors, z]
  have hFpos : 0 < mass F := by rw [hFm]; dsimp [z]; linarith
  let p := (t - z) / mass F
  have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr hv) hFpos.le
  have hp1 : p ≤ 1 := by
    apply (div_le_one hFpos).mpr
    rw [hFm]
    dsimp [t]
    linarith
  have hpF : p * mass F = t - z := div_mul_cancel₀ _ (ne_of_gt hFpos)
  have hEe : energy G E = 0 := neighbors_energy G hG D v
  have hBF := support_degree_bound G B D F (mass B / 2) hF hFD hdeg
  have hEF : bilin G E F ≤ z * mass F := bilin_le_mass_product G E F hE hF
  have hFF := weighted_mantel G hG F hF
  let x := fun u ↦ B u + (E u + p * F u)
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro u
    have hpf : p * F u ≤ F u := by nlinarith [hF u]
    constructor
    · exact add_nonneg (hB u) (add_nonneg (hE u) (mul_nonneg hp0 (hF u)))
    · have hx : x u ≤ B u + D u := by dsimp [x, F] at *; linarith
      exact hx.trans (hbox u)
  · change mass x = 1 / 2
    dsimp [x]
    rw [mass_add, mass_add, mass_smul, neighbors_mass, hpF]
    dsimp [t, z]
    ring
  · have hid : energy G x = energy G B + bilin G B E + p * bilin G B F +
        p * bilin G E F + p^2 * energy G F := by
      dsimp [x]
      rw [energy_add, energy_add, energy_smul, hEe, bilin_smul_right,
        bilin_add_right, bilin_smul_right]
      ring
    rw [hid]
    change _ ≤ energy G B + bilin G B E + mass B / 2 * (t-z) + z*(t-z) + (t-z)^2/4
    calc
      _ ≤ energy G B + bilin G B E + p * (mass B / 2 * mass F) +
          p * (z * mass F) + p^2 * ((mass F)^2/4) := by
        nlinarith [mul_le_mul_of_nonneg_left hBF hp0, mul_le_mul_of_nonneg_left hEF hp0,
          mul_le_mul_of_nonneg_left hFF (sq_nonneg p)]
      _ = _ := by rw [← hpF]; ring

end SparseHalf
