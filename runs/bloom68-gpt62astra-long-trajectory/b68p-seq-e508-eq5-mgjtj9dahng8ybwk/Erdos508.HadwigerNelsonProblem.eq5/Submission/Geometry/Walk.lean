import Submission.Geometry.Targets

/-! # A bounded walk of switched triples

Always take slot zero. The accumulated displacement is a geometric series
in `moser`, so the centers stay on one circle. The circle contains only
finitely many exact triples, whereas the Moser turn has infinite order.
-/

namespace Erdos508.Geometry
open Set

/-- In a compact window, exact triples are finite: group them by the
unordered pair of names outside the center's list. -/
theorem Cover.finite_exact_triples (C : Cover) (hp : C.PairFinite) (ht : C.TripleRims)
    (K : Set ℂ) (hK : IsCompact K) : {x ∈ K | (C.L x).card = 3}.Finite := by
  let Pair := {s : Mask // s.card = 2}
  let locus (p : Pair) := {x ∈ K | (C.L x)ᶜ = p.val}
  have fin (p : Pair) : (locus p).Finite := by
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp p.property
    exact (hp a b hab K hK).subset fun x hx => ⟨hx.1, ht hab (hx.2.trans he)⟩
  apply (finite_iUnion fin).subset
  rintro x ⟨hx, h₃⟩
  have h₂ : (C.L x)ᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, h₃]
  exact mem_iUnion.mpr ⟨⟨_, h₂⟩, hx, rfl⟩

/-- Following just the first slot makes the centers a bounded orbit. For a
nonidentity turn `m`, the `n`th center is `(x - a) + a * m^n`, where
`a * (m - 1) = u`. Thus the powers can be recovered from the centers. -/
private theorem finite_walk_powers {C : Cover} (hp : C.PairFinite) (ht : C.TripleRims)
    {x : ℂ} {u m : Circle} (start : C.FlipsAt x u)
    (step : ∀ y v, C.FlipsAt y v → C.FlipsAt (y + (v : ℂ)) (m * v)) :
    (range (fun n : ℕ => m ^ n)).Finite := by
  by_cases hm : m = 1
  · simp [hm]
  have hd : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hm (Circle.coe_eq_one.mp h))
  let a : ℂ := (u : ℂ) / ((m : ℂ) - 1)
  have ha : a ≠ 0 := div_ne_zero (Circle.coe_ne_zero u) hd
  have hau : a * ((m : ℂ) - 1) = u := div_mul_cancel₀ _ hd
  let site (t : Circle) : ℂ := x - a + a * (t : ℂ)
  have advance (t : Circle) : site (m * t) = site t + (t : ℂ) * (u : ℂ) := by
    simp only [site, Circle.coe_mul]; rw [← hau]; ring
  have walk (n : ℕ) : C.FlipsAt (site (m ^ n)) (m ^ n * u) := by
    induction n with
    | zero => simpa [site] using start
    | succ n ih =>
      rw [pow_succ', advance, mul_assoc]
      simpa only [Circle.coe_mul] using step _ _ ih
  have bounded (t : Circle) : site t ∈ Metric.closedBall (x - a) ‖a‖ := by
    simp [site, Metric.mem_closedBall, dist_eq_norm, Circle.norm_coe]
  have inj : Function.Injective site := fun _ _ h =>
    Circle.ext (mul_left_cancel₀ ha (add_left_cancel h))
  have fin := C.finite_exact_triples hp ht _ (isCompact_closedBall (x - a) ‖a‖)
  apply (fin.preimage inj.injOn).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨bounded _, (walk n).1⟩

/-- A torsion Moser turn would have integral trace, but its trace is `5/3`. -/
theorem moser_not_isOfFinOrder : ¬ IsOfFinOrder moser := by
  intro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have he' : (moser : ℂ) ^ n = 1 := congrArg ((↑) : Circle → ℂ) he
  have hi : IsIntegral ℤ (moser : ℂ) := .of_pow hn (he' ▸ isIntegral_one)
  have htrace := hi.add (map_isIntegral_int (starRingEnd ℂ) hi)
  have trace_eq : (moser : ℂ) + (starRingEnd ℂ) moser = ((5 / 3 : ℚ) : ℂ) := by
    rw [Complex.add_conj, show (moser : ℂ).re = 5 / 6 from rfl]
    norm_num
  rw [trace_eq, IsIntegral.ratCast_iff] at htrace
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral htrace
  exact (by norm_num : (5 / 3 : ℚ).den ≠ 1) (hz ▸ Rat.den_intCast z)

/-- A switched triple cannot propagate forever to all six prescribed children. -/
theorem Cover.walk_false (C : Cover) (hp : C.PairFinite) (ht : C.TripleRims)
    (start : ∃ x u, C.FlipsAt x u)
    (step : ∀ x u, C.FlipsAt x u → ∀ i : Fin 6,
      C.FlipsAt (x + (u : ℂ) * (hex i : ℂ)) (moser * u)) : False := by
  obtain ⟨x, u, h⟩ := start
  have fin := finite_walk_powers hp ht h (m := moser) fun y v hv => by
    simpa only [hex_zero, Circle.coe_one, mul_one] using step y v hv 0
  exact infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr moser_not_isOfFinOrder) fin

end Erdos508.Geometry
