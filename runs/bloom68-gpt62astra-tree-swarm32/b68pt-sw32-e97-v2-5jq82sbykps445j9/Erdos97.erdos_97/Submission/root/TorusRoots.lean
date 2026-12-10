import FormalConjecturesUtil

/-! Nearest complex roots of a monic polynomial whose value is small. -/
namespace TorusRoots
open Filter Polynomial
open scoped Topology

private theorem prodNorm (s : Multiset ℂ) (a : ℂ) :
    ‖(s.map fun b => a - b).prod‖ = (s.map fun b => ‖a - b‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]

theorem nearRoot {p : ℂ[X]} (hm : p.Monic) {n : ℕ} (hd : p.natDegree = n)
    (hn : 0 < n) (a : ℂ) : ∃ z : ℂ, p.eval z = 0 ∧ dist a z ^ n ≤ ‖p.eval a‖ := by
  classical
  have hc : p.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hd
  have hnle : p.roots ≠ 0 := by
    intro hz
    rw [hz, Multiset.card_zero] at hc
    omega
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image p.roots.toFinset (dist a) (Multiset.toFinset_nonempty.mpr hnle)
  refine ⟨z, (Polynomial.mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hz), ?_⟩
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm, prodNorm]
  have hh := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ : ℂ => dist a z) (fun b : ℂ => ‖a-b‖)
    (fun _ _ => dist_nonneg) (fun b hb => by simpa [dist_eq_norm] using hmin b (Multiset.mem_toFinset.mpr hb))
  simpa [Multiset.map_const', Multiset.prod_replicate, hc] using hh

end TorusRoots
