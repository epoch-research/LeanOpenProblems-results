import Submission.Proof713.LatinExtract713.Counts

/-! # The weighted three-star selection lemma

Within one neighborhood, average over three ordered neighbors *with replacement*.
Divide out one factor of the local degree before summing across hubs. This gives a
wedge-weighted Markov principle without needing pointwise near-regularity.
The cost of a repeated direction is prohibitive, so the final directions are distinct. -/

namespace Erdos713.LatinExtract
open Finset SimpleGraph Erdos713.Twins
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma avg_three (s : Finset V) (w : V → V → ℕ) (k : ℕ)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, k ≤ w x y + w x z + w y z) :
    k * s.card^2 ≤ 3 * ∑ x ∈ s, ∑ y ∈ s, w x y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h' := sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ sum_le_sum fun z hz ↦ h x hx y hy z hz
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h'
  apply Nat.le_of_mul_le_mul_left (c := s.card) _ (card_pos.mpr hs)
  nlinarith only [h']

/-- A single tuple has total cost at most three times the wedge-weighted mean.
The division-free statement does not need uniformity, degree bounds, or symmetry of `w`. -/
theorem exists_light_star (G : SimpleGraph V) (w : V → V → ℕ) (hQ : Q G ≠ 0) :
    ∃ l x y z, x ∈ nb G l ∧ y ∈ nb G l ∧ z ∈ nb G l ∧
      (w x y + w x z + w y z) * Q G ≤ 3 * ∑ h, wedge G h w := by
  obtain ⟨l,x,hx⟩ : ∃ (l x : V), x ∈ nb G l := by
    by_contra! h
    have he (l : V) : nb G l = ∅ := eq_empty_iff_forall_notMem.mpr (h l)
    simp [Q, deg, he] at hQ
  let Has (k : ℕ) := ∃ l x y z, x ∈ nb G l ∧ y ∈ nb G l ∧ z ∈ nb G l ∧ w x y + w x z + w y z = k
  have hex : ∃ k, Has k := ⟨_, l, x, x, x, hx, hx, hx, rfl⟩
  obtain ⟨l', x', y', z', hx', hy', hz', hmin⟩ := Nat.find_spec hex
  refine ⟨l',x',y',z',hx',hy',hz',?_⟩
  rw [hmin, Q, mul_sum, mul_sum]
  apply sum_le_sum; intro v _
  apply avg_three
  intro a ha b hb c hc; exact Nat.find_min' hex (show Has _ from ⟨v,a,b,c,ha,hb,hc,rfl⟩)

/-- The directions are indexed in row, column, symbol order. -/
structure Axes (G : SimpleGraph V) where
  hub : V
  dir : Fin 3 → V
  incident : ∀ i, G.Adj (dir i) hub
  ordinary : ∀ i j, i ≠ j → Ordinary G (dir i) (dir j)

/-- Sum of direction misses and the sum of the three pencil-pair loads. -/
def misses (G : SimpleGraph V) (a : Fin 3 → V) := ∑ i, #(missing G (a i))
def loads (G : SimpleGraph V) (a : Fin 3 → V) :=
  load G (a 0) (a 1) + load G (a 0) (a 2) + load G (a 1) (a 2)

theorem Ordinary.symm {G : SimpleGraph V} {x y : V} (h : Ordinary G x y) : Ordinary G y x :=
  ⟨h.1.symm,(cg_comm G y x).trans h.2⟩

/-- Below the exact separation threshold, no collision of directions or failure of the
unique-hub condition is possible in the chosen three-star. -/
theorem exists_axes (G : SimpleGraph V) (D : ℕ) (hd : ∀ x, deg G x ≤ D)
    (hsep : 3 * budget G D < Fintype.card V * Q G) :
    ∃ a : Axes G, (2 * misses G a.dir + loads G a.dir) * Q G ≤ 3 * budget G D := by
  have hQ : Q G ≠ 0 := by rintro H; rw [H, mul_zero] at hsep; omega
  obtain ⟨l,x,y,z,hx,hy,hz,hw⟩ := exists_light_star G (cost G) hQ
  have hav := hw.trans (Nat.mul_le_mul_left 3 (sum_wedge_cost_le G D hd))
  have hlt : cost G x y + cost G x z + cost G y z < Fintype.card V := Nat.lt_of_mul_lt_mul_right (hav.trans_lt hsep)
  have hok (u v : V) (hh : cost G u v < Fintype.card V) : Ordinary G u v := by
    by_contra h; simp [cost, h] at hh
  have hxy := hok x y (by omega)
  have hxz := hok x z (by omega)
  have hyz := hok y z (by omega)
  let a : Fin 3 → V := ![x,y,z]
  have inc (i : Fin 3) : G.Adj (a i) l := by
    fin_cases i
    · exact (mem_nb.mp hx).symm
    · exact (mem_nb.mp hy).symm
    · exact (mem_nb.mp hz).symm
  have ord (i j : Fin 3) (hij : i ≠ j) : Ordinary G (a i) (a j) := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hxy | exact hxz | exact hyz | exact hxy.symm | exact hxz.symm | exact hyz.symm
  refine ⟨⟨l, a, inc, ord⟩, ?_⟩
  have e : 2 * misses G a + loads G a = cost G x y + cost G x z + cost G y z := by
    simp [misses, loads, a, cost, hxy, hxz, hyz, Fin.sum_univ_three]; ring
  exact e ▸ hav

end
end Erdos713.LatinExtract
