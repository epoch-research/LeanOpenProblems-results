import Submission.HueCoeff2

/-!
# Selecting a table at the main prime

The table's dimension, denominator and coefficient bounds may depend arbitrarily on the square
mask. The set of masks is finite, so the main prime can nevertheless dominate every such bound.
-/

namespace Erdos66.HueCoeff
noncomputable section

variable {J : Type} {a b : J → ℤ} {G : Finset J}

/-- Rank for APIs expecting an integer-dimensional coordinate vector. -/
abbrev Table.rank (T : Table a b G) := Fintype.card T.M.I

theorem Table.rank_pos (T : Table a b G) : 0 < T.rank := Fintype.card_pos

/-- The integral coordinate basis indexed consecutively. -/
def Table.finBasis (T : Table a b G) : Module.Basis (Fin T.rank) ℤ T.M.R :=
  T.M.basis.reindex (Fintype.equivFin T.M.I)

@[simp] theorem Table.finBasis_repr (T : Table a b G) (x : T.M.R) (j : Fin T.rank) :
    T.finBasis.repr x j = T.M.coords x ((Fintype.equivFin T.M.I).symm j) := by
  rw [Table.finBasis,Module.Basis.repr_reindex_apply,RadicalOrder.Model.basis,
    Module.Basis.ofEquivFun_repr_apply]

/-- A common threshold for the finitely many bad primes in the integral relations. -/
def Table.badPrimeBound [Fintype J] (T : Table a b G) : ℕ :=
  max 2 (max T.D.natAbs (Finset.univ.sup fun j => (a j * b j).natAbs))

private theorem int_not_dvd {p : ℕ} {z : ℤ} (hz : z ≠ 0) (hp : z.natAbs < p) : ¬(p : ℤ) ∣ z := by
  intro h
  have H := Int.natAbs_le_of_dvd_ne_zero h hz
  exact hp.not_ge (by simpa using H)

private theorem bound_data [Fintype J] (T : Table a b G) (p : ℕ)
    (h : T.badPrimeBound < p) (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) :
    p ≠ 2 ∧ ¬(p : ℤ) ∣ T.D ∧ ∀ j, ¬(p : ℤ) ∣ a j*b j := by
  have h2 := (le_max_left ..).trans_lt h
  refine ⟨Ne.symm h2.ne, int_not_dvd T.nonzero ?_,fun j => int_not_dvd (mul_ne_zero (ha j) (hb j)) ?_⟩
  · exact ((le_max_left ..).trans (le_max_right ..)).trans_lt h
  · exact ((Finset.le_sup (f:=fun j => (a j * b j).natAbs) (Finset.mem_univ j)).trans
      ((le_max_right ..).trans (le_max_right ..))).trans_lt h

/-- A single quantitatively good auxiliary prime supplies exactly `rank` simultaneous maps,
separating all small nonzero digit vectors even if the full integer norm is very large. -/
theorem Table.auxFin [Fintype J] (T : Table a b G) (p : ℕ) [Fact p.Prime]
    (h : T.badPrimeBound < p) (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) :
    (T.D : GaloisField p 2) ≠ 0 ∧
    ∃ f : Fin T.rank → (T.M.R →+* GaloisField p 2),
      ∀ x : T.M.R, (∀ i, f i x = 0) → ∀ j, (p : ℤ) ∣ T.finBasis.repr x j := by
  classical
  obtain ⟨hp,hd,hs⟩ := bound_data T p h ha hb
  refine ⟨mt (CharP.intCast_eq_zero_iff _ p T.D).mp hd,?_⟩
  obtain ⟨f,hf⟩ := T.aux p hp (fun j _ => hs j)
  let e := Fintype.equivFin T.M.I
  refine ⟨f ∘ e.symm, ?_⟩
  intro x hx i
  exact T.finBasis_repr x i ▸ hf x (fun t => by simpa [Function.comp_def] using hx (e t)) (e.symm i)

/-- Choose the square mask at the main prime only after the caller supplies any desired table
threshold (e.g. a lift bound depending on its integral basis and multiplication matrices).
This removes the need to track specific sign normalizations in the hue proof. -/
theorem exists_threshold [Fintype J] (a b : J → ℤ) (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (threshold : (S : Finset J) → Table a b S → ℕ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∀ (_hp : Fact p.Prime),
      ∃ (S : Finset J) (T : Table a b S),
        threshold S T < p ∧ (T.D : ZMod p) ≠ 0 ∧
        Nonempty (T.M.R →+* ZMod p) ∧
        ∀ j, j ∈ S ↔ IsSquare (↑(a j) * ↑(b j) : ZMod p) := by
  classical
  let A := fun S : Finset J => table a b S ha hb
  let B := fun S : Finset J => max (threshold S (A S)) (A S).badPrimeBound
  refine ⟨1 + Finset.univ.sup B, ?_⟩
  intro p hp hpFact
  let S := Finset.univ.filter fun j => IsSquare (↑(a j) * ↑(b j) : ZMod p)
  have hs j : j ∈ S ↔ IsSquare (↑(a j) * ↑(b j) : ZMod p) := by simp [S]
  have hB : B S < p := by
    have h0 := Finset.le_sup (f:=B) (Finset.mem_univ S)
    omega
  have hbound := (le_max_right ..).trans_lt hB
  obtain ⟨hp2,hD,hA⟩ := bound_data (A S) p hbound ha hb
  refine ⟨S,A S,(le_max_left ..).trans_lt hB,
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hD, ?_, hs⟩
  apply (A S).reduce p hp2
  intro j hj
  exact ⟨by simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (a j*b j) p).mp (hA j), (hs j).mp hj⟩

end
end Erdos66.HueCoeff
