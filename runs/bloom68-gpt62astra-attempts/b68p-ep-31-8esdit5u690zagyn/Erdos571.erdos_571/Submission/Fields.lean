import Submission.FieldsSizes
import Submission.FieldsLimit
import Submission.FieldsObstruction

/-!
# Lower bounds for powers of rooted finite bipartite patterns

`Pattern.fields_lower` proves a lower bound for some positive power of **every**
pattern with `0 < |A| ≤ |E|`. The eventual-in-the-power version is
`Pattern.fields_lower_eventually`. Neither statement assumes balance or connectedness.
-/

namespace Erdos571.Work.Pattern
open Fields SimpleGraph Filter Asymptotics

/-- Polynomial-host lower bound for some positive blow-up multiplicity. -/
theorem fields_lower (P : Pattern) (ha : 0 < Fintype.card P.A) (hae : Fintype.card P.A ≤ Fintype.card P.E) :
    ∃ t : ℕ, 1 ≤ t ∧ (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card P.A : ℝ) / Fintype.card P.E))
      =O[atTop] (fun n => (extremalNumber n (P.graph t) : ℝ)) := by
  classical
  let a := Fintype.card P.A
  let e := Fintype.card P.E
  let m := e * (e * Fintype.card P.R + 1)
  let σ : Fin (e-a) ⊕ Fin a ≃ Fin e := Fintype.equivFinOfCardEq (by simp [Nat.sub_add_cancel hae, e, a])
  by_contra! hbad
  have get (i : ℕ) := exists_forcing_prime (t := copies i) (m := m) P σ ha hae
    (hbad _ (copies_pos i)) (max (i+1) (copies i))
  choose p hsize hp hall using get
  let : ∀ i, Fact (p i).Prime := hp
  let : CharZero (PrimeLim p) := charZero_primeLim p (fun i => (le_max_left ..).trans (hsize i))
  let : Uncountable (PrimeLim p) := uncountable_primeLim p (fun i => (le_max_right ..).trans (hsize i))
  obtain ⟨c,hc⟩ := exists_generic (k := ℚ) (K := PrimeLim p) (Label e (e-a) a m)
  obtain ⟨b⟩ := limit_blocks p P σ hall c
  have := cantor_uncountable
  exact (no_generic_blocks (J := Set ℕ) (P := P) (σ := σ) rfl rfl ha (by dsimp [m]; rw [Nat.mul_comm]) hc).false b

/-- The smaller power embeds into the larger power, including all isolated vertices. -/
theorem fields_power_mono (P : Pattern) {s t : ℕ} (hst : s ≤ t) : P.graph s ⊑ P.graph t := by
  let g := Fin.castLEEmb hst
  let f : P.V s ↪ P.V t := (Function.Embedding.refl P.R).sumMap (g.prodMap (.refl P.A))
  have hl (j : Fin s) (w : P.R ⊕ P.A) : f (P.loc j w) = P.loc (g j) w := by cases w <;> rfl
  refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
  rintro u v ⟨j,i,h⟩
  refine ⟨g j, i, ?_⟩
  rcases h with ⟨hu,hv⟩ | ⟨hv,hu⟩
  · exact Or.inl ⟨(hl ..).symm.trans (congrArg f hu), (hl ..).symm.trans (congrArg f hv)⟩
  · exact Or.inr ⟨(hl ..).symm.trans (congrArg f hv), (hl ..).symm.trans (congrArg f hu)⟩

/-- In fact every sufficiently large power has the same lower bound. -/
theorem fields_lower_eventually (P : Pattern) (ha : 0 < Fintype.card P.A)
    (hae : Fintype.card P.A ≤ Fintype.card P.E) :
    ∀ᶠ t : ℕ in atTop, (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card P.A : ℝ) / Fintype.card P.E))
      =O[atTop] (fun n => (extremalNumber n (P.graph t) : ℝ)) := by
  obtain ⟨s,_,hs⟩ := P.fields_lower ha hae
  filter_upwards [eventually_ge_atTop s] with t hst
  apply hs.trans (isBigO_of_le atTop ?_)
  intro n
  have h := (P.fields_power_mono hst).extremalNumber_le (n := n)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), Nat.cast_le] using h

end Erdos571.Work.Pattern
