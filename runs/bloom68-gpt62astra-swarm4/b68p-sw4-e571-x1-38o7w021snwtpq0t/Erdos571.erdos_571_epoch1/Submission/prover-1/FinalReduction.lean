import Submission.DensifyUpper
import Submission.Densify
import Submission.RationalReduction
import Submission.AnchoredStructure
import Submission.AnchoredBalance

/-!
# Reduction of Erdős 571 to the upper bound for anchored caterpillars

Write the reduced defect `2 - α` as `a / b`. The case `a = 1` is already
known. For `a < b < 2*a`, the required graph is a power of an anchored
caterpillar. Above that range, densifying a pattern keeps its unroots and
adds one edge per unroot: the defect goes from `a / b` to `a / (b+a)`.
The lower and upper estimates are for the *same* power of the final pattern.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos571

/-- The only upper estimate assumed in this reduction. The shadow has `b` edges
and `n+1` unroots; each shadow edge is replaced by a path of length `m+1`.
There is no coprimality restriction or uniformity in the parameters. -/
def AnchoredUpper : Prop :=
  ∀ (n b : ℕ) (hn : n+1 ≤ b) (m : ℕ), 0 < m → ∀ t : ℕ, 0 < t →
    let T := (Pattern.ratCaterpillar hn).anchored m
    (fun N : ℕ => (extremalNumber N (T.power t) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 + (b : ℝ) / (((m+1 : ℕ) : ℝ) * b + ((n+1 : ℕ) : ℝ))))

namespace FinalReduction

/-- A pattern at slope `x = α-1`. The cardinal identity and structural fields
allow us to apply the balanced-pattern lower theorem *after* any densifications. -/
structure Model (x : ℚ) where
  R : Type
  U : Type
  E : Type
  [finR : Fintype R]
  [finU : Fintype U]
  [finE : Fintype E]
  [neR : Nonempty R]
  [neU : Nonempty U]
  [neE : Nonempty E]
  T : Pattern R U E
  ratio : x = 1 - (Fintype.card U : ℚ) / (Fintype.card E : ℚ)
  moreEdges : Fintype.card U < Fintype.card E
  balanced : T.Balanced
  simpleEdges : T.SimpleEdges
  hasInternalEnd : T.HasInternalEnd
  noLoops : T.NoLoops
  connected : ∀ t > 0, (T.power t).Connected
  noIsolates : ∀ t > 0, ∀ v, ¬ (T.power t).IsIsolated v
  color : R ⊕ U → Bool
  proper : T.ProperColor color
  both : Function.Surjective (fun u : U => color (.inr u))
  upper : ∀ t > 0, (fun N : ℕ => (extremalNumber N (T.power t) : ℝ)) =O[atTop]
    (fun N : ℕ => (N : ℝ) ^ (1 + (x : ℝ)))

attribute [instance] Model.finR Model.finU Model.finE Model.neR Model.neU Model.neE

/-- Divide `b-1`, rather than `b`, to make the remainder in `1, …, p` after
adding one. In particular a divisible `b` causes no zero-length spine. -/
private theorem base_parameters {p b : ℕ} (hp : 0 < p) (hb : 2*p < b) :
    ∃ n m : ℕ, n+1 ≤ p ∧ 0 < m ∧ (m+1)*p + (n+1) = b := by
  let k := (b-1) / p
  let n := (b-1) % p
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hdiv : n + p*k = b-1 := Nat.mod_add_div _ _
  refine ⟨n, k-1, Nat.mod_lt _ hp, by omega, ?_⟩
  rw [show k-1+1 = k by omega, Nat.mul_comm k p]
  omega

/-- In the base band the model has precisely `a` unroots and `b` edges.
Here `p = b-a` is the number of edges of the *shadow*, not the final pattern. -/
theorem exists_base_model (h : AnchoredUpper) {a b : ℕ} (hab : a < b) (hband : b < 2*a) :
    Nonempty (Model (1 - (a : ℚ) / b)) := by
  let p := b-a
  have hp : 0 < p := Nat.sub_pos_of_lt hab
  have hpa : p+a = b := Nat.sub_add_cancel hab.le
  obtain ⟨n, m, hn, hm, hshape⟩ := base_parameters hp (b := b) (by omega)
  let U := Fin (n+1) ⊕ (Fin p × Fin m)
  let E := Fin (n+1) ⊕ (Fin p × Fin (m+1))
  have hU : Fintype.card U = a := by
    simp only [U, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hs := hshape
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m p] at hs
    omega
  have hE : Fintype.card E = b := by
    simpa [E, Nat.add_comm, Nat.mul_comm] using hshape
  let : NeZero (p-n) := .of_pos (by omega)
  obtain ⟨lab, parent, hJ⟩ := Pattern.ratCaterpillar_presentation hn
  have hstruct := Pattern.exists_anchored_properties lab parent hm
  rw [← hJ] at hstruct
  obtain ⟨hnl, hse, hie, hconn, _, hni, χ, hχ, hboth⟩ := hstruct
  refine ⟨{
    R := Fin (p-n) ⊕ Fin (n+1), U := U, E := E
    T := (Pattern.ratCaterpillar hn).anchored m
    ratio := by rw [hU, hE]
    moreEdges := by simpa only [hU, hE] using hab
    balanced := (Pattern.ratCaterpillar hn).anchored_balanced (Pattern.ratCaterpillar_balanced hn) m
    simpleEdges := hse, hasInternalEnd := hie, noLoops := hnl
    connected := hconn, noIsolates := hni, color := χ, proper := hχ, both := hboth
    upper := ?_ }⟩
  intro t ht
  have hd : (((m+1 : ℕ) : ℝ) * p + ((n+1 : ℕ) : ℝ)) = b := by exact_mod_cast hshape
  have hs : (p : ℝ) / b = 1 - (a : ℝ) / b := by
    have hb : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hsum : (p : ℝ) + a = b := by exact_mod_cast hpa
    field_simp [hb.ne']
    linarith
  simpa only [hd, hs, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using
    h n p hn m hm t ht

/-- The genuine density of a model puts its slope strictly between zero and one. -/
theorem Model.slope_bounds {x : ℚ} (M : Model x) : 0 < x ∧ x < 1 := by
  have hU : 0 < (Fintype.card M.U : ℚ) := by exact_mod_cast Fintype.card_pos (α := M.U)
  have hE : 0 < (Fintype.card M.E : ℚ) := by exact_mod_cast Fintype.card_pos (α := M.E)
  rw [M.ratio]
  exact ⟨sub_pos.mpr ((div_lt_one hE).mpr (by exact_mod_cast M.moreEdges)),
    sub_lt_self _ (div_pos hU hE)⟩

/-- In defect coordinates the rational map `x ↦ 1/(2-x)` adds the numerator
to the denominator. The same identity works for the actual pattern counts. -/
private theorem densified_slope {a b : ℚ} (ha : 0 ≤ a) (hb : 0 < b) :
    1 / (2 - (1 - a / b)) = 1 - a / (b+a) := by
  have hba := add_pos_of_pos_of_nonneg hb ha
  have hd : 2 - (1 - a / b) = (b+a)/b := by field_simp; ring
  rw [hd, div_div_eq_mul_div]
  field_simp
  ring

/-- Add the two centers. The *same color* is used for defining its edges,
verifying connectivity, and extending copies from the attached cut. -/
def Model.densify {x : ℚ} (M : Model x) : Model (1 / (2 - x)) where
  R := M.R ⊕ Bool
  U := M.U
  E := M.E ⊕ M.U
  T := M.T.densify M.color
  ratio := by
    conv_lhs => rw [M.ratio]
    rw [Fintype.card_sum, Nat.cast_add]
    exact densified_slope (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos (α := M.E))
  moreEdges := by
    rw [Fintype.card_sum]
    have := M.moreEdges
    omega
  balanced := M.T.densify_balanced M.color M.balanced
  simpleEdges := M.T.densify_simpleEdges M.color M.simpleEdges
  hasInternalEnd := M.T.densify_hasInternalEnd M.color M.hasInternalEnd
  noLoops := M.T.densify_noLoops M.color M.noLoops
  connected := fun t ht => M.T.densify_power_connected_of_connected M.color (M.connected t ht) ht M.both
  noIsolates := fun _ ht => M.T.densify_power_not_isIsolated M.color (M.connected 1 (by decide)) M.both ht
  color := M.T.densifyColor M.color
  proper := M.T.densifyColor_proper M.color M.proper
  both := M.both
  upper := by
    intro t ht
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_sub, Rat.cast_ofNat]
    apply DensifyUpper.upper (x : ℝ) (by exact_mod_cast M.slope_bounds.1)
      (by exact_mod_cast M.slope_bounds.2) (H := M.T.power t) _ (M.upper t ht)
    intro V _ G X Y a b hat hcopy
    exact M.T.densify_power_isContained_of_induce_between M.color M.proper (M.connected t ht)
      X Y a b hat.ne (Finset.disjoint_coe.mpr hat.disjoint) hat.a_out hat.b_out hat.adj_X hat.adj_Y hcopy

/-- Every reduced nonreciprocal defect is realized. In the induction step
`a/(b-a)` is still reduced, and its denominator is strictly smaller. -/
theorem exists_model (h : AnchoredUpper) {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : a.Coprime b) : Nonempty (Model (1 - (a : ℚ) / b)) := by
  induction b using Nat.strong_induction_on with | _ b ih =>
  by_cases hsmall : b < 2*a
  · exact exists_base_model h hab hsmall
  have hne : b ≠ 2*a := by
    rintro rfl
    simp [two_mul] at hcop
    omega
  have hprev : a < b-a := by omega
  obtain ⟨M⟩ := ih (b-a) (by omega) hprev ((Nat.coprime_sub_self_right hab.le).mpr hcop)
  have heq : 1 / (2 - (1 - (a : ℚ) / ((b-a : ℕ) : ℚ))) = 1 - (a : ℚ) / b := by
    rw [densified_slope (Nat.cast_nonneg a) (by exact_mod_cast (by omega : 0 < b-a)),
      ← Nat.cast_add, Nat.sub_add_cancel hab.le]
  rw [← heq]
  exact ⟨M.densify⟩

/-- The balanced-pattern lower theorem chooses a *positive* `t`; apply the
model's upper estimate at that index and relabel its vertices by `Fin q`. -/
theorem Model.exists_fin_isTheta {x : ℚ} (M : Model x) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun N : ℕ => (extremalNumber N G : ℝ))
        (fun N : ℕ => (N : ℝ) ^ ((1+x : ℚ) : ℝ)) := by
  obtain ⟨t, ht, hlower⟩ := M.T.exists_power_bigO_lower M.balanced M.simpleEdges
    M.hasInternalEnd M.noLoops M.noIsolates M.moreEdges.le
  refine exists_fin_isTheta_of_isBipartite
    (M.T.power_isBipartite_of_boolColor M.color M.proper t) ⟨?_, ?_⟩
  · simpa only [Rat.cast_add, Rat.cast_one] using M.upper t ht
  · have hexp : ((1+x : ℚ) : ℝ) = 2 - (Fintype.card M.U : ℝ) / (Fintype.card M.E : ℝ) := by
      have hq : 1+x = 2 - (Fintype.card M.U : ℚ) / (Fintype.card M.E : ℚ) := by
        linarith only [M.ratio]
      simpa only [Rat.cast_sub, Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast] using
        congrArg (fun r : ℚ => (r : ℝ)) hq
    simpa only [hexp] using hlower

end FinalReduction

/-- Conditional Erdős 571, with exactly the rational range, finite bipartite
witness, and two-sided extremal estimate of the original proposition. -/
theorem erdos_571_of_anchoredUpper (h : AnchoredUpper) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop (fun N : ℕ => (extremalNumber N G : ℝ))
          (fun N : ℕ => (N : ℝ) ^ (α : ℝ)) := by
  intro α h₁ h₂
  obtain ⟨k, b, hab, hcop, rfl⟩ := exists_defect_ratio α h₁ h₂
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using erdos_571_reciprocal b (by omega)
  have hlt : k+1 < b := hab.lt_of_ne fun heq => by
    rw [← heq, Nat.coprime_self] at hcop
    omega
  obtain ⟨M⟩ := FinalReduction.exists_model h (by omega : 2 ≤ k+1) hlt hcop
  rw [show 2 - ((k+1 : ℕ) : ℚ) / b = 1 + (1 - ((k+1 : ℕ) : ℚ) / b) by ring]
  exact M.exists_fin_isTheta

end Erdos571
