import Submission.Realization
import Submission.IndexTransfer
import Submission.Lower.Base
import Submission.Lower.Color
import Submission.Lower.Routing
import Submission.Lower.ExtensionConnected

/-!
# Induction using anchored subdivisions of a rooted pattern

We carry a whole family of clean powers of a single pattern.  All its powers
satisfy the upper bound; choosing one sufficiently large power gives the lower
bound with the same exponent.  The underlying edge density of the pattern is
updated by an operation which closes the set of degree exponents under
`β ↦ 1 / (k+1-β)`.

More precisely, if `a` vertices are not roots and there are `b` edges, then
`β = 1 - a/b`. Subdividing each edge into `k` edges uses `(k-1)b` extra
vertices. The two new roots are joined to the old nonroots by `a` edges, so
the new values are `a + (k-1)b` and `kb + a`.

For the upper bound, `regular_routes_or_bound` treats a host of order `n`
with degrees in `[d,Kd]`. Many heavy paths yield a routing of a complete
bipartite graph. Otherwise two neighborhoods are joined by many paths with
private interiors. Either a copy of the old pattern power lifts from their
endpoint graph, or that graph's edge count is bounded by its extremal
number. In the latter case one gets `d^(k+2) ≤ A n ex(m,F)` with `m ≤ 2Kd`,
hence `d = O(n^(1/(k+1-β)))`. Regularization transfers this to general hosts.
The lower estimate for a sufficiently high power, proved in `Lower.Power`,
comes from polynomial incidence graphs over finite fields of characteristic two.
-/

namespace Erdos571

open SimpleGraph Lower

/-- The routing estimate on connected bipartite graphs, before specializing to
the indexed sheets of a rooted power. -/
def RoutingEstimate : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (F : SimpleGraph V), F.Connected → ∀ (c : V → Bool),
    (∀ {x y}, F.Adj x y → c x ≠ c y) → ∀ (src dst : E → V),
    (∀ e, c (src e) = false) → (∀ e, F.Adj (src e) (dst e)) →
    Function.Injective (fun e => (src e, dst e)) → ∀ k : ℕ, 0 < k →
    RouteBound F src dst c k

/-- A path of length two rooted at one end is the starting pattern. -/
noncomputable def FamilyWitness.base : FamilyWitness 0 where
  r := 1
  a := 2
  b := 2
  P := basePattern
  color := baseColor
  ha := by decide
  hr := by decide
  hab := le_rfl
  degreeExponent := by norm_num
  properColor := baseColor_proper
  bothColors := baseColor_exists_side
  connected t ht := basePattern.connected_power (by decide) ht base_connected
  upper t _ := by
    refine ⟨2*(t:ℝ)+1, by positivity, fun n => ?_⟩
    simpa only [Rat.cast_zero, add_zero, Real.rpow_one] using
      (show (extremalNumber n (basePattern.power t) : ℝ) ≤ (2*(t:ℝ)+1)*(n:ℝ) by
        exact_mod_cast base_upper_nat t n)

private lemma extension_alternative {β : ℚ} (W : FamilyWitness β) (k : ℕ) (hk : 0 < k)
    (R : RoutingEstimate) (t : ℕ) (ht : 0 < t) :
    RegAlternative (W.P.power t) ((W.P.extension W.color k hk).power t) k := by
  apply RegAlternative.of_routeBound _ _ (fun h => W.P.extension_power_contained W.color hk h)
  apply reroute_bound (F := W.P.power t) (s := powSrc W.P) (t := powDst W.P)
    (c := powerColor W.color) (fun e => W.P.power_adj e.1 e.2)
    (fun _ _ h => W.P.powerColor_proper W.properColor h) (W.P.edge_distinct · ·)
  intro s' t' ha hs _ hj
  exact R _ (W.connected t ht) _ (W.P.powerColor_proper W.properColor) s' t' hs ha hj k hk

/-- Subdivide each old edge into `k` edges and attach each old interior
vertex to a new root chosen by its old color. -/
noncomputable def FamilyWitness.extend (R : RoutingEstimate) {β : ℚ} (W : FamilyWitness β)
    (hβ : 0 ≤ β) (hb : β < 1) (k : ℕ) (hk : 0 < k) :
    FamilyWitness (1 / ((k:ℚ)+1-β)) where
  r := W.r + 2
  a := W.a + (k-1)*W.b
  b := k*W.b + W.a
  P := W.P.extension W.color k hk
  color := extensionColor W.P W.color k
  ha := W.ha.trans_le (Nat.le_add_right ..)
  hr := by omega
  hab := by rw [add_comm]; gcongr; omega
  degreeExponent := by
    conv_lhs => rw [W.degreeExponent]
    exact extension_exponent hk (W.ha.trans_le W.hab)
  properColor := extensionColor_proper W.P W.color k hk W.properColor
  bothColors := extensionColor_both W.P W.color k hk (W.ha.trans_le W.hab) W.bothColors
  connected t ht := (W.P.extension W.color k hk).connected_power (by omega) ht
    (W.P.extension_connected W.color k hk (W.connected 1 (by decide)) W.bothColors)
  upper t ht := by
    push_cast
    exact transfer_with_reg (by exact_mod_cast hβ) (by exact_mod_cast hb) hk
      (W.upper t ht) (extension_alternative W k hk R t ht)

/-- The negative continued fraction induction, followed by selection of one power. -/
theorem allExponents_of_routing (R : RoutingEstimate) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → HasExponent571 α := by
  apply gen571 (fun β => Nonempty (FamilyWitness β))
  · exact fun _ ⟨W⟩ => W.realizes
  · exact ⟨FamilyWitness.base⟩
  · exact fun k hk _ hβ hb ⟨W⟩ => ⟨W.extend R hβ hb k hk⟩

end Erdos571
