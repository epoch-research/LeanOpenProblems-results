import Submission.RouteSlices
import Submission.RouteColor
import Submission.RouteBounds

/-! # Universal edge-disjoint greedy routing from `EG.Cut`

Main interface: `EG.router_of_cut`. The stronger `EG.Routing.shortRouter_of_cut` also
bounds each simple route by `2 * ⌈4 log(2n)/α⌉₊` edges. `EG.Routing.shortRouter_of_slices`
is the deterministic core if colors have already been fixed.
-/

universe u
namespace EG
noncomputable section
variable {V : Type*} [DecidableEq V]

namespace Routing

/-- Quantitative routing from an ordinary cut certificate. The choice of all slices
precedes the universal quantifier over indexed demands. -/
theorem shortRouter_of_cut (E : Edges V) (Q : Finset V) {n D : ℕ} {α t : ℝ}
    (hQn : Q.card ≤ n) (hD : 1 ≤ D) (hDn : D ≤ n) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsize : 100000 * (D:ℝ) * (Real.log (2*(n:ℝ)))^2 / α^2 ≤ t) (hcut : Cut E Q α t) :
    ShortRouter E Q D (lengthBound n α) := by
  by_cases hsmall : Q.card ≤ 1
  · exact shortRouter_small E _ _ hsmall
  have hn : 2 ≤ n := by omega
  obtain ⟨hcolor,hu,hfit⟩ := slice_budgets hn hD hα hα1 hsize
  obtain ⟨C,hsub,hdis,hcuts⟩ := exists_cut_slices E Q hn hQn (rounds_pos (by omega))
    ((rounds_le_sq n).trans_lt (Random.sq_lt_budget hn)) hα1 hcolor hcut
  exact shortRouter_of_slices C hsub hdis hcuts hQn hDn le_rfl hα hα1 hu hfit

end Routing

/-- **Router theorem.** Even when the ambient type is infinite, only `Q.card ≤ n`
matters. In particular `On E S`, `Q ⊆ S`, `S.card ≤ n` suffice for the order bound. -/
theorem router_of_cut (E : Edges V) (Q : Finset V) {n D : ℕ} {α t : ℝ}
    (hQn : Q.card ≤ n) (hD : 1 ≤ D) (hDn : D ≤ n) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsize : 100000 * (D:ℝ) * (Real.log (2*(n:ℝ)))^2 / α^2 ≤ t) (hcut : Cut E Q α t) :
    Router E Q D := (Routing.shortRouter_of_cut E Q hQn hD hDn hα hα1 hsize hcut).router

/-- The requested form using one absolute constant for coefficient and exponents.
The sharper `router_of_cut` generally requires a much smaller tolerance. -/
theorem router_of_cut_poly (E : Edges V) (Q : Finset V) {C n D : ℕ} {α t : ℝ}
    (hC : 100000 ≤ C) (hQn : Q.card ≤ n) (hD : 1 ≤ D) (hDn : D ≤ n) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsize : (C:ℝ) * D * (Real.log (2*(n:ℝ)))^C / α^C ≤ t) (hcut : Cut E Q α t) : Router E Q D := by
  by_cases hsmall : Q.card ≤ 1
  · exact (Routing.shortRouter_small E D 0 hsmall).router
  have hn : 2 ≤ n := by omega
  have hL : 1 ≤ Real.log (2*(n:ℝ)) := Routing.one_le_logOrder hn
  have hL₀ := zero_le_one.trans hL
  have hC' : (100000:ℝ) ≤ C := by exact_mod_cast hC
  have hexp : 2 ≤ C := by omega
  apply router_of_cut E Q hQn hD hDn hα hα1 _ hcut
  apply le_trans _ hsize
  exact div_le_div₀ (by positivity) (mul_le_mul
    (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)) (pow_le_pow_right₀ hL hexp)
    (sq_nonneg _) (by positivity)) (pow_pos hα _) (pow_le_pow_of_le_one hα.le hα1 hexp)

/-- Absolute, universe-polymorphic router constant in the graph-on-`S` formulation. -/
theorem exists_router_constant : ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type u} [DecidableEq V] {E : Edges V} {S Q : Finset V} {n D : ℕ} {α t : ℝ},
      On E S → Q ⊆ S → S.card ≤ n → 1 ≤ D → D ≤ n → 0 < α → α ≤ 1 → Cut E Q α t →
      (C:ℝ)*D*(Real.log (2*(n:ℝ)))^C/α^C ≤ t → Router E Q D := by
  refine ⟨100000,by decide,?_⟩
  intro V _ E S Q n D α t _ hQS hSn hD hDn hα hα1 hcut hsize
  exact router_of_cut_poly E Q le_rfl ((Finset.card_le_card hQS).trans hSn) hD hDn hα hα1 hsize hcut

end
end EG
