import Submission.Erdos713.CoarseSelect
import Submission.Erdos713.WireMass
import Submission.Erdos713.WireCore
import Submission.Erdos713.HubCompiler
/-! # Extremal bound for the bare, book-free core of a subdivided equality-test pattern -/
open Finset SimpleGraph E713 E713.Pattern
open scoped Classical
universe u
namespace Erdos713.BoolNet
set_option backward.isDefEq.respectTransparency.types false
abbrev roleReserve (F : Pattern) (k : ℕ) : ℕ := 2 * Fintype.card F.Role + 4*(k*F.edgeCount) + 2

theorem bareCopy_of_safe_cartesian {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Pattern)
    (k T : ℕ) (hT : roleReserve F k ≤ T) (hmin : ∀ x, T ≤ G.degree x)
    (x y : Fin (max F.leftSize F.rightSize) ↪ V) (hsep : ∀ i j, x i ≠ y j)
    (hsafe : ∀ i j, wireSafe G k T (x i) (y j)) : F.bareGraph k ⊑ G := by
  classical
  let L := Fin.castLEEmb (le_max_left F.leftSize F.rightSize)
  let R := Fin.castLEEmb (le_max_right F.leftSize F.rightSize)
  let r : F.Role → V := Sum.elim (fun a => y (L a)) (fun b => x (R b))
  have hr : Function.Injective r := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (L.injective (y.injective eq))
    · exact False.elim (hsep _ _ eq.symm)
    · exact False.elim (hsep _ _ eq)
    · exact congrArg Sum.inr (R.injective (x.injective eq))
  obtain ⟨q,-,hq⟩ := exists_wire_core G F k T ⟨r,hr⟩ hT hmin (fun e => hsafe _ _)
  exact ⟨bareCopy q q.injective (fun {_ _} ha => hq 0 ha.toArc)⟩

/-- Every dense enough finite graph at scale `n*sqrt n` contains the bare pattern,
with a constant dependent only on the fixed incidence graph and the core length. -/
theorem bare_forcing_constant (F : Pattern) (k : ℕ) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      0 < Fintype.card V → c*(Fintype.card V)*Real.sqrt (Fintype.card V) ≤ (G.edgeFinset.card : ℝ) →
      F.bareGraph k ⊑ G := by
  classical
  let T := roleReserve F k
  let r := max F.leftSize F.rightSize
  let C := ((2*k+2)^2 + k*(T+T^2) + (2*k)*T)
  obtain ⟨B,hB⟩ := exists_coarse_cartesian_threshold.{u} 131072 k r C hk
  let B' := B + T
  refine ⟨32*((B':ℝ)+1),by positivity,?_⟩
  intro V _ G hn he
  obtain ⟨s,hs,d,D,hD,hd,hd2,hg⟩ := exists_coarse_regular G B' hn
    (he.trans (by linarith [show (0:ℝ) ≤ G.edgeFinset.card by positivity]))
  let J := G.induce (s : Set V)
  have hs' : 0 < Fintype.card s := by simpa using card_pos.mpr hs
  have deg (x : s) : d ≤ J.degree x ∧ J.degree x ≤ D := hg x
  letI : DecidableEq s := Classical.decEq _
  letI : DecidableRel J.Adj := fun _ _=> Classical.propDecidable _
  obtain ⟨x,y,hxy,hbad⟩ := hB J (fun a b => ¬wireSafe J k T a b) d D hs' hD
    (by dsimp [B'] at hd; omega) (by simpa using lt_of_le_of_lt (Nat.mul_le_mul_right s.card (by dsimp [B']; omega : B≤B')) hd2)
    (fun x => (deg x).1) (fun y => (deg y).2) (wireMass J k T D (fun y => (deg y).2))
  have hT : T ≤ d := by dsimp [B'] at hd; omega
  have hsub := bareCopy_of_safe_cartesian J F k T le_rfl (fun a => hT.trans (deg a).1)
    x y hxy (fun i j => Classical.byContradiction (hbad i j))
  exact hsub.trans ⟨(SimpleGraph.Embedding.induce (s:Set V)).toCopy⟩

/-- Edge-count bound independent of the clone multiplicity. -/
theorem bare_free_bound (F : Pattern) (k : ℕ) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), (F.bareGraph k).Free G →
      (G.edgeFinset.card : ℝ) ≤ c*(Fintype.card V)*Real.sqrt (Fintype.card V) := by
  classical
  obtain ⟨c,hc,h⟩ := bare_forcing_constant.{u} F k hk
  refine ⟨c,hc,?_⟩
  intro V _ G hfree
  by_cases hn : 0 < Fintype.card V
  · exact le_of_not_ge fun he => hfree (h G hn he)
  · have hz : Fintype.card V = 0 := by omega
    have e := G.card_edgeFinset_le_card_choose_two
    simp [hz] at e ⊢
    exact e
end Erdos713.BoolNet
