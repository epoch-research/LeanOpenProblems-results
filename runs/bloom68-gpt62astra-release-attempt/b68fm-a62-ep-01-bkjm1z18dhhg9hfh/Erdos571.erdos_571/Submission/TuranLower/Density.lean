import Submission.TuranLower.Avoidance
import Submission.TuranLower.Moments
import Submission.TuranLower.EvalLaw
import Submission.TuranLower.Exceptional
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Dense good specializations and the ordinary extremal lower bound at
finite-field host orders. -/

namespace TuranLower
open MvPolynomial Finset Fintype
open scoped BigOperators Classical Sym2

private theorem orderedPair_injective {E : Type} {b : ℕ} :
    Function.Injective (orderedPair (E := E) (b := b)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨hL,hR⟩ | ⟨hL,_⟩
  · funext j
    cases j with
    | inl l => exact congrFun (congrArg Prod.snd hL) l
    | inr l => exact congrFun (congrArg Prod.snd hR) l
  · cases congrArg Prod.fst hL

private theorem sum_bit_le_edges {E : Type} [Field E] [Fintype E] {a b d : ℕ}
    (c : Coeff a b d → E) : (∑ w, bit (allZero c w)) ≤ ((host c).edgeFinset.card : ℝ) := by
  classical
  let S := univ.filter (fun w ↦ allZero c w)
  let edge (w : S) : (host c).edgeSet := ⟨orderedPair w.1, (SimpleGraph.fromEdgeSet_adj _).mpr
    ⟨⟨w.1, (mem_filter.mp w.2).2, rfl⟩, fun h ↦ by cases congrArg Prod.fst h⟩⟩
  have hinj : Function.Injective edge := fun _ _ h ↦ Subtype.ext (orderedPair_injective (congrArg Subtype.val h))
  have hle := Fintype.card_le_of_injective edge hinj
  rw [Fintype.card_coe, SimpleGraph.card_edgeSet] at hle
  simp only [bit, sum_boole]
  exact_mod_cast hle

/-- Dense nonexceptional host for every sufficiently large finite extension.
The numerical conditions separate the two uses of largeness. -/
theorem dense_good_host {k E : Type} [Field k] [Field E] [Algebra k E] [Fintype E]
    {a b d : ℕ} (hd : 1 ≤ d) (ha : a ≤ 2*b) {g : MvPolynomial (Coeff a b d) k} (hg : g ≠ 0)
    (hq : 2*g.totalDegree < card E) (hsize : 8 < (card E : ℝ)^(2*b-a)) :
    ∃ c : Coeff a b d → E, aeval c g ≠ 0 ∧ (card E : ℝ)^(2*b-a)/2 ≤ (host c).edgeFinset.card := by
  classical
  let p := ((card E : ℝ)^a)⁻¹
  let ev (w : EdgeVar b → E) (c : Coeff a b d → E) := allZero c w
  have h1 (w : EdgeVar b → E) : (𝔼 c, bit (ev w c)) = p := by
    have h := joint_zero_mean (I := Fin a) (d := d) (by simp) (fun _ : Unit ↦ w)
      (Function.injective_of_subsingleton _)
    simpa [ev, p] using h
  have h2 (w w' : EdgeVar b → E) (hn : w ≠ w') : (𝔼 c, bit (ev w c ∧ ev w' c)) = p*p := by
    let v : Bool → EdgeVar b → E := fun i ↦ if i then w' else w
    have hv : Function.Injective v := by
      rintro (_|_) (_|_) <;> simp [v, hn, Ne.symm hn]
    have h := joint_zero_mean (I := Fin a) (d := d) (by simpa using hd) v hv
    simpa [ev, v, p, Bool.forall_bool, pow_mul, pow_two] using h
  have hpos : (0 : ℝ) < card E := by exact_mod_cast Fintype.card_pos
  have hm : (card (EdgeVar b → E) : ℝ)*p = (card E : ℝ)^(2*b-a) := by
    simp only [EdgeVar, card_fun, card_sum, Fintype.card_fin, Nat.cast_pow, p, ← two_mul,
      pow_sub₀ _ hpos.ne' ha]
  have hbad : (𝔼 c : Coeff a b d → E, bit (aeval c g = 0)) < 1/2 := by
    apply (zero_mean_le (E := E) hg).trans_lt
    apply (div_lt_iff₀ hpos).mpr
    have h' : (2:ℝ)*g.totalDegree < card E := by exact_mod_cast hq
    linarith
  obtain ⟨c, hc, hcount⟩ := dense_sample ev (fun c ↦ aeval c g = 0) p h1 h2 hbad (hm ▸ hsize)
  rw [hm] at hcount
  exact ⟨c, hc, hcount.trans (sum_bit_le_edges c)⟩

/-- The Bukh–Conlon type lower bound at all sufficiently large field orders
in a fixed characteristic, in terms of mathlib's ordinary `extremalNumber`. -/
theorem field_order_lower (k : Type) [Field k] {r a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (halt : a < 2*b) : ∃ H Q : ℕ, ∀ {E : Type} [Field E] [Algebra k E] [Fintype E], Q ≤ card E →
      ∀ (T : Pattern r a b) (h : ℕ), H ≤ h → (card E : ℝ)^(2*b-a)/2 ≤
        SimpleGraph.extremalNumber (2*card E^b) (T.power h) := by
  let d := max 1 ((b*r+1)*b-1)
  obtain ⟨g, H, hg, hfree⟩ := generic_power_free k (r := r) ha hb (d := d) (le_max_right ..)
  refine ⟨H,max 9 (2*g.totalDegree+1), ?_⟩
  intro E _ _ _ hQ T h hh
  have h9 : (8:ℝ) < card E := by exact_mod_cast (show 8 < card E by omega)
  have hsize : 8 < (card E : ℝ)^(2*b-a) := h9.trans_le <| by
    simpa only [pow_one] using pow_le_pow_right₀ (a := (card E : ℝ)) (by linarith) (show 1 ≤ 2*b-a by omega)
  obtain ⟨c,hc,he⟩ := dense_good_host (E := E) (le_max_left ..) halt.le hg (by omega) hsize
  have hex := SimpleGraph.card_edgeFinset_le_extremalNumber (hfree c hc T h hh)
  simp only [HostVert, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin] at hex
  exact he.trans (by exact_mod_cast hex)

end TuranLower
