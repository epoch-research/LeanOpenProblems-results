import Submission.E101.Weld.ArithmeticRows
import Submission.E101.Weld.ArithmeticCalibration

/-! # From an off-`S` match and bounded relative words to fixed additions

The finite menu comes **before** the crop, the readings and the wire
multipliers. The two additions use the same two input roles. Both are
simultaneously constant on one counted set of actual rows. -/
namespace E101.Weld.Arithmetic
open Finset Local Function
open scoped Classical NumberField
universe u v
noncomputable section
variable {K W P τ I : Type*} [Field K] {m : ℕ}

omit [Field K] in
/-- An elementary finite-word pigeonhole. No probabilistic coloring. -/
private theorem word_fiber (rows : Finset P) (hr : rows.Nonempty) (menu : Finset K)
    (f : P → Fin 2 → Fin 2 → K) (hm : ∀ p ∈ rows, ∀ k j, f p k j ∈ menu) :
    ∃ a : Fin 2 → Fin 2 → K, (∀ k j, a k j ∈ menu) ∧ rows.card ≤ menu.card^4 * (rows.filter (fun p => f p = a)).card := by
  let words := univ.image (fun (a : Fin 2 → Fin 2 → ↥menu) k j => (a k j : K))
  have maps (p) (hp : p ∈ rows) : f p ∈ words := mem_image.mpr ⟨fun k j => ⟨f p k j,hm p hp k j⟩,mem_univ _,rfl⟩
  have card : words.card ≤ menu.card^4 := calc
    _ ≤ Fintype.card (Fin 2 → Fin 2 → ↥menu) := card_image_le.trans_eq card_univ
    _ = _ := by simp [Fintype.card_pi]; ring
  obtain ⟨p,hp⟩ := hr
  obtain ⟨a,ha,big⟩ := words.exists_max_image (fun a => (rows.filter fun p => f p = a).card) ⟨_,maps p hp⟩
  refine ⟨a,?_,?_⟩
  · obtain ⟨a,_,rfl⟩ := mem_image.mp ha; exact fun k j => (a k j).property
  · exact (card_le_mul_card_image_of_maps_to maps _ big).trans ((Nat.mul_le_mul_left _ card).trans_eq (Nat.mul_comm ..))

/-- Four true coefficients, not four projective rays. `scale` is defined
once per wire even if a name recurs on both of the retained additions. -/
structure Fixed (R : Table K W P m) (rows : Finset P) (menu : Finset K) where
  scale : W → Kˣ
  word : Fin 2 → Fin 2 → K
  member : ∀ k j, word k j ∈ menu
  kept : Finset P
  sub : kept ⊆ rows
  population : rows.card ≤ menu.card^4 * kept.card
  add : ∀ p ∈ kept, ∀ k, (scale (R.output p k) : K) • R.q (R.output p k) =
    word k 0 • ((scale (R.input p 0) : K) • R.q (R.input p 0)) +
    word k 1 • ((scale (R.input p 1) : K) • R.q (R.input p 1))

variable [NumberField K]

def Table.Controlled (R : Table K W P m) {S : Finset (Prime K)} (X : W → LogSpace S) (M : ℝ) (p : P) :=
  ∀ k j, ‖logs S (R.raw p k j : K) + X (R.input p j) - X (R.output p k)‖ ≤ M

def Table.MatchedOff (R : Table K W P m) (C : Catalogue τ I K m) (S : Finset (Prime K)) (p : P) :=
  ∃ B : Block C R.q, B.Covers R p ∧ ∀ v ∉ S, Match (v.valuation K) (B.matrix : Mat m K)

abbrev Table.Matched (R : Table K W P m) (C : Catalogue τ I K m) := R.MatchedOff C (badPrimes C)

/-- Arithmetic client with explicit intrinsic-gauge input. `X` can depend
on the entire crop. Neither its norm nor the size of any raw coefficient
is bounded. The finite prime set and finite coefficient menu do not depend
on the rows, placements, chart scales or the choice of `X`. -/
theorem fixed_off (C : Catalogue τ I K m) (S : Finset (Prime K)) (larger : badPrimes C ⊆ S) (M : ℝ) : ∃ menu : Finset K, 0 ∉ menu ∧
    ∀ {W : Type u} {P : Type v} (R : Table K W P m) (rows : Finset P), rows.Nonempty →
    (∀ p ∈ rows, R.MatchedOff C S p) → ∀ X : W → LogSpace S,
    (∀ p ∈ rows, R.Controlled X M p) → Nonempty (Fixed R rows menu) := by
  obtain ⟨menu,nz,correct,test⟩ := calibration S M
  refine ⟨menu,nz,?_⟩
  intro W P R rows hr matched X controlled
  obtain ⟨s,primitive⟩ := R.has_primitives C
  let Y w := X w + logs S (s w : K)
  let scale w := s w * (correct (Y w)).val
  have accept (p) (hp : p ∈ rows) (k j) : (R.weight scale p k j : K) ∈ menu := by
    obtain ⟨B,cover,good⟩ := matched p hp
    let u : UnitGroup S := ⟨R.weight s p k j,B.unit_weight_off larger (fun w p hp => primitive w p (fun h => hp (larger h))) good cover k j⟩
    let o := R.output p k
    let i := R.input p j
    have intrinsic : logs S (u.val : K) + Y i - Y o = logs S (R.raw p k j : K) + X i - X o := intrinsic_rescale ..
    have ok := test (Y o) (Y i) u (intrinsic ▸ controlled p hp k j)
    have eqn : R.weight scale p k j = (u * correct (Y o) / correct (Y i)).val := by
      change R.raw p k j * (s o * _) / (s i * _) = (R.raw p k j * s o / s i) * _ / _
      simp only [div_eq_mul_inv,mul_inv_rev]; ac_rfl
    rwa [eqn]
  let f p k j := (R.weight scale p k j : K)
  obtain ⟨a,member,bound⟩ := word_fiber rows hr menu f accept
  refine ⟨⟨scale,a,member,rows.filter fun p => f p = a,filter_subset ..,bound,?_⟩⟩
  intro p hp k; have h := mem_filter.mp hp |>.2
  simpa only [Fin.sum_univ_two,← show ∀ j, (R.weight scale p k j : K) = a k j from fun j => congrFun (congrFun h k) j] using R.rescaled scale p k

/-- Canonical first-catalogue version of `fixed_off`. -/
theorem fixed_of_bounded (C : Catalogue τ I K m) (M : ℝ) : ∃ menu : Finset K, 0 ∉ menu ∧
    ∀ {W : Type u} {P : Type v} (R : Table K W P m) (rows : Finset P), rows.Nonempty →
    (∀ p ∈ rows, R.Matched C p) → ∀ X : W → LogSpace (badPrimes C),
    (∀ p ∈ rows, R.Controlled X M p) → Nonempty (Fixed R rows menu) :=
  fixed_off C _ (Finset.Subset.refl _) M

end
end E101.Weld.Arithmetic
