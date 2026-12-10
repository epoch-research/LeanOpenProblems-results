import Submission.CapDefs
import Submission.Cuts

/-!
# Cut transfer and clean annuli

A proper Boolean coloring on an annulus is constant on each component's
level-`r` boundary. Choosing the opposite color for its apex creates no new bad
edges. Among `b + 1` annuli with starting levels `m + 4 * i`, at least one is
clean whenever the enclosing prefix has a cut with at most `b` bad edges.

The spacing-four version has the explicit outer bound `m + 4 * (b + 1)`.
The closed annuli then have disjoint vertex sets, so the counting argument does
not require a separate argument about their shared independent levels.
-/

namespace Erdos74Finite

open SimpleGraph

universe u
variable {V : Type u}

namespace CapCuts

/-- The Boolean parity used to compare proper colorings of an annulus. -/
def parity (n : ℕ) : Bool := decide (n % 2 = 0)

lemma parity_ne_of_adj (G : SimpleGraph V) (level : V → ℕ) {r : ℕ}
    (hlev : Levelled G level) (hr : 2 ≤ r) {v w : V}
    (h : (annulus G level r).Adj v w) : parity (level v) ≠ parity (level w) := by
  have hne : level v % 2 ≠ level w % 2 := by
    have hv := h.2.1
    rcases hlev h.1 with ⟨heq, hlow⟩ | hup | hdown <;> omega
  by_cases hv : level v % 2 = 0
  · have hw : level w % 2 ≠ 0 := by omega
    simp [parity, hv, hw]
  · have hw : level w % 2 = 0 := by omega
    simp [parity, hv, hw]

/-- Along a proper binary-colored annular walk, color xor level parity is
constant. In particular, vertices in the same level and component agree. -/
lemma boundary_color_eq (G : SimpleGraph V) (level : V → ℕ) {r : ℕ}
    (hlev : Levelled G level) (hr : 2 ≤ r) (tau : V → Bool)
    (hproper : ∀ ⦃v w⦄, (annulus G level r).Adj v w → tau v ≠ tau w)
    {v w : V} (hv : level v = r) (hw : level w = r)
    (hcomp : (annulus G level r).connectedComponentMk v =
      (annulus G level r).connectedComponentMk w) : tau v = tau w := by
  have hedge {x y : V} (h : (annulus G level r).Adj x y) :
      (tau x ^^ parity (level x)) = (tau y ^^ parity (level y)) := by
    have hc := hproper h
    have hp := parity_ne_of_adj G level hlev hr h
    cases htx : tau x <;> cases hty : tau y <;>
      cases hpx : parity (level x) <;> cases hpy : parity (level y) <;> simp_all
  have hwalk {x y : V} (p : (annulus G level r).Walk x y) :
      (tau x ^^ parity (level x)) = (tau y ^^ parity (level y)) := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (hedge h).trans ih
  obtain ⟨p⟩ := ConnectedComponent.exact hcomp
  have hp := hwalk p
  rw [hv, hw] at hp
  cases parity r <;> simpa using hp

/-- A boundary-constant binary cut extends across the cap without increasing
its cost. Components with no boundary vertex receive an arbitrary apex color. -/
lemma cut_extension [Finite V] (G : SimpleGraph V) (level : V → ℕ) (r : ℕ)
    (sigma : {v // level v ≤ r} → Bool)
    (hboundary : ∀ v w : {v // level v ≤ r}, level v.val = r → level w.val = r →
      (annulus G level r).connectedComponentMk v.val =
        (annulus G level r).connectedComponentMk w.val → sigma v = sigma w) :
    ∃ d : CapVertex G level r → Bool,
      (badEdges (cap G level r) d).card ≤ (badEdges (initialGraph G level r) sigma).card := by
  classical
  let apex : (annulus G level r).ConnectedComponent → Bool := fun C =>
    if h : ∃ v : {v // level v ≤ r}, level v.val = r ∧
        (annulus G level r).connectedComponentMk v.val = C then
      !(sigma h.choose)
    else false
  let d : CapVertex G level r → Bool := Sum.elim sigma apex
  have hapex (v : {v // level v ≤ r}) (hv : level v.val = r) :
      apex ((annulus G level r).connectedComponentMk v.val) = !(sigma v) := by
    have hx : ∃ w : {v // level v ≤ r}, level w.val = r ∧
        (annulus G level r).connectedComponentMk w.val =
          (annulus G level r).connectedComponentMk v.val := ⟨v, hv, rfl⟩
    simp only [apex, dif_pos hx]
    rw [hboundary hx.choose v hx.choose_spec.1 hv hx.choose_spec.2]
  have hnew (v : {v // level v ≤ r}) (C : (annulus G level r).ConnectedComponent)
      (h : (cap G level r).Adj (.inl v) (.inr C)) : d (.inl v) ≠ d (.inr C) := by
    change sigma v ≠ apex C
    rw [← h.2, hapex v h.1]
    cases sigma v <;> decide
  have hsub : badEdges (cap G level r) d ⊆
      (badEdges (initialGraph G level r) sigma).image
        (Sym2.map (Sum.inl : {v // level v ≤ r} → CapVertex G level r)) := by
    intro e he
    induction e using Sym2.ind with
    | h v w =>
      obtain ⟨hvw, hd⟩ := (mem_badEdges (cap G level r) d v w).mp he
      cases v with
      | inl v =>
        cases w with
        | inl w =>
          exact Finset.mem_image.mpr
            ⟨s(v, w), (mem_badEdges (initialGraph G level r) sigma v w).mpr ⟨hvw, hd⟩, rfl⟩
        | inr C => exact (hnew v C hvw hd).elim
      | inr C =>
        cases w with
        | inl w => exact (hnew w C hvw.symm hd.symm).elim
        | inr D => exact hvw.elim
  exact ⟨d, (Finset.card_le_card hsub).trans (Finset.card_image_le)⟩

end CapCuts

/-- A bounded-cost cut on an enclosing prefix transfers to a cap if it is
proper on that cap's annulus. -/
theorem cap_cuts [Finite V] (G : SimpleGraph V) (level : V → ℕ) {r R b : ℕ}
    (hlev : Levelled G level) (hr : 2 ≤ r) (hR : r + 3 ≤ R)
    (tau : {v // level v ≤ R} → Bool)
    (hcost : (badEdges (initialGraph G level R) tau).card ≤ b)
    (hclean : ∀ v w : {v // level v ≤ R},
      (annulus G level r).Adj v.val w.val → tau v ≠ tau w) :
    Cuts (cap G level r) b := by
  classical
  let tau0 : V → Bool := fun v => if hv : level v ≤ R then tau ⟨v, hv⟩ else false
  have hproper {v w : V} (h : (annulus G level r).Adj v w) : tau0 v ≠ tau0 w := by
    have hv : level v ≤ R := h.2.2.1.trans hR
    have hw : level w ≤ R := h.2.2.2.2.trans hR
    simpa [tau0, hv, hw] using hclean ⟨v, hv⟩ ⟨w, hw⟩ h
  have hrR : r ≤ R := by omega
  let inclusion : initialGraph G level r →g initialGraph G level R :=
    { toFun := fun v => ⟨v.val, v.property.trans hrR⟩
      map_rel' := fun h => h }
  have hinj : Function.Injective inclusion := by
    intro v w h
    exact Subtype.ext (congrArg (fun x : {v // level v ≤ R} => x.val) h)
  let sigma : {v // level v ≤ r} → Bool := tau ∘ inclusion
  have hsigma (v : {v // level v ≤ r}) : sigma v = tau0 v.val := by
    change tau ⟨v.val, v.property.trans hrR⟩ = tau0 v.val
    simp only [tau0, dif_pos (v.property.trans hrR)]
  have hboundary (v w : {v // level v ≤ r}) (hv : level v.val = r)
      (hw : level w.val = r)
      (hC : (annulus G level r).connectedComponentMk v.val =
        (annulus G level r).connectedComponentMk w.val) : sigma v = sigma w := by
    rw [hsigma v, hsigma w]
    exact CapCuts.boundary_color_eq G level hlev hr tau0 (fun _ _ h => hproper h) hv hw hC
  obtain ⟨d, hd⟩ := CapCuts.cut_extension G level r sigma hboundary
  exact ⟨d, hd.trans ((badEdges_card_comp_le inclusion hinj tau).trans hcost)⟩

/-- Among `b + 1` vertex-disjoint three-layer annuli there is a clean one.
Consequently a cut of cost at most `b` on the indicated prefix yields a cap
with a cut of cost at most `b`, starting at some level at least `m`. -/
theorem cap_reduce [Finite V] (G : SimpleGraph V) (level : V → ℕ)
    (hlev : Levelled G level) {m b : ℕ} (hm : 2 ≤ m)
    (hcut : Cuts (initialGraph G level (m + 4 * (b + 1))) b) :
    ∃ r, m ≤ r ∧ r + 3 ≤ m + 4 * (b + 1) ∧ Cuts (cap G level r) b := by
  classical
  obtain ⟨tau, htau⟩ := hcut
  have hclean : ∃ i : Fin (b + 1),
      ∀ v w : {v // level v ≤ m + 4 * (b + 1)},
        (annulus G level (m + 4 * i.val)).Adj v.val w.val → tau v ≠ tau w := by
    by_contra h
    push Not at h
    choose v w hadj hbad using h
    let e : Fin (b + 1) → Sym2 {v // level v ≤ m + 4 * (b + 1)} :=
      fun i => s(v i, w i)
    have hmem (i : Fin (b + 1)) :
        e i ∈ badEdges (initialGraph G level (m + 4 * (b + 1))) tau :=
      (mem_badEdges _ _ _ _).mpr ⟨(hadj i).1, hbad i⟩
    have hinj : Function.Injective e := by
      intro i j he
      have hi := hadj i
      have hj := hadj j
      change s(v i, w i) = s(v j, w j) at he
      rcases Sym2.eq_iff.mp he with ⟨hv, _⟩ | ⟨hv, _⟩
      · have hl := congrArg (fun x : {v // level v ≤ m + 4 * (b + 1)} => level x.val) hv
        apply Fin.ext
        have hi₁ := hi.2.1
        have hi₂ := hi.2.2.1
        have hj₁ := hj.2.1
        have hj₂ := hj.2.2.1
        omega
      · have hl := congrArg (fun x : {v // level v ≤ m + 4 * (b + 1)} => level x.val) hv
        apply Fin.ext
        have hi₁ := hi.2.1
        have hi₂ := hi.2.2.1
        have hj₁ := hj.2.2.2.1
        have hj₂ := hj.2.2.2.2
        omega
    let f : Fin (b + 1) → ↥(badEdges (initialGraph G level (m + 4 * (b + 1))) tau) :=
      fun i => ⟨e i, hmem i⟩
    have hf : Function.Injective f := by
      intro i j hij
      exact hinj (congrArg Subtype.val hij)
    have hcard := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨i, hi⟩ := hclean
  have hir : m + 4 * i.val + 3 ≤ m + 4 * (b + 1) := by
    have := i.isLt
    omega
  refine ⟨m + 4 * i.val, by omega, hir, ?_⟩
  exact cap_cuts G level hlev (by omega) hir tau htau hi

end Erdos74Finite
