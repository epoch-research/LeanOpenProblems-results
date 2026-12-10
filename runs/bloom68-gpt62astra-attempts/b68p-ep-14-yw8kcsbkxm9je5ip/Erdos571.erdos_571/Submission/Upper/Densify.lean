import Submission.Upper.DensEstimate
import Submission.Upper.DensPacking
import Submission.Upper.Regularize

/-!
# Density plus one for clean rooted powers (upper bound)

`apex T c` adds one new root for each occupied private side of a connected
bicolored template, adjacent just to the private vertices on that side. It
performs the same operation separately in each component in the disconnected
case. Thus no hypothesis about orientations of different components, or about
balance, is implicit in the transfer.

`densify_step` and `densify_iterate` are the packaged template theorems. The
underlying `apex_upper` uses an ordinary extremal upper bound for a *single*
parent graph (the `2*t`-power). In an almost-regular host of degree scale `d`,
three-path averaging finds a link of order `O(d)` with `Ω(d³/m)` edges. This
forces the parent at `d ≫ m^(1/(1+α))` if its upper exponent is `2-α`. Links
can avoid any previously used bounded set, allowing separate components to be
packed vertex-disjointly. No asymptotic loss is incurred.

Reference: Kang–Kim–Liu, *On the rational Turán exponents conjecture*, §4.1
(densification), using the trimmed extension `F_*(1)`.
-/

open SimpleGraph Erdos571.Alg

namespace Erdos571.Densify

variable {R U : Type} [Fintype R] [Fintype U] (T : SimpleGraph (R ⊕ U))

/-- Two-sided apex transfer at a single power. The factor `2` in the hypothesis
allows even a rootless component to switch orientation between its copies. -/
theorem apex_upper (c : T.Coloring Bool) {t : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 2)
    (h : Upper (cleanPower T (2*t)) (2-α)) :
    Upper (cleanPower (apex T c) t) (1+(1+α)⁻¹) := by
  classical
  let _ : Fintype (Side T c) := .ofFinite _
  let _ : Fintype T.ConnectedComponent := .ofFinite _
  let W := (R ⊕ Side T c) ⊕ (Fin t × U)
  obtain ⟨C,D,force⟩ := force_link hα hα' h (Regularize.factor (1+α)⁻¹) (Fintype.card W)
  apply Regularize.isBigO_of_embedding _ (show 0 < (1+α)⁻¹ by positivity) (C := C) (D := D)
  intro m d G _ hm _hd hD hdeg hlo hhi
  apply pack _ G (piece T c) (fun {_ _} hadj ↦ piece_eq_of_adj T c hadj)
  intro i F hF
  obtain ⟨link⟩ := force m d G F hm hF hD hdeg hlo hhi
  exact piece_in_link c link i

/-- Sharp upper exponents for every fixed positive clean power. There is no
uniformity in `t` in the implied constants. -/
abbrev PowerUpper (u b : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → Upper (cleanPower T t) (2-(u:ℝ)/b)

/-- The exponent identity, including the convention for zero division. -/
theorem exponent_step {u b : ℕ} (hb : u ≤ b) :
    1+(1+(u:ℝ)/b)⁻¹ = 2-(u:ℝ)/(↑(b+u) : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · obtain rfl : u = 0 := by omega
    norm_num
  · have h : (0:ℝ) < b := by exact_mod_cast hpos
    have hu : 0 ≤ (u:ℝ) := by positivity
    push_cast
    field_simp; ring

/-- The sharp upper implication for the explicit new template. -/
theorem powerUpper_step (c : T.Coloring Bool) {u b : ℕ} (hb : u ≤ b)
    (h : PowerUpper T u b) : PowerUpper (apex T c) u (b+u) := by
  intro t ht
  rw [← exponent_step hb]
  apply apex_upper T c (by positivity) _ (h (2*t) (by omega))
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · simp
  · apply (div_le_iff₀ (show (0:ℝ) < b by exact_mod_cast hpos)).mpr
    exact_mod_cast (by omega : u ≤ 2*b)

open Classical in
/-- All the data at a denominator `b` that are propagated by the upper
transfer. The number of private vertices is literally `Fintype.card U`. -/
structure UpperTemplate (b : ℕ) : Prop where
  bipartite : T.IsBipartite
  independent : ∀ r s : R, ¬ T.Adj (.inl r) (.inl s)
  edges : T.edgeFinset.card = b
  upper : PowerUpper T (Fintype.card U) b

/-- Having no isolates is optional for the upper transfer. It is preserved for
use with `Erdos571.Alg.clean_lower`. -/
abbrev NoIsolates {W : Type*} (H : SimpleGraph W) : Prop := ∀ x, ∃ y, H.Adj x y

/-- From `b` to `b+u` with unchanged private type, independent roots and a
sharp upper for **all** positive powers. If the parent is preconnected, at most
two roots are added in total. Otherwise the two-sided step is componentwise. -/
theorem densify_step {b : ℕ} (hb : Fintype.card U ≤ b) (h : UpperTemplate T b) :
    ∃ (L : Type) (_ : Fintype L) (T' : SimpleGraph ((R ⊕ L) ⊕ U)),
      UpperTemplate T' (b+Fintype.card U) ∧ (NoIsolates T → NoIsolates T') ∧
      (T.Preconnected → T'.Preconnected ∧ Fintype.card L ≤ 2) ∧ T ⊑ T' := by
  classical
  let c : T.Coloring Bool := h.bipartite.toColoring (by simp)
  let _ : Fintype (Side T c) := .ofFinite _
  refine ⟨Side T c, inferInstance, apex T c, ⟨apex_bipartite T c,
    attach_independent T _ h.independent, ?_, powerUpper_step T c hb h.upper⟩,
    attach_no_isolates T (sideOf_surjective T c), fun hc ↦
      ⟨attach_preconnected T (sideOf_surjective T c) hc, card_side_le_two T c hc⟩,
    (oldCopy T _).isContained⟩
  calc
    _ = T.edgeFinset.card + Fintype.card U := by
      convert! attach_edges T (sideOf T c) using 1
      unfold apex; congr; exact Subsingleton.elim _ _
    _ = _ := by rw [h.edges]

/-- Iteration: every denominator `b+j*u` is reached, with the *same private
vertex type*. For a preconnected seed the number of roots increases by at
most `2*j`; absence of isolates is preserved whether or not it is connected. -/
theorem densify_iterate {b : ℕ} (hb : Fintype.card U ≤ b) (h : UpperTemplate T b) (j : ℕ) :
    ∃ (R' : Type) (_ : Fintype R') (T' : SimpleGraph (R' ⊕ U)),
      UpperTemplate T' (b+j*Fintype.card U) ∧ (NoIsolates T → NoIsolates T') ∧
      (T.Preconnected → T'.Preconnected ∧ Fintype.card R' ≤ Fintype.card R + 2*j) ∧ T ⊑ T' := by
  induction j with
  | zero => exact ⟨R, inferInstance, T, by simpa using h, id, fun hc ↦ ⟨hc, by simp⟩, .refl T⟩
  | succ j ih =>
    obtain ⟨R',_,S,hs,hn,hp,hTS⟩ := ih
    obtain ⟨L,_,S',hs',hn',hp',hSS'⟩ := densify_step S (by omega) hs
    refine ⟨R' ⊕ L, inferInstance, S', by simpa [Nat.succ_mul,Nat.add_assoc] using hs',
      hn' ∘ hn, fun hc ↦ ?_, hTS.trans hSS'⟩
    obtain ⟨hsc,hr⟩ := hp hc
    obtain ⟨hsc',hl⟩ := hp' hsc
    exact ⟨hsc', by rw [Fintype.card_sum]; omega⟩

/-- An isolate-free upper witness, in the private-vertex format of `clean_lower`. -/
abbrev Witness (u b : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (T : SimpleGraph (R ⊕ Fin u)), UpperTemplate T b ∧ NoIsolates T

/-- Strip the integer part of the density. Only **one** seed denominator in
`[u,2*u)` is needed for the given target (when `u > 0`). -/
theorem witness_of_residue {u b : ℕ} (hb : u ≤ b) (h : Witness u (u+(b-u)%u)) : Witness u b := by
  obtain ⟨R,_,T,hT,hni⟩ := h
  obtain ⟨R',i,S,hS,hkeep,_,_⟩ := densify_iterate T
    (show Fintype.card (Fin u) ≤ u+(b-u)%u by simp) hT ((b-u)/u)
  have he : u+(b-u)%u + (b-u)/u*u = b := by
    have hdiv := Nat.mod_add_div (b-u) u
    rw [Nat.mul_comm] at hdiv
    omega
  exact ⟨R',i,S,by simpa only [Fintype.card_fin, he] using hS,hkeep hni⟩

/-- Thus matching upper templates in the base density interval suffice for
*all* higher densities. This is conditional on the base witnesses. -/
theorem witness_of_base_range {u : ℕ} (hu : 0 < u)
    (base : ∀ b₀, u ≤ b₀ → b₀ < 2*u → Witness u b₀) (b : ℕ) (hb : u ≤ b) : Witness u b :=
  witness_of_residue hb (base _ (Nat.le_add_right ..) (by have := Nat.mod_lt (b-u) hu; omega))

end Erdos571.Densify
