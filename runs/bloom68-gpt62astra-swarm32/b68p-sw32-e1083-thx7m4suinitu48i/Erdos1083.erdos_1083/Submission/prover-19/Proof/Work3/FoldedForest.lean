import Submission.Proof.Work.PolarForest32

/-! # Composing cuts after folding their forests

All masses are cardinalities of original edge masks at the same good parent. `Affordable`
retains the strictly-smaller-radius hypothesis with an arbitrarily small coefficient;
it is *not* an absolute incidence bound. `Capture` contains only geometric data, not
this hypothesis, a recurrence constant, or an affordability field. A same-scale exit can
use any independently folded class, without embedding its nodes or comparing its ranks.
-/

noncomputable section
namespace Erdos1083.FoldedForest
open PolarClaims5 PolarForest32 Finset
open scoped BigOperators

variable {a b : ℕ} {F : Family a b} {ε : ℝ}

/-- The first argument is an allowed format bound. No monotonicity is required. -/
abbrev Mask (F : Family a b) := ℕ → (i : F.ι) → Finset (F.Pair i) → Prop

/-- A normalized bound at a fixed format and contraction. Constants precede the data. -/
def Pays (F : Family a b) (ε : ℝ) (A : Mask F) (d : ℕ) (η : ℝ) : Prop :=
  ∃ (C : ℝ) (Rmin : ℕ), 0 ≤ C ∧ ∀ i, Rmin ≤ F.R i → ∀ E ⊆ F.flags i, A d i E →
    ∀ K : ℝ, 0 ≤ K → Smaller F ε i K → (E.card : ℝ) ≤ (C + η*K) * price a b (F.R i) ε

def Affordable (F : Family a b) (ε : ℝ) (A : Mask F) : Prop :=
  ∀ d η, 0 < η → Pays F ε A d η

/-- Single-node domination, not equality and not a budget assumption on the mask. -/
def forestMask (G : Strata F) (h : ℕ) : Mask F := fun d i E =>
  ∃ s : G.Node i, G.rank s ≤ h ∧ G.fmt s ≤ d ∧ E ⊆ G.edges s

private theorem smaller_iff (G : Strata F) (t : Unit) (i : F.ι) (K : ℝ) :
    G.problem.Smaller (exponent a b ε) t i K ↔ Smaller F ε i K := by
  have half (j : F.ι) : (F.R j : ℝ) ≤ (F.R i : ℝ)/2 ↔ 2 * F.R j ≤ F.R i := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]; norm_cast
  exact ⟨fun ih j hj => ih j ((half j).mpr hj), fun ih j hj => ih j ((half j).mp hj)⟩

/-- Also accepts an already-proved arm-wise `Local`. No roots are needed to fold a node. -/
theorem Affordable.of_local (G : Strata F) (loc : G.problem.Local (exponent a b ε)) (h : ℕ) :
    Affordable F ε (forestMask G h) := by
  intro d η hη
  obtain ⟨t, fold⟩ := G.problem.folded_of_local _ loc h d η hη
  obtain ⟨C,R₀,hC,pay⟩ := fold t le_rfl
  refine ⟨C,⌈R₀⌉₊,hC,?_⟩
  rintro i hi E _ ⟨s,hs,hd,hsub⟩ K hK ih
  have hr : R₀ ≤ (F.R i : ℝ) := (Nat.le_ceil R₀).trans (Nat.cast_le.mpr hi)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (pay i hr ⟨i,s⟩ rfl hs hd K hK ((smaller_iff G t i K).mpr ih))

theorem Affordable.of_forest (G : Strata F) (cut : Cuts G ε) (bill : DirtyBill F ε) (h : ℕ) :
    Affordable F ε (forestMask G h) := Affordable.of_local G (local_of_cuts G cut bill) h

variable {A L : Mask F}

/-- Restrict to arbitrary original submasks of paid masks, with a uniform format change. -/
theorem Affordable.of_subsets (paid : Affordable F ε L)
    (dom : ∀ d, ∃ d', ∀ i E, E ⊆ F.flags i → A d i E →
      ∃ S, E ⊆ S ∧ S ⊆ F.flags i ∧ L d' i S) : Affordable F ε A := by
  intro d η hη
  obtain ⟨d',dom⟩ := dom d
  obtain ⟨C,R,hC,pay⟩ := paid d' η hη
  refine ⟨C,R,hC,fun i hi E he ha K hK ih => ?_⟩
  obtain ⟨S,hES,hS,hL⟩ := dom i E he ha
  exact (Nat.cast_le.mpr (card_le_card hES)).trans (pay i hi S hS hL K hK ih)

/-- Different occurrences on the exit list can select different arms. -/
def anyOf {ι : Type*} (M : ι → Mask F) : Mask F := fun d i E => ∃ k, M k d i E

theorem Affordable.anyOf {ι : Type*} [Fintype ι] {M : ι → Mask F}
    (paid : ∀ k, Affordable F ε (M k)) : Affordable F ε (anyOf M) := by
  classical
  intro d η hη
  choose C R hC pay using fun k => paid k d η hη
  refine ⟨∑ k, C k,univ.sup R,sum_nonneg (fun k _ => hC k),?_⟩
  rintro i hi E he ⟨k,h⟩ K hK ih
  have h₁ := pay k i ((le_sup (mem_univ k)).trans hi) E he h K hK ih
  have h₂ : C k ≤ ∑ j, C j := single_le_sum (fun j _ => hC j) (mem_univ k)
  exact h₁.trans (mul_le_mul_of_nonneg_right (add_le_add_left h₂ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- `q.A` is the direct cost in units of parent price. `q.frac` is the positive
fraction retained *after* discards. A `lower` need not be a node of the parent forest.
Fanouts count occurrences, so overlaps and repeated masks are allowed. -/
structure Capture (F : Family a b) (ε τ : ℝ) (L : Mask F) (q : Limits) {i : F.ι}
    (E : Finset (F.Pair i)) where
  ns : ℕ
  strict : Fin ns → StrictLeaf F q.M i
  ns_le : ns ≤ q.strictMax
  nw : ℕ
  lower : Fin nw → Finset (F.Pair i)
  nw_le : nw ≤ q.wallMax
  eligible : ∀ k, lower k ⊆ F.flags i
  routed : ∀ k, L q.nextFmt i (lower k)
  cover : q.frac * E.card ≤ q.A * price a b (F.R i) ε + (∑ j, ((strict j).E.card : ℝ)) +
    ∑ k, ((lower k).card : ℝ)
  packing : ∑ j, price a b (strict j).r ε ≤ q.frac * τ * price a b (F.R i) ε

/-- Pointwise cover constructor. Credit is measured *net* of `discard`; the direct
set needs an ordinary price proof, never an estimate involving the scale IH. -/
def Capture.of_cover {τ : ℝ} {q : Limits} {i : F.ι} {E : Finset (F.Pair i)} {ns nw : ℕ}
    (strict : Fin ns → StrictLeaf F q.M i) (lower : Fin nw → Finset (F.Pair i))
    (hs : ns ≤ q.strictMax) (hw : nw ≤ q.wallMax) (he : ∀ k, lower k ⊆ F.flags i)
    (route : ∀ k, L q.nextFmt i (lower k)) (seen discard direct : Finset (F.Pair i))
    (hd : (direct.card : ℝ) ≤ q.A * price a b (F.R i) ε)
    (net : q.frac * E.card + discard.card ≤ (seen.card : ℝ))
    (cover : ∀ e ∈ seen, e ∈ discard ∨ e ∈ direct ∨ (∃ j, e ∈ (strict j).E) ∨ ∃ k, e ∈ lower k)
    (pack : ∑ j, price a b (strict j).r ε ≤ q.frac * τ * price a b (F.R i) ε) :
    Capture F ε τ L q E :=
  ⟨ns,strict,hs,nw,lower,hw,he,route,
    (cover_of_discard E seen discard direct (fun j => (strict j).E) lower q.frac net cover).trans
      (add_le_add (add_le_add hd le_rfl) le_rfl),pack⟩

/-- Reuse the coverage, packing and strict packets of an actual cut if its walls
are routed to paid masks. The selected parent may be a subset of the cut node. -/
def Capture.of_cut {G : Strata F} {τ : ℝ} {q : Limits} {i : F.ι} {s : G.Node i}
    {E : Finset (F.Pair i)} (c : Cut G ε τ q s) (hE : E ⊆ G.edges s)
    (route : ∀ k, L q.nextFmt i (G.edges (c.wall k))) : Capture F ε τ L q E where
  ns := c.ns
  strict := c.strict
  ns_le := c.ns_le
  nw := c.nw
  lower k := G.edges (c.wall k)
  nw_le := c.nw_le
  eligible k := G.eligible (c.wall k)
  routed := route
  cover := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hE)) q.frac_pos.le).trans
    (c.cover.trans (add_le_add (add_le_add c.direct_bill le_rfl) le_rfl))
  packing := c.packing

/-- Geometry picks *all* its limits before seeing an instance, with no `K` available. -/
def Captures (F : Family a b) (ε : ℝ) (A L : Mask F) : Prop :=
  ∀ d τ, 0 < τ → ∃ q : Limits, ∀ i, q.Rmin ≤ F.R i → ∀ E ⊆ F.flags i,
    A d i E → Nonempty (Capture F ε τ L q E)

/-- Fold one more cut above independently paid exits. First choose the cut at `η/2`.
Only then choose the lower tolerance: its denominator includes `wallMax / frac`.
All `K`-independent costs and both radius thresholds are fixed before `i`. -/
theorem assemble (cut : Captures F ε A L) (lower : Affordable F ε L) (bill : DirtyBill F ε) :
    Affordable F ε A := by
  intro d η hη
  obtain ⟨q,geom⟩ := cut d (η/2) (by positivity)
  have hf := q.frac_pos
  let W := 1 / q.frac
  let B := W * q.wallMax
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let δ := η / (2*(B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have split : B*δ ≤ η/2 := by
    have eqn : (B+1)*δ = η/2 := by dsimp [δ]; field_simp
    exact (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+1) hδ.le).trans_eq eqn
  obtain ⟨C,R,hC,pay⟩ := lower q.nextFmt δ hδ
  obtain ⟨Z,hZ,strictBill⟩ := bill q.M
  let D := (q.A + q.strictMax*Z)/q.frac
  have hD : 0 ≤ D := by have := q.A_nonneg; dsimp [D]; positivity
  refine ⟨D+B*C,max q.Rmin R,by positivity,?_⟩
  intro i hi E he ha K hK ih
  obtain ⟨c⟩ := geom i ((le_max_left ..).trans hi) E he ha
  let P := price a b (F.R i) ε
  have hP : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have first : (E.card : ℝ) ≤ (D+η/2*K)*P + W*∑ k, ((c.lower k).card : ℝ) := by
    apply Forest31.cut_account (univ : Finset (Fin c.ns)) (univ : Finset (Fin c.nw))
      E.card 1 (fun j => (c.strict j).E.card) (fun _ => Z) (fun j => price a b (c.strict j).r ε)
      (fun k => (c.lower k).card) q.frac (η/2) q.A (q.strictMax*Z) K P hf hK hP
    · simpa only [one_mul] using c.cover
    · exact fun j _ => strictBill i (c.strict j) K hK ih
    · simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c.ns_le : (c.ns:ℝ) ≤ q.strictMax) hZ
    · exact c.packing
  have rest : W*∑ k, ((c.lower k).card : ℝ) ≤ B*((C+δ*K)*P) := calc
    _ ≤ W*∑ _k : Fin c.nw, (C+δ*K)*P := mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
      pay i ((le_max_right ..).trans hi) _ (c.eligible k) (c.routed k) K hK ih) hW
    _ = (W*c.nw)*((C+δ*K)*P) := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c.nw_le) hW) (by positivity)
  have coeff : (D+η/2*K)+B*(C+δ*K) ≤ D+B*C+η*K := by
    linarith only [mul_le_mul_of_nonneg_right split hK]
  calc
    _ ≤ (D+η/2*K)*P + B*((C+δ*K)*P) := first.trans (add_le_add_right rest _)
    _ = ((D+η/2*K)+B*(C+δ*K))*P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coeff hP

/-- Root class at the original good input, with no deletion beyond `F.flags`. -/
def full (F : Family a b) : Mask F := fun _ i E => E = F.flags i

/-- Only the radius, goal and bounded-scale lemma of this one full-flag node are used.
No cut or rank descent is asserted for it. -/
private def fullNode (F : Family a b) : Strata F where
  Node _ := Unit
  edges {i} _ := F.flags i
  eligible _ := Subset.rfl
  rank _ := 0
  fmt _ := 0

theorem claim_of_affordable (pay : Affordable F ε (full F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, Goal F i (C * price a b (F.R i) ε) := by
  let G := fullNode F
  obtain ⟨C,R,hC,step⟩ := pay 0 (1/2) (by norm_num)
  apply G.problem.close_scale (exponent a b ε) () (G.bounded ε ()) C R hC
  intro i hi K hK ih
  change (R : ℝ) ≤ (F.R i : ℝ) at hi
  change ((F.flags i).card : ℝ) ≤ (C+K/2) * price a b (F.R i) ε
  rw [show K/2 = 1/2*K by ring]
  exact step i (Nat.cast_le.mp hi) _ Subset.rfl rfl K hK ((smaller_iff G () i K).mp ih)

/-- In particular `m = .neg` retains *all* annihilating flags in the original input. -/
theorem term_of_affordable {Cn : CanonicalSystem} {m : Mode} {P B e f : ℕ}
    (pay : Affordable (termFamily Cn m P B e f) ε (full _)) : TermClaim Cn m P B e f ε := by
  obtain ⟨C,hC,H⟩ := claim_of_affordable pay
  refine ⟨C,hC,?_⟩
  intro V add mod fd Q hdim R hR X Y hX hY ha
  let A : Ambient := { V := V, Q := Q }
  exact H (⟨A,hdim,R,hR,X,Y,hX,hY,ha⟩ : TermInput Cn m P B e f)

end Erdos1083.FoldedForest
