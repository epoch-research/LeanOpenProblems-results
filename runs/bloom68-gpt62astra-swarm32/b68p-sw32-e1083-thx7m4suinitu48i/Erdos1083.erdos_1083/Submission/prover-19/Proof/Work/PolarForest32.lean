import Submission.Proof.Work.PolarFamily32
import Submission.Proof.Work.Forest31

/-! # A wall forest on actual polar flags

Clients supply `Cuts`, `Roots`, and the separate `DirtyBill`. A cut is geometric data
on a single selected edge set, with **no** inductive coefficient in any field. Only
its strict leaves may use the dirty bill. Walls keep the same dependent parent.
-/

noncomputable section
namespace Erdos1083.PolarForest32
open PolarClaims5 Finset
open scoped BigOperators

variable {a b : ℕ} {F : Family a b} {ε : ℝ}

abbrev exponent (a b : ℕ) (ε : ℝ) : ℝ := ((a+b-1 : ℕ) : ℝ) + ε

/-- A node can include the chart, selected mask, equations and all witnesses needed to
cut again. Its *counted* object is a finset of actual parent edges, not witness tuples. -/
structure Strata (F : Family a b) where
  Node : F.ι → Type*
  edges : {i : F.ι} → Node i → Finset (F.Pair i)
  eligible : ∀ {i : F.ι} (s : Node i), edges s ⊆ F.flags i
  rank : {i : F.ι} → Node i → ℕ
  fmt : {i : F.ι} → Node i → ℕ

/-- The forest's master format is trivial: the polar family (including L or mode) is fixed. -/
def Strata.problem (G : Strata F) : Forest31.Problem F.ι ((i : F.ι) × G.Node i) Unit where
  radius i := F.R i
  radius_one i := by exact_mod_cast F.R_one i
  goal _ := Goal F
  goal_mono := by intro t i x y h hb; exact le_trans hb h
  live _ i s := s.1 = i
  mass _ _ s := (G.edges s.2).card
  rank s := G.rank s.2
  format s := G.fmt s.2

/-- On a bounded interval of integer radii the trivial product bound suffices, even
if ε is not positive. No lower cardinality assumptions on the colors are used. -/
theorem Strata.bounded (G : Strata F) (ε : ℝ) (t : Unit) : G.problem.Bounded (exponent a b ε) t := by
  intro B
  let v (r : ℕ) : ℝ := (r^(a+b) : ℕ) / price a b r ε
  have hv (r : ℕ) : 0 ≤ v r := by dsimp [v, price]; positivity
  let J := range (⌊B⌋₊ + 1)
  refine ⟨∑ r ∈ J, v r, sum_nonneg (fun r _ => hv r), ?_⟩
  intro i hi
  have hr : F.R i ∈ J := mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hi))
  have hp : 0 < price a b (F.R i) ε := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast (F.R_one i)
  have hs := (div_le_iff₀ hp).mp (single_le_sum (fun r _ => hv r) hr)
  have hc : (F.flags i).card ≤ F.R i ^ (a+b) := calc
    _ ≤ (F.X i ×ˢ F.Y i).card := card_le_card (F.flags_sub i)
    _ = (F.X i).card * (F.Y i).card := card_product ..
    _ ≤ F.R i ^ a * F.R i ^ b := Nat.mul_le_mul (F.X_size i) (F.Y_size i)
    _ = _ := (pow_add ..).symm
  exact (Nat.cast_le.mpr hc).trans hs

/-- Parameters chosen at a fixed rank/format and requested contraction, *before* i. -/
structure Limits where
  M : ℕ
  strictMax : ℕ
  wallMax : ℕ
  nextFmt : ℕ
  Rmin : ℕ
  frac : ℝ
  frac_pos : 0 < frac
  A : ℝ
  A_nonneg : 0 ≤ A

/-- Pointwise cover accounting. Lists of sets need not be disjoint or non-repeating. -/
theorem card_cover {α : Type*} {n : ℕ} (s direct : Finset α) (z : Fin n → Finset α)
    (cover : ∀ x ∈ s, x ∈ direct ∨ ∃ k, x ∈ z k) :
    s.card ≤ direct.card + ∑ k, (z k).card := by
  classical
  have hs : s ⊆ direct ∪ univ.biUnion z := by
    intro x hx
    simpa using cover x hx
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

/-- A witness chart sees `seen`; some of its edges may be discarded for free. Only
the fraction left *after* that subtraction may be used in `Cut.cover` and `Cut.packing`.
With exact coverage use `seen = S`, `frac = 1` and `discard = ∅`. -/
theorem cover_of_discard {α : Type*} {ns nw : ℕ} (S seen discard direct : Finset α)
    (strict : Fin ns → Finset α) (wall : Fin nw → Finset α) (frac : ℝ)
    (retained : frac * S.card + discard.card ≤ (seen.card : ℝ))
    (cover : ∀ x ∈ seen, x ∈ discard ∨ x ∈ direct ∨ (∃ j, x ∈ strict j) ∨ ∃ k, x ∈ wall k) :
    frac * S.card ≤ direct.card + (∑ j, ((strict j).card : ℝ)) + ∑ k, ((wall k).card : ℝ) := by
  classical
  have hc := card_cover seen ((discard ∪ direct) ∪ univ.biUnion strict) wall (by
    intro x hx
    simpa [or_assoc] using cover x hx)
  have h₁ := card_union_le (discard ∪ direct) (univ.biUnion strict)
  have h₂ := card_union_le discard direct
  have h₃ := card_biUnion_le (s := univ) (t := strict)
  have h : seen.card ≤ discard.card + direct.card + ∑ j, (strict j).card + ∑ k, (wall k).card := by omega
  have h' : (seen.card : ℝ) ≤ discard.card + direct.card + (∑ j, ((strict j).card : ℝ)) +
      ∑ k, ((wall k).card : ℝ) := by exact_mod_cast h
  linarith only [retained, h']

/-- A common upper child radius and a fanout-times-price estimate suffice for packing.
Alternatively geometry can supply a nonuniform sum directly. -/
theorem packing_of_radius {M ns n rmax : ℕ} {i : F.ι} (l : Fin ns → StrictLeaf F M i)
    (frac η : ℝ) (hn : ns ≤ n) (hr : ∀ j, (l j).r ≤ rmax) (hp : 0 ≤ exponent a b ε)
    (h : (n:ℝ) * price a b rmax ε ≤ frac * η * price a b (F.R i) ε) :
    ∑ j, price a b (l j).r ε ≤ frac * η * price a b (F.R i) ε := calc
  _ ≤ ∑ _j : Fin ns, price a b rmax ε := by
    apply sum_le_sum
    intro j _
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr j) hp
  _ = ns * price a b rmax ε := by simp [nsmul_eq_mul]
  _ ≤ n * price a b rmax ε := by
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  _ ≤ _ := h

/-- A chart cut with a directly priced edge set, actual strict packets, and same-scale
wall successors. `cover_of_discard` is one way to produce the coverage inequality. -/
structure Cut (G : Strata F) (ε η : ℝ) (q : Limits) {i : F.ι} (s : G.Node i) where
  ns : ℕ
  strict : Fin ns → StrictLeaf F q.M i
  ns_le : ns ≤ q.strictMax
  nw : ℕ
  wall : Fin nw → G.Node i
  nw_le : nw ≤ q.wallMax
  lower : ∀ k, G.rank (wall k) < G.rank s
  format_le : ∀ k, G.fmt (wall k) ≤ q.nextFmt
  direct : Finset (F.Pair i)
  direct_bill : (direct.card : ℝ) ≤ q.A * price a b (F.R i) ε
  cover : q.frac * (G.edges s).card ≤ direct.card + (∑ j, ((strict j).E.card : ℝ)) +
    ∑ k, ((G.edges (wall k)).card : ℝ)
  packing : ∑ j, price a b (strict j).r ε ≤ q.frac * η * price a b (F.R i) ε

/-- No leaf IH, leaf bill or unknown recurrence constant in the geometry. -/
def Cuts (G : Strata F) (ε : ℝ) : Prop :=
  ∀ h d : ℕ, ∀ η : ℝ, 0 < η → ∃ q : Limits, ∀ i : F.ι, q.Rmin ≤ F.R i →
    ∀ s : G.Node i, G.rank s ≤ h → G.fmt s ≤ d → Nonempty (Cut G ε η q s)

/-- Keep the factor `1/frac` on the direct and wall terms only. -/
theorem local_of_cuts (G : Strata F) (cut : Cuts G ε) (bill : DirtyBill F ε) :
    G.problem.Local (exponent a b ε) := by
  intro h d η hη
  obtain ⟨q, geom⟩ := cut h d η hη
  obtain ⟨C, hC, cost⟩ := bill q.M
  have hf := q.frac_pos
  have hA := q.A_nonneg
  refine ⟨(), q.nextFmt, q.wallMax, 1/q.frac, by positivity, fun _ _ =>
    ⟨(q.A+q.strictMax*C)/q.frac, q.Rmin, by positivity, ?_⟩⟩
  rintro i hi ⟨j,s⟩ live hh hd K hK rec
  change j = i at live
  subst j
  change (q.Rmin : ℝ) ≤ (F.R i : ℝ) at hi
  obtain ⟨c⟩ := geom i (by exact_mod_cast hi) s hh hd
  refine ⟨c.nw, fun k => ⟨i, c.wall k⟩, c.nw_le, fun k => ⟨rfl, c.lower k, c.format_le k⟩, ?_⟩
  have ih : Smaller F ε i K := by
    intro j hj
    apply rec j
    change (F.R j : ℝ) ≤ (F.R i : ℝ) / 2
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    exact_mod_cast hj
  apply Forest31.cut_account (univ : Finset (Fin c.ns)) (univ : Finset (Fin c.nw))
    ((G.edges s).card:ℝ) 1 (fun j => (c.strict j).E.card) (fun _ => C)
    (fun j => price a b (c.strict j).r ε) (fun k => (G.edges (c.wall k)).card)
    q.frac η q.A (q.strictMax*C) K (price a b (F.R i) ε) hf hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [one_mul]
    exact c.cover.trans (add_le_add (add_le_add c.direct_bill le_rfl) le_rfl)
  · exact fun j _ => cost i (c.strict j) K hK ih
  · simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c.ns_le : (c.ns:ℝ) ≤ q.strictMax) hC
  · exact c.packing

/-- Initial charts can have overlapping flags and an optional direct bill. -/
structure Charts (G : Strata F) (ε : ℝ) (h d n : ℕ) (A : ℝ) (i : F.ι) where
  m : ℕ
  root : Fin m → G.Node i
  m_le : m ≤ n
  ranks : ∀ k, G.rank (root k) ≤ h
  formats : ∀ k, G.fmt (root k) ≤ d
  direct : Finset (F.Pair i)
  direct_bill : (direct.card : ℝ) ≤ A * price a b (F.R i) ε
  cover : ∀ x ∈ F.flags i, x ∈ direct ∨ ∃ k, x ∈ G.edges (root k)

def Roots (G : Strata F) (ε : ℝ) : Prop :=
  ∃ (h d n Rmin : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ i : F.ι, Rmin ≤ F.R i → Nonempty (Charts G ε h d n A i)

theorem roots_of_singleton (G : Strata F) (h d : ℕ) (s : (i : F.ι) → G.Node i)
    (hh : ∀ i, G.rank (s i) ≤ h) (hd : ∀ i, G.fmt (s i) ≤ d)
    (hc : ∀ i, F.flags i ⊆ G.edges (s i)) : Roots G ε := by
  refine ⟨h,d,1,0,0,le_rfl,fun i _ => ⟨⟨1, fun _ => s i, le_rfl, fun _ => hh i,
    fun _ => hd i, ∅, by simp, fun x hx => Or.inr ⟨0, hc i hx⟩⟩⟩⟩

theorem root_of_charts (G : Strata F) (roots : Roots G ε) : G.problem.Root (exponent a b ε) := by
  obtain ⟨h,d,n,Rmin,A,hA,roots⟩ := roots
  refine ⟨(), h, d, n, by positivity, fun _ _ => ⟨A, Rmin, hA, ?_⟩⟩
  intro i hi Z hZ bound
  change (Rmin : ℝ) ≤ (F.R i : ℝ) at hi
  obtain ⟨c⟩ := roots i (by exact_mod_cast hi)
  let pow := price a b (F.R i) ε
  have hp : 0 ≤ pow := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hc := card_cover (F.flags i) c.direct (fun k => G.edges (c.root k)) c.cover
  change ((F.flags i).card:ℝ) ≤ (A + n*Z)*pow
  calc
    _ ≤ c.direct.card + ∑ k, ((G.edges (c.root k)).card : ℝ) := by exact_mod_cast hc
    _ ≤ A * pow + ∑ _k : Fin c.m, Z * pow := add_le_add c.direct_bill (sum_le_sum (fun k _ =>
      bound ⟨i, c.root k⟩ rfl (c.ranks k) (c.formats k)))
    _ = A*pow + c.m*(Z*pow) := by simp [nsmul_eq_mul]
    _ ≤ A*pow + n*(Z*pow) := by gcongr; exact c.m_le
    _ = _ := by ring

/-- Eliminate wall depth and close the strict-radius recurrence using f300, not a
second induction. The coefficient precedes the choice of ambient space and parent. -/
theorem uniform_of_forest (G : Strata F) (cut : Cuts G ε) (root : Roots G ε) (bill : DirtyBill F ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ i : F.ι, Goal F i (K * price a b (F.R i) ε) := by
  obtain ⟨t, ht⟩ := G.problem.uniform_bound (exponent a b ε) (local_of_cuts G cut bill)
    (root_of_charts G root) (G.bounded ε)
  exact ht t le_rfl

variable {Cn : CanonicalSystem} {m : Mode} {d e f L P B : ℕ}

/-- Conditional split estimate, deleting exactly the original f311 exempt flags. -/
theorem splitClaim_of_forest (G : Strata (splitFamily Cn d e f L)) (cut : Cuts G ε)
    (root : Roots G ε) (bill : DirtyBill (splitFamily Cn d e f L) ε) : SplitClaim Cn d e f L ε := by
  obtain ⟨K,hK,H⟩ := uniform_of_forest G cut root bill
  refine ⟨K,hK,?_⟩
  intro V add mod fd Q hdim hpos hneg R hR X Y hX hY
  let A : Ambient := { V := V, Q := Q }
  exact H (⟨A, hdim, hpos, hneg, R, hR, X, Y, hX, hY⟩ : SplitInput Cn d e f L)

/-- Conditional compressed estimate, with both signature modes and no deletion. -/
theorem termClaim_of_forest (G : Strata (termFamily Cn m P B e f)) (cut : Cuts G ε)
    (root : Roots G ε) (bill : DirtyBill (termFamily Cn m P B e f) ε) : TermClaim Cn m P B e f ε := by
  obtain ⟨K,hK,H⟩ := uniform_of_forest G cut root bill
  refine ⟨K,hK,?_⟩
  intro V add mod fd Q hdim R hR X Y hX hY hadm
  let A : Ambient := { V := V, Q := Q }
  exact H (⟨A, hdim, R, hR, X, Y, hX, hY, hadm⟩ : TermInput Cn m P B e f)

end Erdos1083.PolarForest32
