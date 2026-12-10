import Submission.HeavyQuotientPacking713
import Submission.HeavyQuotientBounds713
import Submission.HeavyQuotientPrune713

/-! §5, actual quotient lifting. A copy of the ordinary non-Fano test in the
class graph yields a physical injective copy of `HeavyTag713.H s`. The class
sets need not cover the host; only edges of the class graph are constrained. -/
namespace HeavyTag713
open SimpleGraph Finset Route713 QuotientLift
open scoped Classical
variable {V C : Type*}

/-- Integral version, for an arbitrary page count `k` and integral row-error
budget `t`. There is no division in the block hypothesis. -/
theorem quotient_lift_nat [Fintype C] (G : SimpleGraph V) (Q : SimpleGraph C) (part : C → Finset V)
    {k t : ℕ} (hd : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hsize : ∀ i, (k+1)/2 + 250 + 662*t < (part i).card)
    (hmiss : ∀ i j, Q.Adj i j → missingFlags G (part i) (part j) < (t+1)^2)
    (hdegree : ∀ i, 0 < Q.degree i → 413 ≤ Q.degree i) : NonFano.B ⊑ Q → graph k ⊑ G := by
  classical
  intro hB
  obtain ⟨L⟩ := layout_of_copy Q hdegree hB
  let R := Q.comap L.slot
  let P (j : Site) := part (L.slot j)
  let n := (k+1)/2
  have cap (j : Site) : n+250+250*t < (goodPool G R P t j).card := by
    have h₁ : n+250+662*t < (P j).card := hsize (L.slot j)
    have h₂ := goodPool_budget G R P t (fun a b e => hmiss _ _ e) j
    simp only [card_site] at h₂
    omega
  let a : Site := .inl (.inl (.center (.inl .p1)))
  obtain ⟨x,_⟩ := card_pos.mp (Nat.zero_lt_of_lt (cap a))
  let : Nonempty V := ⟨x⟩
  obtain ⟨p⟩ := pack G R P n t cap (by
    intro a b z ha hb
    by_contra ne
    exact Finset.disjoint_left.mp (hd _ _ (L.slot.injective.ne ne)) ha hb) (by
    rintro (m|m)
    · exact L.spine m
    · exact (L.spine m).symm) L.pool
  exact contained_of_packed L k p

/-- A directly usable all-natural sufficient condition. The class sizes need
only a *lower* bound when the block budget is absolute (scaled by `s²`). -/
theorem quotient_lift_counts [Fintype C] (G : SimpleGraph V) (Q : SimpleGraph C) (part : C → Finset V)
    {s : ℕ} (hs : 2000 ≤ s) (hd : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hsize : ∀ i, 99*s ≤ 100*(part i).card)
    (hmiss : ∀ i j, Q.Adj i j → 10^8*missingFlags G (part i) (part j) ≤ s*s)
    (hdegree : ∀ i, 0 < Q.degree i → 413 ≤ Q.degree i) : NonFano.B ⊑ Q → H s ⊑ G :=
  quotient_lift_nat G Q part (k := Pages s) (t := s/10000) hd (fun i => counts_room hs (hsize i))
    (fun i j e => counts_block (hmiss i j e)) hdegree

/-- Real-density interface: `hmiss` counts ordered missing flags. The degree
cutoff 413 can, in particular, be supplied by a minimum nonisolated degree
of 501 or 2000. No finite-type assumption on the physical host is needed. -/
theorem quotient_lift [Fintype C] (G : SimpleGraph V) (Q : SimpleGraph C) (part : C → Finset V)
    {s : ℕ} {δ : ℝ} (hs : 10^10 ≤ s) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 10^16)
    (hd : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hsize : ∀ i, (1-δ)*(s:ℝ) ≤ (part i).card ∧ ((part i).card:ℝ) ≤ (1+δ)*s)
    (hmiss : ∀ i j, Q.Adj i j → (missingFlags G (part i) (part j):ℝ) ≤ δ*(part i).card*(part j).card)
    (hdegree : ∀ i, 0 < Q.degree i → 413 ≤ Q.degree i) : NonFano.B ⊑ Q → H s ⊑ G :=
  quotient_lift_nat G Q part (k := Pages s) (t := s/10000) hd
    (fun i => halfBook_room hs hδ (hsize i).1)
    (fun i j e => relative_block_bound hδ₀ hδ (hsize i).2 (hsize j).2 (hmiss i j e)) hdegree

/-- Freeness transfers in the direction needed by the unit-shadow theorem. -/
theorem quotient_free [Fintype C] (G : SimpleGraph V) (Q : SimpleGraph C) (part : C → Finset V)
    {s : ℕ} {δ : ℝ} (hs : 10^10 ≤ s) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 10^16)
    (hd : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hsize : ∀ i, (1-δ)*(s:ℝ) ≤ (part i).card ∧ ((part i).card:ℝ) ≤ (1+δ)*s)
    (hmiss : ∀ i j, Q.Adj i j → (missingFlags G (part i) (part j):ℝ) ≤ δ*(part i).card*(part j).card)
    (hdegree : ∀ i, 0 < Q.degree i → 413 ≤ Q.degree i) (hf : (H s).Free G) : NonFano.B.Free Q :=
  fun h => hf (quotient_lift G Q part hs hδ₀ hδ hd hsize hmiss hdegree h)

/-- Finite-only class-label interface, without needing a supplied enumeration
or decidable adjacency instance in the statement. -/
theorem quotient_lift_finite [Finite C] (G : SimpleGraph V) (Q : SimpleGraph C) (part : C → Finset V)
    {s : ℕ} {δ : ℝ} (hs : 10^10 ≤ s) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 10^16)
    (hd : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hsize : ∀ i, (1-δ)*(s:ℝ) ≤ (part i).card ∧ ((part i).card:ℝ) ≤ (1+δ)*s)
    (hmiss : ∀ i j, Q.Adj i j → (missingFlags G (part i) (part j):ℝ) ≤ δ*(part i).card*(part j).card)
    (hdegree : ∀ i, 0 < Nat.card (Q.neighborSet i) → 413 ≤ Nat.card (Q.neighborSet i)) :
    NonFano.B ⊑ Q → H s ⊑ G := by
  classical
  let : Fintype C := Fintype.ofFinite C
  apply quotient_lift G Q part hs hδ₀ hδ hd hsize hmiss
  simpa only [Nat.card_eq_fintype_card,Q.card_neighborSet_eq_degree] using hdegree

/-- Extraction-to-freeness interface. Start with *no* minimum-degree
hypothesis on `Q`. The same vertex type survives; the edge loss, lower
degree on the surviving nonisolates and ordinary B-freeness hold together. -/
theorem exists_pruned_free_quotient [Fintype C] (G : SimpleGraph V) (Q : SimpleGraph C)
    (part : C → Finset V) {s D : ℕ} {δ : ℝ} (hs : 10^10 ≤ s) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 10^16)
    (hd : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hsize : ∀ i, (1-δ)*(s:ℝ) ≤ (part i).card ∧ ((part i).card:ℝ) ≤ (1+δ)*s)
    (hmiss : ∀ i j, Q.Adj i j → (missingFlags G (part i) (part j):ℝ) ≤ δ*(part i).card*(part j).card)
    (hD : 413 ≤ D) (hf : (H s).Free G) :
    ∃ R : SimpleGraph C, LowPruning D Q R ∧ R ≤ Q ∧ (∀ i, 0 < R.degree i → D ≤ R.degree i) ∧
      Q.edgeFinset.card ≤ R.edgeFinset.card+(D-1)*Fintype.card C ∧ NonFano.B.Free R := by
  obtain ⟨R,h,hdg,loss⟩ := exists_isolation_pruning Q D
  have hg (i : C) (hi : 0 < R.degree i) : D ≤ R.degree i := (hdg i).resolve_left hi.ne'
  refine ⟨R,h,h.le,hg,loss.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) _),?_⟩
  exact quotient_free G R part hs hδ₀ hδ hd hsize (fun i j hij => hmiss i j (h.le hij))
    (fun i hi => hD.trans (hg i hi)) hf

end HeavyTag713
