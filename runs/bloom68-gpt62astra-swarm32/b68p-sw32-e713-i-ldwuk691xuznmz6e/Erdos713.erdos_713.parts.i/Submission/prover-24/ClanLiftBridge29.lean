import Submission.ClanLift29

/-! # Clans-to-pattern interface for arbitrary quotient birelations -/
open SimpleGraph Function Fintype Finset
open scoped Classical symmDiff

namespace Erdos713.ClanLift
section
variable {P L I K A V : Type*}

/-- This is the universal supergraph of the port compiler whose original incidences may be
attached to any slot of the corresponding group. Each undirected edge is listed in one orientation. -/
private def Arc (Inc : P → L → Prop) (δ₀ δ₁ : K → I) (u v : Labels P L I K) : Prop :=
  match u,v with
  | .inr (.inl l), .inl (p,_) => Inc p l
  | .inr (.inr (.inl p)), .inl (q,_) => p = q
  | .inr (.inr (.inr (p,k))), .inl (q,i) => p = q ∧ (i = δ₀ k ∨ i = δ₁ k)
  | _,_ => False

def super (Inc : P → L → Prop) (δ₀ δ₁ : K → I) : SimpleGraph (Labels P L I K) where
  Adj u v := Arc Inc δ₀ δ₁ u v ∨ Arc Inc δ₀ δ₁ v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro (⟨p,i⟩|l|p|⟨p,k⟩) <;> simp [Arc]⟩

/-- Only the constructor of this graph is needed by a compiler-specific decoder. -/
theorem super_anchor (Inc : P → L → Prop) (δ₀ δ₁ : K → I) (p : P) (i : I) :
    (super Inc δ₀ δ₁).Adj (an p) (pt p i) := Or.inl rfl

theorem super_line {Inc : P → L → Prop} (δ₀ δ₁ : K → I) (p : P) (l : L) (h : Inc p l) (i : I) :
    (super Inc δ₀ δ₁).Adj (ln l) (pt p i) := Or.inl h

theorem super_mark₀ (Inc : P → L → Prop) (δ₀ δ₁ : K → I) (p : P) (k : K) :
    (super Inc δ₀ δ₁).Adj (mk p k) (pt p (δ₀ k)) := Or.inl ⟨rfl,Or.inl rfl⟩

theorem super_mark₁ (Inc : P → L → Prop) (δ₀ δ₁ : K → I) (p : P) (k : K) :
    (super Inc δ₀ δ₁).Adj (mk p k) (pt p (δ₁ k)) := Or.inl ⟨rfl,Or.inr rfl⟩

/-- `Inc` can be embedded with distinct labels on each side of the birelation `Q`. No
inequality is required between *opposite* sorts. -/
def Hosted (Inc : P → L → Prop) (Q : A → A → Prop) : Prop :=
  ∃ (g : P ↪ A) (h : L ↪ A), ∀ p l, Inc p l → Q (g p) (h l)

variable [Fintype P] [Fintype L] [Fintype I] [Fintype K] [Fintype V]

/-- A `Hosted` pattern in a cluster quotient lifts to the universal compiler supergraph on the
original host. Each clan is a row-metric ball around (`cen i`) of radius at most `r`; the
quotient representative `rep i` may be its center or any other chosen member. -/
theorem lift_quotient (G : SimpleGraph V) (C : A → Finset V) (cen rep : A → V)
    (Q : A → A → Prop) (Inc : P → L → Prop) (δ₀ δ₁ : K → I)
    (U : ℕ) (r : ℝ)
    (disj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (cOK : ∀ i, cen i ∈ C i) (rOK : ∀ i, rep i ∈ C i)
    (small : ∀ i, #(C i) ≤ U) (large : ∀ i, 4*(Fintype.card I+1) ≤ 3*#(C i))
    (lineCov : ∀ i j, Q i j → generous G (C i) (rep j))
    (degInc : ∀ p, #(univ.filter (Inc p)) ≤ 3)
    (hball : ∀ i, ∀ x ∈ C i,
      (#(G.neighborFinset (cen i) ∆ G.neighborFinset x) : ℝ) ≤ r)
    (budget : ∀ i, (Fintype.card P * U + Fintype.card L + Fintype.card P +
      Fintype.card P * Fintype.card K : ℕ) + 33*r ≤ (G.degree (cen i) : ℝ))
    (hR : Hosted Inc Q) : (super Inc δ₀ δ₁).IsContained G := by
  obtain ⟨ip,il,hR⟩ := hR
  have unique {i j : A} {x : V} (hi : x ∈ C i) (hj : x ∈ C j) : i = j :=
    by_contra fun hn => Finset.disjoint_left.mp (disj i j hn) hi hj
  let rep' : A ↪ V := ⟨rep,fun i j hh => unique (rOK i) (hh.symm ▸ rOK j)⟩
  let hrep := il.trans rep'
  let N := G.neighborFinset
  have hxy (i : A) (x : V) (hx : x ∈ C i) : (#(N (cen i) \ N x) : ℝ) ≤ r ∧
      (#(N x \ N (cen i)) : ℝ) ≤ r := by
    have h1 := hball i x hx
    rw [_root_.symmDiff_def] at h1
    constructor <;> refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h1
    · exact subset_union_left
    · exact subset_union_right
  have hdiam (i : A) {x y : V} (hx : x ∈ C i) (hy : y ∈ C i) :
      #(N x \ N y) ≤ ⌊2*r⌋₊ := by
    apply Nat.le_floor
    have hS : N x \ N y ⊆ (N x \ N (cen i)) ∪ (N (cen i) \ N y) := by
      intro v hv
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
      by_cases h : v ∈ N (cen i)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,h₂⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h₁,h⟩)
    have h₁ : (#(N x \ N y) : ℝ) ≤ #(N x \ N (cen i)) + #(N (cen i) \ N y) :=
      by exact_mod_cast (card_le_card hS).trans (card_union_le ..)
    linarith [(hxy i x hx).2,(hxy i y hy).1]
  have hbud (i : A) (x : V) (hx : x ∈ C i) : Fintype.card P*U + Fintype.card L +
      Fintype.card P + Fintype.card P*Fintype.card K + 16*⌊2*r⌋₊ ≤ G.degree x := by
    have h1 := hxy i x hx
    have hr : 0 ≤ r := le_trans (Nat.cast_nonneg _) h1.1
    have h2 : #(N (cen i)) ≤ #(N (cen i) \ N x) + #(N x) := card_le_card_sdiff_add_card
    dsimp only [N] at h2; simp only [card_neighborFinset_eq_degree] at h2
    have h3 : (G.degree (cen i) : ℝ) ≤ #(N (cen i) \ N x)+(G.degree x : ℝ) := by exact_mod_cast h2
    have h4 := budget i
    push_cast at h4
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*r by positivity)]
  have hrare (i : A) : #((C i) ∩ univ.image hrep) ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    obtain ⟨hw,hw'⟩ := mem_inter.mp hw
    obtain ⟨l,_,rfl⟩ := mem_image.mp hv'
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw'
    have h₁ : i = il l := unique hv (rOK _)
    have h₂ : i = il k := unique hw (rOK _)
    rw [il.injective (h₁.symm.trans h₂)]
  obtain ⟨f,_,ha,hl,hm⟩ := lift G (fun p => C (ip p)) hrep (fun p => univ.filter (Inc p)) δ₀ δ₁
    ⌊2*r⌋₊ U (fun p => ⟨_,cOK _⟩) (fun p q h => disj _ _ (ip.injective.ne h))
    (fun _ => small _) (fun _ => large _) (fun _ => hrare _)
    (fun p l hl => lineCov _ _ (hR p l (mem_filter.mp hl).2)) degInc (fun _ _ hx _ hy => hdiam _ hx hy)
    (fun p x hx => hbud _ x hx)
  have harc {u v} (h : Arc Inc δ₀ δ₁ u v) : G.Adj (f u) (f v) := by
    rcases u with ⟨p,i⟩|l|p|⟨p,k⟩ <;> rcases v with ⟨q,j⟩|z|q|⟨q,k'⟩ <;> dsimp only [Arc] at h
    · exact hl q l (mem_filter.mpr ⟨mem_univ _,h⟩) j
    · subst q; exact ha p j
    · obtain ⟨rfl,h|h⟩ := h <;> subst j
      · exact (hm p k).1
      · exact (hm p k).2
  exact ⟨⟨⟨f,fun h => h.elim (fun hc => harc hc) (fun hc => (harc hc).symm)⟩, f.injective⟩⟩

end
end Erdos713.ClanLift

#print axioms Erdos713.ClanLift.lift_quotient
