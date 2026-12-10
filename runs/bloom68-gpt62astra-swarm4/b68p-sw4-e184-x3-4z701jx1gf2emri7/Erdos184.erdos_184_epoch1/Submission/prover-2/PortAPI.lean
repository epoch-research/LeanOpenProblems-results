import Submission.Blueprint

/-! Interfaces for the three combinatorial operations used in sparse external-link compression. -/
namespace E184

def WingPass : Prop := ∀ (V c l d : Nodes) (E : Edges) (τ L : ℕ), IsGraph V E →
    l ⊆ c → c ⊆ V → d ⊆ V → Disjoint c d → E = cut E l d → 1 ≤ L →
    (∀ z ∈ l, (nbrs V E z).card ≤ τ) →
    ∃ odd ⊆ E, (∀ z ∈ d, (nbrs l odd z).card ≤ 1) ∧
      Nonempty (Blueprint (E \ odd) (fun j => j.dom = c ∧ j.allow = c)
        (8*(τ+c.card+1) + 2*(E.card/L)) E.card τ (3*L) L)

def PairPass : Prop := ∀ (V c c' l l' : Nodes) (E : Edges) (τ L : ℕ), IsGraph V E →
    l ⊆ c → l' ⊆ c' → c ⊆ V → c' ⊆ V → Disjoint c c' → E = cut E l l' → 1 ≤ L →
    (∀ z ∈ l ∪ l', (nbrs V E z).card ≤ τ) →
      Nonempty (Blueprint E (fun j => (j.dom = c ∨ j.dom = c') ∧ j.allow = j.dom)
        (8*(τ+1) + 2*(E.card/L)) E.card τ (4*L) (2*L))

/-- Replace each light core fiber (core minus retained set T) by one fresh virtual port.
No active edge connects light to light, and every D-vertex has at most one edge to each fiber. -/
def LiftPass : Prop := ∀ (v T : Nodes) (cs : List Nodes) (E : Edges) (τ : ℕ),
    let S := carriers cs
    let D := (v \ S) ∪ T
    IsGraph v E → cs.Pairwise Disjoint → (∀ c ∈ cs, c ⊆ v ∧ c.Nonempty) → T ⊆ S →
    cut E (S \ T) (S \ T) = ∅ →
    (∀ c ∈ cs, ∀ y ∈ D, (nbrs (c \ T) E y).card ≤ 1) →
    (∀ x ∈ S \ T, (nbrs v E x).card ≤ τ) →
    ∃ w f, IsGraph w f ∧ w.card ≤ D.card + cs.length ∧ f.card ≤ E.card ∧
      ∀ p, HasParts f p → Nonempty (Blueprint E (PlainHoles cs) p
        (2*(E \ cut E D D).card) τ (T.card+3) cs.length)

/-- Robust unrestricted-in-core short paths. Parameters deliberately leave margins
 for integer division when inserting the ranked-neighborhood certificates. -/
def PlainRouter : Prop := ∀ (v c : Nodes) (bank : Edges) (q : ℕ),
  let N := v.card
  IsGraph v bank → c ⊆ v → 2 ≤ c.card → Expand c bank (N/q) →
  1000 ≤ q → q^100 ≤ N → Routes c bank c (N/q^3) (q^3)

end E184
