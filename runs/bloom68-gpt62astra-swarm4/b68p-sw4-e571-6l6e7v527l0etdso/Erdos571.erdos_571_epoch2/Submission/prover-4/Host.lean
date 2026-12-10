import Submission.Incidence
import Submission.Petals
import Submission.Samples

open SimpleGraph MvPolynomial

namespace Erdos571.Lower
noncomputable section

abbrev Coord (A H : Type) := A ⊕ H
abbrev Input (A H : Type) := Coord A H ⊕ H
abbrev Point (A H K : Type) := Bool × (Coord A H → K)

variable {F A H K X S : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype A] [Fintype H] {e : ℕ}

def source (z : Input A H → K) : Point A H K := (false, z ∘ .inl)
def target (c : Coeff F (Input A H) A e → K) (z : Input A H → K) : Point A H K :=
  (true,Sum.elim (output c z) (z ∘ .inr))

def socket (c : Coeff F (Input A H) A e → K) (z : Input A H → K) : Sym2 (Point A H K) :=
  s(source z, target c z)

def host (c : Coeff F (Input A H) A e → K) : SimpleGraph (Point A H K) :=
  fromEdgeSet (Set.range (socket c))

variable (c : Coeff F (Input A H) A e → K)

lemma socket_inj : Function.Injective (socket c) := by
  intro z w h
  rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩|⟨hl,hr⟩
  · funext i; cases i with
    | inl j => exact congrArg (fun p : Point A H K => p.2 j) hl
    | inr j => exact congrArg (fun p : Point A H K => p.2 (.inr j)) hr
  · have he := congrArg Prod.fst hl
    contradiction

open scoped Classical in
lemma card_edges_host [Fintype K] :
    Fintype.card K ^ Fintype.card (Input A H) ≤ (host c).edgeFinset.card := by
  classical
  let g (z : Input A H → K) : (host c).edgeSet := ⟨socket c z,
    (by change (host c).Adj (source z) (target c z)
        rw [host, fromEdgeSet_adj]; exact ⟨⟨z,rfl⟩, by simp [source,target]⟩)⟩
  have hg : Function.Injective g := fun _ _ eq ↦ socket_inj c (congrArg Subtype.val eq)
  rw [edgeFinset_card]
  simpa using Fintype.card_le_of_injective _ hg

lemma host_extremal_le [Fintype K] {J : Type} {D : SimpleGraph J}
    (hf : D.Free (host c)) :
    (Nat.card K)^(Nat.card (Input A H)) ≤ extremalNumber (Nat.card (Point A H K)) D := by
  classical
  simp only [Nat.card_eq_fintype_card]
  exact (card_edges_host c).trans (card_edgeFinset_le_extremalNumber hf)

/-- A relation valid on every bounded realization of a specified number of
distinct edges. The field elements read may be any coordinates of any vertices
in the realization. -/
theorem host_relation [Fintype X] [Fintype S]
    (hF : e * e < Fintype.card F)
    (hd : Fintype.card (X × Coord A H) + 1 < Fintype.card S + Fintype.card A * e) :
    ∃ P : MvPolynomial (S ⊕ Coeff F (Input A H) A e) F, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (c : Coeff F (Input A H) A e → K)
        (v : X ↪ Point A H K) (l r : Fin e → X),
        Function.Injective (fun j ↦ s(l j,r j)) →
        (∀ j, (host c).Adj (v (l j)) (v (r j))) →
        ∀ read : S → (X × Coord A H),
          aeval (Sum.elim (fun i ↦ (v (read i).1).2 (read i).2) c) P = 0 := by
  classical
  obtain ⟨P,hP,h⟩ := incidence_relation (I := Input A H) hF hd
  refine ⟨P,hP,?_⟩
  intro K _ _ c v l r distinct edges read
  have hz (k : Fin e) : ∃ z, socket c z = s(v (l k),v (r k)) :=
    ((fromEdgeSet_adj _).mp (edges k)).1
  choose z hz using hz
  have hz' : Function.Injective z := by
    intro i j hij
    apply distinct
    have hsym : s(v (l i),v (r i)) = s(v (l j),v (r j)) := by rw [← hz, ← hz, hij]
    simpa only [Sym2.eq_iff, v.injective.eq_iff] using hsym
  have hf (k : Fin e) : ∃ u u' : X, v u = source (z k) ∧ v u' = target c (z k) := by
    rcases Sym2.eq_iff.mp (hz k) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨l k,r k,h₁.symm,h₂.symm⟩
    · exact ⟨r k,l k,h₁.symm,h₂.symm⟩
  choose u u' hu hu' using hf
  let g (p : X × Coord A H) := (v p.1).2 p.2
  let src (k : Fin e) : Input A H → X × Coord A H :=
    Sum.elim (fun i ↦ (u k,i)) (fun j ↦ (u' k,.inr j))
  let dst (k : Fin e) (a : A) : X × Coord A H := (u' k,.inl a)
  have hs (k : Fin e) : g ∘ src k = z k := by
    funext i; cases i <;> simp [g,src,hu,hu',source,target]
  apply h K src dst read g c
  · simpa only [hs] using hz'
  · intro k a; simp [hs,g,dst,hu',target]

end
end Erdos571.Lower
