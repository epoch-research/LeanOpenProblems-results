import Submission.FlowerDimension
import Submission.FlowerInterpolation

namespace Erdos571.Flower
open Set Function

/-- Number of petals tested jointly in the algebraic dependence count. -/
abbrev kBound (r a b : ℕ) := r * b + a + 1
abbrev eBound (r a b : ℕ) := kBound r a b * b
abbrev SepIdx (r a b : ℕ) := Fin (eBound r a b * eBound r a b * (b+b) + 1)
abbrev CoeffIdx (r a b : ℕ) := SepIdx r a b ⊕ Fin a × SepIdx r a b × Fin (eBound r a b)

def indexedColor {K : Type} [CommSemiring K] {r a b : ℕ}
    (par : CoeffIdx r a b → K) (v : Fin (b+b) → K) :=
  polyColor (par ∘ Sum.inl) (fun w z j ↦ par (.inr ⟨w,z,j⟩)) v

lemma impossible_flower {r a b : ℕ} (hb : 0 < b) {R K : Type} [Field R] [Countable R]
    [Field K] [Algebra R K] {P : Type} [Uncountable P]
    (par : CoeffIdx r a b → K) (hp : AlgebraicIndependent R par)
    (root : Fin r × Fin b → K) (pet : P → Fin a × Fin b → K) (hn : Injective pet)
    (point : P × Fin b → Fin (b+b) → K) (hpt : Injective point)
    (hsupport : ∀ x i, point x i ∈ range root ∪ range (pet x.1))
    (tag : Fin a → K) (ht : ∀ x, indexedColor par (point x) = tag) : False := by
  classical
  let k := kBound r a b
  let m := eBound r a b
  let S := SepIdx r a b
  let s : S → K := par ∘ Sum.inl
  let c : Fin a → S → Fin m → K := fun w z j ↦ par (.inr ⟨w,z,j⟩)
  obtain ⟨p, ix, hpi, h_ind⟩ := exists_independent_choice par hp pet hn k
  let nodes : Fin k × Fin b → Fin (b+b) → K := fun x ↦ point (p x.1,x.2)
  have hN : Injective nodes := fun x y h ↦ by
    obtain ⟨h1,h2⟩ := Prod.mk.inj (hpt h)
    exact Prod.ext (hpi h1) h2
  have hM : Fintype.card (Fin k × Fin b) = m := by simp [k,m,eBound]
  have hC : Fintype.card (Fin k × Fin b) * Fintype.card (Fin k × Fin b) * (b+b) < Fintype.card S := by
    rw [hM]; simp [S,m,SepIdx]
  obtain ⟨z,hz⟩ := exists_separating (by omega : 0 < b+b) s
    (hp.injective.comp Sum.inl_injective) nodes hN hC
  let J := S ⊕ Fin r × Fin b ⊕ Fin k × Fin a × Fin b ⊕ Fin a ⊕ Fin a × {y : S // y ≠ z} × Fin m
  let gen : J → K := Sum.elim s <| Sum.elim root <| Sum.elim (fun x ↦ pet (p x.1) x.2) <|
    Sum.elim tag (fun x ↦ c x.1 x.2.1.1 x.2.2)
  let B := IntermediateField.adjoin R (range gen)
  have hm (j : J) : gen j ∈ B := IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩
  have hnode (e : Fin k × Fin b) (i : Fin (b+b)) : nodes e i ∈ B := by
    change point (p e.1,e.2) i ∈ B
    rcases hsupport (p e.1,e.2) i with ⟨w,h⟩ | ⟨w,h⟩
    · exact h ▸ hm (.inr (.inl w))
    · exact h ▸ hm (.inr (.inr (.inl ⟨e.1,w⟩)))
  have hcoeff : ∀ w i j, c w i j ∈ B :=
    coeff_mem_of_color B hM s c nodes z (fun i ↦ hm (.inl i))
      (fun w i hi j ↦ hm (.inr (.inr (.inr (.inr ⟨w, ⟨i,hi⟩, j⟩))))) hnode hz (fun w e ↦ by
        change indexedColor par (point (p e.1,e.2)) w ∈ B
        rw [ht]; exact hm (.inr (.inr (.inr (.inl w)))))
  have hfinal := independent_le_generators (Sum.elim par fun j ↦ pet (p j) (ix j)) gen h_ind (by
    intro i
    rcases i with (i|⟨w,i,j⟩)|j
    · exact hm (.inl i)
    · exact hcoeff w i j
    · exact hm (.inr (.inr (.inl ⟨j,ix j⟩))))
  have hSZ : Fintype.card {y : S // y ≠ z} = Fintype.card S - 1 :=
    (Fintype.card_subtype_compl (· = z)).trans (by rw [Fintype.card_subtype_eq])
  simp only [CoeffIdx, J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    hSZ] at hfinal
  dsimp [S,SepIdx,k,m,eBound,kBound] at hfinal
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at hfinal
  ring_nf at hfinal
  omega

end Erdos571.Flower
