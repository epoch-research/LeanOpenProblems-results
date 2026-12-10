import Submission.DenseSampling104
import Submission.RankRectangle104
import Submission.PacketGerm104
import Submission.PacketTensor104

/-!
# Independent generic packets on an arbitrary dense marked bipartite graph

Choose a density-preserving ultrafilter on the *actual marks* maximizing its row
vanishing ideal. Noetherianity captures this ideal by one positive-density event.
Any relation with coefficients from the column dictionary that is independent in
the row polynomial algebra would, by the finite-rank marked rectangle lemma,
pin a nonzero column coefficient vector on a further positive-density event. This
strictly enlarges the row ideal, which contradicts maximality.
-/

namespace Erdos104.PacketSelection
open Filter Set MvPolynomial PacketGerm DenseSampling
open scoped Classical

noncomputable section

private abbrev RankBound (d k : ℕ) := k * ((2*k)*(4*k)^(d+1))

variable {I α β C : Type*} [Field C]

/-- On a positive-density set one can freeze all column coefficients by choosing
ONE actual column, while preserving both the equation and its nonzero coefficient. -/
theorem pin_column {d : ℕ} (A : Finset α) (B : Finset β) (S : Finset (α × β))
    (u : α → Fin d → C) (v : β → Fin d → C) (j : Fin d) (N k : ℕ)
    (hN : 0 < N) (hAB : A.card*B.card ≤ N) (hS : S ⊆ A ×ˢ B)
    (hden : N ≤ k * S.card) (hrel : ∀ p ∈ S, ∑ t, u p.1 t * v p.2 t = 0)
    (hnz : ∀ p ∈ S, v p.2 j ≠ 0) :
    ∃ (b : β) (S' : Finset (α × β)), S' ⊆ S ∧ v b j ≠ 0 ∧
      N ≤ RankBound d k * S'.card ∧ ∀ p ∈ S', ∑ t, u p.1 t * v b t = 0 := by
  let L (b : β) : (Fin d → C) →ₗ[C] C := ∑ t, v b t • LinearMap.proj t
  have H (a : α) (b : β) : u a ∈ (L b).ker ↔ ∑ t, u a t * v b t = 0 := by
    simp [L, LinearMap.mem_ker, LinearMap.sum_apply, mul_comm]
  have hk : 0 < k := Nat.pos_of_mul_pos_right (hN.trans_le hden)
  obtain ⟨A',_,B',_,hr,_,_,hD⟩ := RankRectangle.exists_marked_rectangle A B u
    (fun b => (L b).ker) S k hk hS (fun p hp => (H ..).mpr (hrel _ hp)) (hAB.trans hden)
  let S' := S ∩ (A' ×ˢ B')
  have hb : N ≤ RankBound d k * S'.card := by
    calc N ≤ k * (A ×ˢ B).card := hden.trans (Nat.mul_le_mul_left k (Finset.card_le_card hS))
         _ ≤ k * (((2*k)*(4*k)^(d+1))*S'.card) := by
           rw [Finset.card_product]; apply Nat.mul_le_mul_left
           simpa [S'] using hD
         _ = _ := by rw [← mul_assoc]
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hN.trans_le hb))
  exact ⟨p.2,S',Finset.inter_subset_left,hnz p (Finset.mem_inter.mp hp).1,hb,fun e he =>
    (H ..).mp (hr _ (Finset.mem_product.mp (Finset.mem_inter.mp he).2).1 _
      (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).2)⟩

private lemma mem_fiber {I M : Type*} {w : I → Finset M} {s : Set (I × M)} {i : I} {m : M} :
    m ∈ fiber w s i ↔ m ∈ w i ∧ (i,m) ∈ s := Finset.mem_filter

private lemma fiber_subset {I M : Type*} (w : I → Finset M) (s : Set (I × M)) (i : I) :
    fiber w s i ⊆ w i := Finset.filter_subset ..

abbrev Joint (I α β : Type*) := I × (α × β)
variable {ι : Type*} {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset (α × β)}

/-- Admissible ultrafilters. -/
abbrev Samples (U : Ultrafilter I) (N : I → ℕ) (w : I → Finset (α × β)) (hN : ∀ᶠ i in U, 0 < N i) :=
  {V : Ultrafilter (Joint I α β) // ↑V ≤ coDense U N w hN}

variable {hN : ∀ᶠ i in U, 0 < N i} (x : I → α → ι → C) (T : Samples U N w hN)

abbrev row (j : Joint I α β) := x j.1 j.2.1
abbrev col {κ} (y : I → β → κ → C) (j : Joint I α β) := y j.1 j.2.2

abbrev rows : ι → K T.val C := fun t => ((fun j : Joint I α β => row x j t) : K T.val C)
abbrev cols {κ} (y : I → β → κ → C) : κ → K T.val C := fun t => ((fun j : Joint I α β => col y j t) : K T.val C)

abbrev sampleAlg := pullAlgebra (C := C) Prod.fst (tendsto_fst T.property)

local instance : Algebra (K U C) (K T.val C) := sampleAlg (C := C) T

def rowIdeal : Ideal (MvPolynomial ι (K U C)) := RingHom.ker (aeval (rows x T))

abbrev test (x : I → α → ι → C) (p : MvPolynomial ι (K U C)) (j : Joint I α β) : C :=
  eval (row x j) (polyRep p j.1)

theorem mem_rowIdeal_iff (p : MvPolynomial ι (K U C)) : p ∈ rowIdeal x T ↔
    ∀ᶠ j : Joint I α β in T.val, test x p j = 0 :=
  aeval_eq_zero_iff Prod.fst (tendsto_fst T.property) p (row x)

theorem ideal_anchor [Finite ι] :
    ∃ s ∈ T.val, ∀ T' : Samples U N w hN, s ∈ T'.val → rowIdeal x T ≤ rowIdeal x T' := by
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian (rowIdeal x T)
  let s : Set (Joint I α β) := {j | ∀ p ∈ S, test x p j = 0}
  refine ⟨s,(Finset.eventually_all S).mpr (fun p hp => (mem_rowIdeal_iff x T p).mp ?_),?_⟩
  · rw [← hS]; exact Ideal.subset_span hp
  · intro T' hs
    rw [← hS,Ideal.span_le]; intro p hp
    apply (mem_rowIdeal_iff x T' p).mpr
    exact mem_of_superset hs (fun j hj => hj p hp)


/-- Finite bilinear forms can be evaluated before taking the germ. -/
private theorem germ_dot {J : Type*} (l : Filter J) {d : ℕ} (f g : J → Fin d → C) :
    ∑ t, ((fun j => f j t) : l.Germ C) * ((fun j => g j t) : l.Germ C) =
      ((fun j => ∑ t, f j t * g j t) : l.Germ C) := by
  let co := Germ.coeRingHom (R := C) l
  change ∑ t, co (fun j => f j t) * co (fun j => g j t) = co _
  simp_rw [← map_mul, ← map_sum]
  apply congrArg co
  ext; simp

/-- The selected row algebra admits no new polynomial relation after adding arbitrary
scalars from the column dictionary, even columns that were not in a specified finite tuple. -/
def RowGeneric : Prop :=
  ∀ (d : ℕ) (u : Fin d → MvPolynomial ι (K U C)) (v : I → β → Fin d → C),
    LinearIndependent (K U C) (fun i => aeval (rows x T) (u i)) →
    (∀ᶠ j : Joint I α β in T.val, ∑ t, test x (u t) j * v j.1 j.2.2 t = 0) →
    ∀ t, ∀ᶠ j : Joint I α β in T.val, v j.1 j.2.2 t = 0

/-- Maximality of the row vanishing ideal implies genericity relative to all columns. -/
theorem rowGeneric_of_maximal [Finite ι] (A : I → Finset α) (B : I → Finset β)
    (hAB : ∀ᶠ i in U, (A i).card*(B i).card ≤ N i)
    (hw : ∀ᶠ i in U, w i ⊆ A i ×ˢ B i)
    (hmax : ∀ T' : Samples U N w hN, ¬ rowIdeal x T < rowIdeal x T') : RowGeneric x T := by
  intro d u v hind hrel t₀
  by_contra hnot
  have hnz := Ultrafilter.eventually_not.mpr hnot
  obtain ⟨anc,hanc,hsub⟩ := ideal_anchor x T
  let S : Set (Joint I α β) := {j | j ∈ anc ∧ (∑ t, test x (u t) j * v j.1 j.2.2 t = 0) ∧ v j.1 j.2.2 t₀ ≠ 0}
  have hS : S ∈ T.val := by
    filter_upwards [hanc, hrel, hnz] with j ha hb hc using ⟨ha,hb,hc⟩
  obtain ⟨k, hk⟩ := dense_of_mem T.property hS
  let a (i : I) (p : α) (t : Fin d) := eval (x i p) (polyRep (u t) i)
  have hpin : ∀ᶠ i in U, ∃ (c : Fin d → C) (R : Finset (α × β)), R ⊆ fiber w S i ∧
      c t₀ ≠ 0 ∧ N i ≤ RankBound d k * R.card ∧ ∀ e ∈ R, ∑ t, a i e.1 t * c t = 0 := by
    filter_upwards [hk, hw, hAB, hN] with i hki hwi hABi hNi
    obtain ⟨b,R,hR,h₀,hcount,hform⟩ := pin_column (A i) (B i) (fiber w S i) (a i) (v i) t₀
      (N i) k hNi hABi ((fiber_subset ..).trans hwi) hki
      (fun p hp => ((mem_fiber.mp hp).2 : (i,p) ∈ S).2.1)
      (fun p hp => ((mem_fiber.mp hp).2 : (i,p) ∈ S).2.2)
    exact ⟨v i b,R,hR,h₀,hcount,hform⟩
  obtain ⟨c,hc⟩ := hpin.choice
  obtain ⟨R,hR⟩ := hc.choice
  let S' : Set (Joint I α β) := {j | j ∈ anc ∧ ∑ t, a j.1 j.2.1 t * c j.1 t = 0}
  have hdense : Dense U N w S' := by
    refine ⟨RankBound d k,?_⟩
    filter_upwards [hR] with i hi
    apply hi.2.2.1.trans <| Nat.mul_le_mul_left _ <| Finset.card_le_card ?_
    intro e he
    obtain ⟨hew, heS⟩ := mem_fiber.mp (hi.1 he)
    exact mem_fiber.mpr ⟨hew,(heS : (i,e) ∈ S).1,hi.2.2.2 e he⟩
  obtain ⟨V',hV',hmem⟩ := exists_ultra hN hdense
  let T' : Samples U N w hN := ⟨V',hV'⟩
  have hle : rowIdeal x T ≤ rowIdeal x T' := hsub T' <| mem_of_superset hmem (fun j hj => hj.1)
  let coeffs (t : Fin d) : K U C := ((fun i => c i t) : K U C)
  have hcoeff : coeffs t₀ ≠ 0 := fun hz => (Ultrafilter.eventually_not.mp (hR.mono (fun i hi => hi.2.1))) (Germ.coe_eq.mp hz)
  let p := ∑ t, MvPolynomial.C (coeffs t) * u t
  let := sampleAlg (C := C) T'
  have hp : p ∈ rowIdeal x T' := by
    change aeval (rows x T') p = 0
    simp only [p,map_sum,map_mul,aeval_C,coeffs]
    calc _ = ∑ t, ((fun j : Joint I α β => c j.1 t) : K V' C) *
         ((fun j : Joint I α β => a j.1 j.2.1 t) : K V' C) := by
           apply Finset.sum_congr rfl; intro t _
           rw [aeval_polyRep Prod.fst (tendsto_fst T'.property) (u t) (row x)]; rfl
         _ = _ := by rw [germ_dot]; exact Germ.coe_eq.mpr (mem_of_superset hmem
              (fun j hj => by
                change (∑ t, c j.1 t * a j.1 j.2.1 t) = 0
                simpa only [mul_comm] using (hj : j ∈ S').2))
  have hpT : p ∈ rowIdeal x T := by
    by_contra hn; exact hmax T' (lt_of_le_not_ge hle fun hge => hn (hge hp))
  change aeval (rows x T) p = 0 at hpT
  have hzero := (Fintype.linearIndependent_iff.mp hind) coeffs
  apply hcoeff
  apply hzero _ t₀
  simpa [p,Algebra.smul_def] using hpT


/-- Every dense marked graph has a generic actual marked-packet sample. The coordinates
in columns can be chosen *afterward*, even from arbitrarily large dictionaries. -/
theorem exists_rowGeneric [Finite ι] (A : I → Finset α) (B : I → Finset β)
    (hAB : ∀ᶠ i in U, (A i).card*(B i).card ≤ N i) (hw : ∀ᶠ i in U, w i ⊆ A i ×ˢ B i)
    (hden : Dense U N w univ) : ∃ T : Samples U N w hN, RowGeneric x T := by
  obtain ⟨V,hV,_⟩ := exists_ultra hN hden
  let T₀ : Samples U N w hN := ⟨V,hV⟩
  obtain ⟨_,⟨T,rfl⟩,hmax⟩ := wellFounded_gt.has_min (Set.range (rowIdeal x (hN := hN)))
    ⟨rowIdeal x T₀, T₀,rfl⟩
  exact ⟨T,rowGeneric_of_maximal x T A B hAB hw (fun T' => hmax _ ⟨T',rfl⟩)⟩

variable {κ : Type*}

/-- Independent polynomial tests, yielding `PacketTensor.tensorMul_injective` and its
fraction-field instance on the actual compositum. -/
theorem polynomialTests_of_rowGeneric (h : RowGeneric x T) (y : I → β → κ → C) :
    PacketTensor.PolynomialTests (K U C) (rows x T) (cols T y) := by
  intro d hd u v hs
  by_cases hli : LinearIndependent (K U C) (fun t => aeval (rows x T) (u t))
  · right; intro hli'
    let a (j : Joint I α β) (t : Fin d) := test x (u t) j
    let b (i : I) (p : β) (t : Fin d) := eval (y i p) (polyRep (v t) i)
    have ha (t : Fin d) : aeval (rows x T) (u t) = ((fun j => a j t) : K T.val C) :=
      aeval_polyRep Prod.fst (tendsto_fst T.property) (u t) (row x)
    have hb (t : Fin d) : aeval (cols T y) (v t) =
        ((fun j : Joint I α β => b j.1 j.2.2 t) : K T.val C) :=
      aeval_polyRep Prod.fst (tendsto_fst T.property) (v t) (col y)
    simp_rw [ha,hb] at hs
    rw [germ_dot] at hs
    let j₀ : Fin d := ⟨0,hd⟩
    exact hli'.ne_zero j₀ <| (hb j₀).trans <| Germ.coe_eq.mpr (h d u b hli (Germ.coe_eq.mp hs) j₀)
  · exact .inl hli

/-- On this sample all original marks survive, and any two chosen finite-coordinate
fields of rows and columns are linearly disjoint over the coefficient ultrapower. -/
theorem generic_product [Finite ι] (A : I → Finset α) (B : I → Finset β)
    (hAB : ∀ᶠ i in U, (A i).card*(B i).card ≤ N i) (hw : ∀ᶠ i in U, w i ⊆ A i ×ˢ B i)
    (hden : Dense U N w univ) (y : I → β → κ → C) :
    ∃ T : Samples U N w hN, (letI := sampleAlg (C := C) T
      PacketTensor.PolynomialTests (K U C) (rows x T) (cols T y)) ∧
      ∀ᶠ j : Joint I α β in T.val, j.2 ∈ w j.1 := by
  obtain ⟨T,hT⟩ := exists_rowGeneric x (hN := hN) A B hAB hw hden
  exact ⟨T,polynomialTests_of_rowGeneric x T hT y,mem_witnesses T.property⟩

end
end Erdos104.PacketSelection
