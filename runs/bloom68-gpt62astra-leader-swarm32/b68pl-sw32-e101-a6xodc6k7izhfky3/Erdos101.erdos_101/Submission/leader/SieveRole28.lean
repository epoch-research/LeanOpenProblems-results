import Mathlib

/-! Affine rank-three specialization of the true-plane curve sweep over a
real-embeddable function field. Only the linear-dependence diagram needs to agree;
no coordinate bounds are required on the chosen realization. -/
namespace Erdos101.SieveRole28
noncomputable section
open Finset MvPolynomial Matrix Submodule
open scoped Classical
variable {F E A W : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Affine plane points, in the last-coordinate convention used in the sieve. -/
def hom (x y : F) : Fin 3→F := ![x,y,1]

private lemma triple {T : Type*} (f : A→T) (u v w : A) : f ∘ ![w,u,v] = ![f w, f u, f v] := by
  funext i; fin_cases i <;> rfl

lemma dependent_iff {x y z : E} (pair : LinearIndependent F ![x,y]) :
    ¬ LinearIndependent F ![z,x,y] ↔ z ∈ span F {x,y} := by
  have h : LinearIndependent F ![z,x,y] ↔ z ∉ span F {x,y} := by
    simpa [pair,Set.pair_comm x y] using (linearIndependent_finCons (K:=F) (x:=z) (v:=![x,y]))
  exact by simpa only [Classical.not_not] using not_congr h

def side (p q r : ℝ × ℝ) : ℝ := (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)

lemma side_iff (ψ : F→+*ℝ) (x y : A→F) (a b c : A) :
    side (ψ (x a),ψ (y a)) (ψ (x b),ψ (y b)) (ψ (x c),ψ (y c)) = 0 ↔
      ¬ LinearIndependent F ![hom (x c) (y c),hom (x a) (y a),hom (x b) (y b)] := by
  let X := Matrix.of ![hom (x c) (y c),hom (x a) (y a),hom (x b) (y b)]
  have hdet : side (ψ (x a),ψ (y a)) (ψ (x b),ψ (y b)) (ψ (x c),ψ (y c)) = ψ X.det := by
    simp [X,hom,side,Matrix.det_fin_three]; ring
  have hr : X.det ≠ 0 ↔ LinearIndependent F ![hom (x c) (y c),hom (x a) (y a),hom (x b) (y b)] :=
    (Matrix.linearIndependent_rows_iff_isUnit (A:=X) |>.trans ((Matrix.isUnit_iff_isUnit_det X).trans isUnit_iff_ne_zero)).symm
  rw [hdet]; simp only [map_eq_zero,←hr,not_not]

/-- One already ordered finite row system has the real sweep bound. Stocked by
FinitePictures25.Sparse.curve_sparse (uniform N) after the degree/cap data. -/
def RealTest [Fintype A] (s D : ℕ) (row : W→Fin 4→A) : Prop :=
  ∀ z : A → ℝ×ℝ, Function.Injective z →
    (∀ w i j l, side (z (row w i)) (z (row w j)) (z (row w l)) = 0) →
    (∀ a b : A, a≠b → (univ.filter fun c => side (z a) (z b) (z c)=0).card ≤ 4) →
    ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 → p.totalDegree ≤ D →
      s * (univ.filter fun i => eval ![(z i).1,(z i).2] p = 0).card < Fintype.card A

/-- Transfer a fixed finite real sweep profile to every affine chart preserving the
triples of the chosen projective lift; curve coefficients range over `F`, not ℝ. -/
theorem rank_test [Fintype A] (ψ : F →+* ℝ) (s D : ℕ) (row : W → Fin 4 → A) (p : A→E)
    (law : RealTest s D row)
    (line : ∀ w i j l, ¬ LinearIndependent F ![p (row w l),p (row w i),p (row w j)])
    (cap : ∀ a b : A, a≠b → (univ.filter fun c => ¬ LinearIndependent F ![p c,p a,p b]).card ≤ 4)
    (x y : A→F) (hi : Function.Injective (fun a => (x a,y a)))
    (h3 : ∀ v : Fin 3→A, LinearIndependent F (fun i => hom (x (v i)) (y (v i))) ↔ LinearIndependent F (p ∘ v)) :
    ∀ g : MvPolynomial (Fin 2) F, g≠0 → g.totalDegree ≤ D →
      s * (univ.filter fun a => eval ![x a,y a] g=0).card < Fintype.card A := by
  let z (a : A) := (ψ (x a),ψ (y a))
  have z₁ : Function.Injective z := by
    intro a b eq; apply hi; exact Prod.ext (ψ.injective (congrArg Prod.fst eq)) (ψ.injective (congrArg Prod.snd eq))
  have area (a b c : A) : side (z a) (z b) (z c)=0 ↔ ¬LinearIndependent F ![p c,p a,p b] := by
    refine (side_iff ψ x y a b c).trans (not_congr ?_)
    have T := h3 ![c,a,b]
    have hl : (fun i => hom (x (![c,a,b] i)) (y (![c,a,b] i))) = ![hom (x c) (y c),hom (x a) (y a),hom (x b) (y b)] := by
      ext i; fin_cases i <;> rfl
    simpa only [hl,triple] using T
  have hL (w : W) (i j l : Fin 4) := (area _ _ _).mpr (line w i j l)
  have hC (a b:A) (ne:a≠b) : (univ.filter fun c => side (z a) (z b) (z c)=0).card ≤ 4 := by
    refine (card_le_card ?_).trans (cap a b ne); intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(area a b v).mp (mem_filter.mp hv).2⟩
  intro g gn gd
  have hdeg : (map ψ g).totalDegree ≤ D := (Finset.sup_mono (support_map_subset ψ g)).trans gd
  have nz : map ψ g ≠ 0 := fun he => gn (map_injective ψ ψ.injective (he.trans (map_zero _).symm))
  refine (Nat.mul_le_mul_left s (card_le_card ?_)).trans_lt (law z z₁ hL hC (map ψ g) nz hdeg)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hv : ![(z i).1,(z i).2] = ψ ∘ ![x i,y i] := by funext j; fin_cases j <;> rfl
  rw [hv,←map_eval,(mem_filter.mp hi).2,map_zero]

/-- A linear image of the free lift in the original true catalog rules out
large pair-spans even on an *unmarked* secant of the free lift. -/
lemma cap_lift {κ M : Type*} [Fintype κ] [AddCommGroup M] [Module F M] (S : Finset κ)
    (p : κ → M) (q : S→E) (L : E →ₗ[F] M) (hL : ∀ i:S,L (q i) = p i)
    (pair : ∀ a b : κ, a ≠ b → LinearIndependent F ![p a,p b])
    (cap : ∀ a b : κ, a≠b → (univ.filter fun c => p c ∈ span F {p a,p b}).card ≤ 4) :
    ∀ a b : S, a≠b → (univ.filter fun c => ¬ LinearIndependent F ![q c,q a,q b]).card ≤ 4 := by
  intro a b ne
  have ne' : a.val ≠ b.val := fun eq => ne (Subtype.ext eq)
  refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans (cap _ _ ne')
  intro c hc
  refine mem_filter.mpr ⟨mem_univ _, (dependent_iff (pair _ _ ne')).mp ?_⟩
  intro hi
  apply (mem_filter.mp hc).2
  apply LinearIndependent.of_comp L
  have eq : L ∘ ![q c,q a,q b] = ![p c,p a,p b] := by ext i; fin_cases i <;> simp [hL]
  rwa [eq]


/-- The count of actual hosts having this label in one specified role. -/
def hits [Fintype W] (row : W → Fin 4→A) (j : Fin 4) (v : A) : Finset W := by
  classical exact univ.filter fun w=>row w j=v

@[simp] lemma mem_hits [Fintype W] {row : W→Fin 4→A} {j : Fin 4} {v : A} {w : W} :
    w∈hits row j v ↔ row w j=v := by classical simp [hits]

universe u v

/-- Uniform finite real-plane curve bound, reordered so the fixed hypergraph data
are independent of the affine realization. This is the real sweep obstruction. -/
def Uniform (s t D N : ℕ) : Prop :=
  ∀ {A : Type u} {W : Type v} [Fintype A] [Fintype W] (row : W→Fin 4→A),
    N ≤ Fintype.card A → (∀ w,Function.Injective (row w)) →
    (∀ i j : Fin 4, i≠j → Function.Injective (fun w => (row w i,row w j))) →
    (∀ a, Fintype.card A ≤ t * ∑ j, (hits row j a).card) → RealTest s D row

/-- Bringing an ordered row catalog down to a genuine subcore preserves a single
occurrence in each pair of positions, and preserves the host degree in the sum of roles. -/
lemma core_counts {κ ρ : Type*} [Fintype κ] [DecidableEq κ]
    (points : Finset κ) (edges : Finset ρ) (k t : ℕ) (hn : Fintype.card κ ≤ t*k)
    (raw : ρ→Fin 4→κ) (row : edges→Fin 4→points) (hr : ∀ w j,(row w j).1 = raw w j)
    (dist : ∀ w, Function.Injective (raw w))
    (lin : ∀ {e f : ρ} {a b : κ}, a≠b → a∈Set.range (raw e) → b∈Set.range (raw e) →
      a∈Set.range (raw f) → b∈Set.range (raw f) → e=f)
    (deg : ∀ a∈points,k ≤ (edges.filter fun e => a ∈ univ.image (raw e)).card) :
    (∀ w, Function.Injective (row w)) ∧
    (∀ i j : Fin 4, i≠j → Function.Injective (fun w => (row w i,row w j))) ∧
    ∀ a : points, Fintype.card points ≤ t * ∑ j, (hits row j a).card := by
  classical
  have inj (w:edges) : Function.Injective (row w) := by
    intro i j eq; apply dist (w:ρ); rw [←hr,←hr,eq]
  refine ⟨inj,?_,?_⟩
  · intro i j ne a b he
    have he1 : raw a i = raw b i := (hr a i).symm.trans <| (congrArg Subtype.val (congrArg Prod.fst he)).trans (hr b i)
    have he2 : raw a j = raw b j := (hr a j).symm.trans <| (congrArg Subtype.val (congrArg Prod.snd he)).trans (hr b j)
    exact Subtype.ext <| lin ((dist (a:ρ)).ne ne) (Set.mem_range_self i) (Set.mem_range_self j) ⟨i,he1.symm⟩ ⟨j,he2.symm⟩
  · intro a
    have inc : (edges.filter fun e => (a:κ)∈univ.image (raw e)) ⊆ univ.biUnion fun j:Fin 4=> (hits row j a).image Subtype.val := by
      intro e he
      obtain ⟨he',hm⟩ := mem_filter.mp he
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      let e' : edges := ⟨e,he'⟩
      have ee : row e' i = a := Subtype.ext <| (hr e' i).trans hi
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨e',mem_hits.mpr ee,rfl⟩⟩
    have hi : k ≤ ∑ j, (hits row j a).card := by
      simpa only [card_image_of_injective _ Subtype.val_injective] using
        ((deg a a.2).trans (card_le_card inc)).trans card_biUnion_le
    exact (by simpa using Finset.card_le_univ points : Fintype.card points ≤ Fintype.card κ).trans <| hn.trans (Nat.mul_le_mul_left t hi)

lemma notLI_of_onrows (p : A → E) (row : W → Fin 4 → A)
    (line : ∀ w i j, i≠j → ∀ l, p (row w l) ∈ span F {p (row w i),p (row w j)}) :
    ∀ w i j l, ¬LinearIndependent F ![p (row w l),p (row w i),p (row w j)] := by
  intro w i j l h
  by_cases ne : i=j
  · subst j; exact (by decide : (1:Fin 3)≠2) (h.injective (a₁:=1) (a₂:=2) rfl)
  · have hh := (linearIndependent_finCons (K:=F)).mp h
    exact hh.2 (by simpa [Set.pair_comm (p (row w i)) (p (row w j))] using line w i j ne l)

end
end Erdos101.SieveRole28

#print axioms Erdos101.SieveRole28.rank_test
#print axioms Erdos101.SieveRole28.cap_lift
#print axioms Erdos101.SieveRole28.core_counts
