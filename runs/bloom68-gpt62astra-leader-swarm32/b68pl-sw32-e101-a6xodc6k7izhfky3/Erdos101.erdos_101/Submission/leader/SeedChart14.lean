import Submission.PinnedMotion14

/-! Simultaneous polynomial coordinates for copies of a pinned dense web.  The only variables
are the coordinates of the bounded seed; all other coefficients come from the static pivots. -/
namespace Erdos101.SeedChart14
open Finset Matrix MvPolynomial
open scoped Matrix
open Erdos101.HeightCover14 Erdos101.PinnedSeed14
noncomputable section
variable {F S C : Type*} [Field F] [DecidableEq S]

local notation "V3" R => (Fin 3 → R)

/-- Cross=0 iff one vector is a scalar multiple of a fixed nonzero other vector. -/
private lemma exists_multiple {u v : V3 F} (hu : u≠0) (hc : u ⨯₃ v = 0) :
    ∃ a:F, v=a • u := by
  by_contra! h
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' hu).mpr (fun a => (h a).symm))) hc

/-- The join–meet formula evaluates to a nonzero multiple of the shared point.  The two
strict nonincidences come from linearness of the hypergraph and exactness of its projective lines. -/
theorem read_formula {x y z a b : V3 F} (hx : x ≠ 0)
    (h₁ : x ⬝ᵥ a ⨯₃ y = 0) (h₂ : x ⬝ᵥ b ⨯₃ z = 0)
    (h₃ : z ⬝ᵥ a ⨯₃ y ≠ 0) (h₄ : y ⬝ᵥ b ⨯₃ z ≠ 0) :
    ∃ r:F, r≠0 ∧ ((a ⨯₃ y) ⨯₃ (b ⨯₃ z)) = r • x := by
  have hneq : a ⨯₃ y ≠ 0 := fun h => h₃ (by rw [h,dotProduct_zero])
  have hne : ((a ⨯₃ y) ⨯₃ (b ⨯₃ z)) ≠ 0 := by
    intro h
    obtain ⟨s,hs⟩ := exists_multiple hneq h
    apply h₄
    rw [hs,dotProduct_smul,dot_cross_self,smul_zero]
  have hperp : x ⨯₃ ((a ⨯₃ y) ⨯₃ (b ⨯₃ z)) = 0 := by
    rw [cross_cross_eq_smul_sub_smul',h₂,dotProduct_comm (a ⨯₃ y),h₁]
    simp
  obtain ⟨r,hr⟩ := exists_multiple hx hperp
  exact ⟨r,fun h => hne (by rw [hr,h,zero_smul]),hr⟩

private lemma cross_eval {I : Type*} (v : I → F) (a b : V3 (MvPolynomial I F)) :
    (fun i => eval v ((a ⨯₃ b) i)) = ((fun i => eval v (a i)) ⨯₃ (fun i => eval v (b i))) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma cross_degree {I : Type*} {a b : V3 (MvPolynomial I F)} {k l : ℕ}
    (ha : ∀ i, (a i).totalDegree ≤ k) (hb : ∀ i, (b i).totalDegree ≤ l) :
    ∀ i, ((a ⨯₃ b) i).totalDegree ≤ k+l := by
  have bd (i j : Fin 3) := (totalDegree_mul (a i) (b j)).trans (Nat.add_le_add (ha i) (hb j))
  have h (i j m n : Fin 3) := (totalDegree_sub (a i*b j) (a m*b n)).trans (max_le (bd i j) (bd m n))
  intro i; fin_cases i
  · exact h 1 2 2 1
  · exact h 2 0 0 2
  · exact h 0 1 1 0

/-- Simultaneous from-above bound on polynomial degree **and** actual evaluation on each copy. -/
def Encoded (J : Finset S) (P : C → S → V3 F) (d : ℕ) (x : S)
    (p : V3 (MvPolynomial (J × Fin 3) F)) : Prop :=
  (∀ i, (p i).totalDegree ≤ d) ∧ ∀ c:C, ∃ a:F, a≠0 ∧
    (fun i => eval (fun (t : J × Fin 3) => P c t.1 t.2) (p i)) = a • P c x

/-- If the drawn line `pin(e),y` contains exactly those moving sites prescribed by `e`,
any readable vertex has one common polynomial formula of twice the input degree. -/
theorem read_polys {G : Web S} {P : C → S → V3 F} {pin : Finset S → V3 F} {J T R : Finset S}
    {d : ℕ} {x : S} (hx : x∈R) (hz : ∀ c y,y∈R → P c y≠0) (hTR : T⊆R)
    (hp : ∀ c e, e∈G.edges → ∀ y∈e, y∈R → ∀ z∈R,
      (P c z ⬝ᵥ pin e ⨯₃ P c y=0 ↔ z∈e))
    (hT : ∀ y∈T, ∃ p, Encoded J P d y p) (hrd : Readable G x T) :
    ∃ p, Encoded J P (2*d) x p := by
  classical
  obtain ⟨e,hes,f,hfs,hef,⟨y,hyT,hye,hyx⟩,z,hzT,hzf,hzx⟩ := hrd
  obtain ⟨he,hxe⟩ := mem_filter.mp hes
  obtain ⟨hf,hxf⟩ := mem_filter.mp hfs
  have hyR := hTR hyT
  have hzR := hTR hzT
  have hyf : y∉f := fun h => hef (G.unique he hf hyx hye hxe h hxf)
  have hze : z∉e := fun h => hef (G.unique he hf hzx h hxe hzf hxf)
  obtain ⟨u,hu,heu⟩ := hT y hyT
  obtain ⟨v,hv,hev⟩ := hT z hzT
  let A := fun i => (MvPolynomial.C (pin e i) : MvPolynomial (J × Fin 3) F)
  let B := fun i => (MvPolynomial.C (pin f i) : MvPolynomial (J × Fin 3) F)
  let p := (A ⨯₃ u) ⨯₃ (B ⨯₃ v)
  refine ⟨p,?_,?_⟩
  · have hA : ∀i, (A i).totalDegree ≤ 0 := by simp [A]
    have hB : ∀i, (B i).totalDegree ≤ 0 := by simp [B]
    simpa only [Nat.zero_add,two_mul] using cross_degree (cross_degree hA hu) (cross_degree hB hv)
  · intro c
    obtain ⟨a,ha,ea⟩ := heu c
    obtain ⟨b,hb,eb⟩ := hev c
    obtain ⟨r,hr,er⟩ := read_formula (hz c x hx) ((hp c e he y hye hyR x hx).mpr hxe)
      ((hp c f hf z hzf hzR x hx).mpr hxf) (fun h => hze ((hp c e he y hye hyR z hzR).mp h))
      (fun h => hyf ((hp c f hf z hzf hzR y hyR).mp h))
    refine ⟨b*(a*r),mul_ne_zero hb (mul_ne_zero ha hr),?_⟩
    dsimp only [p]
    rw [cross_eval,cross_eval,cross_eval,ea,eb]
    simp only [A,B,eval_C,map_smul,LinearMap.smul_apply,er,smul_smul]

/-- Polynomial bounded-parameter model for *all copies at once*. The second static slot chart
is immaterial: the hypotheses use the actual primary homogeneous pivot of each edge only.
The scalar of a formula is allowed to depend on the vertex and copy, but the formula and its
coefficients are the SAME across copies, and its degree ≤4 independently of the pattern size.
-/
theorem pinned_chart (G : Web S) (R : Finset S) (P : C → S → V3 F) (pin : Finset S → V3 F)
    (K n : ℕ) (hK : 0<K) (hn : 4*K≤n) (hR : R.card≤n)
    (hd : ∀ x∈R, n≤K*(G.star x).card)
    (hother : ∀ x∈R, ∀ e∈G.star x, ∃ y∈R, y∈e ∧ y≠x)
    (hz : ∀ c y,y∈R → P c y≠0)
    (hp : ∀ c e, e∈G.edges → ∀ y∈e, y∈R → ∀ z∈R,
      (P c z ⬝ᵥ pin e ⨯₃ P c y=0 ↔ z∈e)) :
    ∃ J⊆R, J.card≤24*K^2 ∧ ∀ x∈R, ∃ p, Encoded J P 4 x p := by
  classical
  obtain ⟨J,hJR,hJ,U,hUR,hU,h⟩ := pinned_seed G R K n hK hn hR hd hother
  have base (y:S) (hy:y∈J) : ∃p, Encoded J P 1 y p := by
    refine ⟨fun j => X (⟨y,hy⟩,j), by simp, fun c => ⟨1,one_ne_zero,?_⟩⟩
    simp
  exact ⟨J,hJR,hJ,fun x hx => read_polys hx hz hUR hp
    (fun y hy => read_polys (hUR hy) hz hJR hp base (hU y hy)) (h x hx)⟩

end
end Erdos101.SeedChart14
#print axioms Erdos101.SeedChart14.pinned_chart
