import FormalConjecturesUtil
import Submission.Specialize18

/-! A bounded-parameter constructible predicate for ordinary tangents with forbidden data. -/

noncomputable section

namespace Erdos101.TangentCert18

open Topology Polynomial PrimeSpectrum Erdos101.Specialize18 Erdos101.Tangent18

variable {A L : Type*} [CommRing A] [Field L]

/-- A finite Boolean combination of polynomial tests, as a constructible set. -/
structure Test (A : Type*) [CommRing A] where
  carrier : Set (PrimeSpectrum A)
  constr : IsConstructible carrier

namespace Test

variable {ι : Type*}

protected def nz (a : A) : Test A := ⟨basicOpen a,isConstructible_basicOpen⟩
protected def neg (p : Test A) : Test A := ⟨p.carrierᶜ,p.constr.compl⟩
protected def eq0 (a : A) : Test A := (Test.nz a).neg
protected def both (p q : Test A) : Test A := ⟨p.carrier ∩ q.carrier,p.constr.inter q.constr⟩
protected def all [Finite ι] (f : ι → Test A) : Test A := ⟨⋂ i, (f i).carrier,.iInter (fun i ↦ (f i).constr)⟩
protected def any [Finite ι] (f : ι → Test A) : Test A := ⟨⋃ i, (f i).carrier,.iUnion (fun i ↦ (f i).constr)⟩
protected def top : Test A := ⟨Set.univ,.univ⟩

def Holds (p : Test A) (φ : A →+* L) := specPt φ ∈ p.carrier

variable {φ : A →+* L} {a : A} {p q : Test A} {f : ι → Test A}

@[simp] lemma holds_nz : (Test.nz a).Holds φ ↔ φ a ≠ 0 := Iff.rfl
@[simp] lemma holds_eq0 : (Test.eq0 a).Holds φ ↔ φ a = 0 := not_not
@[simp] lemma holds_neg : p.neg.Holds φ ↔ ¬ p.Holds φ := Iff.rfl
@[simp] lemma holds_both : (p.both q).Holds φ ↔ p.Holds φ ∧ q.Holds φ := Iff.rfl
@[simp] lemma holds_all [Finite ι] : (Test.all f).Holds φ ↔ ∀ i, (f i).Holds φ := Set.mem_iInter
@[simp] lemma holds_any [Finite ι] : (Test.any f).Holds φ ↔ ∃ i, (f i).Holds φ := Set.mem_iUnion
@[simp] lemma holds_top : (Test.top).Holds φ := Set.mem_univ _

/-- Test a predicate on all coefficients; as indicated, only the finite support matters. -/
def zeroes (p : A[X]) (J : ℕ → Prop) [DecidablePred J] : Test A :=
  Test.all fun i : Fin (p.natDegree+1) ↦ if J i.val then Test.eq0 (p.coeff i.val) else Test.top

@[simp] lemma holds_zeroes (p : A[X]) (J : ℕ → Prop) [DecidablePred J] :
    (zeroes p J).Holds φ ↔ ∀ i, J i → (p.map φ).coeff i = 0 := by
  simp only [zeroes,holds_all,coeff_map]
  constructor
  · intro h i hi
    by_cases hn : i ≤ p.natDegree
    · simpa [hi] using h (⟨i,by omega⟩ : Fin (p.natDegree+1))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  · intro h i
    split_ifs with hi
    · simpa using h i hi
    · exact holds_top

def zpoly (p : A[X]) := zeroes p (fun _ ↦ True)
def leDeg (p : A[X]) (n : ℕ) := zeroes p (n < ·)
def eqDeg (p : A[X]) (n : ℕ) := if n=0 then leDeg p 0 else (leDeg p n).both (leDeg p (n-1)).neg

@[simp] lemma holds_zpoly (p : A[X]) : (zpoly p).Holds φ ↔ p.map φ=0 := by
  simp [zpoly,Polynomial.ext_iff]
@[simp] lemma holds_leDeg (p : A[X]) (n : ℕ) : (leDeg p n).Holds φ ↔ (p.map φ).natDegree ≤ n := by
  simp only [leDeg,holds_zeroes,natDegree_le_iff_coeff_eq_zero]
@[simp] lemma holds_eqDeg (p : A[X]) (n : ℕ) : (eqDeg p n).Holds φ ↔ (p.map φ).natDegree = n := by
  unfold eqDeg; split_ifs <;> simp [*] <;> omega

/-- Coprimality is a constructible predicate even when the specialized degrees drop. -/
def coprime (p q : A[X]) : Test A :=
  ((zpoly p).both (zpoly q)).neg.both (Test.any fun i : Fin (p.natDegree+1) ↦
    Test.any fun j : Fin (q.natDegree+1) ↦ (eqDeg p i).both ((eqDeg q j).both
      (Test.nz (p.resultant q i j))))

@[simp] lemma holds_coprime (p q : A[X]) : (coprime p q).Holds φ ↔ IsCoprime (p.map φ) (q.map φ) := by
  simp only [coprime,holds_both,holds_neg,holds_zpoly,holds_any,holds_eqDeg,holds_nz]
  constructor
  · rintro ⟨h,⟨i,j,hi,hj,hres⟩⟩
    by_contra hn
    have hr := Polynomial.resultant_eq_zero_iff.mpr (And.intro (not_and_or.mp h) hn)
    rw [hi,hj,resultant_map_map] at hr
    exact hres hr
  · intro h
    refine ⟨?_,⟨⟨_,Nat.lt_succ_of_le (natDegree_map_le)⟩,⟨_,Nat.lt_succ_of_le (natDegree_map_le)⟩,rfl,rfl,?_⟩⟩
    · rintro ⟨h₁,h₂⟩; obtain ⟨a,b,e⟩ := h; simp [h₁,h₂] at e
    · rw [← resultant_map_map]; exact resultant_ne_zero _ _ h

end Test

/-- Remove the known common factor `X-q`. Over an algebraically closed field the
reduced section and its reduced derivative are coprime iff the double at `q` is
ordinary and there are no other repeated roots. -/
def cut (p : A[X]) (q : A) := p /ₘ (X-C q)

lemma cut_map (p : A[X]) (q : A) (φ : A →+* L) : (cut p q).map φ = cut (p.map φ) (φ q) := by
  simp [cut,map_divByMonic φ (monic_X_sub_C q)]

def Ordinary (p : L[X]) (q : L) := p.eval q=0 ∧ p.derivative.eval q=0 ∧
  p.derivative.derivative.eval q≠0 ∧ ∀ u, p.eval u=0 → p.derivative.eval u=0 → u=q

lemma factor_cut {p : L[X]} {q : L} (h : p.eval q=0) : (X-C q)*cut p q=p := mul_divByMonic_eq_iff_isRoot.mpr h

lemma ordinary_iff [IsAlgClosed L] (p : L[X]) (q : L) : Ordinary p q ↔
    p.eval q=0 ∧ p.derivative.eval q=0 ∧ p.derivative.derivative.eval q≠0 ∧
      IsCoprime (cut p q) (cut p.derivative q) := by
  unfold Ordinary
  apply and_congr_right; intro h
  apply and_congr_right; intro h'
  apply and_congr_right; intro h''
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L (cut p q) (cut p.derivative q)]
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id]
  have h₁ := factor_cut h
  have h₂ := factor_cut h'
  have hit : (cut p.derivative q).eval q ≠ 0 := by
    rw [← h₂] at h''; simpa using h''
  constructor
  · intro H u; classical
    by_contra! hs
    have ha : p.eval u = 0 := by rw [← h₁]; simp [hs]
    have hb : p.derivative.eval u=0 := by rw [← h₂]; simp [hs]
    exact hit ((H u ha hb) ▸ hs.2)
  · intro H u hu hj
    have t := H u
    contrapose! t
    rw [← h₁] at hu; rw [← h₂] at hj
    simpa [sub_ne_zero.mpr t] using And.intro hu hj


/-- Semantic predicate read in an algebraically closed field, with `H,H_y,G`
the primary section, its vertical-derivative section, and the opposing section. -/
def Good {J I : Type*} (H Hy G : L[X]) (r v m b q : L) (cx cy : J → L) (sl : I → L) :=
  m*r+b=v ∧ q≠r ∧ Ordinary H q ∧ Hy.eval q ≠ 0 ∧
    (∀ u, G.eval u=0 → G.derivative.eval u≠0) ∧
    (∀ j, m*(cx j)+b≠cy j) ∧ ∀ i, m≠sl i

lemma simple_iff [IsAlgClosed L] (G : L[X]) : (∀ u, G.eval u=0 → G.derivative.eval u≠0) ↔
    IsCoprime G G.derivative := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L]
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id]
  exact forall_congr' fun _ ↦ by tauto

section System

variable {J I : Type*} [Finite J] [Finite I]

def ordinaryTest (H : A[X]) (q : A) : Test A :=
  (Test.eq0 (H.eval q)).both <| (Test.eq0 (H.derivative.eval q)).both <|
    (Test.nz (H.derivative.derivative.eval q)).both <| Test.coprime (cut H q) (cut H.derivative q)

def goodTest (H Hy G : A[X]) (r v m b q : A) (cx cy : J → A) (sl : I → A) : Test A :=
  (Test.eq0 (m*r+b-v)).both <| (Test.nz (q-r)).both <| (ordinaryTest H q).both <|
    (Test.nz (Hy.eval q)).both <| (Test.coprime G G.derivative).both <|
    (Test.all fun j ↦ Test.nz (m*(cx j)+b-cy j)).both <| Test.all fun i ↦ Test.nz (m-sl i)

lemma map_eval (φ : A →+* L) (p : A[X]) (a : A) : φ (p.eval a) = (p.map φ).eval (φ a) := by
  simp [Polynomial.eval_map, eval₂_at_apply]

lemma holds_ordinary [IsAlgClosed L] (φ : A →+* L) (p : A[X]) (q : A) :
    (ordinaryTest p q).Holds φ ↔ Ordinary (p.map φ) (φ q) := by
  simp only [ordinaryTest,Test.holds_both,Test.holds_nz,Test.holds_eq0,Test.holds_coprime,map_eval,
    ordinary_iff,cut_map,derivative_map]

lemma holds_good [IsAlgClosed L] (φ : A →+* L) (H Hy G : A[X]) (r v m b q : A)
    (cx cy : J → A) (sl : I → A) :
    (goodTest H Hy G r v m b q cx cy sl).Holds φ ↔
    Good (H.map φ) (Hy.map φ) (G.map φ) (φ r) (φ v) (φ m) (φ b) (φ q)
      (φ ∘ cx) (φ ∘ cy) (φ ∘ sl) := by
  simp only [goodTest, Test.holds_both,Test.holds_all,Test.holds_nz,Test.holds_eq0,Test.holds_coprime,
    holds_ordinary,Good,Function.comp_apply,map_add,map_mul,map_sub,sub_eq_zero,sub_ne_zero,map_eval,← derivative_map,
    simple_iff]

end System

/-- A section polynomial over an arbitrary coefficient ring, written from a finite
coefficient table. Taking vertical derivatives is implemented by differentiating the
outer polynomial *before* forming the slice. -/

def grid (d : ℕ) (c : Fin (d+1) → Fin (d+1) → A) : A[X][X] :=
  ∑ i, C (∑ j, C (c i j)*X^j.val)*X^i.val

def line (f : A[X][X]) (m b : A) := f.eval (C m*X+C b)

lemma map_grid {K : Type*} [CommRing K] (φ : A →+* K) (d : ℕ) (c : Fin (d+1) → Fin (d+1) → A) :
    (grid d c).map (mapRingHom φ)=grid d (fun i j ↦ φ (c i j)) := by simp [grid,Polynomial.map_sum]

lemma map_line (φ : A →+* L) (f : A[X][X]) (m b : A) : (line f m b).map φ =
    line (f.map (mapRingHom φ)) (φ m) (φ b) := by
  have h := Polynomial.eval₂_at_apply (p := f) (mapRingHom φ) (C m*X+C b)
  simpa [line,Polynomial.eval_map] using h.symm

lemma grid_of_coeff (f : A[X][X]) (d : ℕ) (hf : f.natDegree ≤ d) (hfc : ∀ i, (f.coeff i).natDegree ≤ d) :
    grid d (fun i j ↦ (f.coeff i.val).coeff j.val) = f := by
  classical
  let t (i : ℕ) := f.coeff i
  have hc (i : ℕ) : ∑ j : Fin (d+1), C ((t i).coeff j.val) * X ^ j.val = t i := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ C ((t i).coeff j)*X^j) (d+1)]; exact ((t i).as_sum_range_C_mul_X_pow' (n := d+1) (Nat.lt_succ_of_le (hfc i))).symm
  change ∑ i : Fin (d+1), C (∑ j : Fin (d+1), C ((t i.val).coeff j.val)*X^j.val)*X^i.val = _
  simp only [hc]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (t i)*X^i) (d+1)]
  exact (f.as_sum_range_C_mul_X_pow' (by omega)).symm


lemma line_scalar {k : Type*} [Field k] [Algebra k L] (f : Bi k) (m b : L) :
    line (f.map (mapRingHom (algebraMap k L))) m b = slice f m b := by simp [line,slice,Polynomial.eval_map]

/-- Coefficients of two curves and a list of forbidden points and directions. -/
inductive Param (d n s : ℕ) where
  | F (i j : Fin (d+1))
  | G (i j : Fin (d+1))
  | px (i : Fin n)
  | py (i : Fin n)
  | sl (i : Fin s)
  deriving Fintype

variable {k : Type*} [Field k]

abbrev Vars (k : Type*) [Field k] (d n s : ℕ) := fullRing k (Param d n s) (Fin 3)

variable {d n s : ℕ}

local instance vring : CommRing (Vars k d n s) :=
  @AddMonoidAlgebra.commRing _ (Fin 3 →₀ ℕ) (inferInstance : CommRing (MvPolynomial (Param d n s) (Bi k))) inferInstance

def tag (j : Param d n s) : Vars k d n s := MvPolynomial.C (MvPolynomial.X j)
def raw (p : Bi k) : Vars k d n s := MvPolynomial.C (MvPolynomial.C p)
def wit (i : Fin 3) : Vars k d n s := MvPolynomial.X i

def schema (k : Type*) [Field k] (d n s : ℕ) : Test (Vars k d n s) :=
  let F := grid d fun i j ↦ tag (k := k) (Param.F (n := n) (s := s) i j)
  let G := grid d fun i j ↦ tag (k := k) (Param.G (n := n) (s := s) i j)
  goodTest (line F (wit 0) (wit 1)) (line F.derivative (wit 0) (wit 1)) (line G (wit 0) (wit 1))
    (raw (C X)) (raw X) (wit 0) (wit 1) (wit 2) (tag ∘ Param.px) (tag ∘ Param.py) (tag ∘ Param.sl)

def vals (f g : Bi k) (p : Fin n → k × k) (t : Fin s → k) : Param d n s → k
  | .F i j => (f.coeff i.val).coeff j.val
  | .G i j => (g.coeff i.val).coeff j.val
  | .px i => (p i).1
  | .py i => (p i).2
  | .sl i => t i

abbrev Format (d : ℕ) (f : Bi k) := f.natDegree ≤ d ∧ ∀ i, (f.coeff i).natDegree ≤ d

variable [Algebra k L]

def FiberGood (f g : Bi k) (p : Fin n → k × k) (t : Fin s → k) (r v m b q : L) :=
  Good (slice f m b) (slice f.derivative m b) (slice g m b) r v m b q
    (fun j ↦ algebraMap k L (p j).1) (fun j ↦ algebraMap k L (p j).2) (algebraMap k L ∘ t)

def Extends (φ : Vars k d n s →ₐ[k] L) (τ : Param d n s → k) (r v : L) :=
  ∀ a : MvPolynomial (Param d n s) (Bi k), φ (MvPolynomial.C a) = atXY r v (par τ a)

lemma tag_apply {φ : Vars k d n s →ₐ[k] L} {τ : Param d n s → k} {r v : L} (hc : Extends φ τ r v)
    (i : Param d n s) : φ (tag i) = algebraMap k L (τ i) := by
  simp [tag,hc _,par,atXY_apply,point,fiber]

lemma raw_apply {φ : Vars k d n s →ₐ[k] L} {τ : Param d n s → k} {r v : L} (hc : Extends φ τ r v)
    (a : Bi k) : φ (raw a) = point a r v := by
  simp [raw,hc _,par,atXY_apply]

lemma schema_iff [IsAlgClosed L] (φ : Vars k d n s →ₐ[k] L) (f g : Bi k) (hf : Format d f)
    (hg : Format d g) (p : Fin n → k × k) (t : Fin s → k) (r v : L)
    (hc : Extends φ (vals f g p t) r v) :
    (schema k d n s).Holds φ.toRingHom ↔ FiberGood f g p t r v (φ (wit 0)) (φ (wit 1)) (φ (wit 2)) := by
  let F := grid d fun i j ↦ tag (k := k) (Param.F (n := n) (s := s) i j)
  let G := grid d fun i j ↦ tag (k := k) (Param.G (n := n) (s := s) i j)
  have hF : F.map (mapRingHom φ.toRingHom) = f.map (mapRingHom (algebraMap k L)) := by
    dsimp only [F]
    rw [show f = grid d (fun i j ↦ (f.coeff i.val).coeff j.val) from (grid_of_coeff f d hf.1 hf.2).symm,
      map_grid,map_grid]; exact congrArg _ (funext fun i ↦ funext fun j ↦ tag_apply hc (.F i j))
  have hG : G.map (mapRingHom φ.toRingHom) = g.map (mapRingHom (algebraMap k L)) := by
    dsimp only [G]
    rw [show g = grid d (fun i j ↦ (g.coeff i.val).coeff j.val) from (grid_of_coeff g d hg.1 hg.2).symm,
      map_grid,map_grid]; exact congrArg _ (funext fun i ↦ funext fun j ↦ tag_apply hc (.G i j))
  have hR : φ (raw (Polynomial.C Polynomial.X)) = r := by simp [raw_apply hc,point,fiber]
  have hV : φ (raw (Polynomial.X : Bi k)) = v := by simp [raw_apply hc,point,fiber]
  change (goodTest (line F (wit 0) (wit 1)) (line F.derivative (wit 0) (wit 1))
    (line G (wit 0) (wit 1)) _ _ _ _ _ _ _ _).Holds φ.toRingHom ↔ _
  rw [holds_good]
  have hFy := congrArg Polynomial.derivative hF
  simp only [derivative_map] at hFy
  simp only [map_line,hF,hFy,hG,line_scalar,FiberGood]
  simp only [AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,hR,hV, Function.comp_def,tag_apply hc,vals]


/-- Actual coordinates supply a character on the full universal witness ring. -/
def coordChar (τ : Param d n s → k) (r v : L) (w : Fin 3 → L) : Vars k d n s →ₐ[k] L :=
  { (MvPolynomial.eval₂Hom ((atXY r v).comp (par τ)).toRingHom w) with
    commutes' := fun c ↦ by change MvPolynomial.eval₂Hom _ w (MvPolynomial.C (algebraMap k _ c)) = _; simp [par,atXY_apply,point,fiber] }

lemma coord_extends (τ : Param d n s → k) (r v : L) (w : Fin 3 → L) :
    Extends (coordChar τ r v w) τ r v := fun a ↦ by simp [coordChar]

lemma coord_wit (τ : Param d n s → k) (r v : L) (w : Fin 3 → L) (i : Fin 3) :
    coordChar τ r v w (wit i) = w i := by simp [coordChar,wit]

/-- Uniform generic-to-actual specialization with the actual finite tangent predicate,
including uniqueness of a repeated root, nonvanishing vertical derivative at contact,
all opposing roots simple, and a prescribed list of forbidden points and slopes. -/
theorem spread [IsAlgClosed k] [IsAlgClosed L] (d n s : ℕ) :
    ∃ B : ℕ, ∀ (f g : Bi k), Format d f → Format d g → f.Monic → Irreducible (genericFiber f) →
      ∀ (p : Fin n → k × k) (t : Fin s → k) (r v m b q : L), Transcendental k r → point f r v=0 →
      FiberGood f g p t r v m b q →
      ∃ h : Bi k, Format B h ∧ point h r v ≠ 0 ∧ ∀ x y : k, point f x y=0 → point h x y≠0 →
        ∃ m b q : k, FiberGood f g p t x y m b q := by
  classical
  obtain ⟨S,hS⟩ := exists_constructibleSetData_iff.mpr (schema k d n s).constr
  obtain ⟨B,hB⟩ := specialize_curve (L := L) (Param d n s) (Fin 3) S
  refine ⟨B,fun f g hf hg hm hi p t r v m b q hr hv ht ↦ ?_⟩
  let τ : Param d n s → k := vals f g p t
  let φ := coordChar τ r v ![m,b,q]
  have hφ : Extends φ τ r v := coord_extends _ _ _ _
  have hgood : (schema k d n s).Holds φ.toRingHom := (schema_iff _ _ _ hf hg _ _ _ _ hφ).mpr <| by
    simpa [φ,coord_wit] using ht
  obtain ⟨h,h₁,h₂,hh,h'⟩ := hB τ f hm hi r v hr hv ⟨φ,hφ,hS.symm ▸ hgood⟩
  refine ⟨h,⟨h₁,h₂⟩,hh,fun x y hxy hhit ↦ ?_⟩
  obtain ⟨ψ,hψ,hmem⟩ := h' x y hxy hhit
  exact ⟨_,_,_,(schema_iff ψ f g hf hg p t x y hψ).mp (by simpa only [Test.Holds,← hS] using hmem)⟩

end Erdos101.TangentCert18
