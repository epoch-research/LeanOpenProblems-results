import Submission.ScalarFibers
open Polynomial IntermediateField
open Erdos104.ContactCount Erdos104.UnaryCurve Erdos104.ScalarFibers
open scoped IntermediateField
namespace Erdos104.TaggedDegree
noncomputable section
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
def lin (a b : k) (z w : L) : L := algebraMap k L a*z + algebraMap k L b*w
theorem toPlane_eval (f : k[X][X]) (z w : L) :
    MvPolynomial.aeval ![z,w] (Bivariate.equivMvPolynomial k f) = f.eval₂ (aeval z).toRingHom w := by
  let α := (MvPolynomial.aeval ![z,w]).comp (Bivariate.equivMvPolynomial k).toAlgHom
  let β : k[X][X] →ₐ[k] L := Polynomial.eval₂AlgHom (aeval z) w (fun _ ↦ Commute.all ..)
  have eq : α = β := by
    ext
    · change _ = eval₂ (aeval z).toRingHom w (C X)
      simp [α]
    · change _ = eval₂ (aeval z).toRingHom w X
      simp [α]
  exact DFunLike.congr_fun eq f
lemma degrees (f : k[X][X]) : xDegree f ≤ (Bivariate.equivMvPolynomial k f).totalDegree ∧ f.natDegree ≤ (Bivariate.equivMvPolynomial k f).totalDegree := by
  let p := Bivariate.equivMvPolynomial k f
  have h₁ : (MvPolynomial.aeval ![(C X:k[X][X]),X]) p = f := (Bivariate.equivMvPolynomial k).symm_apply_apply f
  have h₂ : (MvPolynomial.aeval ![(X:k[X][X]),C X]) p = Bivariate.swap f := by
    have h : (MvPolynomial.aeval ![(X:k[X][X]),C X]).comp (Bivariate.equivMvPolynomial k).toAlgHom = Bivariate.swap.toAlgHom := by
      ext <;> simp [Bivariate.swap_X,Bivariate.swap_Y]
    exact DFunLike.congr_fun h f
  have hd₁ := degree_linear_aeval (k := k) ![(C X:k[X][X]),X] (fun i ↦ by fin_cases i <;> simp) p
  have hd₂ := degree_linear_aeval (k := k) ![(X:k[X][X]),C X] (fun i ↦ by fin_cases i <;> simp) p
  rw [h₁] at hd₁; rw [h₂] at hd₂
  exact ⟨hd₂,hd₁⟩
lemma bidegrees (f : k[X][X]) : xDegree f + f.natDegree ≤ 2*(Bivariate.equivMvPolynomial k f).totalDegree := by
  rw [two_mul]; exact Nat.add_le_add (degrees _).1 (degrees _).2
theorem visible (E : IntermediateField k L) {f : k[X][X]} (hf : f ≠ 0)
    {a b : k} (hb : b ≠ 0) {z w : L} (hc : OnCurve f z w)
    (hs : Transcendental k (lin a b z w)) (hE : lin a b z w ∈ E) :
    ∃ A : IntermediateField E L, FiniteDimensional E A ∧
      Module.finrank E A ≤ (Bivariate.equivMvPolynomial k f).totalDegree ∧ z ∈ A ∧ w ∈ A := by
  let s : E := ⟨_,hE⟩
  have hst : Transcendental k s := fun h ↦ hs (h.algHom E.val)
  obtain ⟨h1,h2⟩ := adjoin_bound (exists_fibre_poly ((map_ne_zero_iff _ (Bivariate.equivMvPolynomial k).injective).mpr hf)
    a b hb s hst z w rfl ((toPlane_eval f z w).trans hc))
  let A := E⟮z⟯
  have hz : z ∈ A := mem_adjoin_simple_self E z
  have ha (c : k) : algebraMap k L c ∈ A := A.algebraMap_mem (algebraMap k E c)
  have hsm : lin a b z w ∈ A := A.algebraMap_mem s
  have hb' := (algebraMap k L).injective.ne hb
  rw [map_zero] at hb'
  have e : w = (lin a b z w-algebraMap k L a*z)/algebraMap k L b := by
    apply (eq_div_iff hb').mpr; simp only [lin,add_sub_cancel_left]; ring
  refine ⟨A,h1,h2,hz,?_⟩
  rw [e]; exact A.div_mem (A.sub_mem hsm (A.mul_mem (ha _) hz)) (ha _)
theorem center (E : IntermediateField k L) {Q R h g : L} (hh : h ≠ 0) (hg : g ≠ 0) (hne : h ≠ g)
    (z : Q+h ∈ E) (w : R+h⁻¹ ∈ E) (z' : Q+g ∈ E) (w' : R+g⁻¹ ∈ E) :
    ∃ A : IntermediateField E L, FiniteDimensional E A ∧ Module.finrank E A ≤ 2 ∧ Q ∈ A ∧ R ∈ A := by
  let u : E := ⟨(Q+h)-(Q+g),E.sub_mem z z'⟩
  let v : E := ⟨(R+h⁻¹)-(R+g⁻¹),E.sub_mem w w'⟩
  have hu : (u:L) = h-g := by simp [u]
  have hv : (v:L) = h⁻¹-g⁻¹ := by simp [v]
  have hv0 : v ≠ 0 := by
    intro H; apply hne; exact inv_injective (sub_eq_zero.mp (hv ▸ congrArg Subtype.val H))
  let P : E[X] := C v * X ^ 2 - C (u*v)*X + C u
  have hp0 : P ≠ 0 := by
    intro hz
    have hx := congrArg (coeff · 2) hz
    exact hv0 (by simpa [P,coeff_C_mul,coeff_X_pow] using hx)
  have hpe : aeval h P = 0 := by
    simp [P, hu, hv]; field_simp [hh,hg]; ring
  have hpd : P.natDegree ≤ 2 := by dsimp [P]; compute_degree!
  obtain ⟨hf,hd⟩ := adjoin_bound (t := h) (d := 2) ⟨P,hp0,hpd,hpe⟩
  let A := E⟮h⟯
  have hm : h ∈ A := mem_adjoin_simple_self E h
  exact ⟨A,hf,hd,by simpa using A.sub_mem (A.algebraMap_mem (⟨_,z⟩ : E)) hm,
    by simpa using A.sub_mem (A.algebraMap_mem (⟨_,w⟩ : E)) (A.inv_mem hm)⟩
theorem hidden (E : IntermediateField k L) {f : k[X][X]} (hf : f ≠ 0) (a b : k)
    {Q R h : L} (hQ : Transcendental k Q) (Qm : Q ∈ E) (Rm : R ∈ E) (hc : Contact f Q R h) :
    ∃ A : IntermediateField E L, FiniteDimensional E A ∧ Module.finrank E A ≤ xDegree f + f.natDegree ∧
      lin a b (Q+h) (R+h⁻¹) ∈ A := by
  let q : E := ⟨Q,Qm⟩
  let r : E := ⟨R,Rm⟩
  have hq : Transcendental k q := fun hh ↦ hQ (hh.algHom E.val)
  let p := W f q r
  have hp : p ≠ 0 := fun h ↦ coeff_zero_W_ne hf hq r (by rw [← show p = W f q r from rfl, h,coeff_zero])
  have heval : aeval h p = 0 := by
    rw [← eval_map_algebraMap]
    have hm : p.map (algebraMap E L) = W f Q R := map_W E.val f q r
    rw [hm]
    exact (isRoot_W_iff hf hQ R h).mpr hc
  obtain ⟨h1,h2⟩ := adjoin_bound ⟨p,hp,natDegree_W_le ..,heval⟩
  let A := E⟮h⟯
  have hm : h ∈ A := mem_adjoin_simple_self E h
  have c (y : k) : algebraMap k L y ∈ A := A.algebraMap_mem (algebraMap k E y)
  exact ⟨A,h1,h2,A.add_mem (A.mul_mem (c _) (A.add_mem (A.algebraMap_mem q) hm))
    (A.mul_mem (c _) (A.add_mem (A.algebraMap_mem r) (A.inv_mem hm)))⟩
section Nest
variable {F : Type*} [Field F] [Algebra F L] {A : IntermediateField F L} {B : IntermediateField A L}
omit [Field k] [Algebra k L] in
lemma stack {m n : ℕ} (hA : FiniteDimensional F A) (ha : Module.finrank F A ≤ m)
    (hB : FiniteDimensional A B) (hb : Module.finrank A B ≤ n) :
    FiniteDimensional F (B.restrictScalars F) ∧ Module.finrank F (B.restrictScalars F) ≤ m*n := by
  have freeAB : Module.Free (↥A) (↥B) := Module.Free.of_basis (Module.Basis.ofVectorSpace (↥A) (↥B))
  let : Algebra F B := inferInstanceAs (Algebra F (B.restrictScalars F))
  have : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have ff : FiniteDimensional F B := Module.Finite.trans (R := F) (↥A) (↥B)
  have hh : Module.finrank F B ≤ m*n := (Module.finrank_mul_finrank F (↥A) (↥B)).symm.le.trans (Nat.mul_le_mul ha hb)
  exact ⟨ff,hh⟩
end Nest
theorem decode (E : IntermediateField k L) {f g p : k[X][X]} (hf : f ≠ 0) (hg : g ≠ 0) (hp : p ≠ 0)
    {a b c d : k} (hb : b ≠ 0) (hd : d ≠ 0) (e l : k) {Q R x y z : L} (hQ : Transcendental k Q)
    (hx : Contact f Q R x) (hy : Contact g Q R y) (hz : Contact p Q R z) (hxy : x ≠ y)
    (hs : Transcendental k (lin a b (Q+x) (R+x⁻¹))) (ht : Transcendental k (lin c d (Q+y) (R+y⁻¹)))
    (h1 : lin a b (Q+x) (R+x⁻¹) ∈ E) (h2 : lin c d (Q+y) (R+y⁻¹) ∈ E) :
    ∃ A : IntermediateField E L, FiniteDimensional E A ∧ Module.finrank E A ≤
      (Bivariate.equivMvPolynomial k f).totalDegree * (Bivariate.equivMvPolynomial k g).totalDegree * 2 *
        (xDegree p + p.natDegree) ∧ Q ∈ A ∧ R ∈ A ∧ lin e l (Q+z) (R+z⁻¹) ∈ A := by
  obtain ⟨B,hB,br,zx,wx⟩ := visible E hf hb hx.2 hs h1
  obtain ⟨C,hC,cr,zy,wy⟩ := visible E hg hd hy.2 ht h2
  let F := B ⊔ C
  have fdF : FiniteDimensional E F := inferInstanceAs (FiniteDimensional E (B ⊔ C : IntermediateField E L))
  have rf := (finrank_sup_le B C).trans (Nat.mul_le_mul br cr)
  have bl : B ≤ F := le_sup_left
  have cl : C ≤ F := le_sup_right
  obtain ⟨J,hJ,rJ,qJ,vJ⟩ := center (F.restrictScalars k) hx.1 hy.1 hxy (bl zx) (bl wx)
    (cl zy) (cl wy)
  let J' : IntermediateField F L := J
  obtain ⟨fdJ,rj⟩ := stack (A := F) (B := J') fdF rf hJ rJ
  let M := J'.restrictScalars E
  obtain ⟨N,hN,rN,memN⟩ := hidden (M.restrictScalars k) hp e l hQ qJ vJ hz
  let N' : IntermediateField M L := N
  obtain ⟨fdN,rn⟩ := stack (A := M) (B := N') fdJ rj hN rN
  exact ⟨N'.restrictScalars E,fdN,rn,N.algebraMap_mem (⟨Q,qJ⟩ : M.restrictScalars k),
    N.algebraMap_mem (⟨R,vJ⟩ : M.restrictScalars k),memN⟩
def drop (s : Fin 3 → L) (i : Fin 3) : {j : Fin 3 // j ≠ i} → L := fun j ↦ s j
theorem deletion_bounds (f : Fin 3 → k[X][X]) (hf : ∀ i, f i ≠ 0) (D : ℕ)
    (hd : ∀ i, (Bivariate.equivMvPolynomial k (f i)).totalDegree ≤ D)
    (a b : Fin 3 → k) (hb : ∀ i, b i ≠ 0) (Q R : L) (hi : AlgebraicIndependent k ![Q,R])
    (h : Fin 3 → L) (dist : Function.Injective h) (hc : ∀ i, Contact (f i) Q R (h i))
    (hs : ∀ i, Transcendental k (lin (a i) (b i) (Q+h i) (R+(h i)⁻¹))) :
    let s := fun i ↦ lin (a i) (b i) (Q+h i) (R+(h i)⁻¹)
    ∀ i : Fin 3, let T := adjoin k (Set.range (drop s i))
      AlgebraicIndependent k (drop s i) ∧ IsAlgebraic T (s i) ∧ (minpoly T (s i)).natDegree ≤ 4*D^3 := by
  intro s i T
  let e := finSuccAboveEquiv i
  let j := (e 0).1
  let l := (e 1).1
  have hjl : j ≠ l := fun hh ↦ (by decide : (0:Fin 2) ≠ 1) (e.injective (Subtype.ext hh))
  have ht (d : {r : Fin 3 // r ≠ i}) : s d ∈ T := subset_adjoin _ _ ⟨d,rfl⟩
  obtain ⟨A,hA,bd,qA,rA,sm⟩ := decode T (hf j) (hf l) (hf i) (hb j) (hb l) (a i) (b i)
    (hi.transcendental 0) (hc j) (hc l) (hc i) (dist.ne hjl) (hs j) (hs l) (ht (e 0)) (ht (e 1))
  have er : Set.range (drop s i ∘ e) = Set.range (drop s i) := e.surjective.range_comp _
  have alg (x : L) (hx : x ∈ A) : IsAlgebraic T x := (Algebra.IsAlgebraic.isAlgebraic (R := T) (⟨x,hx⟩ : A)).algHom A.val
  refine ⟨(algebraicIndependent_equiv e).mp ?_,alg _ sm,?_⟩
  · apply Pencil.replace_tuple hi
    rw [er]
    intro t; fin_cases t
    · exact alg _ qA
    · exact alg _ rA
  · have mm := minpoly.algHom_eq A.val A.val.injective (⟨s i,sm⟩ : A)
    change minpoly T (s i) = _ at mm
    rw [mm]
    have : Module.Free (↥T) (↥A) := Module.Free.of_basis (Module.Basis.ofVectorSpace (↥T) (↥A))
    exact (minpoly.natDegree_le (A := T) (⟨s i,sm⟩ : A)).trans (bd.trans (calc
      _ ≤ D*D*2*(2*D) := Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (hd j) (hd l))) ((bidegrees _).trans (Nat.mul_le_mul_left 2 (hd i)))
      _ = 4*D^3 := by ring))
end
end Erdos104.TaggedDegree
