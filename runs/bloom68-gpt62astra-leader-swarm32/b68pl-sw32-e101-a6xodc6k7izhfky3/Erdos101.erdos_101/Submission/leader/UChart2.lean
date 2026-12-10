import Submission.ProfileTransfer2
/-! A common plane projection of a countable sequence of homogeneous configurations. -/
noncomputable section
namespace Erdos101.UChart
open Function Set MvPolynomial Filter
open Erdos101.ProfileTransfer
open scoped Topology

/-- Simultaneous avoidance of all nonzero members of a countable list of polynomials. -/
theorem common_assignment {I σ : Type*} [Countable I] [Fintype σ] (P : I → MvPolynomial σ ℂ) :
    ∃ a : σ → ℂ, ∀ i, eval a (P i) = 0 ↔ P i = 0 := by
  classical
  let S (i : {i // P i ≠ 0}) := {x : σ → ℂ | eval x (P i.1) ≠ 0}
  have hd (i : {i // P i ≠ 0}) : Dense (S i) := by
    have hcl := Erdos101.Zariski7.closure_stratum (∅ : Set (MvPolynomial σ ℂ)) (P i.1)
    simp only [Set.mem_empty_iff_false, false_implies, implies_true, true_and] at hcl
    intro x
    rw [show closure (S i) = _ from hcl]
    intro q hq
    have hzero : q * (P i.1) = 0 := MvPolynomial.funext (fun z ↦ by
      rw [map_zero,map_mul,mul_eq_zero]
      by_cases h : eval z (P i.1) = 0
      · exact .inr h
      · exact .inl (hq z h))
    simp [(mul_eq_zero.mp hzero).resolve_right i.2]
  have hd' := dense_iInter_of_isOpen (f := S) (fun i ↦ isOpen_ne_fun (P i.1).continuous_eval continuous_const) hd
  obtain ⟨a, ha⟩ := hd'.nonempty
  refine ⟨a,fun i ↦ ⟨fun hv ↦ by_contra (fun hp ↦ (Set.mem_iInter.mp ha ⟨i,hp⟩) hv), ?_⟩⟩
  rintro he; simp [he]

variable {V d : Type*} [Fintype d]
/-- The `j`th homogeneous output, before dehomogenization. -/
def proj (w : Fin 3 × d → ℂ) (M : V × d → ℂ) (r : V) (j : Fin 3) := ∑ c, w (j,c) * M (r,c)

def lead {r : Fin 4} (j : Fin r) : Fin 3 := j.castLE (by omega)
private def detPoly (M : V × d → ℂ) {r : Fin 4} (v : Fin r → V) : MvPolynomial (Fin 3 × d) ℂ :=
  Matrix.det (Matrix.of fun i j ↦ ∑ c, X (lead j,c) * C (M (v i,c)))
private theorem eval_detPoly (M : V × d → ℂ) {r : Fin 4} (v : Fin r → V) (w : Fin 3 × d → ℂ) :
    eval w (detPoly M v) = Matrix.det (Matrix.of fun i j ↦ proj w M (v i) (lead j)) := by
  rw [detPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, proj]

private theorem all_minors_of_detPoly (M : V × d → ℂ) {r : Fin 4} (v : Fin r → V) (h : detPoly M v = 0) :
    ∀ c : Fin r → d, Matrix.det (Matrix.of fun i j ↦ M (v i,c j)) = 0 := by
  classical
  intro c
  let w (t : Fin 3 × d) := if hj : t.1.val < r.val then if c ⟨t.1.val,hj⟩ = t.2 then (1:ℂ) else 0 else 0
  have h' := congrArg (MvPolynomial.eval w) h
  rw [eval_detPoly,map_zero] at h'
  simpa [proj,w,lead] using h'
private theorem projected_zero_of_minors (M : V × d → ℂ) {r : Fin 4} (v : Fin r → V) (w : Fin 3 × d → ℂ)
    (h : ∀ c : Fin r → d, Matrix.det (Matrix.of fun i j ↦ M (v i,c j)) = 0) :
    Matrix.det (Matrix.of fun i j ↦ proj w M (v i) (lead j)) = 0 := by
  classical
  let g := (Matrix.detRowAlternating (R := ℂ) (n := Fin r.val)).toMultilinearMap
  let b := fun c ↦ (fun i : Fin r.val ↦ M (v i,c))
  let τ (j : Fin r.val) (c : d) := w (lead j,c) • b c
  have heq : Matrix.of (fun i j ↦ proj w M (v i) (lead j)) = (Matrix.of (fun j ↦ ∑ c, τ j c)).transpose := by
    ext i j
    simp [proj,τ,b,Finset.sum_apply]
  rw [heq, Matrix.det_transpose]
  change g (fun j ↦ ∑ c, τ j c) = 0
  rw [g.map_sum τ]
  apply Finset.sum_eq_zero
  intro c _
  dsimp [τ]
  rw [g.map_smul_univ]
  have hz : g (fun j ↦ b (c j)) = 0 := by
    change Matrix.det (Matrix.of (fun i j ↦ M (v i,c j))).transpose = 0
    exact (Matrix.det_transpose _).trans (h c)
  simp [hz]

/-- Over one countable catalogue of configurations, one constant real-analytic
(in fact complex linear) three-coordinate chart detects EVERY genuine one-, two-,
and three-row minor witness simultaneously. The first `r` coordinates alone
have full row rank exactly when some `r`-coordinate restriction did. -/
theorem common_projection {I : Type*} [Countable I] [Fintype V] (M : I → V × d → ℂ) :
    ∃ w : Fin 3 × d → ℂ, ∀ (i : I) (r : Fin 4) (v : Fin r → V),
      Matrix.det (Matrix.of fun a b ↦ proj w (M i) (v a) (lead b)) = 0 ↔
        ∀ c : Fin r → d, Matrix.det (Matrix.of fun a b ↦ M i (v a,c b)) = 0 := by
  classical
  let τ := I × ((r : Fin 4) × (Fin r → V))
  let P (s : τ) := detPoly (M s.1) s.2.2
  obtain ⟨w,hw⟩ := common_assignment P
  refine ⟨w, fun i r v ↦ ⟨?_,projected_zero_of_minors _ _ _⟩⟩
  intro h
  apply all_minors_of_detPoly
  exact (hw ⟨i,r,v⟩).mp ((eval_detPoly _ _ _).trans h)
/-- Universal comparison of first three leading-dimensional determinants. -/
def Good (w : Fin 3 × d → ℂ) (Y : V × d → ℂ) : Prop :=
  ∀ (r : Fin 4) (v : Fin r → V), Matrix.det (Matrix.of fun a b ↦ proj w Y (v a) (lead b)) = 0 ↔
    ∀ c : Fin r → d, Matrix.det (Matrix.of fun a b ↦ Y (v a,c b)) = 0

private theorem Good.denom {w : Fin 3 × d → ℂ} {Y : V × d → ℂ} (g : Good w Y) (i : V)
    (hn : ∃ c, Y (i,c) ≠ 0) : proj w Y i 0 ≠ 0 := by
  obtain ⟨c,hc⟩ := hn
  intro hz
  have h := ((g (1 : Fin 4) (fun _ ↦ i)).mp (by simpa [Matrix.det_fin_one,lead] using hz)) (fun _ ↦ c)
  exact hc (by simpa [Matrix.det_fin_one] using h)

/-- Affine coordinates, using the first leading coordinate as denominator. -/
def affine (w : Fin 3 × d → ℂ) (Y : V × d → ℂ) (i : V) : ℂ × ℂ :=
  (proj w Y i 1 / proj w Y i 0, proj w Y i 2 / proj w Y i 0)

def sameRay {A : Type*} [CommRing A] (M : V × d → A) (i j : V) : Prop :=
  ∀ c d', M (i,c)*M (j,d') = M (i,d')*M (j,c)

private theorem Good.xeq {w : Fin 3 × d → ℂ} {Y : V × d → ℂ} (g : Good w Y) (i j : V)
    (hn : ∀ i, ∃ c, Y (i,c) ≠ 0) : (affine w Y i).1 = (affine w Y j).1 ↔ sameRay Y i j := by
  have h := g (2:Fin 4) ![i,j]
  simp [Matrix.det_fin_two, lead, sub_eq_zero] at h
  change _ / _ = _ / _ ↔ _
  rw [div_eq_div_iff (g.denom i (hn i)) (g.denom j (hn j))]
  constructor
  · intro he c d'
    simpa using (h.mp (by linear_combination -he)) ![c,d']
  · intro he
    have hh := h.mpr (fun c ↦ he (c 0) (c 1))
    linear_combination -hh

/-- A determinant on normalized affine points, interpreted as homogeneous `[1:x:y]`. -/
def area (Q : V → ℂ × ℂ) (v : Fin 3 → V) := Matrix.det (Matrix.of fun i ↦ ![1,(Q (v i)).1,(Q (v i)).2])

private theorem Good.area_iff {w : Fin 3 × d → ℂ} {Y : V × d → ℂ} (g : Good w Y)
    (hn : ∀ i, ∃ c, Y (i,c) ≠ 0) (v : Fin 3 → V) :
    area (affine w Y) v = 0 ↔ ∀ c : Fin 3 → d, Matrix.det (Matrix.of fun a b ↦ Y (v a,c b)) = 0 := by
  let U := Matrix.of fun i j : Fin 3 ↦ proj w Y (v i) j
  let A := Matrix.of fun i ↦ ![(1 : ℂ),(affine w Y (v i)).1,(affine w Y (v i)).2]
  have hm : U = Matrix.diagonal (fun a ↦ proj w Y (v a) 0) * A := by
    ext i j
    rw [Matrix.diagonal_mul]
    have hw := g.denom _ (hn (v i))
    fin_cases j <;> simp [U,A,affine] <;> field_simp
  have hp := g (3:Fin 4) v
  change U.det = 0 ↔ _ at hp
  rw [hm,Matrix.det_mul,Matrix.det_diagonal,mul_eq_zero] at hp
  have h0 : ∏ j, proj w Y (v j) 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ g.denom _ (hn (v j))
  change A.det = 0 ↔ ∀ c : Fin (3:Fin 4).val → d, _
  simp only [h0, false_or] at hp
  apply Iff.trans hp
  apply forall_congr'
  intro c
  rfl

private theorem affine_cont_at (w : Fin 3 × d → ℂ) {L : V × d → ℂ} (hn : ∀ v, proj w L v 0 ≠ 0) :
    ContinuousAt (affine w : (V × d → ℂ) → (V → ℂ × ℂ)) L := by
  apply continuousAt_pi.mpr
  intro v
  have hcont (j) : Continuous (fun Y ↦ proj w Y v j) := by unfold proj; fun_prop
  apply ContinuousAt.prodMk
  · exact (hcont _).continuousAt.div (hcont _).continuousAt (hn v)
  · exact (hcont _).continuousAt.div (hcont _).continuousAt (hn v)

private theorem Good.eq_iff {w : Fin 3 × d → ℂ} {Y : V × d → ℂ} (g : Good w Y) (i j : V)
    (hn : ∀ i, ∃ c, Y (i,c) ≠ 0) : affine w Y i = affine w Y j ↔ sameRay Y i j := by
  constructor
  · exact fun h ↦ (g.xeq i j hn).mp (congrArg Prod.fst h)
  · intro h
    obtain ⟨c,hc⟩ := hn j
    let s := Y (i,c) / Y (j,c)
    have hrow (a : d) : Y (i,a) = s * Y (j,a) := by
      dsimp [s]
      field_simp
      linear_combination h a c
    have hproj (r : Fin 3) : proj w Y i r = s * proj w Y j r := by
      unfold proj
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hrow a]; ring
    apply Prod.ext
    all_goals
      change _ / _ = _ / _
      rw [div_eq_div_iff (g.denom i (hn i)) (g.denom j (hn j)), hproj, hproj 0]
      ring

omit [Fintype d] in
theorem sameRay_iff_of_agrees {A B : Type*} [CommRing A] [CommRing B] {D : ℕ} (hd : 2 ≤ D)
    {Y : V × d → A} {Z : V × d → B} (hh : Agrees D Y Z) (i j : V) :
    sameRay Y i j ↔ sameRay Z i j := by
  have h (a b : d) := hh.det_iff hd ![i,j] ![a,b]
  simp [Matrix.det_fin_two, sub_eq_zero] at h
  exact forall₂_congr h

omit [Fintype d] in
private theorem collapse_nz (h : d) (z : V × d → ℂ) (hn : ∀ i, ∃ c, z (i,c) ≠ 0) (i : V) :
    ∃ c, collapse h z (i,c) ≠ 0 := by
  by_cases hi : z (i,h) = 0
  · simpa [collapse,hi] using hn i
  · exact ⟨h, by simp [collapse,hi]⟩

omit [Fintype d] in
theorem collapse_sameRay (h : d) (z : V × d → ℂ) (hn : ∀ i, ∃ c, z (i,c) ≠ 0) (i j : V) :
    sameRay (collapse h z) i j ↔ (z (i,h) = 0 ↔ z (j,h) = 0) ∧ (z (i,h) = 0 → sameRay z i j) := by
  classical
  by_cases hi : z (i,h) = 0 <;> by_cases hj : z (j,h) = 0
  · simp [sameRay,collapse,hi,hj]
  · simp only [hi,hj,iff_false,not_true_eq_false,false_and,iff_false]
    intro hh
    obtain ⟨c,hc⟩ := hn i
    exact hc (by simpa [collapse,hi,hj] using hh c h)
  · simp only [hi,hj,false_iff,not_true_eq_false,false_and,iff_false]
    intro hh
    obtain ⟨c,hc⟩ := hn j
    exact hc (by simpa [collapse,hi,hj] using hh h c)
  · have hsame : sameRay (collapse h z) i j := by
      intro a b
      simp [collapse,hi,hj,mul_comm]
    simp [hsame,hi,hj]

/-- Canonical affine line through two projected labels with distinct abscissas,
written as `(m,b)` so that row membership is `y=m*x+b`. -/
def join (p q : ℂ × ℂ) : ℂ × ℂ :=
  let m := (q.2 - p.2)/(q.1 - p.1)
  (m, p.2 - m*p.1)

theorem join_test (Q : V → ℂ × ℂ) (i j : V) (hx : (Q i).1 ≠ (Q j).1) (k : V) :
    (Q k).2 = (join (Q i) (Q j)).1 * (Q k).1 + (join (Q i) (Q j)).2 ↔ area Q ![i,j,k] = 0 := by
  have hn : (Q j).1 - (Q i).1 ≠ 0 := sub_ne_zero.mpr hx.symm
  simp [join,area,Matrix.det_fin_three]
  field_simp
  constructor <;> intro hh <;> linear_combination hh

theorem join_cont_at (p q : ℂ × ℂ) (hx : p.1 ≠ q.1) :
    ContinuousAt (fun z : (ℂ × ℂ) × (ℂ × ℂ) ↦ join z.1 z.2) (p,q) := by
  have hn : q.1-p.1 ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold join
  fun_prop (disch := assumption)


/-- The limit record of the `x_h=0` degeneration: all outside rows coincide;
inside rows retain precisely their residual projective equality; the two sets
of limit rows are disjoint. -/
def limitEq {B : Type*} [CommRing B] (R : V × d → B) (h : d) (i j : V) : Prop :=
  (R (i,h) = 0 ↔ R (j,h) = 0) ∧ (R (i,h) = 0 → sameRay R i j)

/-- All properties needed of the AFFINE generic drawings, including the fact
that no two distinct points at any stage accidentally share an abscissa. -/
structure PlaneLimit {A B : Type*} [CommRing A] [CommRing B] (M : V × d → A) (R : V × d → B) (h : d) where
  Q : ℕ → (V → ℂ × ℂ)
  L : V → ℂ × ℂ
  tends : Tendsto Q atTop (𝓝 L)
  sample_abscissa (n : ℕ) (i j : V) : (Q n i).1 = (Q n j).1 ↔ sameRay M i j
  sample_eq (n : ℕ) (i j : V) : Q n i = Q n j ↔ sameRay M i j
  sample_area (n : ℕ) (v : Fin 3 → V) : area (Q n) v = 0 ↔
    ∀ c : Fin 3 → d, Matrix.det (Matrix.of fun a b ↦ M (v a,c b)) = 0
  limit_abscissa (i j : V) : (L i).1 = (L j).1 ↔ limitEq R h i j
  limit_eq (i j : V) : L i = L j ↔ limitEq R h i j

universe u v
/-- Finite row catalogs over any characteristic-zero domain, with reduction
to an arbitrary field of characteristic zero or sufficiently large characteristic,
admit a single affine complex plane degeneration. The threshold depends only on
the row/coordinate index TYPES, not on the coefficients, horizon or model. -/
theorem affine_residue_sequence (V d : Type*) [Fintype V] [Fintype d] :
    ∃ N : ℕ, ∀ {A : Type u} [CommRing A] [IsDomain A] [CharZero A] {B : Type v} [Field B]
      (π : A →+* B) (M : V × d → A) (h : d), ringChar B = 0 ∨ N < ringChar B →
      (∀ i : V, ∃ c, π (M (i,c)) ≠ 0) → Nonempty (PlaneLimit M (π ∘ M) h) := by
  classical
  obtain ⟨N,hN⟩ := projective_profiles.{u,v,_,_} V d 3
  refine ⟨N, ?_⟩
  intro A _ _ _ B _ π M h hc hn
  obtain ⟨z,hz,hagr⟩ := hN π M hc
  obtain ⟨s, hs,ht⟩ := mem_closure_iff_seq_limit.mp (collapse_mem hz h)
  let L := collapse h z
  have hzn (i : V) : ∃ c, z (i,c) ≠ 0 := by
    obtain ⟨c,hc⟩ := hn i
    exact ⟨c, mt (hagr.entry_iff (by decide) i c).mp hc⟩
  have hLn := collapse_nz h z hzn
  have hsn (n : ℕ) (i : V) : ∃ c, s n (i,c) ≠ 0 := by
    obtain ⟨c,hc⟩ := hn i
    exact ⟨c,fun hh ↦ hc (by rw [((hs n).entry_iff (by decide) i c).mp hh,map_zero])⟩
  let family (a : Option ℕ) := a.elim L s
  obtain ⟨w,hw⟩ := common_projection family
  have gl : Good w L := hw none
  have gs (n : ℕ) : Good w (s n) := hw (some n)
  have hcls (i j : V) : sameRay L i j ↔ limitEq (π ∘ M) h i j := by
    unfold limitEq
    rw [collapse_sameRay h z hzn, hagr.entry_iff (by decide) i h, hagr.entry_iff (by decide) j h,
      sameRay_iff_of_agrees (by decide : 2 ≤ 3) hagr]
  refine ⟨{
    Q := fun n ↦ affine w (s n)
    L := affine w L
    tends := (affine_cont_at _ (fun i ↦ gl.denom i (hLn i))).tendsto.comp ht
    sample_abscissa := fun n i j ↦ ((gs n).xeq i j (hsn n)).trans (sameRay_iff_of_agrees (by decide) (hs n) i j)
    sample_eq := fun n i j ↦ ((gs n).eq_iff i j (hsn n)).trans (sameRay_iff_of_agrees (by decide) (hs n) i j)
    sample_area := fun n v ↦ ((gs n).area_iff (hsn n) _).trans (forall_congr' fun c ↦ (hs n).det_iff le_rfl v c)
    limit_abscissa := fun i j ↦ (gl.xeq i j hLn).trans (hcls i j)
    limit_eq := fun i j ↦ (gl.eq_iff i j hLn).trans (hcls i j)}⟩

omit [Fintype d] in
theorem flat_map {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) (M : V × d → A) (e : Fin 4 → V)
    (hf : FlatTriple M e) : FlatTriple (π ∘ M) e := by
  intro j c
  have hh := congrArg π (hf j c)
  rw [RingHom.map_det, map_zero] at hh
  exact hh

omit [Fintype d] in
theorem horizon_pairs {B : Type*} [CommRing B] [IsDomain B] (R : V × d → B) (h : d) (e : Fin 4 → V)
    (hf : FlatTriple R e) (a b : Fin 4) (ha : R (e a,h) = 0) (hb : R (e b,h) ≠ 0) :
    ∀ i, R (e i,h) = 0 → sameRay R (e i) (e a) := by
  intro i hi j k
  have hh := hf ![i,a,b] ![j,k,h]
  simp [Matrix.det_fin_three,ha,hi] at hh
  have hr : (R (e i,j)*R (e a,k)-R (e i,k)*R (e a,j)) * R (e b,h) = 0 := by linear_combination hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hb)

namespace PlaneLimit
omit [Fintype d]
variable {A B : Type*} [CommRing A] [CommRing B] {M : V × d → A} {R : V × d → B} {h : d}
open Classical in
/-- The actual limit on each straddling genuine quartet is exactly two affine
points with DISTINCT abscissas; every row goes to its indicated class. -/
theorem mixed [IsDomain B] (S : PlaneLimit M R h) (e : Fin 4 → V) (hf : FlatTriple R e) {a b : Fin 4}
    (ha : R (e a,h) = 0) (hb : R (e b,h) ≠ 0) :
    (S.L (e a)).1 ≠ (S.L (e b)).1 ∧ ∀ i, S.L (e i) = if R (e i,h) = 0 then S.L (e a) else S.L (e b) := by
  constructor
  · intro hh
    exact hb (((S.limit_abscissa _ _).mp hh).1.mp ha)
  · intro i
    split_ifs with hi
    · exact (S.limit_eq _ _).mpr ⟨by simp [hi,ha], fun _ ↦ horizon_pairs R h e hf a b ha hb i hi⟩
    · exact (S.limit_eq _ _).mpr ⟨by simp [hi,hb],fun h' ↦ False.elim (hi h')⟩

/-- In every approximant the actual finite line equation obtained from any two
true distinct labels cuts out EXACTLY the original rank-two flat. -/
theorem exact_line (S : PlaneLimit M R h) (n : ℕ) (i j : V) (hf : ¬sameRay M i j) (k : V) :
    let line := join (S.Q n i) (S.Q n j)
    (S.Q n k).2 = line.1 * (S.Q n k).1 + line.2 ↔ ∀ c : Fin 3 → d,
      Matrix.det (Matrix.of fun a b ↦ M ((![i,j,k] : Fin 3 → V) a,c b)) = 0 :=
  (join_test (S.Q n) i j (mt (S.sample_abscissa n i j).mp hf) k).trans (S.sample_area n ![i,j,k])

attribute [local irreducible] join in
/-- If the limiting abscissas are different (in particular on inside/outside
pairs), the resulting line coordinates also converge in the same sequence. -/
theorem line_tends (S : PlaneLimit M R h) (i j : V) (hn : ¬limitEq R h i j) :
    Tendsto (fun n ↦ join (S.Q n i) (S.Q n j)) atTop (𝓝 (join (S.L i) (S.L j))) := by
  have hnz (k : V) : Tendsto (fun n ↦ S.Q n k) atTop (𝓝 (S.L k)) :=
    (tendsto_pi_nhds (A := fun _ : V ↦ ℂ × ℂ) (f := S.Q) (g := S.L)).mp S.tends k
  have hpair := (hnz i).prodMk_nhds (hnz j)
  have hc := join_cont_at (S.L i) (S.L j) (mt (S.limit_abscissa i j).mp hn)
  exact hc.tendsto.comp hpair
end PlaneLimit

end Erdos101.UChart
#print axioms Erdos101.UChart.common_projection
#print axioms Erdos101.UChart.affine_residue_sequence
#print axioms Erdos101.UChart.PlaneLimit.mixed
#print axioms Erdos101.UChart.PlaneLimit.exact_line
#print axioms Erdos101.UChart.PlaneLimit.line_tends
