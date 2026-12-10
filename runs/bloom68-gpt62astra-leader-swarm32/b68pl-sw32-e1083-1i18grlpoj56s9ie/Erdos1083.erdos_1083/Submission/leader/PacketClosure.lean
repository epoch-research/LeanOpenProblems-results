import Submission.PacketForcing
import Submission.HilbertDoubling
/-!
# From interpolation in one fiber to small polynomial closure of linear packets

For a closed family of packets, interpolation on one fiber gives a polynomial matrix whose
specialization there is the identity.  It is injective on polynomial columns, so the number of
packets can be bounded by comparing degrees before and after multiplication by a degree-`D`
column. The estimates are uniform in the interpolation degree.
-/
noncomputable section
namespace Erdos1083.PacketClosure
open MvPolynomial Module
variable {K σ τ Z : Type*} [Field K]

/-- Algebra map restricting the ambient polynomial to the `z`-th graph. The first block of
variables is the common domain coordinate. -/
def graph (g : τ → MvPolynomial σ K) : MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial σ K :=
  aeval (Sum.elim X g)

@[simp] theorem graph_inl (g : τ → MvPolynomial σ K) (f : MvPolynomial σ K) :
    graph g (rename Sum.inl f) = f := by
  suffices (graph g).comp (rename Sum.inl) = AlgHom.id K _ by
    exact DFunLike.congr_fun this f
  ext; simp [graph]

@[simp] theorem graph_inr (g : τ → MvPolynomial σ K) (f : MvPolynomial τ K) :
    graph g (rename Sum.inr f) = (aeval g) f := by
  suffices (graph g).comp (rename Sum.inr) = aeval g by exact DFunLike.congr_fun this f
  ext; simp [graph]

/-- A polynomial on one graph restricts to at most its original degree when the graph is linear. -/
lemma graph_degree (g : τ → MvPolynomial σ K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (f : MvPolynomial (σ ⊕ τ) K) : (graph g f).totalDegree ≤ f.totalDegree := by
  classical
  let l : σ ⊕ τ → MvPolynomial σ K := Sum.elim X g
  have hl (i) : (l i).totalDegree ≤ 1 := by cases i with
    | inl q => exact le_of_eq (totalDegree_X q)
    | inr j => exact hg j
  have mon (a : σ ⊕ τ →₀ ℕ) (c : K) : ((graph g) (monomial a c)).totalDegree ≤ a.sum (fun _ x => x) := by
    change ((bind₁ l) (monomial a c)).totalDegree ≤ _
    rw [bind₁_monomial]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans <| by
      have := Nat.mul_le_mul_left (a j) (hl j)
      simpa [mul_comm] using this
  conv_lhs => rw [as_sum f, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le fun j hj => (mon j _).trans (le_totalDegree hj)

/-- Evaluation at common `q`, after polynomial restriction to a linear graph. -/
lemma eval_graph (g : τ → MvPolynomial σ K) (f : MvPolynomial (σ ⊕ τ) K) (q : σ → K) :
    eval q (graph g f) = eval (Sum.elim q (fun j => eval q (g j))) f := by
  change ((eval q).comp (graph g).toRingHom) f = _
  congr 1
  ext a <;> first | cases a <;> simp [graph] | simp [graph]

/-- Closure under degree-bounded polynomials on the graphs. -/
def Captured (g : Z → τ → MvPolynomial σ K) (B : Finset Z) (D : ℕ) (z : Z) :=
  ∀ W : MvPolynomial (σ ⊕ τ) K, W.totalDegree ≤ D →
    (∀ b ∈ B, graph (g b) W = 0) → graph (g z) W = 0

/-- If one degree-`D` interpolation fiber exists for `A`, and all its packets lie in the
`2D`-closure of `B`, then `A` has at most a dimension-dependent constant times `#B` elements. -/
theorem card_le_of_single_fiber [Fintype σ] {g : Z → τ → MvPolynomial σ K}
    {A B : Finset Z} [DecidableEq Z] {D : ℕ}
    (hlin : ∀ b ∈ B, ∀ j, (g b j).totalDegree ≤ 1)
    (hcl : ∀ z ∈ A, Captured g B (2*D) z) {q : σ → K}
    (P : A → MvPolynomial (σ ⊕ τ) K) (hp : ∀ i, (P i).totalDegree ≤ D)
    (hsep : ∀ i j : A, eval q (graph (g i) (P j)) = if i=j then 1 else 0) :
    A.card ≤ (2*(Fintype.card σ+1)+1)^Fintype.card σ * B.card := by
  classical
  let V (n : ℕ) := restrictTotalDegree σ K n
  let W (a : A → V D) : MvPolynomial (σ ⊕ τ) K := ∑ i, (rename Sum.inl (a i).val) * P i
  have hW (a : A → V D) : (W a).totalDegree ≤ 2*D := by
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    have hv := (mem_restrictTotalDegree _ _ _).mp (a i).prop
    exact (Nat.add_le_add ((totalDegree_rename_le _ _).trans hv) (hp i)).trans_eq (two_mul D).symm
  let L : (A → V D) →ₗ[K] (B → V (2*D)) := {
    toFun := fun a b => ⟨graph (g b) (W a), (mem_restrictTotalDegree _ _ _).mpr
      ((graph_degree _ (hlin b b.prop) _).trans (hW a))⟩
    map_add' := fun v w => by ext1 b; apply Subtype.ext; simp [W, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c v => by ext1 b; apply Subtype.ext; simp [W, Finset.smul_sum]
  }
  let M : Matrix A A (MvPolynomial σ K) := fun i j => graph (g i) (P j)
  have hM : M.det ≠ 0 := by
    have e : (eval q).mapMatrix M = 1 := by
      ext i j
      change eval q (M i j) = (1 : Matrix A A K) i j
      rw [Matrix.one_apply]
      exact hsep i j
    intro h
    have H := congrArg Matrix.det e
    rw [← (eval q).map_det, h, map_zero, Matrix.det_one] at H
    exact zero_ne_one H
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro a ha
    have hb (b : Z) (hm : b ∈ B) : graph (g b) (W a) = 0 :=
      congrArg Subtype.val (congrFun ha ⟨b,hm⟩)
    have hc (i : A) : graph (g i) (W a) = 0 := hcl i i.prop _ (hW a) hb
    have hmul : M.mulVec (fun i => (a i).val) = 0 := by
      ext1 i
      simpa only [W,map_sum,map_mul,graph_inl,Matrix.mulVec,dotProduct,M,mul_comm,Pi.zero_apply]
        using hc i
    have hcol := (Matrix.mulVec_injective_of_det_ne_zero hM) (hmul.trans M.mulVec_zero.symm)
    ext1 i
    exact Subtype.ext (congrFun hcol i)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hd
  let k := (2*(Fintype.card σ+1)+1)^Fintype.card σ
  have hdouble : finrank K (V (2*D)) ≤ k * finrank K (V D) := by
    have := Hilbert.imageHilbert_mul_le (AlgHom.id K (MvPolynomial σ K)) 2 D
    change finrank K ((V (2*D)).map LinearMap.id) ≤ k * finrank K ((V D).map LinearMap.id) at this
    rw [Submodule.map_id, Submodule.map_id] at this
    exact this
  have hpos : 0 < finrank K (V D) := by
    apply Module.finrank_pos_iff.mpr
    apply nontrivial_of_ne (⟨1,(mem_restrictTotalDegree _ _ _).mpr (by simp)⟩ : V D) 0
    exact fun h => one_ne_zero (congrArg Subtype.val h)
  exact Nat.le_of_mul_le_mul_right (by nlinarith [Nat.mul_le_mul_left B.card hdouble] :
    A.card * finrank K (V D) ≤ k*B.card * finrank K (V D)) hpos

/-- Every finite subfamily contains a controlled fraction of labels admitting degree-`D`
Lagrange interpolation in a *single* `q`-fiber.  The frame and interpolation polynomials are
allowed to depend on the subfamily. -/
def SingleFrameSplit [DecidableEq Z] (g : Z → τ → MvPolynomial σ K) (U : Finset Z) (k D : ℕ) :=
  ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k*A.card ∧
    ∃ (q : σ → K) (P : A → MvPolynomial τ K), (∀ i, (P i).totalDegree ≤ D) ∧
      ∀ i j : A, eval (fun h => eval q (g i h)) (P j) = if i.val=j.val then 1 else 0

/-- Bounded-degree wall separation on arbitrary linear graphs. -/
theorem small_graph_closure [Fintype σ] {g : Z → τ → MvPolynomial σ K}
    {U B : Finset Z} [DecidableEq Z] {k D : ℕ}
    (hlin : ∀ b ∈ B, ∀ j, (g b j).totalDegree ≤ 1) (hs : SingleFrameSplit g U k D) :
    ∃ C ⊆ U, C.card ≤ (k * (2*(Fintype.card σ+1)+1)^Fintype.card σ) * B.card ∧
      ∀ z ∈ U\C, ∃ W : MvPolynomial (σ ⊕ τ) K, W.totalDegree ≤ 2*D ∧
        (∀ b ∈ B, graph (g b) W = 0) ∧ graph (g z) W ≠ 0 := by
  classical
  let C := U.filter (Captured g B (2*D))
  refine ⟨C,Finset.filter_subset _ _,?_,?_⟩
  · obtain ⟨A,hA,hc,q,P,hdeg,he⟩ := hs C (Finset.filter_subset _ _)
    have cap (z) (hz : z ∈ A) : Captured g B (2*D) z := (Finset.mem_filter.mp (hA hz)).2
    have hA' := card_le_of_single_fiber hlin cap (q := q) (fun j => rename Sum.inr (P j))
      (fun j => (totalDegree_rename_le _ _).trans (hdeg j))
    have hd (i j : A) : eval q (graph (g i) (rename Sum.inr (P j))) = if i=j then 1 else 0 := by
      rw [eval_graph,eval_rename]
      change eval (fun h => eval q (g i h)) (P j) = _
      rw [he i j]
      by_cases h : i=j
      · simp only [h, if_true]
      · rw [if_neg h, if_neg (fun hh => h (Subtype.ext hh))]
    exact hc.trans ((Nat.mul_le_mul_left k (hA' hd)).trans_eq (Nat.mul_assoc _ _ _).symm)
  · intro z hz
    have h : ¬ Captured g B (2*D) z := fun h => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,h⟩)
    simpa only [Captured, not_forall, exists_prop] using h

end Erdos1083.PacketClosure
