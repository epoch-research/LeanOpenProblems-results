import Submission.QuarticCarrier
import Submission.MarkGeneric

/-! Dense ragged arrays of proper trisecants on three bounded bivariate carriers, e.g. a
spatial quartic snapshot. Their scalar tags need not come from fixed polynomials or curves.
The generic marks lie in one row-parameter plane. -/

noncomputable section
namespace Erdos104.QuarticCarrier
open Matrix CurveTrisecant Filter Germ Finset MarkGeneric
open scoped Matrix

variable {K : Type*} [Field K]

@[simp] theorem map_evalTable {F : Type*} [CommSemiring F] (f : K→+*F) {m : ℕ}
    (d : Fin m → Fin m → K) (z w : K) :
    f (evalTable d z w) = evalTable (fun j i ↦ f (d j i)) (f z) (f w) := by
  simp [evalTable]

/-- One snapshot of the marked triples: common finite bidegree bound, but changing row
coefficients for each role. All values of `s` give proper (non-endpoint) trisecants. -/
structure Snapshot (I K : Type*) [Field K] (π : I→ℕ) (m : ℕ) where
  z : Fin 3 → I → K
  w : Fin 3 → I → K
  s : I → K
  proper : ∀ e, s e ≠ 0 ∧ 1-s e ≠ 0
  meet : ∀ e, lift (z 0 e) (w 0 e) = (1-s e) • lift (z 1 e) (w 1 e) + s e • lift (z 2 e) (w 2 e)
  coeffs : Fin 3 → Fin m → Fin m → ℕ → K
  nonzero : ∀ i n, ∃ a b, coeffs i a b n ≠ 0
  zero : ∀ i e, evalTable (fun a b ↦ coeffs i a b (π e)) (z i e) (w i e) = 0

variable {J : ℕ → Type*} [∀ n, Fintype (J n)]

open scoped Classical in
/-- Uniform linear bound for a unary tag's fibers. -/
def LinearFibers (N : ℕ→ℕ) (f : Sigma J → K) : Prop :=
  ∃ C : ℕ, ∀ n a, (univ.filter (fun j : J n ↦ f ⟨n,j⟩=a)).card ≤ C*N n

open scoped Classical in
/-- Sets with at most `O(n)` values per row and `O(1)` marks per tested scalar pair. -/
structure PairTags (N : ℕ→ℕ) (f g : Sigma J → K) where
  values : ℕ → Finset K
  memL : ∀ e, f e ∈ values e.1
  memR : ∀ e, g e ∈ values e.1
  linear : ∃ A : ℕ, ∀ n, (values n).card ≤ A*N n
  cap : ∃ M : ℕ, ∀ n a b, (univ.filter (fun j : J n ↦ f ⟨n,j⟩=a ∧ g ⟨n,j⟩=b)).card ≤ M

section Extract
variable {N : ℕ→ℕ} (hN : Tendsto N atTop atTop)
variable (V : Ultrafilter (Sigma J)) (hV : (V:Filter _) ≤ densityFilter J)
local notation "k₀" => BaseGerm V Sigma.fst K
local notation "E₀" => MarkGerm V K
local notation "row" => (Germ.coeRingHom (R:=K) (V.map Sigma.fst : Filter ℕ))
local notation "mark" => (Germ.coeRingHom (R:=K) (V : Filter (Sigma J)))

include hV hN in
/-- Bounded unary fibers imply transcendence over *all changing* row coefficients. -/
theorem transc_tag [IsAlgClosed K] {D : ℕ} (hd : ∀ᶠ n in atTop, N n*N n ≤ D*Fintype.card (J n))
    {f : Sigma J→K} (h : LinearFibers N f) :
    let : Algebra k₀ E₀ := (pull V Sigma.fst).toAlgebra
    Transcendental k₀ (mark f) := by
  classical
  let : Algebra k₀ E₀ := (pull V Sigma.fst).toAlgebra
  have := germ_isAlgClosed (V.map Sigma.fst) (K:=K)
  change Transcendental k₀ (mark f)
  intro ha
  have hm : mark f ∈ (algebraMap k₀ E₀).range := ha.isIntegral.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  obtain ⟨c,hc⟩ := hm
  obtain ⟨r,rfl⟩ : ∃ r : ℕ→K, row r = c := Germ.inductionOn c fun f ↦ ⟨f,rfl⟩
  let S : Set (Sigma J) := {e | f e = r e.1}
  obtain ⟨C,hC⟩ := h
  have hn : Sᶜ ∈ (V:Filter _) := hV (notin_linear_scale J hN hd (.of_forall (fun n ↦ hC n (r n))))
  have he : S ∈ (V:Filter _) := Germ.coe_eq.mp hc.symm
  exact (Eventually.and he hn).exists.elim (fun _ h ↦ h.2 h.1)

include hV hN in
/-- Test two named scalar tags using the generic grid estimate. -/
theorem PairTags.indep {D : ℕ} (hd : ∀ᶠ n in atTop, N n*N n ≤ D*Fintype.card (J n))
    {f g : Sigma J→K} (T : PairTags N f g) :
    let : Algebra k₀ E₀ := (pull V Sigma.fst).toAlgebra
    AlgebraicIndependent k₀ ![mark f,mark g] := by
  classical
  let : Algebra k₀ E₀ := (pull V Sigma.fst).toAlgebra
  let x (n : ℕ) (j : J n) : Fin 2 → K := ![f ⟨n,j⟩,g ⟨n,j⟩]
  obtain ⟨M,hM⟩ := T.cap
  obtain ⟨A,hA⟩ := T.linear
  have cap (n) (q : Fin 2→K) : (univ.filter (fun j ↦ x n j=q)).card ≤ M := by
    refine (card_le_card (monotone_filter_right _ ?_)).trans (hM n (q 0) (q 1))
    intro j _ hj
    exact ⟨congrFun hj 0,congrFun hj 1⟩
  have key := independent_tags_scale hN V hV x T.values (fun n j i ↦ by fin_cases i <;> first | exact T.memL _ | exact T.memR _) cap (.of_forall hA) hd
  convert key using 1
  ext i; fin_cases i <;> rfl

variable {m : ℕ} (L : Snapshot (Sigma J) K Sigma.fst m)

def Snapshot.point (i : Fin 3) (e : Sigma J) : Fin 3→K := lift (L.z i e) (L.w i e)
def Snapshot.gpoint (i : Fin 3) : Fin 3 → E₀ := fun j ↦ mark (fun e ↦ L.point i e j)

omit [∀ n, Fintype (J n)] in
theorem Snapshot.gpoint_eq (i : Fin 3) : L.gpoint V i = lift (mark (L.z i)) (mark (L.w i)) := by
  funext j; fin_cases j <;> rfl

omit [∀ n, Fintype (J n)] in
private theorem carrier_record (r : Fin 3) :
    let : Algebra k₀ E₀ := (pull V Sigma.fst).toAlgebra
    let d := fun a b ↦ row (L.coeffs r a b)
    (∃ a b, d a b ≠ 0) ∧ evalTable (fun a b ↦ algebraMap k₀ E₀ (d a b)) (mark (L.z r)) (mark (L.w r)) = 0 := by
  classical
  let : Algebra k₀ E₀ := (pull V Sigma.fst).toAlgebra
  constructor
  · have h : ∀ᶠ n in (V.map Sigma.fst : Filter ℕ), ∃ ab : Fin m × Fin m, L.coeffs r ab.1 ab.2 n ≠ 0 :=
      .of_forall (fun n ↦ by obtain ⟨a,b,h⟩ := L.nonzero r n; exact ⟨(a,b),h⟩)
    obtain ⟨ab,hab⟩ := Ultrafilter.eventually_exists_iff.mp h
    exact ⟨ab.1,ab.2,fun h ↦ Ultrafilter.eventually_not.mp hab (Germ.coe_eq.mp h)⟩
  · let d (a b : Fin m) (e : Sigma J) := L.coeffs r a b e.1
    change evalTable (fun a b ↦ mark (d a b)) (mark (L.z r)) (mark (L.w r)) = 0
    have coe (e : Sigma J) : evalTable d (L.z r) (L.w r) e = 0 := by
      simpa [evalTable,Finset.sum_apply,d] using L.zero r e
    have eq0 : evalTable d (L.z r) (L.w r) = 0 := funext coe
    have he := congrArg mark eq0
    simpa only [evalTable,map_sum,map_mul,map_pow,map_zero] using he

include hV hN in
/-- The mark-generic point lies on a base plane for this snapshot, with no prior restriction
on the dimension of the ambient germs and no generic component supplied. -/
theorem Snapshot.generic_plane [CharZero K] [IsAlgClosed K] {D : ℕ}
    (hd : ∀ᶠ n in atTop, N n*N n ≤ D*Fintype.card (J n))
    (T : PairTags N (L.z 1) (L.z 2)) (hA : LinearFibers N (L.z 0)) (hC : LinearFibers N (L.w 2)) :
    let : Algebra k₀ E₀ := (pull V Sigma.fst).toAlgebra
    ∃ (P : Fin 3 → k₀) (H : k₀), P ≠ 0 ∧ ∀ r, (algebraMap k₀ E₀ ∘ P) ⬝ᵥ (L.gpoint V r) = algebraMap k₀ E₀ H := by
  classical
  let : Algebra k₀ E₀ := (pull V Sigma.fst).toAlgebra
  have := germ_charZero (V.map Sigma.fst) (K:=K)
  have := germ_isAlgClosed (V.map Sigma.fst) (K:=K)
  have ht := T.indep hN V hV hd
  have ha := transc_tag hN V hV hd hA
  have ztr (r) : Transcendental k₀ (mark (L.z r)) := by
    fin_cases r
    · exact ha
    · exact ht.transcendental 0
    · exact ht.transcendental 1
  have cw := transc_tag hN V hV hd hC
  have ac (r) := alg_lift _ (carrier_record V L r).1 (ztr r) (carrier_record V L r).2
  simp_rw [← L.gpoint_eq V] at ac
  have split : L.gpoint V 0 = (1-mark L.s) • L.gpoint V 1 + mark L.s • L.gpoint V 2 := by
    funext j; apply Germ.coe_eq.mpr (.of_forall (fun e ↦ congrFun (L.meet e) j))
  have n0 : mark L.s ≠ 0 := fun h ↦ (Germ.coe_eq.mp h).exists.elim (fun e he ↦ (L.proper e).1 he)
  have n1 : 1-mark L.s ≠ 0 := fun h ↦ (Germ.coe_eq.mp h).exists.elim (fun e he ↦ (L.proper e).2 he)
  obtain ⟨P,H,hP,hH⟩ := unary_trisecant (L.gpoint V 0) (L.gpoint V 1) (L.gpoint V 2) _ _ _ _ ht n0 n1 split
    (ac 1) (ac 2) (ac 0) ⟨0,((ztr 1).pow (by decide : 0<2))⟩ (L.gpoint_eq V 2 ▸ nonlinear (ztr 2) cw)
  exact ⟨P,H,hP,fun r ↦ by apply hH; fin_cases r <;> simp⟩

end Extract
end Erdos104.QuarticCarrier
