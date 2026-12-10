import Submission.TwinDegree
import Submission.TwinGerm
import Submission.TwinOddFibers
import Submission.TwinGenericRow
/-! Paired circumcircles. -/
namespace Erdos104.TwinFiveCover
open TwinRows
def Passes {K : Type*} [Field K] (a a' c c' g g' : Pt K) : Prop :=
  ∃ b : Pt K, Fits a b c c' ∧ Fits a' b g g' ∧ Clean a a' c c' g g' ∧
    a ≠ c ∧ a ≠ c' ∧ a' ≠ g ∧ a' ≠ g' ∧ b ≠ a ∧ b ≠ a' ∧
    b ≠ c ∧ b ≠ c' ∧ b ≠ g ∧ b ≠ g'
def firstPin {K : Type*} (c c' : Fin 5 → Pt K) (j : Fin 5 × Bool) : Pt K :=
  if j.2 then c' j.1 else c j.1
private theorem square_of_passes {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (S : Subfield L) (a a' c c' g g' : Pt S)
    (h : Passes (mapPt S.subtype a) (mapPt S.subtype a') (mapPt S.subtype c)
      (mapPt S.subtype c') (mapPt S.subtype g) (mapPt S.subtype g')) :
    IsSquare (disc a c) ∨ IsSquare (disc a c') ∨ IsSquare (disc a c * disc a c') := by
  obtain ⟨b,H,G,C,ac,ac',ag,ag',ba,-,bc,bc',-,-⟩ := h
  exact Clean.square S a a' c c' g g' H G
    (fun e => ac (congrArg _ e)) (fun e => ac' (congrArg _ e))
    (fun e => ag (congrArg _ e)) (fun e => ag' (congrArg _ e)) ba.symm bc bc' C
private theorem select_blocks {M : Type*} [CommMonoid M] (δ : Fin 5 × Bool → M)
    (h : ∀ i, IsSquare (δ (i,false)) ∨ IsSquare (δ (i,true)) ∨
      IsSquare (δ (i,false) * δ (i,true))) :
    ∃ s : Fin 5 → Finset (Fin 5 × Bool), (∀ i, (s i).Nonempty) ∧
      Pairwise (Function.onFun Disjoint s) ∧ ∀ i, IsSquare (∏ j ∈ s i, δ j) := by
  classical
  have one (i : Fin 5) : ∃ t : Finset (Fin 5 × Bool), t.Nonempty ∧
      (∀ j ∈ t, j.1 = i) ∧ IsSquare (∏ j ∈ t, δ j) := by
    rcases h i with h|h|h
    · exact ⟨{(i,false)}, by simp, by simp, by simpa using h⟩
    · exact ⟨{(i,true)}, by simp, by simp, by simpa using h⟩
    · refine ⟨{(i,false),(i,true)}, by simp, ?_, by simpa using h⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rfl
      · exact congrArg Prod.fst (Finset.mem_singleton.mp hj)
  choose s hs hf hh using one
  refine ⟨s,hs,?_,hh⟩
  intro i k hik
  exact Finset.disjoint_left.mpr fun {_} hj hk => hik ((hf i _ hj).symm.trans (hf k _ hk))
theorem not_generic {F L : Type*} [Field F] [CharZero F] [Field L] [CharZero L]
    [Algebra F L] [IsAlgClosed L] (x : Fin 2 → L) (a' : Pt L)
    (c c' g g' : Fin 5 → Pt F)
    (hz : Function.Injective (fun j : Fin 5 × Bool => (firstPin c c' j).1))
    (h : ∀ i, Passes (x 0,x 1) a' (mapPt (algebraMap F L) (c i))
      (mapPt (algebraMap F L) (c' i)) (mapPt (algebraMap F L) (g i))
      (mapPt (algebraMap F L) (g' i))) : ¬AlgebraicIndependent F x := by
  classical
  intro hx
  let E := IntermediateField.adjoin F (Set.range x)
  let S : IntermediateField E L := ⊥
  let a : Pt L := (x 0,x 1)
  let pin := mapPt (algebraMap F L)
  have memS (u : L) (hu : u ∈ E) : u ∈ S := S.algebraMap_mem (⟨u,hu⟩ : E)
  have hxS (j : Fin 2) : x j ∈ S := memS _ (IntermediateField.subset_adjoin F _ ⟨j,rfl⟩)
  have haS : Over S.toSubfield a := ⟨hxS 0,hxS 1⟩
  have hpS (p : Pt F) : Over S.toSubfield (pin p) :=
    ⟨memS _ (E.algebraMap_mem p.1), memS _ (E.algebraMap_mem p.2)⟩
  obtain ⟨b,H,G,-,ac,ac',-,-,-,-,-,-,bg,bg'⟩ := h 0
  obtain ⟨T,hST,hT,hdeg,ha,ha'⟩ := row_extension S H G ac ac' bg bg' haS
    (hpS _) (hpS _) (hpS _) (hpS _)
  have h16 : Module.finrank E T ≤ 16 := by
    simpa only [S,IntermediateField.finrank_bot,one_mul] using hdeg
  let A := asPt T.toSubfield a ha
  let A' := asPt T.toSubfield a' ha'
  let C (p : Pt F) := asPt T.toSubfield (pin p) ((hpS p).mono hST)
  let δ (j : Fin 5 × Bool) : T := disc A (C (firstPin c c' j))
  obtain ⟨s,hs,hd,hh⟩ := select_blocks δ (fun i =>
    square_of_passes T.toSubfield A A' (C (c i)) (C (c' i)) (C (g i)) (C (g' i)) (h i))
  have ev (p : Pt F) : algebraMap E T (TwinOddFibers.planeEval hx (TwinOddFibers.disc p)) =
      disc A (C p) := by
    apply Subtype.ext
    change (TwinOddFibers.planeEval hx (TwinOddFibers.disc p) : L) = _
    rw [TwinOddFibers.coe_planeEval]
    calc
      _ = disc a (pin p) := by
        simp [TwinOddFibers.disc,TwinOddFibers.gap,disc,d,a,pin,mapPt]
      _ = _ := disc_map T.toSubfield.subtype A (C p)
  have hits (i : Fin 5) : IsSquare (algebraMap E T (TwinOddFibers.planeEval hx
      (∏ j ∈ s i, TwinOddFibers.disc (firstPin c c' j)))) := by
    simp only [TwinOddFibers.planeEval,map_prod]
    exact (show (∏ j ∈ s i, algebraMap E T (TwinOddFibers.planeEval hx
      (TwinOddFibers.disc (firstPin c c' j)))) = ∏ j ∈ s i, δ j from
        Finset.prod_congr rfl fun j _ => ev (firstPin c c' j)) ▸ hh i
  have contra := (TwinOddFibers.pow_count_hits hx (firstPin c c') hz s hs hd hits).trans h16
  norm_num at contra
section Germ
open Filter TwinRows.GermTransfer
private theorem germ_charZero {I K : Type*} [Field K] [CharZero K] (v : Ultrafilter I) :
    CharZero (Germ (v : Filter I) K) where
  cast_injective _ _ h := Nat.cast_injective (R := K) (Germ.const_inj.mp h)
private theorem germ_isAlgClosed {I K : Type*} [Field K] [IsAlgClosed K] (v : Ultrafilter I) :
    IsAlgClosed (Germ (v : Filter I) K) := by
  classical
  let π := Germ.coeRingHom (R := K) (v : Filter I)
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  let d := p.natDegree
  have hd : 0 < d := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp)
  have hc : p.coeff d ≠ 0 := Polynomial.coeff_natDegree.trans_ne (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)
  obtain ⟨P,hP⟩ := Polynomial.map_surjective π (fun u => Quotient.exists_rep u) p
  rw [← hP,Polynomial.coeff_map] at hc
  have hn : ∀ᶠ n in v, (P.coeff d) n ≠ 0 := Ultrafilter.eventually_not.mpr fun he => hc (Germ.coe_eq.mpr he)
  let e n := Pi.evalRingHom (fun _ : I => K) n
  let x n := Classical.epsilon fun a => (P.map (e n)).eval a = 0
  have hx : ∀ᶠ n in v, (P.eval x) n = 0 := by
    filter_upwards [hn] with n hne
    have hc' : (P.map (e n)).coeff d ≠ 0 := by rw [Polynomial.coeff_map]; exact hne
    have hdeg := Polynomial.natDegree_pos_iff_degree_pos.mp (hd.trans_le (Polynomial.le_natDegree_of_ne_zero hc'))
    have hz : (P.map (e n)).eval (e n x) = 0 := Classical.epsilon_spec (IsAlgClosed.exists_root _ hdeg.ne')
    exact (Polynomial.eval_map_apply (e n) x).symm.trans hz
  refine ⟨π x, ?_⟩
  rw [← hP,Polynomial.eval_map_apply]
  exact Germ.coe_eq.mpr hx
private theorem passes_pack {I K : Type*} [Field K] (v : Ultrafilter I)
    (a a' c c' g g' : I → Pt K) (h : ∀ t, Passes (a t) (a' t) (c t) (c' t) (g t) (g' t)) :
    Passes (pack v a) (pack v a') (pack v c) (pack v c') (pack v g) (pack v g') := by
  classical
  choose b H G C ac ac' ag ag' ba ba' bc bc' bg bg' using h
  have ne (p q : I → Pt K) (hn : ∀ t, p t ≠ q t) : pack v p ≠ pack v q := fun e =>
    ((pack_eq v p q).mp e).exists.elim (fun t ht => hn t ht)
  exact ⟨pack v b,(tr_fits ..).mpr (.of_forall H),(tr_fits ..).mpr (.of_forall G),
    lift_clean v _ _ _ _ _ _ (.of_forall C),ne _ _ ac,ne _ _ ac',ne _ _ ag,ne _ _ ag',
    ne _ _ ba,ne _ _ ba',ne _ _ bc,ne _ _ bc',ne _ _ bg,ne _ _ bg'⟩
private structure Pins where
  c : Fin 5 → Pt ℂ
  c' : Fin 5 → Pt ℂ
  g : Fin 5 → Pt ℂ
  g' : Fin 5 → Pt ℂ
  distinct : Function.Injective (fun j : Fin 5 × Bool => (firstPin c c' j).1)
private def Rows (p : Pins) := {r : Pt ℂ × Pt ℂ //
  ∀ i, Passes r.1 r.2 (p.c i) (p.c' i) (p.g i) (p.g' i)}
private def coords (p : Pins) (r : Rows p) : Fin 2 → ℂ := ![r.val.1.1,r.val.1.2]
open TwinGenericRow in
private theorem bad (f : ℕ → Pins) (v : Ultrafilter (Σ n, Rows (f n))) :
    letI := baseAlgebra v ℂ
    ¬AlgebraicIndependent (Base v ℂ) (row v (fun n => coords (f n))) := by
  let := baseAlgebra v ℂ
  let : CharZero (Base v ℂ) := germ_charZero (v.map Sigma.fst)
  let : CharZero (Ambient v ℂ) := germ_charZero v
  let : IsAlgClosed (Ambient v ℂ) := germ_isAlgClosed v
  let pin (p : Pins → Fin 5 → Pt ℂ) (i : Fin 5) : Pt (Base v ℂ) :=
    pack (v.map Sigma.fst) (fun n => p (f n) i)
  have hz : Function.Injective (fun j : Fin 5 × Bool => (firstPin (pin Pins.c) (pin Pins.c') j).1) := by
    have affix (j : Fin 5 × Bool) : (firstPin (pin Pins.c) (pin Pins.c') j).1 =
        Germ.ofFun (fun n => (firstPin (f n).c (f n).c' j).1) := by
      rcases j with ⟨i,b⟩; cases b <;> rfl
    intro i j e
    obtain ⟨n,hn⟩ := (Germ.coe_eq.mp ((affix i).symm.trans (e.trans (affix j)))).exists
    exact (f n).distinct hn
  let a (t : Σ n, Rows (f n)) := t.2.val.1
  let a' (t : Σ n, Rows (f n)) := t.2.val.2
  apply not_generic _ (pack v a') (pin Pins.c) (pin Pins.c') (pin Pins.g) (pin Pins.g') hz
  intro i
  exact passes_pack v a a' (fun t => (f t.1).c i) (fun t => (f t.1).c' i)
    (fun t => (f t.1).g i) (fun t => (f t.1).g' i) (fun t => t.2.property i)
end Germ
theorem uniform_cover : ∃ H : ℕ, ∀ (c c' g g' : Fin 5 → Pt ℂ),
    Function.Injective (fun j : Fin 5 × Bool => (firstPin c c' j).1) →
    ∃ p : MvPolynomial (Fin 2) ℂ, p ≠ 0 ∧ p.totalDegree ≤ H ∧
      ∀ (a a' : Pt ℂ), (∀ i, Passes a a' (c i) (c' i) (g i) (g' i)) →
        MvPolynomial.eval ![a.1, a.2] p = 0 := by
  obtain ⟨H,cover⟩ := TwinGenericRow.uniform_cover Rows coords bad
  refine ⟨H,fun c c' g g' hz => ?_⟩
  obtain ⟨p,hp,hdeg,h⟩ := cover ⟨c,c',g,g',hz⟩
  exact ⟨p,hp,hdeg,fun a a' ha => h ⟨(a,a'),ha⟩⟩
end Erdos104.TwinFiveCover
