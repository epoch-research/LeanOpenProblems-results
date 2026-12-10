import Submission.Proof.VerticalCutBins

/-! Low-rank shortcut: equal-name hits themselves cost only `2n√n`, even
BEFORE thinning arbitrary multiplicities. If all other meetings are on a
fixed finite set of abscissas (e.g. a pencil), there is no sweep at all. -/
namespace Research104.VerticalCut
noncomputable section
open MesoPack Finset
open scoped Classical
variable {T : Table} {D : ℕ}

theorem same_names (C : Chart T D) (S : Finset ℂ) (sub : S⊆T.sites) (same : ∀ z∈S,name (C.atG 0 z)=name (C.atG 1 z)) :
    (S.card:ℝ) ≤ 2*(T.pins.card:ℝ)*Real.sqrt T.pins.card := by
  let value (z : ℂ) := name (C.atG 0 z); let K := S.image value
  let tag (a : RatFunc ℂ) : Option K := if h : a∈K then some ⟨a,h⟩ else none
  let key := tag ∘ value
  let M := codePart S key; let V (i : Option K) := visitors T (M i)
  have uniform {z w : ℂ} (hz : z∈S) (hw : w∈S) (j : Fin 2) (eq : T.w z j.castSucc=T.w w j.castSucc) : key z=key w := by
    apply congrArg tag; fin_cases j
    · exact congrArg (name ∘ C.graph 0) eq
    · exact (same z hz).trans ((congrArg (name ∘ C.graph 1) eq).trans (same w hw).symm)
  have v := visit_sum T S sub key 1 (fun j _ U rep rd ↦ card_le_one_iff_subsingleton_coe.mpr ⟨fun u w ↦ Subtype.ext <|
    (rd u).2.2.symm.trans ((uniform (rd u).1 (rd w).1 j ((rd u).2.1.trans (rd w).2.1.symm)).trans (rd w).2.2)⟩)
  have subM (i : Option K) : M i ⊆ T.sites := fun _ h ↦ sub (in_part h).1
  have cap (i : Option K) : (M i).card ≤ T.pins.card := by
    rcases (M i).eq_empty_or_nonempty with e|⟨z,hz⟩; · simp [e]
    apply C.name_cap 0 _ (subM i) (value z); intro w hw
    have a := (in_part hw).2.trans (in_part hz).2.symm
    have mw : value w∈K := mem_image_of_mem value (in_part hw).1
    have mz : value z∈K := mem_image_of_mem value (in_part hz).1
    change value w=value z; simpa only [key,Function.comp_apply,tag,dif_pos mw,dif_pos mz,Option.some.injEq,Subtype.mk.injEq] using a
  let R := Real.sqrt (T.pins.card:ℝ)
  have bill (i : Option K) : ((M i).card:ℝ) ≤ R*(V i).card := by
    have vs : ((M i).card:ℝ) ≤ ((V i).card:ℝ)^2 := by exact_mod_cast visitors_square T (M i) (subM i)
    have c := (Nat.cast_le (α := ℝ)).mpr (cap i); have r : R^2=T.pins.card := Real.sq_sqrt (Nat.cast_nonneg _)
    rcases le_total ((V i).card:ℝ) R with h|h
    · nlinarith only [vs,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (V i).card)]
    · nlinarith only [c,r,mul_le_mul_of_nonneg_left h (show 0≤R from Real.sqrt_nonneg _)]
  have h := sum_le_sum (s := univ) (fun i _ ↦ bill i); rw [←Nat.cast_sum,←mul_sum,←Nat.cast_sum] at h
  have sum : ∑ i,(M i).card=S.card := part_sum S key; rw [sum] at h
  have vv : ((∑ i,(V i).card:ℕ):ℝ) ≤ 2*T.pins.card := by exact_mod_cast (v.trans_eq (Nat.mul_one _))
  exact h.trans ((mul_le_mul_of_nonneg_left vv (Real.sqrt_nonneg _)).trans_eq (mul_comm ..))

theorem pencil (C : Chart T D) (X : Finset ℂ) (hits : ∀ z∈T.sites, name (C.atG 0 z)=name (C.atG 1 z) ∨ C.x z∈X) :
    (T.sites.card:ℝ) ≤ 2*(T.pins.card:ℝ)*Real.sqrt T.pins.card + T.pins.card*(X.card:ℝ) := by
  let S := T.sites.filter (fun z ↦ name (C.atG 0 z)=name (C.atG 1 z)); let E := T.sites.filter (fun z ↦ C.x z∈X)
  have h := (card_le_card (show T.sites⊆S∪E from fun z hz ↦ (hits _ hz).elim (fun e ↦ mem_union_left _ (mem_filter.mpr ⟨hz,e⟩)) (fun e ↦ mem_union_right _ (mem_filter.mpr ⟨hz,e⟩)))).trans (card_union_le ..)
  have x := (card_le_mul_card_image (f := C.x) E T.pins.card (fun x _ ↦ C.x_cap _ ((filter_subset ..).trans (filter_subset ..)) x (fun _ hz ↦ (mem_filter.mp hz).2))).trans (Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.mpr fun _ hz ↦ (mem_filter.mp hz).2)))
  have a := (Nat.cast_le (α := ℝ)).mpr h; have b := (Nat.cast_le (α := ℝ)).mpr x; push_cast at a b
  linarith only [a,b,same_names C S (filter_subset ..) (fun _ hz ↦ (mem_filter.mp hz).2)]

theorem constant_charts (C : Chart T 0) : (T.sites.card:ℝ) ≤ 2*(T.pins.card:ℝ)*Real.sqrt T.pins.card := by
  apply same_names C _ Subset.rfl; intro z hz
  let f := C.atG 0 z; let g := C.atG 1 z
  have parts (j : Fin 2) : (C.atG j z).num=Polynomial.C ((C.atG j z).num.coeff 0) ∧ (C.atG j z).den=Polynomial.C ((C.atG j z).den.coeff 0) :=
    ⟨Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (C.degree j _).1),Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (C.degree j _).2)⟩
  have nz (j : Fin 2) : (C.atG j z).den≠0 := fun h ↦ C.definedAt _ hz j (by change (C.atG j z).den.eval _=0; simp [h])
  apply (RatFunc.mk_eq_mk (nz 0) (nz 1)).mpr
  have eq : f.num.eval (C.x z)*g.den.eval (C.x z)=g.num.eval (C.x z)*f.den.eval (C.x z) := (div_eq_div_iff (C.definedAt _ hz 0) (C.definedAt _ hz 1)).mp ((C.read _ hz 0).trans (C.read _ hz 1).symm)
  change f.num*g.den=g.num*f.den
  have f' : f.num=_ ∧ f.den=_ := parts 0; have g' : g.num=_ ∧ g.den=_ := parts 1
  rw [f'.1,f'.2,g'.1,g'.2] at eq ⊢; simpa only [←Polynomial.C_mul,Polynomial.C_inj,Polynomial.eval_C] using eq
end
end Research104.VerticalCut
