import Submission.Proof.WindowMovieCasting

/-! Disjoint bins of the original finite marks, retaining the actual
nominated names. Error accounts use the full exponential tail. -/
namespace Research104.WindowMovie
noncomputable section
open Finset FiberSweep
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1200000
variable {A J M : Type} [Fintype A] [Fintype J] [Fintype M]

structure Cuts (assign : M → J) (lab : Fin 2 → M → A) (size : ℕ) (loss fee : ℝ) where
  Key : Type
  [fin : Fintype Key]
  home : Key → J
  part : Key → Finset M
  disj : ∀ i j,i≠j → Disjoint (part i) (part j)
  parent : ∀ i m,m∈part i → assign m=home i
  cap : ∀ i,(part i).card ≤ size
  mass : (Fintype.card M:ℝ) ≤ (∑ i,((part i).card:ℝ))+loss
  visits : (∑ i,((endsIn (lab 0) (lab 1) (part i)).card:ℝ))≤fee
attribute [instance] Cuts.fin

omit [Fintype M] in
private theorem pick (P : Paths J) (assign : M → J) (time : M → ℝ) (lab : Fin 2 → M → A) (ord : M → ℂ)
    (listed : ∀ z,time z∈P.marks (assign z)) (proper : ∀ z,lab 0 z≠lab 1 z) (f : A → Graph) {H : A×A → Finset ℂ} {d L D : ℕ} (R : Reels P f H d L D)
    (read : ∀ r z,(f (lab r z)).den.eval (markBase P assign time z)≠0 → (f (lab r z)).val (markBase P assign time z)=ord z)
    (inj : Function.Injective fun z ↦ (markBase P assign time z,ord z)) {t : ℕ} (tp : 0<t) (width : ∀ j,(P.marks j).card≤t) (K : ℕ)
    (v : Bool) (j : J) (S : Finset M) (atJ : ∀ z∈S,assign z=j) (active : ∀ r z,z∈S → lab r z∈R.act v j) :
    ∃ part : Option (R.act v j) → Finset M, (∀ k,part k⊆S) ∧ (∀ k l,k≠l → Disjoint (part k) (part l)) ∧ (∀ k,(part k).card≤K*t^2) ∧
    (S.card:ℝ)≤(∑ k,((part k).card:ℝ))+2*((P.tickets H j:ℝ)/t+S.card*Real.exp (-(K:ℝ))+1) ∧
    (∑ k,((endsIn (lab 0) (lab 1) (part k)).card:ℝ))≤2*((Fintype.card A:ℝ)+3*P.tickets H j/t+36*((R.film v).strip j).issues*t+1) := by
  let V := (R.film v).strip j
  let g (r : Fin 2) (z : S) : R.act v j := ⟨lab r z.val,active r z.val z.property⟩
  have tm (z : S) : time z.val∈P.marks j := atJ _ z.property ▸ listed z.val
  have dom (z : S) := Set.Ioo_subset_Icc_self (P.interior j (tm z))
  let s (z : S) : P.Dom j := ⟨time z.val,dom z⟩
  have bx (z : S) : markBase P assign time z.val=P.x j (s z) := by dsimp only [markBase]; rw [atJ _ z.property]; exact congrArg (P.x j) (Set.projIcc_of_mem _ (dom z))
  have rd (r) (z : S) : (f (g r z).val).val (P.x j (s z))=ord z.val := by rw [←bx]; exact read r z.val (bx z ▸ R.den v j (g r z) (s z))
  have same (z : S) := ((R.film v).same j (s z) (g 0 z) (g 1 z)).mpr ((rd 0 z).trans (rd 1 z).symm)
  have site : Function.Injective (fun z : S ↦ (time z.val,V.y (g 0 z) (time z.val))) := by
    intro z w eq; have timeEq : time z.val=time w.val := congrArg Prod.fst eq; have yEq := congrArg Prod.snd eq
    have sw : s z=s w := Subtype.ext timeEq
    have ex : markBase P assign time z.val=markBase P assign time w.val := (bx z).trans ((congrArg (P.x j) sw).trans (bx w).symm)
    have e : V.y (g 0 z) (s z).val=V.y (g 0 w) (s z).val := by change V.y _ (time _)=V.y _ (time _) at yEq; rw [←timeEq] at yEq; exact yEq
    have ey := ((R.film v).same j (s z) (g 0 z) (g 0 w)).mp e
    rw [rd,sw,rd] at ey; exact Subtype.ext (inj (Prod.ext ex ey))
  obtain ⟨U,di,cap,ma,vi⟩ := V.partition (fun z : S ↦ time z.val) (g 0) (g 1) (fun z ↦ ((R.film v).times j).symm ▸ tm z)
    (fun z e ↦ proper z.val (congrArg Subtype.val e)) same site tp (by simpa only [V,(R.film v).times] using width j) K
  let out (k) := (U k).image Subtype.val
  have sz (k) : (out k).card=(U k).card := card_image_of_injective _ Subtype.val_injective
  have ends (k) : endsIn (lab 0) (lab 1) (out k)=(endsIn (g 0) (g 1) (U k)).image Subtype.val := by simp [out,endsIn,image_union,image_image,g,Function.comp_def]
  have pe := (Nat.cast_le (α := ℝ)).mpr ((R.film v).pairs j); have pe' := div_le_div_of_nonneg_right pe (Nat.cast_nonneg t)
  have ca := (Nat.cast_le (α := ℝ)).mpr (Fintype.card_subtype_le (fun a ↦ a∈R.act v j))
  refine ⟨out,fun k ↦ image_subset_iff.mpr (fun z _ ↦ z.property),fun k l e ↦ ?_,fun k ↦ (sz k).symm ▸ cap k,?_,?_⟩
  · apply disjoint_left.mpr; rintro _ h h'; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; obtain ⟨w,hw,eq⟩ := mem_image.mp h'; exact disjoint_left.mp (di k l e) hz ((Subtype.ext eq : w=z) ▸ hw)
  · simp only [sz,Fintype.card_coe] at ma ⊢; dsimp only [V] at ma; linarith only [ma,pe']
  · simp only [ends,card_image_of_injective _ Subtype.val_injective]; dsimp only [V] at vi; rw [mul_div_assoc] at vi ⊢; linarith only [vi,pe',ca]

theorem cut_component (P : Paths J) (assign : M → J) (time : M → ℝ) (lab : Fin 2 → M → A) (ord : M → ℂ)
    (listed : ∀ z,time z∈P.marks (assign z)) (proper : ∀ z,lab 0 z≠lab 1 z) (f : A → Graph) {H : A×A → Finset ℂ} {d L D : ℕ} (R : Reels P f H d L D)
    (read : ∀ r z,(f (lab r z)).den.eval (markBase P assign time z)≠0 → (f (lab r z)).val (markBase P assign time z)=ord z)
    (inj : Function.Injective fun z ↦ (markBase P assign time z,ord z)) (uniq : ∀ r z w,lab r z=lab r w → assign z=assign w → time z=time w → z=w)
    {W t : ℕ} (tp : 0<t) (width : ∀ j,(P.marks j).card≤W) (wt : W≤t) (K : ℕ) :
    Nonempty (Cuts assign lab (K*t^2)
      ((2*W*Fintype.card A*(2*d*(L+L*D)+D):ℕ)+4*(∑ j,(P.tickets H j:ℝ))/t+2*Fintype.card M*Real.exp (-(K:ℝ))+4*Fintype.card J)
      (4*(Fintype.card J*(Fintype.card A+1:ℝ)+3*(∑ j,(P.tickets H j:ℝ))/t+36*(4*d*(2*L+10)^3:ℕ)*t))) := by
  obtain ⟨Z⟩ := casting P assign time lab ord listed f R read uniq width
  let key (m : M) := (if h : m∈Z.saved then Z.side ⟨m,h⟩ else false,assign m)
  let S (q : Bool×J) := Z.saved.filter (fun m ↦ key m=q)
  have atJ (q) (m) (hm : m∈S q) : assign m=q.2 := congrArg Prod.snd (mem_filter.mp hm).2
  have act (q r m) (hm : m∈S q) : lab r m∈R.act q.1 q.2 := by
    obtain ⟨save,eq⟩ := mem_filter.mp hm; rw [←eq]; simpa [key,save] using Z.active ⟨m,save⟩ r
  choose part sub di cap ma vi using fun q : Bool×J ↦ pick P assign time lab ord listed proper f R read inj tp (fun j ↦ (width j).trans wt) K q.1 q.2 (S q) (atJ q) (act q)
  let I := Σ q : Bool×J,Option (R.act q.1 q.2)
  let U (i : I) := part i.1 i.2
  have hs : (∑ q,(S q).card)=Z.saved.card := (card_eq_sum_card_fiberwise (fun m (_ : m∈Z.saved) ↦ mem_univ (key m))).symm
  have cnt : (∑ q,((S q).card:ℝ))=Z.saved.card := by exact_mod_cast hs
  have pairs : (∑ q : Bool×J,(P.tickets H q.2:ℝ))=2*∑ j,(P.tickets H j:ℝ) := by rw [Fintype.sum_prod_type,Fintype.sum_bool,two_mul]
  have issues : (∑ q : Bool×J,(((R.film q.1).strip q.2).issues:ℝ))≤2*(4*d*(2*L+10)^3:ℕ) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,two_mul (((4*d*(2*L+10)^3:ℕ):ℝ))]; exact_mod_cast Nat.add_le_add ((R.film true).issues) ((R.film false).issues)
  refine ⟨⟨I,fun i ↦ i.1.2,U,?_,fun i m hm ↦ atJ i.1 m (sub i.1 i.2 hm),fun i ↦ cap i.1 i.2,?_,?_⟩⟩
  · rintro ⟨q,k⟩ ⟨q',l⟩ ne; by_cases eq : q=q'
    · subst q'; exact di q k l (fun e ↦ ne (congrArg (Sigma.mk q) e))
    · exact disjoint_left.mpr fun m h h' ↦ eq (((mem_filter.mp (sub _ _ h)).2.symm).trans (mem_filter.mp (sub _ _ h')).2)
  · have h := sum_le_sum (s := univ) fun q _ ↦ ma q
    simp only [sum_add_distrib,←mul_sum,←sum_div,←sum_mul,pairs,cnt,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at h
    have cut := (Nat.cast_le (α := ℝ)).mpr Z.cost; rw [Nat.cast_add] at cut
    have saved := (Nat.cast_le (α := ℝ)).mpr (card_le_univ Z.saved); have tail := mul_le_mul_of_nonneg_right saved (Real.exp_nonneg (-(K:ℝ)))
    rw [Fintype.sum_sigma]; dsimp only [U]; push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at cut ⊢; simp only [div_eq_mul_inv] at h ⊢; nlinarith only [h,cut,tail]
  · have h := sum_le_sum (s := univ) fun q _ ↦ vi q
    simp only [sum_add_distrib,←sum_div,←sum_mul,←mul_sum,pairs,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at h
    have is' := mul_le_mul_of_nonneg_right issues (Nat.cast_nonneg t); rw [Fintype.sum_sigma]; dsimp only [U]; push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] at is' ⊢; simp only [div_eq_mul_inv] at h ⊢; nlinarith only [h,is']
end
end Research104.WindowMovie
