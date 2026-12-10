import Submission.Proof.PacketBlockSigns

/-! # Planar measured slots; a projective pencil for the partition wall
A line through a point off `W` cannot be contained in `W`. We may choose the
pencil center off the finitely many sample verticals as well. Thus one extra
base coordinate and one degree-two equation suffice for counting *all* cut
words on a wall stratum, even if every label in a role lies there.
-/
namespace PacketBlock
noncomputable section
open Finset Set MvPolynomial
open scoped Classical
abbrev Plane := Pt (Fin 2)
abbrev PP := Pol (Fin 2)
abbrev view {v : Type*} (a : Fin 2 → v) (z : Pt v) : Plane := z ∘ a

def FiniteFrom {v : Type*} (R : Pt v → Prop) (a c : Fin 2 → v) : Prop :=
  ∀ x, (view c '' {z | R z ∧ view a z = x}).Finite

variable {b v I J A N : Type*} [Fintype b] [Fintype v] [Fintype I] [Fintype J] [Fintype A] [Fintype N]

private theorem frame (P : A → Pol v) (R : Pt v → Prop)
    (hP : ∀ z y, R z → (∀ j, agrees (eval z (P j)) (eval y (P j))) → R y)
    (F : N → Pol (b ⊕ v)) (q : J → Pol v) (x : I → Pt b) (z : I → Pt v)
    (hz : ∀ i, R (z i)) (hF : ∀ i j, eval (join (x i) (z i)) (F j) = 0)
    (fin : ∀ x, ((fun y j => eval y (q j)) '' {y | R y ∧ ∀ j, eval (join x y) (F j) = 0}).Finite)
    (sep : ∀ i k, (∀ j, agrees (eval (z i) (q j)) (eval (z k) (q j))) → i=k) :
    Fintype.card I ≤ boostFactor (Fintype.card b) (Fintype.card v) (4*Fintype.card v+8*(cost P+cost F)) *
      (2*cost q+1)^Fintype.card b := by
  let P' := Sum.elim (fun j => rename (Sum.inr : v → b ⊕ v) (P j)) F
  let q' (j : J) := rename (Sum.inr : v → b ⊕ v) (q j)
  have ev (w : Pt b) (y : Pt v) (p : Pol v) : eval (join w y) (rename Sum.inr p) = eval y p := eval_rename ..
  have h := signs_count P' (fun w y => R y ∧ ∀ j, eval (join w y) (F j) = 0) (fun w y y' hy ha =>
    ⟨hP _ _ hy.1 (fun j => by simpa only [P',Sum.elim_inl,ev] using ha (.inl j)),fun j => (ha (.inr j)).1.mp (hy.2 j)⟩)
    q' (fun w => by change ((fun y j => eval (join w y) (q' j)) '' _).Finite; simpa only [q',ev] using fin w) x z (fun i => ⟨hz i,hF i⟩)
    (fun i k hh => sep i k fun j => by simpa only [readings,q',ev] using hh j)
  have hd : cost P' ≤ cost P+cost F := by
    simp only [cost,P',Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Nat.add_le_add_iff_right]
    exact sum_le_sum fun j _ => totalDegree_rename_le ..
  have hq : cost q' ≤ cost q := sum_le_sum fun j _ => totalDegree_rename_le ..
  exact h.trans (by unfold boostFactor; gcongr)

private theorem pencil {W : PP} (o : Plane) (ho : eval o W ≠ 0) (s : ℝ) :
    {x : Plane | eval x W = 0 ∧ x 1 - o 1 = s*(x 0-o 0)}.Finite := by
  let line (t : ℝ) : Plane := ![t,o 1+s*(t-o 0)]
  let coord : Fin 2 → Polynomial ℝ := ![Polynomial.X,Polynomial.C (o 1)+Polynomial.C s*(Polynomial.X-Polynomial.C (o 0))]
  let U := eval₂Hom Polynomial.C coord W
  have read (t : ℝ) : Polynomial.eval t U = eval (line t) W := by
    change Polynomial.evalRingHom t (eval₂Hom Polynomial.C coord W) = _
    rw [map_eval₂Hom]; apply eval₂Hom_congr
    · ext; simp
    · funext k; fin_cases k <;> simp [line,coord]
    · rfl
  have hne : U ≠ 0 := by
    intro he; apply ho; have eq : line (o 0) = o := by funext k; fin_cases k <;> simp [line]
    rw [← eq,← read,he,Polynomial.eval_zero]
  apply ((Polynomial.finite_setOfPred_isRoot hne).image line).subset
  intro x hx; obtain ⟨hx,hh⟩ := hx
  have eq : line (x 0) = x := by funext k; fin_cases k <;> simp [line]; linarith
  exact ⟨x 0,(read _).trans (eq ▸ hx),eq⟩

private theorem choose_origin (W : PP) (hW : W ≠ 0) (x : I → Plane) :
    ∃ o : Plane, eval o W ≠ 0 ∧ ∀ i, x i 0 ≠ o 0 := by
  let p : PP := W * ∏ i, (X 0 - C (x i 0))
  have hn : p ≠ 0 := mul_ne_zero hW (prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (fun h => by have hd := congrArg MvPolynomial.totalDegree h; simp at hd))
  obtain ⟨o,he⟩ : ∃ o : Plane, eval o p ≠ 0 := by
    by_contra! h; exact hn (MvPolynomial.funext fun o => (h o).trans (map_zero _).symm)
  simp only [p,map_mul,map_prod,map_sub,eval_X,eval_C,mul_ne_zero_iff,prod_ne_zero_iff] at he
  exact ⟨o,he.1,fun i => (sub_ne_zero.mp (he.2 i (Finset.mem_univ _))).symm⟩

def pairRead {v : Type*} (a c : Fin 2 → v) (S T : Finset PP) : S ⊕ T → Pol v :=
  Sum.elim (fun p => rename a p.val) (fun p => rename c p.val)

theorem pair_cost {v : Type*} (a c : Fin 2 → v) (S T : Finset PP) : cost (pairRead a c S T) ≤ TestCost S + TestCost T := by
  simp only [cost,pairRead,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  apply Nat.add_le_add <;> apply le_trans (sum_le_sum fun j _ => totalDegree_rename_le _ j.val) <;> exact (Finset.sum_attach _ MvPolynomial.totalDegree).le

omit [Fintype v] in
private theorem finite_read {a c : Fin 2 → v} {R : Pt v → Prop} (hf : FiniteFrom R a c)
    (S T : Finset PP) {U : Set (Pt v)} (hr : ∀ z ∈ U, R z) (hu : (view a '' U).Finite) :
    ((fun y j => eval y (pairRead a c S T j)) '' U).Finite := by
  let F (x : Plane) (y : Plane) : S ⊕ T → ℝ := Sum.elim (fun j => eval x j.val) (fun j => eval y j.val)
  apply (hu.biUnion fun x _ => (hf x).image (F x)).subset
  rintro _ ⟨z,hz,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨_,⟨_,hz,rfl⟩,_,⟨z,⟨hr z hz,rfl⟩,rfl⟩,?_⟩
  funext j; cases j <;> simp [pairRead,F,eval_rename,view]

/-- In dimensions `(d,k)=(2,v)` and `(1,v)`, respectively. The extra four
units in the format pay for the two base coordinates or the pencil equation. -/
def price (v B : ℕ) := (100*(v+2)*(v+2)*(B+1))^(v+2)

private theorem price_bound {d k B F : ℕ} (hd : d ≤ 2) (hF : F ≤ B+2) :
    boostFactor d k (4*k+8*F) ≤ price k B := by
  unfold boostFactor price
  apply Nat.pow_le_pow_left _ _ |>.trans (Nat.pow_le_pow_right (by positivity) (by omega))
  nlinarith only [hF,hd,Nat.mul_le_mul_left (16*k) hF,Nat.zero_le (k*k*B),Nat.zero_le (k*B),Nat.zero_le (k*k),Nat.zero_le k,Nat.zero_le B]

/-- Plane bound with a polynomial format prefactor, before any wall refinement. -/
theorem plane_read (P : Finset (Pol v)) (R : Pt v → Prop) (hp : stable P R) (a c : Fin 2 → v)
    (hf : FiniteFrom R a c) (S T : Finset PP) (z : I → Pt v) (hz : ∀ i, R (z i))
    (hi : ∀ i k, (∀ j, agrees (eval (z i) (pairRead a c S T j)) (eval (z k) (pairRead a c S T j))) → i=k) :
    Fintype.card I ≤ price (Fintype.card v) (TestCost P)*(2*(TestCost S+TestCost T)+1)^2 := by
  let F (i : Fin 2) : Pol (Fin 2 ⊕ v) := X (.inl i)-X (.inr (a i))
  have h := frame (fun p : P => p.val) R (fun z y hr hh => hp z y hr fun p h => hh ⟨p,h⟩) F
    (pairRead a c S T) (fun i => view a (z i)) z hz (fun _ _ => by simp [F,view]) (fun x => ?_) hi
  · simp only [Fintype.card_fin] at h
    have h₀ : cost (fun p : P => p.val) = TestCost P := Finset.sum_attach _ _
    have hd : cost F ≤ 2 := by simpa [cost,F] using sum_le_sum (s := (univ : Finset (Fin 2))) (fun i _ => (totalDegree_sub .. : (F i).totalDegree ≤ _).trans (by simp : _ ≤ 1))
    rw [h₀] at h
    exact h.trans (Nat.mul_le_mul (price_bound le_rfl (Nat.add_le_add_left hd _))
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (pair_cost ..)) _) _))
  · apply finite_read hf S T (fun _ h => h.1)
    apply (Set.finite_singleton x).subset; rintro _ ⟨y,hy,rfl⟩; change view a y = x; funext i; exact (sub_eq_zero.mp (by simpa [F] using hy.2 i : x i-y (a i)=0)).symm

/-- Wall cost with the **first** role on `W`; no bound on wall mass. -/
theorem wall_read (P : Finset (Pol v)) (R : Pt v → Prop) (hp : stable P R) (a c : Fin 2 → v)
    (hf : FiniteFrom R a c) (S T : Finset PP) (z : I → Pt v) (hz : ∀ i, R (z i))
    (hi : ∀ i k, (∀ j, agrees (eval (z i) (pairRead a c S T j)) (eval (z k) (pairRead a c S T j))) → i=k)
    (W : PP) (hW : W ≠ 0) (hw : ∀ i, eval (view a (z i)) W = 0) :
    Fintype.card I ≤ price (Fintype.card v) (TestCost P+W.totalDegree)*(2*(TestCost S+TestCost T)+1) := by
  obtain ⟨o,ho,hor⟩ := choose_origin W hW (fun i => view a (z i))
  let F : Bool → Pol (Unit ⊕ v) := fun j => if j then rename (Sum.inr ∘ a) W else
    (X (.inr (a 1))-C (o 1)) - X (.inl ()) * (X (.inr (a 0))-C (o 0))
  let x (i : I) (_ : Unit) := (z i (a 1)-o 1)/(z i (a 0)-o 0)
  have h := frame (fun p : P => p.val) R (fun z y hr hh => hp z y hr fun p h => hh ⟨p,h⟩) F
    (pairRead a c S T) x z hz (fun i j => ?_) (fun w => ?_) hi
  · simp only [Fintype.card_unit,pow_one] at h
    apply h.trans (Nat.mul_le_mul (price_bound (by simp) ?_) (by gcongr; exact pair_cost ..))
    have d₀ : (F false).totalDegree ≤ 2 := (totalDegree_sub ..).trans (max_le
      ((totalDegree_sub ..).trans (by simp)) ((totalDegree_mul ..).trans (by simp only [totalDegree_X]; have := totalDegree_sub (X (.inr (a 0)) : Pol (Unit ⊕ v)) (C (o 0)); simp at this; omega)))
    have d₁ : (F true).totalDegree ≤ W.totalDegree := totalDegree_rename_le ..
    have d' : cost F ≤ W.totalDegree+2 := by simpa [cost,Fintype.sum_bool] using Nat.add_le_add d₁ d₀
    rw [show cost (fun p : P => p.val) = TestCost P from Finset.sum_attach _ _,add_assoc]; exact Nat.add_le_add_left d' _
  · cases j
    · have hn : z i (a 0)-o 0 ≠ 0 := sub_ne_zero.mpr (hor i)
      simp [F,x,join,hn]
    · simpa [F,eval_rename,Function.comp_def,join,view] using hw i
  · apply finite_read hf S T (fun _ h => h.1)
    apply (pencil o ho (w ())).subset; rintro _ ⟨y,hy,rfl⟩
    exact ⟨by simpa [F,eval_rename,Function.comp_def,join,view] using hy.2 true,by simpa [F,view,join,sub_eq_zero] using hy.2 false⟩

end
end PacketBlock
