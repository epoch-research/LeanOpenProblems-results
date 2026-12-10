import Submission.Proof.FiberSweepPolar

/-! Turn the polar counts into an actual finite exceptional-point list on
the base wall. A final constant offset forbids *all* vertical multiplicities
above three, not only those at the finitely many input marks. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Finset MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false

/-- Monic base chart: the coefficient of the top power of the hidden base
coordinate is nonzero. Other top-degree monomials are allowed. -/
def baseRule {I : Type*} (z : I → Point) {d : ℕ} (hd : 0<d) (q : P4) (hdeg : q.totalDegree≤d)
    (hn : coeff (Finsupp.single 1 d) q ≠ 0) (hz : ∀ j, eval (z j) q=0) : Rule w z 1 d := by
  let c := coeff (Finsupp.single 1 d) q
  let r : P4 := q - C c*X 1^d
  have deg : r.totalDegree ≤ d := (totalDegree_sub ..).trans (max_le hdeg ((totalDegree_mul ..).trans (by simp)))
  have no : coeff (Finsupp.single 1 d) r=0 := by simp [r,c,X_pow_eq_monomial,C_mul_monomial,coeff_monomial]
  have cap : Cap w (2*d-1) r := by
    intro e he; have h := (le_totalDegree he).trans deg
    have ne : e ≠ Finsupp.single 1 d := fun eq => mem_support_iff.mp he (eq ▸ no)
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
    have lt : e 1 < d := by
      by_contra! ge; apply ne; ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]; simp [w]; omega
  exact leading r c hn cap (by change 2*d-1 < d*2; omega) (fun j => by simp [r,hz])

private def triple (F : P4) (x : Point) : Prop :=
  eval x (pderiv 3 F)=0 ∧ eval x (pderiv 3 (pderiv 3 F))=0 ∧ eval x (pderiv 3 (pderiv 3 (pderiv 3 F)))=0

/-- All four constraints are tests on the same polynomial. The chosen
constant may be arbitrarily close to zero; it does not change the partials. -/
theorem avoid_quartic {d h : ℕ} (hd : 0<d) (q : P4) (dq : q.totalDegree≤d) (nq : coeff (Finsupp.single 1 d) q ≠ 0)
    (p : P4) (hp : Cap w h p) {a ε : ℝ} (ha : a≠0) (he : 0<ε) (forbid : Finset ℝ) :
    ∃ b ∈ Set.Ioo 0 ε, b ∉ forbid ∧ ∀ x, eval x q=0 → eval x (force p h a+C b)=0 →
      ¬(eval x (pderiv 3 (force p h a+C b))=0 ∧ eval x (pderiv 3 (pderiv 3 (force p h a+C b)))=0 ∧
        eval x (pderiv 3 (pderiv 3 (pderiv 3 (force p h a+C b))))=0) := by
  let S := {x : Point | eval x q=0 ∧ triple (force p h a) x}
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨T,sub,sz⟩ := Set.Infinite.exists_subset_card_eq inf (d*(h+3)*(h+6)*(h+6)+1)
    have test (j : T) := sub j.property
    have count := derivative_candidates (z := ((↑) : T → Point)) Subtype.val_injective
      (baseRule _ hd q dq nq (fun j => (test j).1)) p hp ha (fun j => (test j).2.1)
      (fun j => (test j).2.2.1) (fun j => (test j).2.2.2)
    rw [Fintype.card_coe,sz] at count; omega
  obtain ⟨b,hb,nb⟩ := (Set.Ioo_infinite he).exists_notMem_finset (forbid ∪ fin.toFinset.image (fun x => -eval x (force p h a)))
  refine ⟨b,hb,fun h => nb (mem_union_left _ h),?_⟩; intro x hx heq jets
  have inS : x ∈ S := ⟨hx,by simpa only [triple,map_add,pderiv_C,add_zero,map_zero] using jets⟩
  exact nb (mem_union_right _ (mem_image.mpr ⟨x,fin.mem_toFinset.mpr inS,by simpa only [map_add,eval_C,add_eq_zero_iff_neg_eq] using heq⟩))

def issues (F : P4) (lo hi : ℝ) (x : Point) : Prop := eval x F=0 ∧ eval x (pderiv 3 F)=0 ∧
  (eval x (pderiv 2 F)=0 ∨ eval x (pderiv 3 (pderiv 3 F))=0 ∨ x 2=lo ∨ x 2=hi)

private theorem finite_pool (S : Set Point) (n : ℕ) (H : ∀ T : Finset Point, ↑T ⊆ S → T.card ≤ n) :
    ∃ E : Finset Point, E.card ≤ n ∧ ∀ x, x ∈ S ↔ x ∈ E := by
  have hf : S.Finite := by
    by_contra inf; obtain ⟨T,h,c⟩ := Set.Infinite.exists_subset_card_eq inf (n+1); have := H T h; omega
  exact ⟨hf.toFinset,H _ (by simp),fun _ => hf.mem_toFinset.symm⟩

/-- Exact finite list of all failure locations for the projection-strand
test, over all windows at once. One may take `h=2L` in the original real
coordinate chart of total degree `L`. No cost per projected crossing. -/
theorem issue_pool {d h : ℕ} (hd : 0<d) (q : P4) (dq : q.totalDegree≤d) (nq : coeff (Finsupp.single 1 d) q ≠ 0)
    (p : P4) (hp : Cap w h p) {a : ℝ} (ha : a≠0) (lo hi : ℝ) :
    ∃ E : Finset Point, E.card ≤ 4*d*(h+10)^3 ∧ ∀ x, x ∈ E ↔ eval x q=0 ∧ issues (force p h a) lo hi x := by
  let F := force p h a
  let core (x : Point) := eval x q=0 ∧ eval x F=0 ∧ eval x (pderiv 3 F)=0
  let T := fun (g : Point → Prop) => {x | core x ∧ g x}
  let n := d*(h+10)^3
  have cover (g : Point → Prop) (cap : ∀ (X : Finset Point), (∀ i : X, core i ∧ g i) → X.card ≤ n) :=
    finite_pool (T g) n (fun X sub => cap X (fun i => sub i.property))
  have bound (B C : ℕ) (hB : B≤h+10) (hC : C≤h+10) : d*(h+10)*B*C ≤ n := by
    dsimp [n]; calc
      _ ≤ d*(h+10)*(h+10)*(h+10) := by gcongr
      _ = _ := by ring
  have sing (X : Finset Point) (H : ∀ i : X, core i ∧ eval i.val (pderiv 2 F)=0) :=
    (singular_count Subtype.val_injective (baseRule _ hd q dq nq (fun i => (H i).1.1)) p hp ha
      (fun i => (H i).1.2.1) (fun i => (H i).2) (fun i => (H i).1.2.2)).trans (bound _ _ (by omega) (by omega))
  obtain ⟨A,ha',ea⟩ := cover (fun x => eval x (pderiv 2 F)=0) (fun X H => by simpa using sing X H)
  have cusp (X : Finset Point) (H : ∀ i : X, core i ∧ eval i.val (pderiv 3 (pderiv 3 F))=0) :=
    (cusp_count Subtype.val_injective (baseRule _ hd q dq nq (fun i => (H i).1.1)) p hp ha
      (fun i => (H i).1.2.1) (fun i => (H i).1.2.2) (fun i => (H i).2)).trans (bound _ _ (by omega) (by omega))
  obtain ⟨B,hb,eb⟩ := cover (fun x => eval x (pderiv 3 (pderiv 3 F))=0) (fun X H => by simpa using cusp X H)
  have face (v : ℝ) (X : Finset Point) (H : ∀ i : X, core i ∧ i.val 2=v) :=
    (face_count Subtype.val_injective (baseRule _ hd q dq nq (fun i => (H i).1.1)) p hp ha
      (fun i => (H i).1.2.1) (fun i => (H i).1.2.2) v (fun i => (H i).2)).trans (bound _ _ (by omega) (by omega))
  obtain ⟨C,hc,ec⟩ := cover (fun x => x 2=lo) (fun X H => by simpa using face lo X H)
  obtain ⟨D,hd',ed⟩ := cover (fun x => x 2=hi) (fun X H => by simpa using face hi X H)
  refine ⟨A∪B∪C∪D,?_,?_⟩
  · have := card_union_le A B; have := card_union_le (A∪B) C; have := card_union_le (A∪B∪C) D
    change _ ≤ 4*d*(h+10)^3; dsimp [n] at *; linarith
  · have logic (q f v u vv a b : Prop) :
        ((((q ∧ f ∧ v) ∧ u) ∨ ((q ∧ f ∧ v) ∧ vv)) ∨ ((q ∧ f ∧ v) ∧ a)) ∨ ((q ∧ f ∧ v) ∧ b) ↔
          q ∧ f ∧ v ∧ (u ∨ vv ∨ a ∨ b) := by tauto
    intro x; rw [mem_union,mem_union,mem_union,←ea x,←eb x,←ec x,←ed x]; exact logic ..

/-- The constant offset can avoid every issue on any prescribed finite list
of base levels. No bound on the size of that input list is needed. -/
theorem forbidden_offsets {h : ℕ} (p : P4) (hp : Cap w h p) {a : ℝ} (ha : a≠0)
    (levels : Finset (ℝ×ℝ)) (lo hi : ℝ) : ∃ B : Finset ℝ, ∀ c ∉ B, ∀ x : Point,
      (x 0,x 1) ∈ levels → ¬issues (force p h a+C c) lo hi x := by
  let F := force p h a
  let P := fun (i : Fin 4) (x : Point) => (![eval x (pderiv 2 F)=0,eval x (pderiv 3 (pderiv 3 F))=0,x 2=lo,x 2=hi] : Fin 4 → Prop) i
  let S (b : ℝ×ℝ) (i : Fin 4) := {x : Point | (x 0,x 1)=b ∧ eval x (pderiv 3 F)=0 ∧ P i x}
  have finite (b : ℝ×ℝ) (i : Fin 4) : (S b i).Finite := by
    by_contra inf
    obtain ⟨X,sub,sz⟩ := Set.Infinite.exists_subset_card_eq inf ((h+8)^2+1)
    have atBase (j : X) := (sub j.property).1
    have tests (j : X) := (sub j.property).2
    have cnt := fixed_candidates (z := ((↑) : X → Point)) Subtype.val_injective (fun j => congrArg Prod.fst (atBase j))
      (fun j => congrArg Prod.snd (atBase j)) p hp ha (fun j => (tests j).1) (by
        fin_cases i
        · exact Or.inl (fun j => (tests j).2)
        · exact Or.inr (Or.inl (fun j => (tests j).2))
        · exact Or.inr (Or.inr ⟨lo,fun j => (tests j).2⟩)
        · exact Or.inr (Or.inr ⟨hi,fun j => (tests j).2⟩))
    rw [Fintype.card_coe,sz] at cnt; omega
  let bad := levels.biUnion fun b => univ.biUnion fun i => (finite b i).toFinset
  refine ⟨bad.image (fun x => -eval x F),?_⟩; rintro c nc x hx ⟨zero,vert,rest⟩
  simp only [map_add,pderiv_C,add_zero,map_zero] at vert rest
  have ex : ∃ i, P i x := by
    rcases rest with r|r|r|r; exact ⟨0,r⟩; exact ⟨1,r⟩; exact ⟨2,r⟩; exact ⟨3,r⟩
  obtain ⟨i,hx'⟩ := ex
  exact nc (mem_image.mpr ⟨x,mem_biUnion.mpr ⟨_,hx,mem_biUnion.mpr ⟨i,mem_univ i,(finite _ i).mem_toFinset.mpr ⟨rfl,vert,hx'⟩⟩⟩,
    by simpa only [map_add,eval_C,add_eq_zero_iff_neg_eq] using zero⟩)

end
end Research104.FiberSweep.Polar
