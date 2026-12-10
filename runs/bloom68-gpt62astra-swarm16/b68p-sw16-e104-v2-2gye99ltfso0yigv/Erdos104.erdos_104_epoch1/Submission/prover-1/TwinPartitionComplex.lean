import Submission.TwinPartitionNames

/-! # Plane partition: TwinPartitionComplex -/
noncomputable section
namespace Erdos104.TwinNames
open Polar MvPolynomial TwinBranch TwinPlane TwinPartitionVisits
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
def HamPort := ∀ {n K : ℕ}, 0<K → K≤n → ∃ r:ℕ, 0<r ∧ r^2 ≤ 4*(n/K) ∧
    ∀ A : Finset Plane, A.card ≤ n → Nonempty (RawCut A K r)
theorem layout (ham : HamPort) {n K : ℕ} (hK : 0<K) (hKn : K≤n)
    (A B : Finset Plane) (ha : A.card ≤ n) (hb : B.card ≤ n) : Nonempty (Layout A B n K layoutFactor) := by
  obtain ⟨r,hr,hs,h⟩ := ham hK hKn
  exact layout_of_cuts hr hs hK A B ha hb (h A ha).some (h B hb).some
abbrev rp (z : ℂ) : Plane := ![z.re,z.im]
lemma rp_inj : Function.Injective rp := fun _ _ h => Complex.ext (congrFun h 0) (congrFun h 1)
lemma unit_rp {x q : ℂ} (h : dist q x = 1) : TwinBranch.D (rp x) (rp q) = 1 := by
  rw [dist_eq_norm] at h
  have hh := Complex.sq_norm (q-x)
  rw [h,one_pow] at hh
  simpa only [D,rp,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,pow_two] using hh.symm
theorem proper_of_bars {a b c c' q q' : ℂ} (hac : a ≠ c) (had : a ≠ c') (hbc : b ≠ c) (hbd : b ≠ c')
    (qa : dist q a=1) (qb : dist q b=1) (qc : dist q c=1) (qa' : dist q' a=1) (qb' : dist q' b=1)
    (qc' : dist q' c'=1) (he : q'=a+b-q) :
    ∃ s : Branch, Admitted (rp c) (rp c') s (rp a) ∧ rp b = g (rp c) (rp c') s (rp a) := by
  apply realFits_iff.mp
  refine ⟨⟨rp q,rp q',(cartesian_star_iff ..).mpr ⟨unit_rp qa,unit_rp qb,unit_rp qc,unit_rp qa',
      unit_rp qb',unit_rp qc',?_⟩⟩,rp_inj.ne hac,rp_inj.ne had,rp_inj.ne hbc,rp_inj.ne hbd⟩
  have hh : q+q'=a+b := by rw [he]; abel
  intro i; fin_cases i
  · exact congrArg Complex.re hh
  · exact congrArg Complex.im hh
private def code {δ : Type*} (S : Finset δ) (v : δ) : ℕ :=
  if h : v ∈ S then (S.equivFin ⟨v,h⟩).val else S.card
private lemma code_inj {δ : Type*} (S : Finset δ) : Set.InjOn (code S) ↑S := by
  intro x hx y hy he
  change x∈S at hx; change y∈S at hy
  simp only [code,hx,hy, ↓reduceDIte] at he
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext he))
private def number (A : Finset ℂ) (l : Plane → Finset Plane) : ℂ → ℕ :=
  let S := (A.image rp).image l
  code S ∘ l ∘ rp
private lemma number_width (A : Finset ℂ) (l : Plane → Finset Plane) {K : ℕ}
    (h : ∀ v, ((A.image rp).filter (fun y => l y=v)).card ≤ K) (v : ℕ) :
    (A.filter (fun x => number A l x = v)).card ≤ K := by
  let T := A.filter (fun x => number A l x = v)
  rcases T.eq_empty_or_nonempty with h0|⟨x,hx⟩
  · change T.card ≤ K; simp [h0]
  obtain ⟨hx0,hx1⟩ := Finset.mem_filter.mp hx
  refine (Finset.card_le_card_of_injOn rp ?_ rp_inj.injOn).trans (h (l (rp x)))
  intro y hy; obtain ⟨hy0,hy1⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy0,?_⟩
  exact code_inj ((A.image rp).image l) (Finset.mem_image_of_mem l (Finset.mem_image_of_mem rp hy0))
    (Finset.mem_image_of_mem l (Finset.mem_image_of_mem rp hx0)) (hy1.trans hx1.symm)
private lemma number_card (A : Finset ℂ) (l : Plane → Finset Plane) :
    (A.image (number A l)).card ≤ ((A.image rp).image l).card := by
  rw [Finset.image_image]
  exact image_code (v := l ∘ rp) (code ((A.image rp).image l)) fun _ _ => rfl
structure Numbered {E : Type*} (T : Finset E) (a b c : E → ℂ) (n K J : ℕ) where
  l : ℂ → ℕ
  s : ℂ → ℕ
  wa : ∀ u, ((T.image a).filter (fun z => l z=u)).card ≤ K
  wb : ∀ u, ((T.image b).filter (fun z => s z=u)).card ≤ K
  na : ((T.image a).image l).card*K ≤ J*n
  nb : ((T.image b).image s).card*K ≤ J*n
  visits : ∀ v, ((T.filter (fun e => c e = v)).image (fun e => (l (a e),s (b e)))).card*K ≤ J*n
theorem complex_names (ham : HamPort) {E : Type*} (T : Finset E) (a b c q q' : E → ℂ)
    (x : ℂ → ℂ) {n K : ℕ} (hK : 0<K) (hKn : K≤n) (ha : (T.image a).card≤n) (hb : (T.image b).card≤n)
    (marks : ∀ e ∈ T, a e ≠ c e ∧ a e ≠ x (c e) ∧ b e ≠ c e ∧ b e ≠ x (c e) ∧
      dist (q e) (a e) = 1 ∧ dist (q e) (b e) = 1 ∧ dist (q e) (c e) = 1 ∧
      dist (q' e) (a e) = 1 ∧ dist (q' e) (b e) = 1 ∧ dist (q' e) (x (c e)) = 1 ∧ q' e=a e+b e-q e) :
    Nonempty (Numbered T a b c n K layoutFactor) := by
  let A := T.image a; let B := T.image b
  obtain ⟨d⟩ := layout ham hK hKn (A.image rp) (B.image rp) (Finset.card_image_le.trans ha)
    (Finset.card_image_le.trans hb)
  refine ⟨⟨number A d.left,number B d.right,number_width _ _ d.leftWidth,number_width _ _ d.rightWidth,
    (Nat.mul_le_mul_right K (number_card ..)).trans d.leftParts,
    (Nat.mul_le_mul_right K (number_card ..)).trans d.rightParts,?_⟩⟩
  intro v
  let U := T.filter (fun e => c e=v)
  have adm : ProperEdges U (rp ∘ a) (rp ∘ b) (rp v) (rp (x v)) := by
    intro e he
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨ac,ax,bc,bx,qa,qb,qc,ua,ub,uc,hh⟩ := marks e he
    exact hv ▸ proper_of_bars ac ax bc bx qa qb qc ua ub uc hh
  have h := d.marked U (rp ∘ a) (rp ∘ b) (rp v) (rp (x v))
    (fun e he => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem a (Finset.mem_filter.mp he).1))
    (fun e he => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem b (Finset.mem_filter.mp he).1)) adm
  apply (Nat.mul_le_mul_right K ?_).trans h
  exact image_code (v := fun e => (d.left (rp (a e)),d.right (rp (b e))))
    (Prod.map (code ((A.image rp).image d.left)) (code ((B.image rp).image d.right))) (fun _ _ => rfl)
end Erdos104.TwinNames
