import Submission.StaticPlanes
import Submission.LiftedQuartic

/-! Connect the split carrier diagrams with actual planar triples and real planes:
four simultaneous unit norms give proper trisecants, while complex planes containing
ordinary lifted points give a nonzero real plane in the section-classification chart. -/

noncomputable section
namespace Erdos104.QuarticCarrier
open Complex ComplexConjugate Matrix Filter MarkGeneric
open scoped Matrix

theorem real_lift (z : ℂ) : lift z (conj z)= ![z^2,conj (z^2), (LiftedQuartic.height z : ℂ)] := by
  funext i; fin_cases i
  · rfl
  · exact (map_pow conj z 2).symm
  · change z^2*(conj z)^2-2*z*conj z = ((LiftedQuartic.height z : ℝ) : ℂ)
    simp only [LiftedQuartic.height,ofReal_sub,ofReal_mul,ofReal_pow,ofReal_ofNat,←Complex.mul_conj]
    ring

/-- Four unit norms and three distinct lifted horizontal coordinates yield a proper real
weight for the secant. -/
theorem branched_weight (z : Fin 3 → ℂ) (c : ℂ) (hu : ∀ i, dist (z i) c=1)
    (hf : ‖z 0+z 1+z 2-c‖=1) (hinj : Function.Injective (fun i ↦ z i^2)) :
    ∃ s : ℂ, s ≠ 0 ∧ 1-s ≠ 0 ∧ lift (z 0) (conj (z 0)) =
      (1-s) • lift (z 1) (conj (z 1)) + s • lift (z 2) (conj (z 2)) := by
  let L := LiftedQuartic.lift
  have h := LiftedQuartic.collinear_of_branched (hu 0) (hu 1) (hu 2) hf
  have hin : Function.Injective (fun i ↦ L (z i)) := fun _ _ hh ↦ hinj (congrArg Prod.fst hh)
  have H : L (z 0) ∈ line[ℝ,L (z 1),L (z 2)] := h.mem_affineSpan_of_mem_of_ne (by simp [L]) (by simp [L]) (by simp [L]) (hin.ne (by decide))
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp H
  have nr : r ≠ 0 := by rintro rfl; exact (hin.ne (by decide : (1:Fin 3) ≠ 0)) (by simpa using hr)
  have nr' : r ≠ 1 := by rintro rfl; exact (hin.ne (by decide : (2:Fin 3) ≠ 0)) (by simpa using hr)
  rw [AffineMap.lineMap_apply_module] at hr
  have he := congrArg Prod.fst hr
  have hh := congrArg Prod.snd hr
  change (1-r) • z 1^2+r • z 2^2 = z 0^2 at he
  simp only [real_smul,ofReal_sub,ofReal_one] at he
  change (1-r)*LiftedQuartic.height (z 1)+r*LiftedQuartic.height (z 2) = LiftedQuartic.height (z 0) at hh
  refine ⟨r,by exact_mod_cast nr, sub_ne_zero.mpr (by exact_mod_cast nr'.symm), ?_⟩
  simp only [real_lift]
  funext i; fin_cases i <;> simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  · exact he.symm
  · simpa using congrArg conj he.symm
  · change ((LiftedQuartic.height (z 0) : ℝ) : ℂ) = (1-r)*(LiftedQuartic.height (z 1) : ℂ)+r*(LiftedQuartic.height (z 2) : ℂ)
    exact_mod_cast hh.symm

/-- A nonzero complex plane gives a nonzero *real* linear condition on the ordinary
spatial lift of each of its real points, in the normalization used in the quartic dichotomy. -/
theorem real_form {P : Fin 3 → ℂ} (hP : P ≠ 0) (H : ℂ) :
    ∃ (r : ℝ) (s : ℂ) (d : ℝ), (r ≠ 0 ∨ s ≠ 0) ∧ ∀ z : ℂ,
      P ⬝ᵥ lift z (conj z) = H → r*LiftedQuartic.height z + 2*(s*z^2).re+d = 0 := by
  let A : ℂ := ⟨((P 0).re+(P 1).re)/2, ((P 0).im-(P 1).im)/2⟩
  let B : ℂ := ⟨((P 0).im+(P 1).im)/2, ((P 1).re-(P 0).re)/2⟩
  by_cases h : (P 2).re ≠ 0 ∨ A ≠ 0
  · refine ⟨(P 2).re,A,-H.re,h, fun z hz ↦ ?_⟩
    rw [real_lift,vec3_dotProduct] at hz
    have eqn := congrArg Complex.re hz
    simp only [Complex.add_re,cons_val,mul_re,conj_re,conj_im,ofReal_re,ofReal_im,mul_zero,sub_zero] at eqn
    simp only [mul_re, A]
    linear_combination eqn
  have hb : (P 2).im ≠ 0 ∨ B ≠ 0 := by
    push Not at h
    by_contra! h'
    have a := Complex.ext_iff.mp h.2
    have b := Complex.ext_iff.mp h'.2
    simp only [A,B,zero_re,zero_im] at a b
    have e0 : P 0 = 0 := by apply Complex.ext <;> simp only [zero_re,zero_im] <;> linarith [a.1,a.2,b.1,b.2]
    have e1 : P 1 = 0 := by apply Complex.ext <;> simp only [zero_re,zero_im] <;> linarith [a.1,a.2,b.1,b.2]
    have e2 : P 2 = 0 := Complex.ext h.1 h'.1
    apply hP; funext i; fin_cases i <;> first | exact e0 | exact e1 | exact e2
  refine ⟨(P 2).im,B,-H.im,hb,fun z hz ↦ ?_⟩
  rw [real_lift,vec3_dotProduct] at hz
  have eqn := congrArg Complex.im hz
  simp only [Complex.add_im,cons_val,mul_im,conj_re,conj_im,ofReal_re,ofReal_im,mul_zero,zero_add] at eqn
  simp only [mul_re, B]
  linear_combination eqn

section Arrays
open Finset
variable {J : ℕ → Type*} [∀ n, Fintype (J n)] {N : ℕ→ℕ} {m : ℕ}

private theorem fibers_conj {z : Sigma J → ℂ} (hf : LinearFibers N z) :
    LinearFibers N (fun e ↦ conj (z e)) := by
  classical
  obtain ⟨K,hK⟩ := hf
  exact ⟨K,fun n a ↦ (card_le_card (monotone_filter_right _ (fun j _ h ↦ by
    simpa using congrArg conj h))).trans (hK n (conj a))⟩

private theorem PairTags.rightLinear {z w : Sigma J → ℂ} (T : PairTags N z w) : LinearFibers N w := by
  classical
  obtain ⟨K,hK⟩ := T.cap; obtain ⟨A,hA⟩ := T.linear
  refine ⟨K*A,fun n a ↦ ?_⟩
  let S := univ.filter (fun j : J n ↦ w ⟨n,j⟩=a)
  let f (j : J n) := z ⟨n,j⟩
  have hf : S.image f ⊆ T.values n := by rintro b hh; obtain ⟨j,_,rfl⟩ := mem_image.mp hh; exact T.memL _
  have cap (b) : (S.filter (fun j ↦ f j=b)).card ≤ K := by
    apply le_trans _ (hK n b a)
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2,(mem_filter.mp (mem_filter.mp hj).1).2⟩
  calc S.card ≤ K*(S.image f).card := card_le_mul_card_image _ _ (fun b _ ↦ cap b)
       _ ≤ K*(A*N n) := Nat.mul_le_mul_left _ ((card_le_card hf).trans (hA n))
       _ = _ := by ring

/-- Real sites at one frame, centered at the constant midpoint of the sign flips. The
properness requirement is on the *lifted* horizontal coordinates, not only on the sites. -/
structure RealFrame (J : ℕ → Type*) (m : ℕ) where
  z : Fin 3 → Sigma J → ℂ
  center : Sigma J → ℂ
  unit : ∀ e i, dist (z i e) (center e) = 1
  fourth : ∀ e, ‖z 0 e+z 1 e+z 2 e-center e‖ = 1
  distinct : ∀ e, Function.Injective (fun i ↦ (z i e)^2)
  coeffs : Fin 3 → Fin m → Fin m → ℕ → ℂ
  nonzero : ∀ i n, ∃ a b, coeffs i a b n ≠ 0
  zero : ∀ i e, evalTable (fun a b ↦ coeffs i a b e.1) (z i e) (conj (z i e)) = 0

private def RealFrame.snap (L : RealFrame J m) : Snapshot (Sigma J) ℂ Sigma.fst m where
  z := L.z
  w := fun i e ↦ conj (L.z i e)
  s := fun e ↦ (branched_weight _ _ (L.unit e) (L.fourth e) (L.distinct e)).choose
  proper := fun e ↦ ⟨(branched_weight _ _ (L.unit e) (L.fourth e) (L.distinct e)).choose_spec.1,
    (branched_weight _ _ (L.unit e) (L.fourth e) (L.distinct e)).choose_spec.2.1⟩
  meet := fun e ↦ (branched_weight _ _ (L.unit e) (L.fourth e) (L.distinct e)).choose_spec.2.2
  coeffs := L.coeffs
  nonzero := L.nonzero
  zero := L.zero

/-- For actual proper ordinary sign-cube frames on bounded carrier equations, one **real**
common plane captures all three roles at all frames on a positive proportion of true marks.
The three unary carrier equations may change with the row and with the frame. -/
theorem real_snapshot_planes {ι : Type*} [Finite ι] (t₀ : ι)
    (hN : Tendsto N atTop atTop) {D : ℕ} (hd : ∀ᶠ n in atTop, N n*N n ≤ D*Fintype.card (J n))
    (L : ι → RealFrame J m) (fixed : ∀ t e, (L t).z 0 e = (L t₀).z 0 e)
    (Z : ∀ t, PairTags N ((L t).z 1) ((L t).z 2)) (za : LinearFibers N ((L t₀).z 0)) :
    ∃ (r : ℕ→ℝ) (s : ℕ→ℂ) (d : ℕ→ℝ) (M : ℕ), (∀ n, r n ≠ 0 ∨ s n ≠ 0) ∧ ∃ᶠ n in atTop,
      Fintype.card (J n) < M * sectionCount J {e | ∀ t i,
        r e.1 * LiftedQuartic.height ((L t).z i e) + 2 * (s e.1 * (L t).z i e ^ 2).re + d e.1 = 0} n := by
  classical
  let F (t) := (L t).snap
  have eq (t) : (F t).point 0=(F t₀).point 0 := by funext e; unfold Snapshot.point; simp only [F,RealFrame.snap,fixed t e]
  have hA (t) : LinearFibers N ((F t).z 0) := by
    change LinearFibers N ((L t).z 0); rw [funext (fixed t)]; exact za
  obtain ⟨P,H,M,hM⟩ := snapshot_planes hN hd F t₀ eq Z hA (fibers_conj za) (fun t ↦ fibers_conj (Z t).rightLinear)
  have forms (n) : ∃ (r : ℝ) (s : ℂ) (d : ℝ), (r≠0 ∨ s≠0) ∧
      ∀ z : ℂ, P n ≠ 0 → P n ⬝ᵥ lift z (conj z) = H n → r*LiftedQuartic.height z+2*(s*z^2).re+d=0 := by
    by_cases hn : P n=0
    · exact ⟨1,0,0,Or.inl one_ne_zero,fun _ h ↦ False.elim (h hn)⟩
    obtain ⟨r,s,d,hs,h⟩ := real_form hn (H n)
    exact ⟨r,s,d,hs,fun z _ he ↦ h z he⟩
  choose r s d hs he using forms
  have mono {S T : Set (Sigma J)} (h : S ⊆ T) (n) : sectionCount J S n ≤ sectionCount J T n :=
    card_le_card (monotone_filter_right _ (fun _ _ hh ↦ h hh))
  refine ⟨r,s,d,M,hs,hM.mono (fun n hn ↦ hn.trans_le (Nat.mul_le_mul_left _ (mono ?_ n)))⟩
  rintro e ⟨h0,h1⟩ t i
  exact he _ _ h0 (h1 t i)

end Arrays
end Erdos104.QuarticCarrier
