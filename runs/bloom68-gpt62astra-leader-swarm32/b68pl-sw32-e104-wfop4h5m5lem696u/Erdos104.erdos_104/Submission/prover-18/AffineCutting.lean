import Submission.CutEnergy
import Submission.CutGeometry
import Submission.TemplateSample

/-! # Weighted real dual cuttings with boundedly many affine sign tests

Finite mixtures of halfspace, strict inequality and equality tests admit
qualitative cuttings for *every* choice of query weights.  This includes
real and complex lines.  Paired with `CutEnergy`, we obtain weak rich-point
energy bounds without using a real or complex Szemerédi–Trotter theorem.
-/

noncomputable section
namespace Erdos104.AffineCutting
open Finset CutEnergy CutGeometry TemplateSample
variable {X Q : Type*} {d t : ℕ}

private lemma temp_count (m d t : ℕ) : Fintype.card (Template d (Fin m × Fin t)) ≤
    ((d+2)*(t+d*2+1)^(d*(d+1)))*(m+1)^(d*(d+1)) := by
  have hh := card_templates (I := Fin m × Fin t) (d := d)
  simp only [Fintype.card_prod, Fintype.card_fin] at hh
  refine hh.trans ?_
  rw [mul_assoc, ← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  nlinarith

/-- `d` real features per label, `t` affine sign tests per query, and an arbitrary
Boolean rule (which may depend on the query). -/
theorem affine_cuts (pos : X → Vec d) (H : Q → Fin t → Vec d →ₗ[ℝ] ℝ) (b : Q → Fin t → ℝ)
    (I : Q → X → Prop) (hsign : ∀ q x y, (∀ j, (H q j (pos x) < b q j ↔ H q j (pos y) < b q j) ∧
       (b q j < H q j (pos x) ↔ b q j < H q j (pos y))) → I q x → I q y) : HasCuts I := by
  classical
  intro ε hε hε'
  let cst := (d+2)*(t+d*2+1)^(d*(d+1))
  obtain ⟨m,hm⟩ := (eventually_schedule (cst:ℝ) ((d+1)*d) (d*(d+1)) hε hε').exists
  let F := Fin m × Fin t
  let Z := Template d F
  let e := Fintype.equivFin Z
  have hzm : (Fintype.card Z : ℝ) ≤ cst * ((m : ℝ)+1)^(d*(d+1)) := by
    exact_mod_cast temp_count m d t
  refine ⟨Fintype.card Z, fun P S μ hμ hμ1 => ?_⟩
  have hne : P.Nonempty := by
    by_contra! he; rw [he, sum_empty] at hμ1; norm_num at hμ1
  let : Nonempty P := (Finset.nonempty_coe_sort).mpr hne
  let R := ∑ x ∈ S, ∑ j, |pos x j|
  have hR (x : S) (j : Fin d) : |pos x j| ≤ R :=
    (single_le_sum (fun i _ => abs_nonneg (pos x i)) (mem_univ j)).trans
      (single_le_sum (fun y _ => sum_nonneg (fun i _ => abs_nonneg (pos y i))) x.2)
  let hlin (s : Fin m → P) (z : F) := H (s z.1) z.2
  let lim (s : Fin m → P) (z : F) := b (s z.1) z.2
  let V (s : Fin m → P) (z : Z) := points (hlin s) (lim s) R z
  let bad (z : Z) (s : Fin m → P) := univ.filter fun q : P => ∃ j, Cross (H q j) (b q j) (V s z)
  have hd (z : Z) (s s' : Fin m → P) (he : ∀ i ∈ requests Prod.fst z, s i = s' i) : bad z s = bad z s' := by
    have he' : V s z = V s' z := by
      apply points_local Prod.fst z
      intro j hj; simp only [hlin,lim,he j.1 hj,and_self]
    simp only [bad, he']
  obtain ⟨s, hs⟩ := exists_sample (fun q : P => μ q) (fun q => hμ q q.2)
    ((sum_coe_sort P μ).trans hμ1) (requests (I := F) Prod.fst) bad hd
    (requests_card Prod.fst) hε.le hε'.le
    ((mul_le_mul_of_nonneg_right hzm (by positivity)).trans_lt hm)
  choose T hTpos hTnc using (fun x : S => template_exists (hlin s) (lim s) (pos x) (hR x))
  let emptyT : Z := ⟨0,fun (i : Fin 0) => i.elim0⟩
  let tag (x : X) := if hx : x∈S then e (T ⟨x,hx⟩) else e emptyT
  have tags {x : X} (hx : x∈S) {j} (h : tag x = j) : T ⟨x,hx⟩ = e.symm j := by
    apply e.injective; simpa only [tag,dif_pos hx,Equiv.apply_symm_apply] using h
  refine ⟨tag,fun j B hB hmix => ?_⟩
  by_cases hB0 : B.Nonempty
  · obtain ⟨u,hu⟩ := hB0
    obtain ⟨x,hx,hxj,_⟩ := (hmix u hu).1
    have hnc := hTnc ⟨x,hx⟩
    rw [tags hx hxj] at hnc
    have hm' : missed s (bad (e.symm j) s) := by
      intro i hi
      obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
      exact hnc (i,k) hk
    have hSub : B.subtype (·∈P) ⊆ bad (e.symm j) s := by
      intro q hq
      have hbq : (q : Q) ∈ B := by simpa using hq
      obtain ⟨⟨x,hx,xt,hix⟩,⟨y,hy,yt,hiy⟩⟩ := hmix q hbq
      have px := hTpos ⟨x,hx⟩
      have py := hTpos ⟨y,hy⟩
      rw [tags hx xt] at px
      rw [tags hy yt] at py
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! Hbad
      exact hiy (hsign q x y (fun k => constant_sign (H q k) (b q k) _ px py (Hbad k)) hix)
    exact (sum_subtype_of_mem μ (fun _ hq => hB hq)).symm.le.trans <|
      (sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => hμ q q.2)).trans (hs _ hm')
  · simpa [not_nonempty_iff_eq_empty.mp hB0] using hε.le

/-- Point on the nonvertical complex line encoded by its slope and intercept. -/
abbrev OnLine (q l : ℂ × ℂ) : Prop := q.1*l.1 + l.2 = q.2

private def features (l : ℂ × ℂ) : Vec 4 := ![l.1.re, l.1.im, l.2.re, l.2.im]

private def tests (q : ℂ × ℂ) : Fin 2 → Vec 4 →ₗ[ℝ] ℝ :=
  ![q.1.re • LinearMap.proj 0 - q.1.im • LinearMap.proj 1 + LinearMap.proj 2,
    q.1.im • LinearMap.proj 0 + q.1.re • LinearMap.proj 1 + LinearMap.proj 3]

private lemma onLine_iff_tests (q l : ℂ × ℂ) : OnLine q l ↔
    ∀ j : Fin 2, tests q j (features l) = ![q.2.re,q.2.im] j := by
  change q.1*l.1+l.2 = q.2 ↔ _
  rw [Complex.ext_iff]
  simp [Fin.forall_fin_two, tests, features, Complex.mul_re, Complex.mul_im, add_comm]

/-- Dual cuttings for complex point-line incidence, with arbitrary real weight on points. -/
theorem complex_line_cuts : HasCuts OnLine := by
  apply affine_cuts features tests (fun q => ![q.2.re,q.2.im])
  intro q x y hs hx
  apply (onLine_iff_tests q y).mpr; intro j
  obtain ⟨hl,hr⟩ := hs j
  have hh := (onLine_iff_tests q x).mp hx j
  exact le_antisymm (le_of_not_gt fun h => (hr.mpr h).ne' hh) (le_of_not_gt fun h => (hl.mpr h).ne hh)

/-- Two different graphs of degree at most one have at most one common point. -/
private theorem line_pair_cap (P : Finset (ℂ × ℂ)) (a b : ℂ × ℂ) (hab : a ≠ b) :
    (P.filter (fun q => OnLine q a ∧ OnLine q b)).card ≤ 1 := by
  classical
  apply card_le_one_iff.mpr
  intro u v hu hv
  obtain ⟨_,hu1,hu2⟩ := mem_filter.mp hu
  obtain ⟨_,hv1,hv2⟩ := mem_filter.mp hv
  unfold OnLine at hu1 hu2 hv1 hv2
  have h1 : (u.1-v.1)*(a.1-b.1) = 0 := by linear_combination hu1-hu2-hv1+hv2
  rcases mul_eq_zero.mp h1 with h|h
  · have h' := sub_eq_zero.mp h
    apply Prod.ext h'
    rw [← hu1, ← hv1, h']
  · apply False.elim (hab (Prod.ext (sub_eq_zero.mp h) ?_))
    rw [sub_eq_zero.mp h] at hu1
    exact add_left_cancel (hu1.trans hu2.symm)

/-- Weak weighted rich-point estimate for complex affine graphs. For every `δ>0`
the intermediate-load points account for at most `δ n²` weighted line pairs.
The occupancy scale, weights, finite line and point sets are all arbitrary. -/
theorem complex_lines {δ : ℝ} (hδ : 0 < δ) : ∃ (R : ℕ) (η : ℝ), 0 < η ∧
    ∀ (S P : Finset (ℂ × ℂ)) (w : ℂ × ℂ → ℝ) (T : ℝ), 0 ≤ T →
    (∀ l ∈ S, 0 ≤ w l ∧ w l ≤ T) →
    let H := fun q => ∑ l ∈ S with OnLine q l, w l
    let n := ∑ l ∈ S, w l
    (∑ q ∈ P with R*T ≤ H q ∧ H q ≤ η*n, H q^2) ≤ δ*n^2 := by
  obtain ⟨R,η,hη,H⟩ := complex_line_cuts.rich_energy 1 hδ
  exact ⟨R,η,hη,fun S P w T hT hw => H S P w T hT hw (fun a _ b _ => line_pair_cap P a b)⟩

end Erdos104.AffineCutting
