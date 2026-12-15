import Submission.J.Line
noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {S : Set (TrioV ι)} {m o : ι}
variable {s k r c : ℝ} {f : FieldV ι} {t : Tune} {u v : Vec ι}

abbrev output (H : Hess ι) (w : Pt) (x : Vec ι) := H w w ⬝ᵥ x
abbrev cubic (H : Hess ι) (u v : Vec ι) (w : Pt) := output H w (pencil u v w)

lemma cub_smul (H : Hess ι) (u v : Vec ι) (w : Pt) (t : ℝ) :
    cubic H u v (t • w) = t^3 * cubic H u v w := by
  have h : pencil u v (t • w) = t • pencil u v w := by
    simp [pencil, smul_add, mul_smul]
  rw [cubic,h,output,map_smul,map_smul,smul_apply,
    smul_dotProduct,smul_dotProduct,dotProduct_smul]
  simp only [cubic,output,smul_eq_mul];ring

lemma an_proj (m : ι) : AnalyticOnNhd ℝ (fun u : Vec ι => u m) Set.univ :=
  (ContinuousLinearMap.proj m : Vec ι →L[ℝ] ℝ).analyticOnNhd _

lemma an_lin (x : Vec ι) : AnalyticOnNhd ℝ (fun u => x ⬝ᵥ u) Set.univ := by
  let L : Vec ι →ₗ[ℝ] ℝ := ⟨⟨_,dotProduct_add x⟩,fun _ _ => dotProduct_smul _ _ _⟩
  exact L.toContinuousLinearMap.analyticOnNhd _

lemma an_out (m : ι) (H : Hess ι) : AnalyticOnNhd ℝ (fun x : Vec ι => output H (dir (x m)) x) Set.univ := by
  let a : Pt := (1,0); let b : Pt := (0,1)
  convert (((an_lin (H a a)).add ((an_proj m).mul (an_lin (H b a)))).add
    (((an_proj m).mul (an_lin (H a b))).add (((an_proj m).pow 2).mul (an_lin (H b b))))) using 1
  funext x
  have hd : dir (x m) = a + x m • b := by simp [a,b,dir]
  simp only [output,hd,map_add,map_smul,add_apply, smul_apply,
    add_dotProduct,smul_dotProduct,Pi.add_apply,Pi.pow_apply,smul_eq_mul];ring


lemma force (hp : Pencils m o S) {H : Hess ι}
    {P : ℝ → ℝ → ℝ} (ha : AnalyticOnNhd ℝ (fun x : Vec ι => P (x m) (output H (dir (x m)) x)) Set.univ)
    (hz : ∀ x ∈ S, ∀ j, den s (x j m) ≠ 0 → P (x j m) (output H (dir (x j m)) (x j)) = 0)
    {x : TrioV ι} (hx : x ∈ S) (hf : Forms m x u v) (b : ℝ) (hb : den s b ≠ 0) :
    P b (cubic H u v (dir b)) = 0 := by
  have hd : AnalyticOnNhd ℝ (fun x : Vec ι => den s (x m)) Set.univ :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul (an_proj m))
  have he := continue_line hp (hd.mul ha) (fun y hy i => by
    by_cases hn : den s (y i m) = 0
    · exact mul_eq_zero.mpr (.inl hn)
    · exact mul_eq_zero.mpr (.inr (hz y hy i hn))) hx hf b
  simp only [proj_slope hp hx hf b] at he; exact (mul_eq_zero.mp he).resolve_left hb

lemma continuous_all {P : ℝ → ℝ} (hc : Continuous P) (s : ℝ)
    (he : ∀ b : ℝ, den s b ≠ 0 → P b = 0) (x : ℝ) : P x = 0 := by
  by_cases hx : den s x = 0
  · refine tendsto_nhds_unique ((hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Set.Ioi x)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    symm; apply he; intro h
    have h0 : s ≠ 0 := fun h0 => by simp [den,h0] at hx
    exact (ne_of_lt hy) (mul_left_cancel₀ h0 (by unfold den at hx h;linarith))
  · exact he x hx

lemma homog {F : Pt → ℝ} {n : ℕ} (hc : Continuous F) (hs : ∀ p t, F (t • p) = t^n * F p)
    (hz : ∀ b, F (dir b) = 0) (p : Pt) : F p = 0 := by
  have hv (a : ℝ) (ha : a ≠ 0) : F (a,p.2) = 0 := by
    have he : (a,p.2) = a • dir (p.2/a) := Prod.ext (mul_one _).symm (mul_div_cancel₀ _ ha).symm
    rw [he,hs,hz,mul_zero]
  by_cases h0 : p.1 = 0
  · have ht : Tendsto (fun x => F (x,p.2)) (𝓝[>] p.1) (𝓝 (F p)) :=
      (hc.tendsto p).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hv x (ne_of_gt (h0 ▸ (show p.1 < x from hx)))).symm
  exact hv _ h0

lemma analytic_cubic (hp : Pencils m o S) {x : TrioV ι} (hx : x ∈ S) (hf : Forms m x u v) (H : Hess ι) :
    AnalyticOnNhd ℝ (fun b => cubic H u v (dir b)) Set.univ := by
  have ha : AnalyticOnNhd ℝ (fun b => pencil u v (dir b)) Set.univ := by
    simp only [pencil,one_smul]
    exact (show AnalyticOnNhd ℝ (fun _ : ℝ => u) Set.univ from analyticOnNhd_const).add (show AnalyticOnNhd ℝ (fun b : ℝ => b • v) Set.univ from analyticOnNhd_id.smul analyticOnNhd_const)
  convert (an_out m H).comp ha (Set.mapsTo_univ _ _) using 1
  ext b; simp only [Function.comp_apply,proj_slope hp hx hf b]

lemma cubic_cont (H : Hess ι) (u v : Vec ι) : Continuous (cubic H u v) := by
  unfold cubic output pencil; fun_prop

private lemma odd_zero (H : Hess ι) (u v : Vec ι) :
    ∃ p : Pt, p ≠ 0 ∧ cubic H u v p = 0 := by
  let X (r : ℝ) : Pt := (Real.cos r,Real.sin r)
  let F : ℝ → ℝ := cubic H u v ∘ X
  have hf := (cubic_cont H u v).comp (show Continuous X by unfold X;fun_prop)
  have hp : F Real.pi = -F 0 := by
    change cubic H u v (X _) = -cubic H u v (X _)
    rw [show X Real.pi = (-1:ℝ) • X 0 by simp [X],cub_smul];norm_num
  have he : (0:ℝ) ∈ Set.range F := by
    rcases le_total (F 0) 0 with h|h
    · exact intermediate_value_univ 0 Real.pi hf ⟨h,by change (0:ℝ) ≤ F Real.pi;linarith⟩
    · exact intermediate_value_univ Real.pi 0 hf ⟨by change F Real.pi ≤ 0;linarith,h⟩
  obtain ⟨x,hx⟩ := he
  refine ⟨X x,?_,hx⟩
  intro hz
  have h1 : Real.cos x = 0 := congrArg Prod.fst hz
  have h2 : Real.sin x = 0 := congrArg Prod.snd hz
  simpa [h1,h2] using Real.sin_sq_add_cos_sq x

lemma an_den (s : ℝ) (m : ι) : AnalyticOnNhd ℝ (fun x : Vec ι => den s (x m)) Set.univ :=
  analyticOnNhd_const.sub (analyticOnNhd_const.mul (an_proj m))

private theorem no_round (hp : Pencils m o S) (H : Hess ι) (hk : k ≠ 0) {q : ℝ} (hq : 0 < q)
    (hr : ∀ x ∈ S, ∀ j, den s (x j m) ≠ 0 → (output H (dir (x j m)) (x j))^2 =
      k^2 * (den s (x j m)^2+(q*x j m)^2)^3) : False := by
  obtain ⟨x,hx⟩ := hp.nz
  obtain ⟨u,v,hf⟩ := forms hp hx
  have he : ∀ p, cubic H u v p ^ 2 - k^2*(raw s p ^2+(q*p.2)^2)^3 = 0 := by
    apply homog (n := 6)
    · have := cubic_cont H u v; unfold raw;fun_prop
    · intro w t
      simp only [cub_smul,raw,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
    refine continuous_all ?_ s ?_
    · have := cubic_cont H u v; unfold raw dir;fun_prop
    intro b hb
    exact force hp (H := H) (P := fun a z => z^2 - k^2 * (den s a^2+(q*a)^2)^3)
      (((an_out m H).pow 2).sub (analyticOnNhd_const.mul (((an_den s m).pow 2).add
        ((analyticOnNhd_const.mul (an_proj m)).pow 2) |>.pow 3)))
      (fun x hx j h => sub_eq_zero.mpr (hr x hx j h)) hx hf b hb
  obtain ⟨p,hp',he'⟩ := odd_zero H u v
  have hz := he p
  rw [he',zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at hz
  have ht := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hk)
  have hv := eq_zero_of_pow_eq_zero ht
  have h0 : q * p.2 = 0 := by nlinarith [sq_nonneg (raw s p)]
  have h2 := (mul_eq_zero.mp h0).resolve_left hq.ne'
  apply hp';apply Prod.ext _ h2
  simpa [raw,h2] using hv

private lemma no_mix (hp : Pencils m o S) (H : Hess ι) (hk : k ≠ 0)
    (he : ∀ x ∈ S, ∀ j, den s (x j m) ≠ 0 → (output H (dir (x j m)) (x j))^2 =
      k^2 * den s (x j m)^6) (hp' : ∀ x ∈ S, ∃ i j, den s (x i m) ≠ 0 ∧ den s (x j m) ≠ 0 ∧
        output H (dir (x i m)) (x i) = k * den s (x i m)^3 ∧
        output H (dir (x j m)) (x j) = -(k * den s (x j m)^3)) : False := by
  obtain ⟨x,hx⟩ := hp.nz
  obtain ⟨u,v,hf⟩ := forms hp hx
  obtain ⟨i,j,hi,hj,hi',hj'⟩ := hp' x hx
  let Q (b : ℝ) := cubic H u v (dir b)
  let R (b : ℝ) := k * den s b ^ 3
  have ha : AnalyticOnNhd ℝ Q Set.univ := analytic_cubic hp hx hf H
  have hb : AnalyticOnNhd ℝ R Set.univ := analyticOnNhd_const.mul
    ((show AnalyticOnNhd ℝ (den s) _ from analyticOnNhd_const.sub
      (analyticOnNhd_const.mul analyticOnNhd_id)).pow 3)
  have h1 : Q (x i m) = R (x i m) := by unfold Q R cubic; rwa [←hf i]
  have h2 : Q (x j m) = -R (x j m) := by unfold Q R cubic; rwa [←hf j]
  have h3 : Q =ᶠ[𝓝 (x i m)] R := by
    have hn : Q (x i m) ≠ - R (x i m) := by
      rw [h1];exact fun h => mul_ne_zero hk (pow_ne_zero 3 hi) (show R (x i m) = 0 by linarith)
    filter_upwards [(ha.continuous.add hb.continuous).continuousAt.eventually_ne (show (Q+R) (x i m) ≠ 0 from fun h => hn (eq_neg_of_add_eq_zero_left h)),
      (show Continuous (den s) by unfold den; fun_prop).continuousAt.eventually_ne hi] with b hb' hden
    apply Or.resolve_right _ (show Q b ≠ -R b from fun h => hb' (add_eq_zero_iff_eq_neg.mpr h))
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have heq := force hp (H := H) (P := fun a z => z^2-k^2*den s a^6)
      (((an_out m H).pow 2).sub (analyticOnNhd_const.mul ((an_den s m).pow 6)))
      (fun x hx j h => sub_eq_zero.mpr (he x hx j h)) hx hf b hden
    exact (sub_eq_zero.mp heq).trans (by unfold R;ring)
  have h4 : Q (x j m) = R (x j m) := ha.eqOn_of_preconnected_of_eventuallyEq hb
    isPreconnected_univ (Set.mem_univ _) h3 (Set.mem_univ _)
  exact mul_ne_zero hk (pow_ne_zero 3 hj) (show R (x j m) = 0 by linarith)

lemma unroll (hp : Pencils m o S) (H : Hess ι) {p : Pt}
    (he : ∀ x ∈ S, ∀ j, den s (x j m) ≠ 0 →
      output H (dir (x j m)) (x j) = c * den s (x j m) * (x j m)^2 * raw s p ^ 2) :
    Identity s c S m p H := by
  intro x hx u v hf
  change ∀ w, cubic H u v w = _
  suffices ∀ w, cubic H u v w - c * raw s w * w.2^2 * raw s p ^ 2 = 0 from fun w => sub_eq_zero.mp (this w)
  apply homog (n := 3)
  · have := cubic_cont H u v; unfold raw;fun_prop
  · intro w t
    simp only [cub_smul,raw,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  refine continuous_all ?_ s ?_
  · have := cubic_cont H u v; unfold raw dir;fun_prop
  intro b hb
  exact force hp (H := H) (P := fun a z => z-c*den s a*a^2*raw s p^2)
    ((an_out m H).sub (((analyticOnNhd_const.mul (an_den s m)).mul ((an_proj m).pow 2)).mul
      analyticOnNhd_const)) (fun x hx j h => sub_eq_zero.mpr (he x hx j h)) hx hf b hb

private lemma no_pole (hp : Pencils m o S) (H : Hess ι) (hs : 0 < s) {A B C y : ℝ}
    (he : ∀ x ∈ S, ∀ j, den s (x j m) ≠ 0 →
      den s (x j m) * output H (dir (x j m)) (x j) = k*(A*(x j m)^4+B*(x j m)^3*den s (x j m)*y+
        C*(x j m)^2*den s (x j m)^2*y^2)) : k*A = 0 := by
  obtain ⟨x,hx⟩ := hp.nz
  obtain ⟨u,v,hf⟩ := forms hp hx
  let P (a z : ℝ) := den s a * z - k*(A*a^4+B*a^3*den s a*y+C*a^2*den s a^2*y^2)
  have ha : AnalyticOnNhd ℝ (fun x : Vec ι => P (x m) (output H (dir (x m)) x)) Set.univ := by
    have hm := an_proj m
    have hd := an_den s m
    exact (hd.mul (an_out m H)).sub (analyticOnNhd_const.mul
      ((((analyticOnNhd_const.mul (hm.pow 4)).add
        (((analyticOnNhd_const.mul (hm.pow 3)).mul hd).mul analyticOnNhd_const))).add
        (((analyticOnNhd_const.mul (hm.pow 2)).mul (hd.pow 2)).mul analyticOnNhd_const)))
  have hz : P (1/s) (cubic H u v (dir (1/s))) = 0 := by
    refine continuous_all (P := fun b => P b (cubic H u v (dir b))) ?_ s
      (fun _ hb => force hp ha (fun x hx j h => sub_eq_zero.mpr (he x hx j h)) hx hf _ hb) _
    have := cubic_cont H u v; unfold P den dir;fun_prop
  have hd : den s (1/s) = 0 := by unfold den;field_simp; ring
  simp only [P,hd,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,zero_sub,neg_eq_zero] at hz
  rw [← mul_assoc] at hz
  exact (mul_eq_zero.mp hz).resolve_right (by positivity)

theorem force_symbol (hp : Pencils m o S) (hs : 0 < s) (ha : Allowed s m S t) :
    ∃ c : ℝ, (c = 0 → k = 0) ∧ ∀ p H, Symbol s m S t k p H → Identity s c S m p H := by
  by_cases hk : k = 0
  · refine ⟨0,fun _ => hk,fun p H he => unroll hp H (fun x hx j hd => ?_)⟩
    rw [output,he _ hx _ hd,hk];ring
  rcases ha with ⟨q,hq,ha⟩|⟨ha,hb⟩|⟨A,B,C,hc,ha⟩
  · refine ⟨1,by simp,fun p H he => False.elim (no_round (s := s) hp H hk hq ?_)⟩
    exact fun x hx j hd => by rw [output,he x hx j hd,mul_pow,ha x hx j p]
  · refine ⟨1,by simp,fun p H he => False.elim (no_mix (s := s) hp H hk ?_ ?_)⟩
    · exact fun x hx j hd => by rw [output,he x hx j hd,mul_pow,ha x hx j p]
    intro x hx
    obtain ⟨i,j,hi,hj,hi',hj'⟩ := hb x hx p
    refine ⟨i,j,hi,hj,?_,?_⟩
    · rw [output,he x hx i hi,hi']
    · rw [output,he x hx j hj,hj',mul_neg]
  · have heq (p H) (he : Symbol s m S t k p H) : k * A = 0 := by
      apply no_pole (B := B) (C := C) (y := raw s p) hp H hs
      intro x hx j hd
      rw [output,he x hx j hd,mul_left_comm,ha x hx j p hd]
    rcases hc with hn|⟨hb,hc⟩
    · exact ⟨1,by simp,fun _ _ he => False.elim (mul_ne_zero hk hn (heq _ _ he))⟩
    refine ⟨k*C,fun h => (mul_eq_zero.mp h).resolve_right hc,fun p H he => unroll hp H ?_⟩
    intro x hx j hd
    have ha0 := (mul_eq_zero.mp (heq _ _ he)).resolve_left hk
    apply mul_left_cancel₀ hd
    rw [output,he x hx j hd,mul_left_comm,ha x hx j p hd,hb,ha0];ring

end Erdos104.J
