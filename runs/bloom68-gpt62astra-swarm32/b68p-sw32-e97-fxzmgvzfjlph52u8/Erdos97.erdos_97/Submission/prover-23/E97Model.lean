import Submission.E97Interface
import Submission.E97Anchors

/-! # A power-separated transverse model -/

open Filter
open scoped Topology
namespace E97D

noncomputable section

private def coef (s : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (-2) / (s * (1 + Real.sqrt (1 - 2 * t^k / s^2)))

private lemma coef_cont {s : ℝ} (hs : s ≠ 0) (k : ℕ) : Continuous (coef s k) := by
  unfold coef
  apply Continuous.div continuous_const
  · fun_prop
  · intro x
    apply mul_ne_zero hs
    positivity

private lemma coef_zero_ne {s : ℝ} (hs : s ≠ 0) {k : ℕ} (hk : k ≠ 0) : coef s k 0 ≠ 0 := by
  simp [coef, hk, hs]

private lemma coef_quad {s : ℝ} (hs : s ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (t^k * coef s k t)^2 / 2 + s * (t^k * coef s k t) + t^k = 0 := by
  let d := fun t : ℝ => 1 - 2 * t^k / s^2
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hd0 : 0 < d 0 := by simp [d,hk]
  filter_upwards [continuousAt_const.eventually_lt (g := d) hd.continuousAt hd0] with t h
  have hsq := Real.sq_sqrt (le_of_lt h)
  let y := Real.sqrt (d t)
  have hy : y^2 = 1 - 2 * t^k / s^2 := hsq
  have hu : t^k * coef s k t = s*(y-1) := by
    change t^k * ((-2) / (s * (1+y))) = _
    rw [mul_div_assoc', div_eq_iff (mul_ne_zero hs (by dsimp [y]; positivity))]
    field_simp [hs] at hy
    nlinarith only [hy]
  rw [hu]
  field_simp [hs] at hy
  nlinarith only [hy]

/-- When the offsets have different orders, their squared-height difference remains supported. -/
private lemma same_support {β : ℝ} (hb : 0 < β) (hb' : β < 1/2) {a b : ℕ}
    (hab : a < b) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h0 : f 0 ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      |β * ((t^a * f t)^2 - (t^b * g t)^2)| < ((t^b * g t) - (t^a * f t))^2/2 := by
  let G (t : ℝ) := t^(b-a) * g t
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hG0 : G 0 = 0 := by simp [G, show b-a ≠ 0 by omega]
  have hs : |β * ((f 0)^2 - (G 0)^2)| < ((G 0) - (f 0))^2 / 2 := by
    rw [hG0, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_sub, neg_sq, abs_of_pos (mul_pos hb (sq_pos_of_ne_zero h0))]
    linarith only [mul_lt_mul_of_pos_right hb' (sq_pos_of_ne_zero h0)]
  have h1 : Continuous (fun t => |β * ((f t)^2-(G t)^2)|) := by fun_prop
  have h2 : Continuous (fun t => ((G t)-(f t))^2/2) := by fun_prop
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    eventually_nhdsWithin_of_eventually_nhds (h1.continuousAt.eventually_lt h2.continuousAt hs)] with t ht h
  change 0 < t at ht
  have he : t^b*g t = t^a*G t := by dsimp [G]; rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab.le]
  rw [he]
  calc
    _ = (t^a)^2 * |β*((f t)^2-(G t)^2)| := by rw [show β * ((t ^ a * f t)^2 - (t ^ a * G t)^2) = (t^a)^2 * (β*((f t)^2-(G t)^2)) by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ < (t^a)^2 * (((G t)-(f t))^2/2) := mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero (pow_ne_zero a ht.ne'))
    _ = _ := by ring

/-- Split the four incidences of every row by powers of a common infinitesimal scale. -/
theorem model_exists {n : ℕ} (seed : Seed n) : Nonempty (Model n) := by
  classical
  obtain ⟨c,hc,_,U,V,hUV,he⟩ := anchor_parameters seed.X seed.g seed.Xinj
  let α := c / (2*(1+c))
  let β := 1 / (2*(1+c))
  have hk : (1+c : ℝ) ≠ 0 := by positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β < 1/2 := by dsimp [β]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsum : α + β = 1/2 := by dsimp [α,β]; field_simp; ring
  let loc : E97Label n → Fin n := Sum.elim id (fun z => seed.dst z.1 z.2)
  let ord : E97Label n → ℕ := Sum.elim (fun _ => n+1) (fun z => z.1.val+1)
  have op (a : E97Label n) : ord a ≠ 0 := by cases a <;> simp [ord]
  let s (i : Fin n) (l : Fin 4) := 2*α*(seed.X (seed.dst i l)-seed.X i)
  have hne (i : Fin n) (l : Fin 4) : s i l ≠ 0 := by
    dsimp [s]; exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (seed.Xinj.ne (seed.no_loop i l)))
  let f : E97Label n → ℝ → ℝ := Sum.elim (fun _ _ => 0) (fun z => coef (s z.1 z.2) (ord (.inr z)))
  have hf (a : E97Label n) : Continuous (f a) := by
    cases a with
    | inl i => exact continuous_const
    | inr z => exact coef_cont (hne z.1 z.2) _
  have f0ne (a : E97Label n) (ha : ord a < n+1) : f a 0 ≠ 0 := by
    cases a with
    | inl i => exact (lt_irrefl _ ha).elim
    | inr z => exact coef_zero_ne (hne z.1 z.2) (op _)
  let v (a : E97Label n) (t : ℝ) := t^(ord a) * f a t
  let x (a : E97Label n) (t : ℝ) := seed.X (loc a) + v a t
  let H (a : E97Label n) (t : ℝ) := U (loc a) - β*(v a t)^2
  have vx (a : E97Label n) : Continuous (v a) := by dsimp [v]; fun_prop
  have cx (a : E97Label n) : Continuous (x a) := continuous_const.add (vx a)
  have cH (a : E97Label n) : Continuous (H a) := continuous_const.sub (continuous_const.mul ((vx a).pow 2))
  have x0 (a : E97Label n) : x a 0 = seed.X (loc a) := by simp [x,v,op]
  have H0 (a : E97Label n) : H a 0 = U (loc a) := by simp [H,v,op]
  have oa (a : E97Label n) : ord a ≤ n+1 := by
    cases a with
    | inl => rfl
    | inr z => change z.1.val+1 ≤ n+1; omega
  have xo (i : Fin n) (t : ℝ) : x (anc i) t = seed.X i := by simp [x,v,f,loc,anc]
  have Ho (i : Fin n) (t : ℝ) : H (anc i) t = U i := by simp [H,v,f,loc,anc]
  have hi (a b : E97Label n) (hj : loc a = loc b) (ho : ord a = ord b) : a = b := by
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl hj
      | inr z => change n+1=z.1.val+1 at ho; omega
    | inr z =>
      cases b with
      | inl j => change z.1.val+1=n+1 at ho; omega
      | inr w =>
        change z.1.val+1 = w.1.val+1 at ho
        change seed.dst z.1 z.2 = seed.dst w.1 w.2 at hj
        have hzw : z.1=w.1 := Fin.ext (by omega)
        rw [← hzw] at hj
        exact congrArg Sum.inr (Prod.ext hzw ((seed.dstinj _ ) hj))
  have hsord (a b : E97Label n) (h : loc a = loc b) (o : ord a < ord b) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, |H b t - H a t| < (x b t - x a t)^2/2 := by
    have hs := same_support hβ hβ' o (hf a) (hf b) (f0ne a (lt_of_lt_of_le o (oa b)))
    filter_upwards [hs] with t ht
    have hv : H b t - H a t = β*((v a t)^2-(v b t)^2) := by dsimp [H]; rw [h]; ring
    have hw : x b t - x a t = v b t - v a t := by dsimp [x]; rw [h]; ring
    rwa [hv, hw]
  have hs (a b : E97Label n) (h : a ≠ b) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, |H b t - H a t| < (x b t - x a t)^2/2 := by
    by_cases hj : loc a = loc b
    · rcases lt_trichotomy (ord a) (ord b) with h'|h'|h'
      · exact hsord a b hj h'
      · exact (h (hi a b hj h')).elim
      · filter_upwards [hsord b a hj.symm h'] with t ht
        rwa [abs_sub_comm, show (x b t-x a t)^2 = (x a t-x b t)^2 by ring]
    · apply eventually_nhdsWithin_of_eventually_nhds
      exact ((cH b).sub (cH a)).abs.continuousAt.eventually_lt (((cx b).sub (cx a)).pow 2 |>.div_const 2 |>.continuousAt) (by change |H b 0 - H a 0| < (x b 0-x a 0)^2/2; simpa only [H0,x0] using hUV _ _ (Ne.symm hj))
  have hd (i : Fin n) (l : Fin 4) : ∀ᶠ t : ℝ in 𝓝 0,
      H (fil i l) t = (V i + t^(ord (fil i l))) + α * (x (fil i l) t - x (anc i) t)^2 := by
    filter_upwards [coef_quad (hne i l) (op (fil i l))] with t ht
    change (v (fil i l) t)^2 / 2 + s i l * v (fil i l) t + t^(ord (fil i l)) = 0 at ht
    rw [xo]; change U (seed.dst i l)-β*(v (fil i l) t)^2 = V i+t^(ord (fil i l))+α*(seed.X (seed.dst i l)+v (fil i l) t-seed.X i)^2
    have hUV' : U (seed.dst i l) - V i = α * (seed.X (seed.dst i l) - seed.X i)^2 := by
      apply he; simpa only [add_comm, mul_comm] using seed.eq_polar i l
    dsimp [s] at ht
    linear_combination hUV' - ht - (v (fil i l) t)^2 * hsum
  have hinv (i : Fin n) (l : Fin 4) (t : ℝ) : H (fil i l) t = H (anc (seed.dst i l)) t - β * (x (fil i l) t-x (anc (seed.dst i l)) t)^2 := by
    rw [Ho,xo]; change U (seed.dst i l) - _ = U (seed.dst i l) - β*(seed.X (seed.dst i l)+v (fil i l) t-seed.X (seed.dst i l))^2
    ring
  have htr (i : Fin n) (l : Fin 4) : ∀ᶠ t : ℝ in 𝓝 0, c*(x (fil i l) t-x (anc i) t)+(x (fil i l) t-x (anc (seed.dst i l)) t) ≠ 0 := by
    apply (show Continuous (fun t => c*(x (fil i l) t-x (anc i) t)+(x (fil i l) t-x (anc (seed.dst i l)) t)) by fun_prop).continuousAt.eventually_ne
    simp only [x0,loc,fil,anc,Sum.elim_inr,Sum.elim_inl,id_eq,sub_self,add_zero]
    exact mul_ne_zero hc.ne' (sub_ne_zero.mpr (seed.Xinj.ne (seed.no_loop i l)))
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ a b, a ≠ b → |H b t - H a t| < (x b t - x a t)^2/2) ∧
      (∀ i l, H (fil i l) t = (V i + t^(ord (fil i l))) + α * (x (fil i l) t - x (anc i) t)^2) ∧
      (∀ i l, c*(x (fil i l) t-x (anc i) t)+(x (fil i l) t-x (anc (seed.dst i l)) t) ≠ 0) := by
    refine Filter.Eventually.and ?_ <| Filter.Eventually.and ?_ ?_
    · refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases h : a=b
      · exact .of_forall fun _ hne => (hne h).elim
      · exact (hs a b h).mono fun _ ht _ => ht
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr fun i => eventually_all.mpr fun l => hd i l)
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr fun i => eventually_all.mpr fun l => htr i l)
  obtain ⟨t,hst,hdt,hrt⟩ := hall.exists
  exact ⟨{c:=c, hc:=hc, x:=fun a => x a t, H:=fun a => H a t, V:=fun i => V i+t^(i.val+1), dst:=seed.dst, support:=hst, direct:=hdt, inverse:=fun i l => hinv i l t, transv:=hrt}⟩

end
end E97D
