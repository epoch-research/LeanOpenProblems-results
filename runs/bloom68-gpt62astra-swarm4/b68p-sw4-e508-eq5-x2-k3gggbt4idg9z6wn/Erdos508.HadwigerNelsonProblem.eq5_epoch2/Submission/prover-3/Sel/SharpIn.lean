import Submission.Sel.SharpOut

/-! A rational family of nearly tangent diamonds. We take `tan(ρ/2)=-t`, rather
than imposing equal tangent gaps: both quadratic leading coefficients remain strictly positive. -/
namespace HNSel.Sharp
open Set Metric Filter ComplexConjugate
open scoped Topology
noncomputable section

def inward (k : ℝ) : ℂ := ⟨-R,k⟩
def J (t : ℝ) : ℂ := ⟨-2/(1+t^2),2*t/(1+t^2)⟩
def turn (t : ℝ) : ℂ := 1+(t:ℂ)*(-2*Complex.I+(t:ℂ)*J t)
@[fun_prop] lemma Jcont : Continuous J := by
  rw [show J = fun t => ((-2/(1+t^2):ℝ):ℂ) + ((2*t/(1+t^2):ℝ):ℂ)*Complex.I by funext t; apply Complex.ext <;> simp only [J,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring]
  fun_prop (disch := intros; positivity)
@[simp] lemma Jzero : J 0 = -2 := by apply Complex.ext <;> norm_num [J]
lemma turn_unit (t : ℝ) : ‖turn t‖=1 := by
  rw [norm_one_iff_sq]; have hh : 0<1+t^2 := by positivity
  norm_num [turn,J,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  field_simp; ring

def nearAngle (k : ℝ) := Real.arctan (-(k+2)/R)+Real.pi/2
lemma nearAngle_open : IsOpenMap nearAngle := by
  apply IsOpenMap.of_nhds_le; intro k
  have H := (Real.hasStrictDerivAt_arctan (-(k+2)/R)).comp k (((hasStrictDerivAt_id k).add_const 2).neg.div_const R) |>.add_const (Real.pi/2)
  apply (H.map_nhds_eq ?_).ge
  apply mul_ne_zero <;> simp [Rpos.ne']; positivity
lemma good_dense (s : Pure) : Dense (s.borderᶜ) := by
  intro x; simp only [Pure.border,compl_compl,closure_union,mem_union]
  by_cases h : x ∈ closure s.neg
  · exact Or.inr h
  · exact Or.inl (subset_closure (s := s.pos) (s.pos_eq ▸ h))
lemma good_open (s : Pure) : IsOpen s.borderᶜ := by rw [Pure.border,compl_compl]; exact s.pos_open.union s.neg_open
lemma choose_k (s : Pure) {W : Set ℝ} (hW : W ∈ 𝓝 0) :
    ∃ k ∈ W, |k|<1/10 ∧ nearAngle k ∉ s.border ∧ nearAngle (-k) ∉ (mirror s).border := by
  let A := nearAngle ⁻¹' s.borderᶜ
  let B := (fun k => nearAngle (-k)) ⁻¹' (mirror s).borderᶜ
  have hA : Dense A := (good_dense s).preimage nearAngle_open
  have hB : Dense B := (good_dense _).preimage (nearAngle_open.comp (Homeomorph.neg ℝ).isOpenMap)
  have ho : IsOpen A := (good_open s).preimage (by unfold nearAngle; fun_prop)
  obtain ⟨k,⟨h₁,h₂⟩,hk,hk'⟩ := (hA.inter_of_isOpen_left hB ho).inter_nhds_nonempty (inter_mem hW (ball_mem_nhds 0 (by norm_num : (0:ℝ)<1/10)))
  exact ⟨k,hk,by simpa [Real.dist_eq] using hk',h₁,h₂⟩

lemma arc_pi (s : Pure) (b : Bool) (x : ℝ) : x+Real.pi ∈ arc s (!b) ↔ x ∈ arc s b := by
  have h : x+sixth+sixth ∈ arc s b ↔ x+sixth ∈ arc s (!b) := by simpa using arc_step s (!b) (x+sixth)
  have H := ((arc_step s b (x+sixth+sixth)).trans (h.trans (arc_step s b x)))
  simpa [show x+sixth+sixth+sixth=x+Real.pi by dsimp [sixth]; ring] using H
lemma mask_neg {s : Pure} {z : ℂ} (hz : z ∈ s.mask) : -z ∈ s.mask := by
  simpa only [← mul_assoc,om_ze,neg_one_mul] using mask_rotate (mask_rotate₂ hz)

def Bdir (k t : ℝ) := inward k + 2*Complex.I-(t:ℂ)*J t
/-- The previously singular middle, using polar angles of `-Bdir` (in the right half-plane). -/
lemma origin_middle {s : Pure} (k : ℝ) (hk : nearAngle k ∉ s.border) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), (t:ℂ)*Bdir k t ∈ s.mask := by
  obtain ⟨b,hb⟩ := pure_of_good hk
  let d (t : ℝ) := -Bdir k t
  have hd : Continuous d := by dsimp [d,Bdir]; fun_prop
  have hre : 0<(d 0).re := by simpa [d,Bdir,inward] using Rpos
  have harg : (d 0).arg = Real.arctan (-(k+2)/R) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
    rw [← Real.arctan_tan h₁ h₂,Complex.tan_arg]; simp [d,Bdir,inward,Complex.add_im,Complex.mul_im,Complex.add_re,Complex.mul_re]
  have ha := (Complex.continuousAt_arg (show d 0 ∈ Complex.slitPlane from Or.inl hre)).tendsto.comp (hd.tendsto 0)
  let z (t : ℝ) := (t:ℂ)*d t
  let γ (t : ℝ) := Real.arccos (‖z t‖/2)
  have hz : Continuous z := by unfold z; fun_prop
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  have γ₀ : γ 0 = Real.pi/2 := by simp [γ,z]
  have hplus : Tendsto (fun t => (d t).arg+γ t) (𝓝 0) (𝓝 (nearAngle k)) := by simpa [Function.comp_def,nearAngle,harg,γ₀] using ha.add (hγ.tendsto 0)
  have hminus : Tendsto (fun t => (d t).arg-γ t) (𝓝 0) (𝓝 (nearAngle k-Real.pi)) := by
    rw [show nearAngle k-Real.pi = (d 0).arg-γ 0 by rw [harg,γ₀,nearAngle]; ring]; exact ha.sub (hγ.tendsto 0)
  have hother : nearAngle k-Real.pi ∈ arc s (!b) := (arc_pi s (!b) _).mp (by simpa using hb)
  have H := ((hplus.eventually ((arc_open s _).mem_nhds hb)).and ((hminus.eventually ((arc_open s _).mem_nhds hother)).and ((hz.norm.tendsto 0).eventually (gt_mem_nhds (show ‖z 0‖ < 2 by simp [z]))))).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [H,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ⟨hp,hm,hr⟩ ht
  have H' := mask_of_arc hp hm
  have eq := polar_sum hr.le
  rw [show (z t).arg = (d t).arg from Complex.arg_real_mul _ ht] at eq
  rw [show phase ((d t).arg+γ t)+phase ((d t).arg-γ t) = z t from eq] at H'
  simpa [z,d] using mask_neg H'

/-- The signed linear part of a circle power. -/
def lin (e : ℝ) (h : ℂ) := h.re + e*R*h.im
lemma lin_add (e : ℝ) (v w : ℂ) (t : ℝ) : lin e (v+(t:ℂ)*w) = lin e v+t*lin e w := by simp [lin,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]; ring
lemma lin_scale (e : ℝ) (w : ℂ) (t : ℝ) : lin e ((t:ℂ)*w)=t*lin e w := by simp [lin,Complex.mul_re,Complex.mul_im]; ring
lemma tangent_positive (e : ℝ) (V : ℂ) {W : ℝ → ℂ} (hc : ContinuousAt W 0)
    (h : 0<lin e V ∨ (lin e V=0 ∧ 0<Complex.normSq V+lin e (W 0))) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0< Complex.normSq ((t:ℂ)*(V+(t:ℂ)*W t)) + lin e ((t:ℂ)*(V+(t:ℂ)*W t)) := by
  let D (t : ℝ) := V+(t:ℂ)*W t
  have hd : ContinuousAt D 0 := by dsimp [D]; fun_prop (disch := assumption)
  have hh : ContinuousAt (fun t => Complex.normSq (D t)+lin e (W t)) 0 := by unfold lin; fun_prop (disch := assumption)
  have h0 : D 0=V := by simp [D]
  have main (t : ℝ) : Complex.normSq ((t:ℂ)*D t)+lin e ((t:ℂ)*D t) = t*(lin e V+t*(Complex.normSq (D t)+lin e (W t))) := by
    rw [map_mul,Complex.normSq_ofReal,lin_scale,show lin e (D t)=_ from lin_add ..]; ring
  simp_rw [show ∀ t : ℝ, V+(t:ℂ)*W t = D t from fun _ => rfl,main]
  rcases h with h|⟨h,h'⟩
  · have H := (continuousAt_const.add (continuousAt_id.mul hh)).tendsto.eventually (lt_mem_nhds (show 0<lin e V+0*(Complex.normSq (D 0)+lin e (W 0)) by simpa using h))
    filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht hp using mul_pos hp ht
  · filter_upwards [(hh.tendsto.eventually (lt_mem_nhds (h0 ▸ h'))).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht hp
    simpa [h] using mul_pos hp (mul_pos hp ht)

lemma out_of_tangent (d : ℂ) (k : ℝ) (A : ℂ) (V : ℂ) (hV : V=conj A*(inward k-2*Complex.I*d))
    (hRe : 0<V.re) (h : ∀ e ∈ ({-1,1}:Set ℝ), 0<lin e V ∨ lin e V=0 ∧ 0<Complex.normSq V+lin e (conj A*(-2)*d)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), let h := (t:ℂ)*(V+(t:ℂ)*(conj A*J t*d)); Out h ∧ 0<h.re := by
  let W (t : ℝ) := conj A*J t*d
  have hW : Continuous W := by dsimp [W]; fun_prop
  have HH (e : ℝ) (he : e ∈ ({-1,1}:Set ℝ)) := tangent_positive e V hW.continuousAt (by simpa [W] using h e he)
  have hre : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), 0<(V+(t:ℂ)*W t).re := (show Continuous (fun t : ℝ => (V+(t:ℂ)*W t).re) by fun_prop).continuousAt.tendsto.eventually (lt_mem_nhds (by simpa using hRe : 0<(V+((0:ℝ):ℂ)*W 0).re))
  filter_upwards [HH (-1) (by simp),HH 1 (by simp),hre.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t h₁ h₂ hh hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [lin,neg_one_mul,neg_mul,one_mul,sub_eq_add_neg,add_assoc] using h₁
  · simpa only [lin,one_mul,add_assoc] using h₂
  · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_pos hp hh

/-- Output of the forward diamond: the tip at `1+t*inward k` is equal-colored to a
point of the curved exterior at `ζ`; all four vertices really lie in the mask. -/
theorem forward {s : Pure} {b : Bool} (hs : Switch s 0 b) {c : ℂ → Fin 3} (hc : ProperThree s.mask c)
    {k : ℝ} (hk : |k|<1/10) (hg : nearAngle k ∉ s.border) {C : Fin 3}
    (hC : ∀ᶠ h in 𝓝 (0:ℂ), Out h → 0<h.re → c (zeta*(1+h))=C) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 1+(t:ℂ)*inward k ∈ s.mask ∧ c (1+(t:ℂ)*inward k)=C := by
  let p (t : ℝ) := 1+(t:ℂ)*inward k
  let D (a d : ℂ) (t : ℝ) := conj a*(inward k-2*Complex.I*d)+(t:ℂ)*(conj a*J t*d)
  let H (a d : ℂ) (t : ℝ) := (t:ℂ)*D a d t
  have eq (a d : ℂ) (ha : a*conj a=1) (h : a=1+d) (t : ℝ) : p t+turn t*d = a*(1+H a d t) := by
    unfold p turn H D; linear_combination (norm := ring_nf) -h - ((t:ℂ)*(inward k-2*Complex.I*d)+(t:ℂ)^2*J t*d)*ha
  have lim (a d : ℂ) : Tendsto (H a d) (𝓝 0) (𝓝 0) := by
    have h : Continuous (H a d) := by dsimp [H,D]; fun_prop
    simpa [H] using h.tendsto 0
  obtain ⟨hk₁,hk₂⟩ := abs_lt.mp hk
  have hL : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), Out (H omega zeta t) ∧ 0<(H omega zeta t).re := by
    apply out_of_tangent _ _ _ _ rfl
    · dsimp [inward]; hex_coords; nlinarith [mul_pos Rpos (show 0<k+1 by linarith)]
    intro e he; simp only [mem_insert_iff,mem_singleton_iff] at he
    rcases he with rfl|rfl
    · right; constructor
      · simp [lin,inward]; hex_coords; ring_nf <;> norm_num <;> ring
      · simp [lin,inward]; hex_coords; ring_nf; norm_num <;> nlinarith [sq_nonneg (k+1),Rsq]
    · left; simp [lin,inward]; hex_coords; nlinarith [mul_pos Rpos (show 0<k+1 by linarith),Rsq]
  have hQ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), Out (H zeta (zeta-1) t) ∧ 0<(H zeta (zeta-1) t).re := by
    apply out_of_tangent _ _ _ _ rfl
    · dsimp [inward]; hex_coords; nlinarith [mul_pos Rpos (show 0<k+3 by linarith)]
    intro e he; simp only [mem_insert_iff,mem_singleton_iff] at he
    rcases he with rfl|rfl
    · left; simp [lin,inward]; hex_coords; nlinarith [mul_pos Rpos (show 0<k+3 by linarith),Rsq]
    · right; constructor
      · simp [lin,inward]; hex_coords; ring_nf <;> norm_num <;> ring
      · simp [lin,inward]; hex_coords; ring_nf; norm_num <;> nlinarith [sq_nonneg k,Rsq]
  have hp₀ : Tendsto (fun t : ℝ => (t:ℂ)*inward k) (𝓝 0) (𝓝 0) := by simpa using (show Continuous (fun t : ℝ => (t:ℂ)*inward k) by fun_prop).tendsto 0
  have hP : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), Inw ((t:ℂ)*inward k) := by
    let N := Complex.normSq (inward k)
    have h₁ : 0<R-R*k := by nlinarith [mul_pos Rpos (show 0<1-k by linarith)]
    have h₂ : 0<R+R*k := by nlinarith [mul_pos Rpos (show 0<1+k by linarith)]
    have HH : Tendsto (fun t : ℝ => t*N) (𝓝 0) (𝓝 0) := by simpa using (show Continuous (fun t : ℝ => t*N) by fun_prop).tendsto 0
    filter_upwards [(HH.eventually (gt_mem_nhds h₁)).filter_mono nhdsWithin_le_nhds,(HH.eventually (gt_mem_nhds h₂)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ha hb ht
    change 0<t at ht; unfold Inw; simp only [map_mul,Complex.normSq_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]; change t*t*N+t*(-R)-R*(t*k)<0 ∧ t*t*N+t*(-R)+R*(t*k)<0
    constructor <;> nlinarith [mul_lt_mul_of_pos_left ha ht,mul_lt_mul_of_pos_left hb ht]
  filter_upwards [hL,hQ,hP,(hp₀.eventually (local_hex hs)).filter_mono nhdsWithin_le_nhds,
    ((lim omega zeta).eventually (local_hex hs)).filter_mono nhdsWithin_le_nhds,
    ((lim zeta (zeta-1)).eventually (local_hex hs)).filter_mono nhdsWithin_le_nhds,
    ((lim zeta (zeta-1)).eventually hC).filter_mono nhdsWithin_le_nhds,origin_middle k hg] with t hl hq hp hpm hlm hqm hcol hbm
  have pM := interior_subset (hpm (Or.inr hp))
  have lM := mask_rotate (interior_subset (hlm (Or.inl hl.1)))
  have qM := mask_rotate₂ (interior_subset (hqm (Or.inl hq.1)))
  have E₁ := eq omega zeta om_conj (by simp [zeta]) t
  have E₂ := eq zeta (zeta-1) ze_conj (by ring) t
  have Eb : p t+turn t*(-1) = (t:ℂ)*Bdir k t := by dsimp [p,turn,Bdir]; ring
  have Eq : p t+(turn t*zeta+turn t*(-1)) = zeta*(1+H zeta (zeta-1) t) := by rw [← E₂]; ring
  refine ⟨pM,?_⟩
  have he := (tilted_diamond.rotate (turn_unit t)).eq_color (p := p t) (U := s.mask) ⟨pM,E₁ ▸ lM,Eb ▸ hbm,Eq ▸ qM⟩ hc
  rw [Eq] at he; exact he.trans (hcol hq.1 hq.2)

end
end HNSel.Sharp
