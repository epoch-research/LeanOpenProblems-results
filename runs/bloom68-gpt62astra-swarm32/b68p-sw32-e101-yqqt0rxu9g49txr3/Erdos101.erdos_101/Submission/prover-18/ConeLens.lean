import FormalConjecturesUtil

/-! Uniform bounds for maps with a positive secant-angle at a fine net of base points.
Used for deterministic extraction of a physically separated rank patch. -/
namespace Erdos101.ConeLens
open scoped InnerProductSpace
open Metric Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A cone condition at good base points, tested against *all* points of the patch. -/
def AngleOn (D G : Set V) (f : V → V) (δ k : ℝ) : Prop :=
  ∀ ⦃a p⦄, a ∈ G → p ∈ D → k ≤ ‖p-a‖ →
    δ * ‖f p-f a‖ * ‖p-a‖ ≤ ⟪f p-f a, p-a⟫_ℝ

/-- A direction within a small relative error of a cone secant still sees a
uniform fraction of the physical displacement. -/
lemma project_of_near {δ t : ℝ} {w d u : V}
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (ht : 0 < t) (hu : ‖u‖=1)
    (hd : ‖d - t • u‖ ≤ (δ/4)*t)
    (hang : δ * ‖w‖ * ‖d‖ ≤ ⟪w,d⟫_ℝ) : (δ/2)*‖w‖ ≤ ⟪w,u⟫_ℝ := by
  have hu' : ‖t • u‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu, mul_one]
  have hnorm := norm_sub_le d (d-t•u)
  simp only [sub_sub_cancel] at hnorm
  rw [hu'] at hnorm
  have hd' : 3*t/4 ≤ ‖d‖ := by nlinarith [mul_nonneg ht.le (sub_nonneg.2 h₁)]
  have hin : ⟪w,d⟫_ℝ ≤ t * ⟪w,u⟫_ℝ + ‖w‖*((δ/4)*t) := by
    have he := real_inner_le_norm w (d-t•u)
    rw [inner_sub_right, real_inner_smul_right] at he
    linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg w)]
  apply (mul_le_mul_iff_right₀ ht).1
  nlinarith [mul_le_mul_of_nonneg_left hd' (mul_nonneg hδ.le (norm_nonneg w))]

lemma length_of_near {δ t : ℝ} {d u : V} (h₁ : δ ≤ 1) (ht : 0 ≤ t) (hu : ‖u‖=1)
    (hd : ‖d - t • u‖ ≤ (δ/4)*t) : t/2 ≤ ‖d‖ := by
  have hh := norm_sub_le d (d-t•u)
  simp only [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one] at hh
  nlinarith [mul_nonneg ht (sub_nonneg.2 h₁)]

/-- Opposite-cone lens: two approximately opposed rank anchors control one target. -/
lemma lens_two {D G : Set V} {f : V → V} {δ k : ℝ} (ha : AngleOn D G f δ k)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) {a b y u : V} (hu : ‖u‖=1)
    (ag : a ∈ G) (bg : b ∈ G) (yd : y ∈ D) {t₁ t₂ : ℝ} (hp : 0 < t₁) (hq : 0 < t₂)
    (hk₁ : k ≤ t₁/2) (hk₂ : k ≤ t₂/2)
    (hy₁ : ‖(y-a) - t₁ • u‖ ≤ (δ/4)*t₁)
    (hy₂ : ‖(y-b) - t₂ • (-u)‖ ≤ (δ/4)*t₂) :
    (δ/2) * ‖f y-f a‖ ≤ ‖f b-f a‖ := by
  have hv : ‖-u‖=1 := by simpa using hu
  have hA := project_of_near hδ h₁ hp hu hy₁
    (ha ag yd (hk₁.trans (length_of_near h₁ hp.le hu hy₁)))
  have hB := project_of_near hδ h₁ hq hv hy₂
    (ha bg yd (hk₂.trans (length_of_near h₁ hq.le hv hy₂)))
  rw [inner_neg_right] at hB
  have hi := real_inner_le_norm (f b-f a) u
  rw [inner_sub_left, hu, mul_one] at hi
  rw [inner_sub_left] at hA hB
  linarith [mul_nonneg (show 0≤δ/2 by linarith) (norm_nonneg (f y-f b))]

/-- Rank net in a closed ball, errors measured in ambient rank units. -/
def Net (G : Set V) (z : V) (r h : ℝ) : Prop :=
  ∀ x, ‖x-z‖ ≤ r → ∃ a ∈ G, ‖x-a‖ ≤ h

/-- The image on the domain part of the ball has a fixed center and a radius bound. -/
def Bound (D : Set V) (f : V → V) (z origin : V) (r M : ℝ) : Prop :=
  ∀ x ∈ D, ‖x-z‖ ≤ r → ‖f x-origin‖ ≤ M

private lemma tangent_norm {γ : ℝ} {n v : V} (hγ : 0 ≤ γ) (hg : γ ≤ 1/4)
    (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) (hperp : ⟪n,v⟫_ℝ = 0) :
    ‖(1-4*γ^2) • n - γ • v‖ ≤ 1-γ^2 := by
  have hg' : γ^2 ≤ 1/16 := by nlinarith [mul_nonneg (show 0≤1/4-γ by linarith) (show 0≤1/4+γ by linarith)]
  have hp := norm_add_sq_real ((1-4*γ^2) • n) (-(γ • v))
  simp only [inner_neg_right, real_inner_smul_left, real_inner_smul_right,hperp,
    mul_zero, neg_zero, norm_neg, norm_smul, Real.norm_eq_abs, hn, hv, mul_one,
    abs_of_nonneg hγ, abs_of_nonneg (show 0≤1-4*γ^2 by linarith), add_zero,
    ←sub_eq_add_neg] at hp
  have hsq : ‖(1-4*γ^2) • n - γ • v‖^2 ≤ (1-γ^2)^2 := by
    nlinarith [mul_nonneg (sq_nonneg γ) (show 0≤5-15*γ^2 by linarith)]
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 hsq

/-- Find one of the two tangential witnesses just inside the current radius. -/
private lemma inner_anchor {G : Set V} {z y n v : V} {r γ : ℝ}
    (hnet : Net G z r (γ^2*r)) (hr : 0 < r) (hg : 0 < γ) (hg' : γ ≤ 1/4)
    (hy1 : r ≤ ‖y-z‖) (hy2 : ‖y-z‖ ≤ (1+γ^2)*r) (hn : ‖n‖=1) (hv : ‖v‖=1)
    (hy : ‖y-z‖ • n = y-z) (hperp : ⟪n,v⟫_ℝ = 0) :
    ∃ a ∈ G, ‖a-z‖ ≤ r ∧ ‖(y-a) - (γ*r) • v‖ ≤ 6*γ^2*r := by
  let p := z + r • ((1-4*γ^2) • n - γ • v)
  have hpr : ‖p-z‖ ≤ r*(1-γ^2) := by
    simp only [p,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (tangent_norm hg.le hg' hn hv hperp) hr.le
  have hpr' : ‖p-z‖ ≤ r := le_trans hpr (by nlinarith [mul_nonneg (sq_nonneg γ) hr.le])
  obtain ⟨a,ha,hpa⟩ := hnet p hpr'
  refine ⟨a,ha,?_,?_⟩
  · have hpa' := norm_sub_le_norm_sub_add_norm_sub a p z
    rw [norm_sub_rev a p] at hpa'
    linarith
  · have heq : (y-a)-(γ*r)•v = (‖y-z‖-r*(1-4*γ^2)) • n + (p-a) := by
      dsimp [p]
      rw [sub_smul,hy]
      module
    rw [heq]
    have hpos : 0 ≤ ‖y-z‖-r*(1-4*γ^2) := by nlinarith [mul_nonneg hr.le (sq_nonneg γ)]
    calc
      _ ≤ ‖(‖y-z‖-r*(1-4*γ^2)) • n‖ + ‖p-a‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos,hn,mul_one]; linarith

/-- Expand a centered oscillation bound by a fixed radius factor. The proof uses two
opposed cones from good points near the tangential chord just inside the old ball. -/
theorem expand {D G : Set V} {f : V → V} {z origin : V} {δ k r M : ℝ}
    (hgD : G ⊆ D) (hang : AngleOn D G f δ k)
    (hperp : ∀ n : V, ‖n‖ = 1 → ∃ v : V, ‖v‖ = 1 ∧ ⟪n,v⟫_ℝ = 0)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hr : 0 < r) (hM : 0 ≤ M)
    (hk : k ≤ (δ/64)*r/2) (net : Net G z r ((δ/64)^2*r))
    (old : Bound D f z origin r M) :
    Bound D f z origin ((1+(δ/64)^2)*r) ((1+4/δ)*M) := by
  intro y hy hyr
  by_cases hsmall : ‖y-z‖ ≤ r
  · have hh : 0≤4/δ := by positivity
    nlinarith [old y hy hsmall,mul_nonneg hh hM]
  have hbig : r ≤ ‖y-z‖ := le_of_lt (lt_of_not_ge hsmall)
  have hnz : ‖y-z‖ ≠ 0 := ne_of_gt (hr.trans_le hbig)
  let n := ‖y-z‖⁻¹ • (y-z)
  have hn : ‖n‖=1 := by simp [n,norm_smul,hnz]
  have hyn : ‖y-z‖ • n = y-z := by simp [n,smul_smul,hnz]
  obtain ⟨v,hv,hpv⟩ := hperp n hn
  have hγ : 0 < δ/64 := by positivity
  have hg : δ/64 ≤ 1/4 := by linarith
  obtain ⟨a,ag,har,hay⟩ := inner_anchor net hr hγ hg hbig hyr hn hv hyn hpv
  have hv' : ‖-v‖=1 := by simpa using hv
  obtain ⟨b,bg,hbr,hby⟩ := inner_anchor net hr hγ hg hbig hyr hn hv' hyn (by simp [hpv])
  have hsmall' : 6*(δ/64)^2*r ≤ (δ/4)*(δ/64*r) := by nlinarith [mul_nonneg (sq_nonneg δ) hr.le]
  have hpos : 0 < δ/64*r := mul_pos hγ hr
  have hangle := lens_two hang hδ h₁ hv ag bg hy hpos hpos hk hk
    (hay.trans hsmall') (hby.trans hsmall')
  have hba := norm_sub_le_norm_sub_add_norm_sub (f b) origin (f a)
  rw [norm_sub_rev origin (f a)] at hba
  have haM := old a (hgD ag) har
  have hbM := old b (hgD bg) hbr
  have hya : ‖f y-f a‖ ≤ 4*M/δ := (le_div_iff₀ hδ).2 (by linarith)
  calc ‖f y-origin‖ ≤ ‖f y-f a‖+‖f a-origin‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by rw [add_mul,one_mul,div_mul_eq_mul_div]; linarith

lemma initial_bound {D G : Set V} {f : V → V} {δ k t : ℝ} {z a b u : V}
    (h : AngleOn D G f δ k) (hδ : 0<δ) (h₁ : δ≤1) (ht : 0<t) (hk : k≤t/2)
    (hu : ‖u‖=1) (ag : a ∈ G) (bg : b ∈ G)
    (ha : ‖(z-t•u)-a‖ ≤ δ*t/16) (hb : ‖(z+t•u)-b‖ ≤ δ*t/16) :
    Bound D f z (f a) (δ*t/16) ((2/δ)*‖f b-f a‖) := by
  intro y hy hdist
  have hya : (y-a)-t•u = (y-z)+((z-t•u)-a) := by abel
  have hyb : (y-b)-t•(-u) = (y-z)+((z+t•u)-b) := by rw [smul_neg]; abel
  have ha' : ‖(y-a)-t•u‖ ≤ δ/4*t := by
    rw [hya]; nlinarith [norm_add_le (y-z) ((z-t•u)-a),mul_nonneg hδ.le ht.le]
  have hb' : ‖(y-b)-t•(-u)‖ ≤ δ/4*t := by
    rw [hyb]; nlinarith [norm_add_le (y-z) ((z+t•u)-b),mul_nonneg hδ.le ht.le]
  have hab := lens_two h hδ h₁ hu ag bg hy ht ht hk hk ha' hb'
  rw [div_mul_eq_mul_div]; exact (le_div_iff₀ hδ).2 (by linarith)

/-- Explicit fixed-factor iteration of the two-anchor cone lens at a fine rank net.
The constants may be poor but do not depend on the number or spacing of sites. -/
theorem local_lens (δ F : ℝ) (hδ : 0<δ) (h₁ : δ≤1) :
    ∃ C > (0:ℝ), ∃ η > (0:ℝ), η ≤ δ/16 ∧
    ∀ {D G : Set V} {f : V → V} {k t : ℝ} (_ : G ⊆ D) (_ : AngleOn D G f δ k)
      (_ : ∀ n : V, ‖n‖ = 1 → ∃ v : V, ‖v‖ = 1 ∧ ⟪n,v⟫_ℝ = 0)
      {z a b u : V}, 0<t → k≤η*t → ‖u‖=1 → a∈G → b∈G →
      ‖(z-t•u)-a‖ ≤ η*t → ‖(z+t•u)-b‖ ≤ η*t → Net G z (F*t) (η*t) →
      Bound D f z (f a) (F*t) (C*‖f b-f a‖) := by
  let γ := δ/64
  let base := 1+γ^2
  let amp := 1+4/δ
  let η := γ^2*δ/32
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hγ₁ : γ ≤ 1/4 := by dsimp [γ]; linarith
  have hγ₂ : γ^2≤γ := by nlinarith [mul_nonneg hγ.le (show 0≤1-γ by linarith)]
  have hbase : 1<base := by dsimp [base]; linarith [sq_pos_of_pos hγ]
  have hamp : 1≤amp := by dsimp [amp]; linarith [show 0 ≤ 4/δ by positivity]
  have hη : 0<η := by dsimp [η]; positivity
  have hη₁ : η≤δ/16 := by dsimp [η]; nlinarith [mul_le_mul_of_nonneg_right hγ₂ hδ.le,
      mul_le_mul_of_nonneg_right hγ₁ hδ.le]
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_ge_atTop (F/(δ/16))).exists
  refine ⟨amp^N*(2/δ), mul_pos (pow_pos (by linarith) _) (by positivity), η,hη,hη₁,?_⟩
  intro D G f k t hgD ha hperp z a b u ht hk hu ag bg hpa hpb hnet
  let R0 := δ*t/16
  let M := (2/δ)*‖f b-f a‖
  have hR : 0<R0 := by dsimp [R0]; positivity
  have hM : 0≤M := by dsimp [M]; positivity
  have hηt : η*t≤R0 := by dsimp [R0]; nlinarith [mul_le_mul_of_nonneg_right hη₁ ht.le]
  have hb0 : Bound D f z (f a) R0 M := initial_bound ha hδ h₁ ht
    (by nlinarith [mul_le_mul_of_nonneg_right h₁ ht.le]) hu ag bg (hpa.trans hηt) (hpb.trans hηt)
  have hrec (j : ℕ) : ∀ y ∈ D, ‖y-z‖ ≤ F*t → ‖y-z‖ ≤ base^j*R0 →
      ‖f y-f a‖ ≤ amp^j*M := by
    induction j with
    | zero => simpa using fun (y:V) (hy:y∈D) (_ : ‖y-z‖≤F*t) => hb0 y hy
    | succ j ih =>
      intro y hyd hyF hyr
      let r := base^j*R0
      have hRr : R0≤r := by dsimp [r]; exact le_mul_of_one_le_left hR.le (one_le_pow₀ hbase.le)
      have hr : 0<r := hR.trans_le hRr
      by_cases hrF : r≤F*t
      · have net' : Net G z r (γ^2*r) := by
          intro p hp
          obtain ⟨q,hg,hq⟩ := hnet p (hp.trans hrF)
          refine ⟨q,hg,hq.trans ?_⟩
          apply le_trans _ (mul_le_mul_of_nonneg_left hRr (sq_nonneg γ))
          dsimp [η,R0]; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg γ) hδ.le) ht.le]
        have hk' : k≤γ*r/2 := by
          calc k ≤ η*t := hk
               _ ≤ γ*R0/2 := by
                 dsimp [η,R0]
                 nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ₂ hδ.le) ht.le]
               _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hRr hγ.le]
        have hex := expand hgD ha hperp hδ h₁ hr (mul_nonneg (pow_nonneg (by linarith : 0≤amp) _) hM)
          hk' net' (fun q hq hqr => ih q hq (hqr.trans hrF) hqr)
        have he' := hex y hyd (by simpa only [r,base,pow_succ,mul_left_comm,mul_assoc,mul_comm] using hyr)
        simpa only [amp,pow_succ,mul_comm,mul_left_comm,mul_assoc] using he'
      · have hbnd := ih y hyd hyF (hyF.trans (le_of_not_ge hrF))
        exact hbnd.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hamp (Nat.le_succ _)) hM)
  intro y hy hyr
  have hF : F ≤ base^N*(δ/16) := (div_le_iff₀ (by positivity)).1 hN
  have hyN : ‖y-z‖ ≤ base^N*R0 := by apply le_trans hyr; dsimp [R0]; nlinarith [mul_le_mul_of_nonneg_right hF ht.le]
  simpa only [M,mul_assoc] using hrec N y hy hyr hyN

/-- A monotone endpoint cannot be physically too close after a transverse test probe. -/
lemma transfer_monotone {δ τ : ℝ} {a b d u : V} (_hδ : 0<δ) (h₁ : δ≤1)
    (hτ : 0<τ) (hu : ‖u‖=1) (hcon : δ/2*‖a‖ ≤ ⟪a,u⟫_ℝ)
    (hdir : ‖d-τ•u‖ ≤ δ/4*τ) (hmon : 0≤⟪b-a,d⟫_ℝ) : δ/8*‖a‖ ≤ ‖b‖ := by
  have he := real_inner_le_norm a (τ•u-d)
  rw [inner_sub_right,real_inner_smul_right,norm_sub_rev (τ•u) d] at he
  have hlow : δ/4*τ*‖a‖ ≤ ⟪a,d⟫_ℝ := by
    nlinarith [mul_le_mul_of_nonneg_left hcon hτ.le,
      mul_le_mul_of_nonneg_left hdir (norm_nonneg a)]
  have hup : ‖d‖ ≤ 2*τ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub d (τ•u) 0
    simp only [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hτ,hu,mul_one] at hh
    nlinarith [mul_le_mul_of_nonneg_right h₁ hτ.le]
  rw [inner_sub_left] at hmon
  apply (mul_le_mul_iff_right₀ hτ).1
  nlinarith [real_inner_le_norm b d,mul_le_mul_of_nonneg_left hup (norm_nonneg b)]

/-- If the rank `b` of a physical point `w` lies far outside the patch, its distance
from the central fourfold dominates the *entire* local image oscillation. Thus a
physical disk centered at that fourfold pulls into the rank ball. The monotone
point `(b,w)` need not coincide with a chosen inverse selector on target ties. -/
theorem physical_disk (δ : ℝ) (hδ : 0<δ) (h₁ : δ≤1) :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ), η ≤ δ/16 ∧
    ∀ {D G : Set V} {f : V → V} {k t : ℝ} {z a b w : V},
      G ⊆ D → AngleOn D G f δ k →
      (∀ n : V, ‖n‖=1 → ∃ v : V, ‖v‖=1 ∧ ⟪n,v⟫_ℝ=0) →
      0<t → k≤η*t → a∈G → ‖z-a‖ ≤ η*t → Net G z (64*t) (η*t) →
      (∀ q∈G, 0 ≤ ⟪w-f q,b-q⟫_ℝ) → 16*t ≤ ‖b-z‖ →
      ∀ y∈D, ‖y-z‖≤40*t → c*‖f y-f a‖ ≤ ‖w-f a‖ := by
  obtain ⟨C,hC,η,hη,hη₁,main⟩ := local_lens (V:=V) δ 50 hδ h₁
  refine ⟨(δ/8)/C,by positivity,η,hη,hη₁,?_⟩
  intro D G f k t z a b w hgD hang hp ht hk ag hza hnet hmon hb y hyd hy
  let B := ‖b-z‖
  have hB : 0<B := by dsimp [B]; linarith
  let u := B⁻¹ • (b-z)
  have hu : ‖u‖=1 := by simp [u,norm_smul,← show B=‖b-z‖ from rfl,abs_of_pos hB,hB.ne']
  have huB : B • u = b-z := by simp [u,smul_smul,hB.ne']
  obtain ⟨q,qg,hq⟩ := hnet (z+(2*t)•u) (by
    simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤2*t),hu,mul_one]; linarith)
  let mid := z + t•u
  have hnet' : Net G mid (50*t) (η*t) := by
    intro p hp'
    apply hnet
    have hh := norm_sub_le_norm_sub_add_norm_sub p mid z
    simp only [mid,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hu,mul_one] at hh
    dsimp [mid] at hp'
    linarith
  have hpa : ‖(mid-t•u)-a‖≤η*t := by simpa [mid] using hza
  have hqb : ‖(mid+t•u)-q‖≤η*t := by
    have htmp : mid+t•u=z+(2*t)•u := by dsimp [mid]; module
    rw [htmp]; exact hq
  have hlens := main hgD hang hp ht hk hu ag qg hpa hqb hnet'
  have hmy : ‖y-mid‖ ≤ 50*t := by
    have hh := norm_sub_le_norm_sub_add_norm_sub y z mid
    rw [norm_sub_rev z mid] at hh
    simp only [mid,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hu,mul_one] at hh
    dsimp [mid]; linarith
  have hsmall : η*t ≤ (δ/16)*t := mul_le_mul_of_nonneg_right hη₁ ht.le
  have hqnear : ‖(q-a)-(2*t)•u‖ ≤ δ/4*(2*t) := by
    have heq : (q-a)-(2*t)•u = (z-a)+(q-(z+(2*t)•u)) := by abel
    rw [heq]
    have hh := norm_add_le (z-a) (q-(z+(2*t)•u))
    rw [norm_sub_rev q (z+(2*t)•u)] at hh
    nlinarith [mul_nonneg hδ.le ht.le]
  have hkt : k ≤ 2*t/2 := by nlinarith [mul_le_mul_of_nonneg_right h₁ ht.le]
  have h2t : 0 < 2*t := by positivity
  have hcone := project_of_near hδ h₁ h2t hu hqnear (hang ag (hgD qg)
    (hkt.trans (length_of_near h₁ h2t.le hu hqnear)))
  have hτ : 0 < B-2*t := by dsimp [B]; linarith
  have hnear : ‖(b-q)-(B-2*t)•u‖ ≤ δ/4*(B-2*t) := by
    have heq : (b-q)-(B-2*t)•u = (z+(2*t)•u)-q := by rw [sub_smul,huB]; abel
    rw [heq]
    apply hq.trans
    have hBt : 16*t≤B := hb
    nlinarith [mul_le_mul_of_nonneg_left hBt hδ.le,mul_nonneg hδ.le ht.le]
  have hm := hmon q qg
  have hdiff : w-f q = (w-f a)-(f q-f a) := by abel
  rw [hdiff] at hm
  have tr := transfer_monotone hδ h₁ hτ hu hcone hnear hm
  have hy' := hlens y hyd hmy
  calc
    (δ/8/C)*‖f y-f a‖ ≤ (δ/8/C)*(C*‖f q-f a‖) := by gcongr
    _ = δ/8 * ‖f q-f a‖ := by field_simp
    _ ≤ _ := tr

/-- The perpendicular-direction hypothesis is automatic in the concrete real plane. -/
theorem plane_perp (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖=1) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖=1 ∧ ⟪u,v⟫_ℝ=0 := by
  use !₂[-u 1, u 0]
  constructor
  · rw [←hu,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two,add_comm]
  · simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

#print axioms physical_disk
end Erdos101.ConeLens
