import Mathlib

/-! Real arithmetic of the all-rank three-matching spectral certificate. -/
namespace K3Flags
noncomputable section

def p (r : ℝ) : ℝ := r / (2*r+1)
def l (r : ℝ) : ℝ := (r-1) / (2*(2*r+1))
def b (r : ℝ) : ℝ := (r-1)*(r-2) / (2*(2*r+1)*(2*r-1))
def C (r : ℝ) : ℝ := (p r - b r) * (p r + l r) / (l r)^2
def S (r : ℝ) : ℝ := (5*r+1)/(3*(3*r+1))
def T (r : ℝ) : ℝ := 1/(3*(1-p r))
def M (r A : ℝ) : ℝ := A - (A-1/3)/(p r)
def U (r A m : ℝ) : ℝ := (p r+b r)*A + (-p r+3*b r+C r*l r)*m
  - (1+b r)*(A+m)^2 + C r*(1-l r)*m^2

private theorem quad {s t x k v w : ℝ} (hk : 0 ≤ k) (hs : s < x) (ht : x ≤ t)
    (h₀ : k*s^2+v*s+w ≤ 0) (h₁ : k*t^2+v*t+w < 0) : k*x^2+v*x+w < 0 := by
  by_cases h : k*(x+s)+v < 0
  · nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hs) h, h₀]
  · have e : 0 ≤ k*(t+x)+v := by nlinarith only [not_lt.mp h, mul_nonneg hk (sub_nonneg.mpr (hs.le.trans ht))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) e, h₁]

private theorem quadratic_endpoint (r : ℝ) :
    ∃ v w : ℝ, ∀ t : ℝ, U r t (M r t) =
      (C r*(1-l r)*(1-1/p r)^2-(1+b r)*(2-1/p r)^2)*t^2+v*t+w := by
  let c : ℝ := (1/3) / p r
  let d : ℝ := 1-1/p r
  let e : ℝ := -p r+3*b r+C r*l r
  refine ⟨(p r+b r)+e*d-2*(1+b r)*(1+d)*c+2*C r*(1-l r)*d*c,
    e*c-(1+b r)*c^2+C r*(1-l r)*c^2, ?_⟩
  intro t; dsimp [U,M,c,d,e]; ring

private theorem quadratic_m (r A : ℝ) : ∃ v w : ℝ, ∀ t : ℝ, U r A t =
    (C r*(1-l r)-(1+b r))*t^2+v*t+w := by
  refine ⟨-p r+3*b r+C r*l r-2*(1+b r)*A,(p r+b r)*A-(1+b r)*A^2,?_⟩
  intro t; unfold U; ring

private theorem consts {r : ℝ} (hr : 2 ≤ r) :
  0 < p r ∧ p r < 1 ∧ 0 < l r ∧ 0 ≤ b r ∧ p r - b r - l r > 0 ∧
  3 < C r ∧ l r < 1/4 ∧ b r < 1/8 ∧ 0 < S r ∧ S r < T r ∧
  (p r+b r)/(1+b r) < S r := by
  obtain ⟨q,hq,rfl⟩ := (show ∃ q : ℝ, 0 ≤ q ∧ r = 2+q from ⟨r-2,sub_nonneg.mpr hr,by ring⟩)
  have hD : (0:ℝ) < 2*(2+q)+1 := by positivity
  have hD' : (0:ℝ) < 2*(2+q)-1 := by linarith
  have hE : (0:ℝ) < 2+q-1 := by linarith
  have hP : 0 < p (2+q) := by unfold p; positivity
  have hL : 0 < l (2+q) := by unfold l; positivity
  have hB : 0 ≤ b (2+q) := by unfold b; apply div_nonneg <;> positivity
  have hp1 : p (2+q) < 1 := by unfold p; rw [div_lt_iff₀ hD]; linarith
  have hd2 : 0 < 3*(3*(2+q)+1) := by positivity
  have hB' : 0 < 1+b (2+q) := by linarith
  have hm : (0:ℝ) < 3*(1-p (2+q)) := by linarith
  have hpl : l (2+q) < p (2+q) / 2 := by unfold l p; field_simp; linarith
  have hs : 0 < p (2+q)-b (2+q)-l (2+q) := by
    unfold p b l; field_simp; ring_nf; positivity
  have hbig : 3 < C (2+q) := by
    unfold C; rw [lt_div_iff₀ (sq_pos_of_pos hL)]
    have hpos : 0 < p (2+q)+l (2+q) := by linarith
    nlinarith only [mul_pos hs hpos, mul_pos (show 0 < p (2+q)-2*l (2+q) by linarith) hL]
  have hl4 : l (2+q) < 1/4 := by unfold l; field_simp; linarith
  have hb8 : b (2+q) < 1/8 := by unfold b; field_simp; apply sub_pos.mp; ring_nf; positivity
  have hS : 0 < S (2+q) := by unfold S; positivity
  have hST : S (2+q) < T (2+q) := by
    unfold S T; rw [div_lt_div_iff₀ hd2 hm]; unfold p; field_simp; apply sub_pos.mp; ring_nf; positivity
  refine ⟨hP,hp1,hL,hB,hs,hbig,hl4,hb8,hS,hST,?_⟩
  unfold S; rw [div_lt_div_iff₀ hB' hd2]; unfold b p; field_simp; apply sub_pos.mp; ring_nf; positivity

/-- Scalar conclusion from the flag dual and the elementary deficit bounds. -/
theorem upper_of_dual {r A m a d : ℝ} (hr : 2 ≤ r) (hm : 0 ≤ m) (hm' : m ≤ M r A)
    (ha : a ≤ m) (hd : 0 ≤ d)
    (hdual : 0 ≤ (p r+b r)*A+(p r+2*b r)*m+(-2*p r+b r+C r*l r)*a+
        (1-C r)*d-(1+b r)*(A+m)^2+C r*(1-l r)*m^2) : A ≤ S r := by
  rcases consts hr with ⟨hp,hp',hl,hb,hs,hC,hl4,hb8,hS,hST,hreg⟩
  have h₀ : 0 < 1+b r := by linarith
  have he : 0 < -2*p r+b r+C r*l r := by
    have heq : -2*p r+b r+C r*l r = p r*(p r-b r-l r)/l r := by
      unfold C; field_simp; ring
    rw [heq]; positivity
  have hU : 0 ≤ U r A m := by
    unfold U; nlinarith only [hdual, mul_nonneg he.le (sub_nonneg.mpr ha),
      mul_nonneg (show 0 ≤ C r-1 by linarith) hd]
  have convex : 0 < C r*(1-l r)-(1+b r) := by
    nlinarith only [mul_pos (sub_pos.mpr hC) (show 0 < 1-l r by linarith), hl4,hb8]
  have hα : A ≤ T r := by
    have := le_trans hm hm'; unfold T; rw [le_div_iff₀ (by linarith : 0 < 3*(1-p r))]
    unfold M at this; field_simp at this; nlinarith only [this]
  by_contra! hn
  have neg₀ {t : ℝ} (ht : S r ≤ t) : U r t 0 < 0 := by
    have hR : p r+b r < (1+b r)*t := by
      have hR := (div_lt_iff₀ h₀).mp (hreg.trans_le ht); linarith
    unfold U; nlinarith only [mul_neg_of_pos_of_neg (hS.trans_le ht) (sub_neg.mpr hR)]
  have hMS : U r (S r) (M r (S r)) = 0 := by
    obtain ⟨q,hq,rfl⟩ := (show ∃ q : ℝ, 0 ≤ q ∧ r = 2+q from ⟨r-2,sub_nonneg.mpr hr,by ring⟩)
    have h : (2:ℝ)+q-1 ≠ 0 := by linarith
    have h' : (2:ℝ)*(2+q)-1 ≠ 0 := by linarith
    unfold U M C S b l p
    field_simp; ring
  have hMT : M r (T r) = 0 := by
    unfold M T; field_simp [ne_of_gt (sub_pos.mpr hp')]; ring
  have hq : 0 ≤ C r*(1-l r)*(1-1/p r)^2-(1+b r)*(2-1/p r)^2 := by
    have hr' : 0 < r := by linarith
    have e₁ : 1-1/p r = -(r+1)/r := by unfold p; field_simp; ring
    have e₂ : 2-1/p r = -1/r := by unfold p; field_simp; ring
    rw [e₁,e₂,div_pow,div_pow,sub_nonneg,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right (sq_pos_of_pos hr')]
    have hbig : (1:ℝ) ≤ (r+1)^2 := by nlinarith only [sq_nonneg r,hr]
    nlinarith only [mul_nonneg (le_trans h₀.le (by linarith : 1+b r ≤ C r*(1-l r))) (sub_nonneg.mpr hbig),convex]
  obtain ⟨v,w,hvw⟩ := quadratic_endpoint r
  have hMU : U r A (M r A) < 0 := by
    rw [hvw]; apply quad hq hn hα
    · rw [←hvw,hMS]
    · rw [←hvw,hMT]; exact neg₀ hST.le
  by_cases h : m=0
  · exact (neg₀ hn.le).not_ge (h ▸ hU)
  obtain ⟨v,w,hvw⟩ := quadratic_m r A
  rw [hvw] at hU
  apply (quad convex.le (lt_of_le_of_ne hm (Ne.symm h)) hm' ?_ ?_).not_ge hU
  · rw [←hvw]; exact (neg₀ hn.le).le
  · rwa [←hvw]

/-- The norm comparison on degree one, before applying the spectral certificate.
Here c and v are the centered incidence-coefficient vectors of x and g respectively. -/
theorem squared_comparison {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {c v : ι → ℝ} {L P : ℝ} (hL : 0 ≤ L) (hc : Antitone c)
    (hc₀ : ∑ i, c i = 0) (hv₀ : ∑ i, v i = 0)
    (h : ∀ i j, i ≤ j → L*(c i-c j) ≤ P*(v i-v j)) :
    L^2 * ∑ i, (c i)^2 ≤ P^2 * ∑ i, (v i)^2 := by
  have mono (i j : ι) (hij : i ≤ j) : (L*(c i-c j))^2 ≤ (P*(v i-v j))^2 :=
    pow_le_pow_left₀ (mul_nonneg hL (sub_nonneg.mpr (hc hij))) (h i j hij) 2
  have sq (i j : ι) : (L*(c i-c j))^2 ≤ (P*(v i-v j))^2 := by
    rcases le_total i j with hij|hji
    · exact mono i j hij
    · nlinarith only [mono j i hji]
  have eqn (a : ℝ) (z : ι → ℝ) (hz : ∑ i, z i = 0) :
        (∑ i, ∑ j, (a*(z i-z j))^2) =
          (2*(Fintype.card ι : ℝ)) * (a^2 * ∑ i, (z i)^2) := by
    simp_rw [mul_pow, ← Finset.mul_sum, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [← Finset.mul_sum, hz, nsmul_eq_mul]
    ring
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ sq i j))
  rwa [eqn L c hc₀, eqn P v hv₀, mul_le_mul_iff_right₀ (by positivity)] at e

/-- Numerical two-function certificate. `nx,ny,ng` are first-level norms of x,x+g,g.
The last two hypotheses are precisely the residual spectral inequalities for y=x+g and g. -/
theorem upper_of_spectral_flags {r A m a d nx ng ny : ℝ}
    (hr : 2 ≤ r) (hm : 0 ≤ m) (hm' : m ≤ M r A) (ha : a ≤ m) (hd : 0 ≤ d)
    (hny : 0 ≤ ny) (htri : ny ≤ nx+ng) (hflag : l r*nx ≤ p r*ng)
    (hy : -(p r-b r)*ny^2 ≤ p r*(A+m-2*a)+d-(A+m)^2 + b r*(A+2*m+a-(A+m)^2))
    (hg : (p r+l r)*ng^2 ≤ l r*(a-m^2)-d+m^2) : A ≤ S r := by
  rcases consts hr with ⟨hp,_,hl,_,hs,hC,_⟩
  have hdom : ny ≤ (1+p r/l r)*ng := by
    have hh : nx ≤ (p r*ng)/l r := (le_div_iff₀ hl).mpr (by linarith)
    calc ny ≤ nx+ng := htri
         _ ≤ (p r*ng)/l r+ng := by linarith
         _ = _ := by ring
  have he : C r * (p r + l r) = (p r - b r)*(1 + p r/l r)^2 := by
    unfold C; field_simp; ring
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hny hdom 2)
    (show 0 ≤ p r-b r by linarith)
  rw [mul_pow,←mul_assoc,←he] at hq
  apply upper_of_dual hr hm hm' ha hd
  nlinarith only [hy,hq,mul_le_mul_of_nonneg_left hg (show 0 ≤ C r by linarith)]

end
end K3Flags
#print axioms K3Flags.squared_comparison
#print axioms K3Flags.upper_of_spectral_flags
