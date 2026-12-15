import Submission.Spherical
import Submission.Gram
import Submission.PET

/-! # Squared radii as local additive coefficients

Two perpendicular lines give the desired local dependence on a *sum* of
squared coordinates. We periodize, translate and average one family to make
it stationary, cutting off the test family to avoid the wrap-around point.
-/

namespace Erdos508.Average
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section

namespace Radial
variable {c : ℂ → ℝ}

def profile (c : ℂ → ℝ) (s : ℝ) := c (Real.sqrt s)

lemma at_sq (h : Radial c) (x : ℂ) : c x = profile c (‖x‖ ^ 2) := by
  unfold profile
  apply h.by_norm
  rw [Real.sqrt_sq (norm_nonneg _),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

lemma gram (h : Radial c) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (V : ℂ → H), ∀ x y, ⟪V x,V y⟫ = c (y-x) := by
  apply realize (fun x y => c (y-x)) _ (fun x a => h.pd x a)
  exact fun x y => h.by_norm (norm_sub_rev y x)

def mixed {α : Type} (T : Mean ℝ) (c : ℂ → ℝ) (z : α → ℝ → ℂ) (a : α → ℝ → ℝ)
    (x y : α) := T (fun t => (a x t * a y t) * c (z y t - z x t))

theorem mixed_gram (h : Radial c) {α : Type} (T : Mean ℝ) (z : α → ℝ → ℂ) (a : α → ℝ → ℝ)
    (ba : ∀ x, Bnd (a x)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (V : α → H), ∀ x y, ⟪V x,V y⟫ = mixed T c z a x y := by
  apply realize
  · intro x y
    apply T.cong
    intro t
    rw [mul_comm (a x t),h.by_norm (norm_sub_rev (z y t) (z x t))]
  · intro β _ x w
    let f (i j : β) (t : ℝ) := a (x i) t * a (x j) t * c (z (x j) t - z (x i) t)
    have b (i j) : Bnd (f i j) := ((ba _).mul (ba _)).mul (h.bnd _)
    let g (i j : β) (t : ℝ) := w i * w j * f i j t
    have b' (i j) : Bnd (g i j) := Bnd.scale _ (b i j)
    have b'' (i) : Bnd (fun t => ∑ j, g i j t) := Bnd.sum _ fun j _ => b' i j
    have p := T.nonneg (Bnd.sum _ (F := fun i t => ∑ j, g i j t) (fun i _ => b'' i)) (by
      intro t
      apply le_of_le_of_eq (h.pd (fun i => z (x i) t) (fun i => w i * a (x i) t))
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold g f
      ring)
    rw [T.sum _ (fun i _ => b'' i)] at p
    simp_rw [T.sum _ (fun j _ => b' _ j),g,T.scale _ (b _ _)] at p
    exact p

namespace Local

def mask (t : ℝ) := 2 * ((if 1 ≤ Int.fract t + 3/4 then (1:ℝ) else 0) -
    (if 1 ≤ Int.fract t + 1/4 then (1:ℝ) else 0))

lemma mass {T : Mean ℝ} (hT : Trans T) : T mask = 1 := by
  unfold mask
  rw [T.scale _ ((wrap_bnd _).sub (wrap_bnd _)),T.sub (wrap_bnd _) (wrap_bnd _),
    hT.wrap (a := 3/4) (by norm_num) (by norm_num),hT.wrap (a := 1/4) (by norm_num) (by norm_num)]
  norm_num

lemma mask_bnd : Bnd mask := Bnd.scale _ ((wrap_bnd _).sub (wrap_bnd _))

lemma mask_loc {t : ℝ} (e : mask t ≠ 0) : 1/4 ≤ Int.fract t ∧ Int.fract t < 3/4 := by
  unfold mask at e
  split_ifs at e <;> norm_num at e <;> constructor <;> linarith

def z (L : ℝ) : Option ℝ → ℝ → ℂ
  | some s, t => ↑(Real.sqrt (L * Int.fract (t+(s-L)/L)))
  | none, t => ↑(Real.sqrt (L-L*Int.fract t)) * Complex.I

def a : Option ℝ → ℝ → ℝ
  | some _, _ => 1
  | none, t => mask t

lemma a_bnd (s) : Bnd (a s) := by
  cases s
  · exact mask_bnd
  · exact Bnd.const 1

lemma square {L s t : ℝ} (hl : 0 < L) (hs : |s-L| < L/4) (ht : mask t ≠ 0) :
    ‖z L none t - z L (some s) t‖ ^ 2 = s := by
  obtain ⟨h₁,h₂⟩ := mask_loc ht
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hs
  have e : Int.fract (t+(s-L)/L) = Int.fract t + (s-L)/L := by
    change Int.fract _ = t - ↑⌊t⌋ + (s-L)/L
    rw [show t - ↑⌊t⌋ + (s-L)/L = t+(s-L)/L-↑⌊t⌋ by ring]
    have u : 0 ≤ Int.fract t + (s-L)/L := by
      linarith [(le_div_iff₀ hl).mpr (show (-1/4)*L ≤ s-L by linarith)]
    have v : Int.fract t + (s-L)/L < 1 := by
      linarith [(div_lt_iff₀ hl).mpr (show s-L < (1/4)*L by linarith)]
    have p := Int.fract_eq_self.mpr ⟨u,v⟩
    change Int.fract (t - ↑⌊t⌋ + (s-L)/L) = t - ↑⌊t⌋ + (s-L)/L at p
    rw [show t - ↑⌊t⌋ + (s-L)/L = t+(s-L)/L-↑⌊t⌋ by ring,Int.fract_sub_intCast] at p
    exact p
  have v : 0 ≤ L-L*Int.fract t := sub_nonneg.mpr (mul_le_of_le_one_right hl.le (Int.fract_lt_one _).le)
  simp [z,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_ofReal]
  rw [← pow_two,Real.sq_sqrt v,← pow_two,Real.sq_sqrt hl.le,e]
  field_simp
  ring

lemma shift (h : Radial c) {T : Mean ℝ} (hT : Trans T) (L x y u : ℝ) :
    mixed T c (z L) a (some (x+u)) (some (y+u)) = mixed T c (z L) a (some x) (some y) := by
  unfold mixed
  simp only [z,a,one_mul]
  refine Eq.trans ?_ (hT.right (u/L) _ (h.bnd _))
  apply T.cong
  intro t
  rw [show t+(y+u-L)/L = t+u/L+(y-L)/L by ring,
      show t+(x+u-L)/L = t+u/L+(x-L)/L by ring]

lemma value (h : Radial c) {T : Mean ℝ} (hT : Trans T) {L s : ℝ} (hl : 0 < L) (hs : |s-L| < L/4) :
    mixed T c (z L) a (some s) none = profile c s := by
  have e : T (fun t => profile c s * mask t) = profile c s := by
    rw [T.scale _ mask_bnd,mass hT,mul_one]
  apply Eq.trans _ e
  apply T.cong
  intro t
  change 1 * mask t * c (z L none t - z L (some s) t) = profile c s * mask t
  rw [one_mul,mul_comm (mask _)]
  by_cases hm : mask t = 0
  · simp [hm]
  · rw [h.at_sq (z L none t - z L (some s) t),square hl hs hm]

end Local

open Polynomial

theorem local_profile (h : Radial c) {L : ℝ} (hl : 0 < L) :
    ∃ f g : ℝ → ℝ, Bnd f ∧ Bnd g ∧ Continuous g ∧
      (∀ s, |s-L| < L/4 → f s = profile c s) ∧
      ∀ M : Mean ℝ, Nice M → ∀ p : ℝ[X], 0 < p.natDegree →
        M (fun t => f (eval t p)) = M (fun t => g (eval t p)) := by
  obtain ⟨T,hT⟩ := has_trans
  obtain ⟨H,ng,ip,cp,V,hV⟩ := h.mixed_gram T (Local.z L) Local.a Local.a_bnd
  have st : Stationary (fun x => V (some x)) := by
    intro x y u
    rw [hV,hV]
    exact Local.shift h hT L x y u
  obtain ⟨g,cg,bg,m⟩ := st.coefficient (V none)
  refine ⟨_,g,st.bnd (V none),bg,cg,?_,m⟩
  intro s hs
  rw [hV]
  exact Local.value h hT hl hs

end Radial
end
end Erdos508.Average
