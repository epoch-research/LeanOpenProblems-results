import Submission.U.Code
import Submission.U.Avoid
import Submission.U.Touch
import Submission.U.Scale
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}

abbrev smallRows (z : Lens Y C F) (E : ℕ → Finset V) (α : ℝ) :=
  ∀ᶠ i in z.U, ((E i).card:ℝ) ≤ α * (k i:ℝ)

abbrev near (l : Line z) (r : ℝ) := l.b^2 ≤ r^2*(1+l.m^2)

def ArrayOn (l : Line z) (t : Node → Trio z) (δ : ℝ) (E : ℕ → Finset V) :=
  (∀ j, Along (t j) l) ∧ (∀ i j : Node, i ≠ j → δ ≤ |(t i).pt.1-(t j).pt.1|) ∧
    (∀ j, ‖(t j).pt‖ < width a) ∧
    ∀ i j, j ≠ l.role → central ((t i).lines j) ∧ ∀ᶠ n in z.U, ((t i).lines j).seq n ∉ E n

def Abundant (z : Lens Y C F) (α δ : ℝ) := 0 < α ∧ 0 < δ ∧ ∀ E, smallRows z E α →
    ∀ l : Line z, central l → ∃ t, ArrayOn l t δ E

lemma ArrayOn.inj {t : Node → Trio z} {δ : ℝ} {E : ℕ → Finset V} (ha : ArrayOn l t δ E)
    (hd : 0 < δ) : Function.Injective (fun j => (t j).pt.1) := by
  intro i j he
  by_contra hn
  exact (abs_pos.mp (hd.trans_le (ha.2.1 i j hn))) (sub_eq_zero.mpr he)

private lemma width_bound {t : Trio z} (hc : central l) (ha : Along t l)
    (ht : |t.pt.1-footX l.b l.m| ≤ 1) : ‖t.pt‖ < width a := by
  let K := a.K+1
  have hk : 1 ≤ K := by unfold K;linarith [a.hk]
  have hk' : 0 < K := one_pos.trans_le hk
  have hm : |l.m| ≤ K := l.mag.trans (le_add_of_nonneg_right one_pos.le)
  have hb : |l.b| ≤ K := bd_disk hc.disk l.mag
  have hx : |footX l.b l.m| ≤ K^2 := by
    rw [footX,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 1+l.m^2),pow_two K]
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))).trans
      (mul_le_mul hm hb (abs_nonneg _) hk'.le)
  have hx' := (abs_sub_abs_le_abs_sub _ _).trans ht
  have h1 : |t.pt.1| ≤ 1+K^2 := by linarith
  have hy := t.inc l.role
  rw [ha.data.1,ha.data.2.1] at hy
  have h2 : |t.pt.2| ≤ K*(1+K^2)+K := by
    rw [hy]; apply (abs_add_le _ _).trans
    rw [abs_mul]; exact add_le_add (mul_le_mul hm h1 (abs_nonneg _) hk'.le) hb
  have H1 : 1 ≤ K^4 := one_le_pow₀ hk
  have H2 := pow_le_pow_right₀ hk (by decide : 2 ≤ 4)
  have H3 := pow_le_pow_right₀ hk (by decide : 3 ≤ 4)
  have H4 := pow_le_pow_right₀ hk (by decide : 1 ≤ 4)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  change _ < 10*K^4
  exact max_lt (by linarith) (by linarith)

lemma gather (ht : 0 < τ) (hs : Sane h z) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∀ E, smallRows z E α → ∀ l : Line z, central l → near l r →
        ∃ t, ArrayOn l t δ E ∧ ∀ i j, j ≠ l.role → near ((t i).lines j) (d*r) := by
  obtain ⟨θ,hθ,hmin⟩ := fixed_theta ht hs
  obtain ⟨d,e,hd,hd',he,he',hfoot⟩ := inward a
  refine ⟨d,hd,hd',fun r hr hr' => ?_⟩
  let δ := e*r/100
  have hδ : 0 < δ := by unfold δ;positivity
  let α := τ * θ * δ /16
  refine ⟨α,δ,by unfold α;positivity,hδ,fun E hE l hl hn => ?_⟩
  have hc : ∀ᶠ i in z.U, 16*((E i).card:ℝ) ≤ τ * l.θ 0 1 * δ * (k i:ℝ) := by
    filter_upwards [hE] with i hi
    refine le_trans (b := τ * θ * δ * (k i:ℝ)) ?_ ?_
    · unfold α at hi;linarith
    · have := hmin l hl;gcongr
  let x := fun i : Node => footX l.b l.m + 4*node i*δ
  choose t ha hx hv using fun i => exclude hs.eq.equip ht hl.active (x i) hδ E hc
  have ha' (i) : |(t i).pt.1-footX l.b l.m| ≤ e*r := by
    have hi : 0 ≤ node i := Nat.cast_nonneg _
    have hi' : node i < 16 := by exact_mod_cast i.isLt
    have h := abs_le.mp (hx i)
    dsimp [x] at h
    have : e*r = δ*100 := by unfold δ; ring
    exact abs_le.mpr ⟨by nlinarith [mul_nonneg hi hδ.le],by nlinarith⟩
  have hf (i j) (hne : j ≠ l.role) := hfoot hr hn (ha i) (ha' i) j hne
  refine ⟨t,⟨ha,?_,fun i => width_bound hl (ha i) ((ha' i).trans (mul_le_one₀ he' hr.le hr')),
    fun i j hj => ⟨central_of ((t i).active j) ((hf i j hj).trans_le ?_),hv i j hj⟩⟩,
    fun i j hj => (hf i j hj).le⟩
  · intro i j hne
    have h₁ := abs_le.mp (hx i); have h₂ := abs_le.mp (hx j)
    dsimp [x] at h₁ h₂
    rcases lt_or_gt_of_ne hne with h|h
    · have hn : node i+1 ≤ node j := by exact_mod_cast (show i.val+1 ≤ j.val from h)
      nlinarith [neg_le_abs ((t i).pt.1-(t j).pt.1),mul_le_mul_of_nonneg_right hn hδ.le]
    · have hn : node j+1 ≤ node i := by exact_mod_cast (show j.val+1 ≤ i.val from h)
      nlinarith [le_abs_self ((t i).pt.1-(t j).pt.1),mul_le_mul_of_nonneg_right hn hδ.le]
  · exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (mul_le_one₀ hd'.le hr.le hr'))

theorem abundance (ht : 0 < τ) (hs : Sane h z) : ∃ α δ : ℝ, Abundant z α δ := by
  obtain ⟨_,_,_,h⟩ := gather ht hs
  obtain ⟨α,δ,ha,hd,hv⟩ := h 1 one_pos le_rfl
  exact ⟨_,_,ha,hd,fun E he l hl => (hv E he l hl (by simpa [near] using hl.disk)).imp fun _ h => h.1⟩
end Erdos104.U
