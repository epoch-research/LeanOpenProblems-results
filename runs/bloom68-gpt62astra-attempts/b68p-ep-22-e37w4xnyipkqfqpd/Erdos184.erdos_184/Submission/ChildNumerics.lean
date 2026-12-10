import Submission.Hierarchy

/-! # Numerical room for the child coloring

A single coarse envelope suffices: `D ≤ s²`, `D³ ≤ s⁶`, `100 L⁵⁰ ≤ s`.
Even after clearing all four inverse powers of the sampled cut parameter in
the routing test, the required product is at most `s¹⁵`, versus `s²⁰` available.
-/
namespace EG.Child
noncomputable section
open Hierarchy Filter

/-- One uniform coloring on the original vertex type. Children use separate buckets. -/
def colors (L : ℝ) (s : ℕ) : ℕ := (degreeCap L s)^3

def eps (L : ℝ) : ℝ := kappa L / 100

def tol (s : ℕ) : ℝ := (s:ℝ)^20 / 4

def sampledTol (L : ℝ) (s : ℕ) : ℝ :=
  eps L * (eps L * ((1 / (colors L s : ℝ)) * tol s) / 16)

/-- Absolute in particular with respect to the ambient `Fintype.card`. -/
def threshold : ℕ := (eventually_atTop.mp eventually_log_room).choose

structure Bounds (n : ℕ) (L : ℝ) (s : ℕ) : Prop where
  order : 2 ≤ n
  cap_lo : 4 ≤ degreeCap L s
  cap_hi : degreeCap L s ≤ n
  few : 2 * (colors L s : ℝ) ≤ cutoff n L
  eps_pos : 0 < eps L
  eps_small : eps L ≤ 1/100
  tol_pos : 0 < tol s
  sample_room : 10000*L ≤ (eps L)^2*((1 / (colors L s : ℝ))*tol s)
  route_room : 100000*(degreeCap L s:ℝ)*L^2/(eps L)^2 ≤ sampledTol L s

private theorem concentration_and_routing {s L a b d : ℝ}
    (hc : 6400000 ≤ s) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hLs : L ≤ s) (has : a ≤ s) (hbs : b ≤ s^6) (hds : d ≤ s^2) :
    10000*L ≤ (1/a)^2*((1/b)*(s^20/4)) ∧
      100000*d*L^2/(1/a)^2 ≤ (1/a)*((1/a)*((1/b)*(s^20/4))/16) := by
  have hs : 1 ≤ s := by linarith only [hc]
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have h₁ : 40000*L*b*a^2 ≤ s^20 := calc
    _ ≤ s*s*s^6*s^2 := by gcongr; linarith only [hc]
    _ = s^10 := by ring
    _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  have h₂ : 6400000*d*L^2*b*a^4 ≤ s^20 := calc
    _ ≤ s*s^2*s^2*s^6*s^4 := by gcongr
    _ = s^15 := by ring
    _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  constructor
  · calc 10000*L ≤ s^20 / (4*b*a^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h₁])
         _ = _ := by field_simp
  · calc 100000*d*L^2/(1/a)^2 = 100000*d*L^2*a^2 := by field_simp
         _ ≤ s^20 / (64*b*a^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h₂])
         _ = _ := by field_simp; ring

/-- Only the order, the absolute log-room threshold and the two scale bounds
are needed; no information on how the hierarchy selected the scale. -/
theorem bounds_at_threshold {n s : ℕ} (hn : threshold ≤ n)
    (hlo : (logOrder n)^3000 ≤ (s:ℝ)) (hhi : (s:ℝ)^20 ≤ (n:ℝ)^(1/10:ℝ)) :
    Bounds n (logOrder n) s := by
  let L := logOrder n
  obtain ⟨hn₂,h100,_,_⟩ := (eventually_atTop.mp eventually_log_room).choose_spec n hn
  change 100 ≤ L at h100
  change L^3000 ≤ (s:ℝ) at hlo
  have hL₁ : 1 ≤ L := by linarith only [h100]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have low {i : ℕ} (hi : i ≤ 3000) : L^i ≤ (s:ℝ) := (pow_le_pow_right₀ hL₁ hi).trans hlo
  have hLs : L ≤ (s:ℝ) := by simpa using low (i := 1) (by decide)
  have hs : (1:ℝ) ≤ s := hL₁.trans hLs
  have hs₀ : (0:ℝ) < s := zero_lt_one.trans_le hs
  have hc : (6400000:ℝ) ≤ s := calc
    _ ≤ (100:ℝ)^4 := by norm_num
    _ ≤ L^4 := pow_le_pow_left₀ (by norm_num) h100 _
    _ ≤ _ := low (by decide)
  have h80 : 2*L^80 ≤ (s:ℝ) := (coeff_pow_le hL₁ (by linarith : 2 ≤ L) (show 80 < 3000 by decide)).trans hlo
  have ha : 100*L^50 ≤ (s:ℝ) := (coeff_pow_le hL₁ h100 (show 50 < 3000 by decide)).trans hlo
  have hprod : (s:ℝ) ≤ (s:ℝ)*L^80 := le_mul_of_one_le_right hs₀.le (one_le_pow₀ hL₁)
  have hdlo : (s:ℝ) ≤ (degreeCap L s:ℝ) := hprod.trans (Nat.le_ceil _)
  have hd₄ : 4 ≤ degreeCap L s := by exact_mod_cast (show (4:ℝ) ≤ degreeCap L s by linarith only [hc,hdlo])
  have hd : (degreeCap L s:ℝ) ≤ (s:ℝ)^2 := calc
    (⌈(s:ℝ)*L^80⌉₊:ℝ) ≤ (s:ℝ)*L^80+1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ (s:ℝ)*(2*L^80) := by linarith only [hs,hprod]
    _ ≤ _ := by simpa only [sq] using mul_le_mul_of_nonneg_left h80 hs₀.le
  have hb : (colors L s:ℝ) ≤ (s:ℝ)^6 := calc
    _ = (degreeCap L s:ℝ)^3 := by simp [colors]
    _ ≤ ((s:ℝ)^2)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd _
    _ = _ := by ring
  have hb₀ : (0:ℝ) < colors L s := by exact_mod_cast pow_pos (by omega : 0 < degreeCap L s) 3
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsn : (s:ℝ)^20 ≤ n := hhi.trans (Real.rpow_le_self_of_one_le hn₁ (by norm_num))
  have hdn : degreeCap L s ≤ n := by
    exact_mod_cast hd.trans ((pow_le_pow_right₀ hs (show 2 ≤ 20 by decide)).trans hsn)
  have hfew : 2*(colors L s:ℝ) ≤ cutoff n L := by
    apply (le_div_iff₀ (pow_pos hL₀ 12)).mpr
    calc 2*(colors L s:ℝ)*L^12 ≤ (s:ℝ)*(s:ℝ)^6*(s:ℝ)^12 := by gcongr; linarith only [hc]
         _ = (s:ℝ)^19 := by ring
         _ ≤ _ := (pow_le_pow_right₀ hs (show 19 ≤ 20 by decide)).trans hsn
  have heq : eps L = 1/(100*L^50) := by rw [eps,kappa,div_div,mul_comm]
  have he : 0 < eps L := by rw [heq]; positivity
  have he₁ : eps L ≤ 1/100 := by
    rw [heq]; apply one_div_le_one_div_of_le (by norm_num)
    linarith only [one_le_pow₀ (n := 50) hL₁]
  obtain ⟨u,v⟩ := concentration_and_routing hc hL₀ (by positivity : 0 < 100*L^50) hb₀
    (Nat.cast_nonneg _) hLs ha hb hd
  rw [← heq] at u v
  exact ⟨hn₂,hd₄,hdn,hfew,he,he₁,by unfold tol; positivity,u,v⟩

theorem Bounds.child_size {V : Type*} [DecidableEq V] {E : Edges V} {S : Finset V} {L : ℝ}
    {w : Cluster E S L} (q : Bounds S.card L w.s) {K : Finset V} (hK : K ∈ w.kids) :
    2 * colors L w.s ≤ K.card := by
  exact_mod_cast (q.few.trans (w.child_large K hK) : 2 * (colors L w.s : ℝ) ≤ (K.card:ℝ))

end
end EG.Child
