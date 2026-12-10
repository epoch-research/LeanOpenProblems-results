import Submission.RollBudget9
import Submission.RollQuant20

/-! Relate the constructed grid to the actual epoch quantities, including the
hypotheses `Rates` for the window-ratio and remote-gap theorems. -/

namespace Erdos66.Roll
open Filter Finset
open E66Aux20.Rolling (step)

/-- The wall of an assigned grid as realized in a `Model`. Local data are
orthogonal to this predicate; only the prime sizes enter `increment`. -/
structure Layout9 (G : Grid9) (M : Model) : Prop where
  seed_big : 1 < M.seed
  left_eq : M.left = G.left
  k_eq : M.k = G.k
  b_eq : M.b = G.buffer
  increment : ∀ t, (1+step (G.width t)) * Real.log (M.U t) < Real.log (M.U (t+1)) ∧
    Real.log (M.U (t+1)) < (1+2*step (G.width t)) * Real.log (M.U t)

namespace Grid9
variable (G : Grid9)

theorem tendsto_left : Tendsto G.left atTop atTop :=
  tendsto_atTop_mono G.left_round_le G.tendsto_round

theorem round_one_apart {t c : ℕ} (hl : t-G.radius (G.round t) ≤ c) (hr : c ≤ t+1) :
    G.round t - 1 ≤ G.round c ∧ G.round c ≤ G.round t +1 := by
  have h1 := G.local_round (s:=c) (t:=t) (by omega)
  have h2 := (G.round_mono hr).trans (G.round_succ t)
  omega

theorem width_one_apart {t c : ℕ} (hl : t-G.radius (G.round t) ≤ c) (hr : c ≤ t+1) :
    G.width t - 1 ≤ G.width c ∧ G.width c ≤ G.width t +1 := by
  have h1 := G.local_width (s:=c) (t:=t) (by omega)
  have h2 := (G.width_mono hr).trans (G.width_succ t)
  omega

theorem neighbor_envelope {t c : ℕ} (hl : t - G.radius (G.round t) ≤ c) (hr : c ≤ t+1) :
    let j := G.round t
    G.k c ≤ 2^(j+1) ∧ G.buffer c ≤ 2^(j+2) ∧
    2^((j-1)+(j-1)/2+2) ≤ G.hueDepth c ∧ G.hueDepth c ≤ 2^((j+1)+(j+1)/2+2) := by
  have ⟨h1,h2⟩ := G.round_one_apart hl hr
  have h11 := Nat.div_le_div_right (c:=2) h1
  have h21 := Nat.div_le_div_right (c:=2) h2
  dsimp only [k,buffer,hueDepth]
  exact ⟨Nat.pow_le_pow_right (by decide) h2, Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega), Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem eventually_room (h : ∀ᶠ j in atTop, 64+8*G.W.d j ≤ j) :
    ∀ᶠ t in atTop, 64+8*G.width t ≤ G.round t := G.tendsto_round.eventually h

end Grid9

namespace Layout9
variable {G : Grid9} {M : Model} (h : Layout9 G M)
include h

theorem buffer_even (c : ℕ) : 2 ∣ M.b c := h.b_eq ▸ G.buffer_even c

theorem two_le_buffer (c : ℕ) : 2 ≤ M.b c := h.b_eq ▸ G.two_le_buffer c

theorem two_pow_le (t : ℕ) : 2^t ≤ M.U t := by
  have hp (t : ℕ) : 0 < M.U t := by
    induction t with
    | zero => exact M.seed_pos
    | succ t ih => exact Nat.mul_pos ih (pow_pos (Nat.mul_pos (M.b_pos t) (M.prime_p t).pos) _)
  exact Nat.le_of_dvd (hp t) (Grid9.two_pow_dvd_U M h.buffer_even t)

theorem eq_width : Schedule20.width M =ᶠ[atTop] G.width := by
  filter_upwards [G.eventually_width_le] with t ht
  simpa only [Schedule20.width,h.left_eq] using G.width_eq_actual ht

theorem rates : Schedule20.Rates M := by
  have hwin : ∀ᶠ t in atTop, ∀ c ≥ G.left t, Schedule20.width M c = G.width c := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp h.eq_width
    filter_upwards [G.tendsto_left.eventually_ge_atTop a] with t ht
    exact fun c hc => ha _ (ht.trans hc)
  refine ⟨h.seed_big, h.left_eq ▸ G.left_mono, h.left_eq ▸ G.left_succ,
    h.left_eq ▸ G.tendsto_left, (tendsto_congr' h.eq_width).2 G.tendsto_width, ?_, ?_⟩
  · filter_upwards [hwin, h.eq_width] with t ht he
    intro c hc hct
    rw [h.left_eq] at hc
    rw [he, ht _ hc]
    have hg : t ≤ c + G.radius (G.round t) := by
      change t - G.width t ≤ c at hc
      change t ≤ c + (6*G.width t+10); omega
    exact ⟨G.width_mono hct.le,G.local_width hg⟩
  · filter_upwards [h.eq_width] with t ht
    simpa only [Schedule20.theta,ht,Schedule20.s] using
      And.intro (h.increment t).1.le (h.increment t).2.le

theorem label_dvd_L {u t : ℕ} (hu : t ≤ u + 4*G.width t + 5) : M.k t ∣ M.L u := by
  rw [h.k_eq]
  exact G.k_dvd_L_of_close M h.buffer_even h.left_eq hu

theorem label_le_cap {s t c : ℕ} (hnear : t ≤ s+1) (hc : c ∈ M.wall s) :
    M.k t ≤ G.capacity c := by
  rw [h.k_eq]; exact G.local_k_wall hnear (by simpa only [Model.wall,h.left_eq] using hc)

theorem label_dvd_label {s t : ℕ} (hs : s ≤ t) : M.k s ∣ M.k t :=
  h.k_eq ▸ G.k_dvd_k hs

theorem two_layers {t s : ℕ} (hts : t ≤ s+1) (hst : s ≤ t+1) :
    max (M.k t) (M.k s) ≤ 2 * min (M.k t) (M.k s) := by
  rw [h.k_eq]
  have H {a b : ℕ} (hb : b ≤ a+1) : G.k b ≤ 2*G.k a := by
    rw [← G.capacity_eq]; apply G.local_k
    change b ≤ a + (6*G.width b+10); omega
  have := H hts; have := H hst; omega

theorem after {P : ℕ → ℕ → ℝ → Prop} (hp : IndexAfter9 G P) : PrefixAfter9 G M P :=
  hp.to_prefix M h.two_pow_le

end Layout9

/-- Assemble the grid, a single preassigned sign table, and the compatible
mixed-radix model. Only the costs are precomputed; the sign bits for a factor
need not be known until its creation. -/
theorem exists_layout9 (P : ℕ → ℕ → ℝ → Prop)
    (hP : ∀ᶠ d in atTop, ∀ᶠ j in atTop, ∀ᶠ x in atTop, P d j x)
    (Sign : Grid9 → (ℕ → ℕ → Bool) → Prop)
    (hsign : ∀ G : Grid9, (∀ᶠ t in atTop, 64+8*G.width t ≤ G.round t) → ∃ tab, Sign G tab)
    (Loc : Grid9 → Model → (ℕ → ℕ → Bool) → Prop)
    (hmenu : ∀ W : Width9, ∃ cost : ℕ → ℕ, ∀ C : ℕ → ℕ, (∀ j, cost j ≤ C j) →
      ∀ tab : ℕ → ℕ → Bool, ∃ M : Model, Layout9 ⟨W,C⟩ M ∧ Loc ⟨W,C⟩ M tab) :
    ∃ (G : Grid9) (M : Model) (tab : ℕ → ℕ → Bool),
      Layout9 G M ∧ Schedule20.Rates M ∧ Sign G tab ∧ Loc G M tab ∧
      (∀ᶠ t in atTop, 64+8*G.width t ≤ G.round t) ∧ PrefixAfter9 G M P := by
  obtain ⟨W,hroom,C,hC⟩ := auxCost9 P hP
  obtain ⟨D,hD⟩ := hmenu W
  let C' : ℕ → ℕ := fun j => max (C j) (D j)
  let G : Grid9 := ⟨W,C'⟩
  have hr := G.eventually_room hroom
  obtain ⟨tab,htab⟩ := hsign G hr
  obtain ⟨M,hl,hloc⟩ := hD C' (fun _ => le_max_right ..) tab
  exact ⟨G,M,tab,hl,hl.rates,htab,hloc,hr,hl.after (hC C' (fun _ => le_max_left ..))⟩

end Erdos66.Roll
