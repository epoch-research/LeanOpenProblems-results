import Submission.LightSpine

/-!
A finite colored-splitting transfer principle.  A cut is *charged* when its average deficit is
below the threshold `T`: it must spend at least `c` units of energy per event of the smaller
child.  If it is above the threshold, the whole node may be paid for at rate `T`.
-/
noncomputable section
open scoped NNReal
namespace LightEnergy
universe u
open LightSpine

/-- Rate that events needing more than `r` light turns must pay. -/
private def rate (T c : ℝ) (r : ℕ) : ℝ := min T (((r : ℝ) + 1) * c)

private theorem rate_nonneg {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (r : ℕ) : 0 ≤ rate T c r :=
  le_min hT (by positivity)

private theorem rate_succ_le (T c : ℝ) (hc : 0 ≤ c) (r : ℕ) :
    rate T c (r+1) ≤ rate T c r + c := by
  unfold rate
  by_cases h : T ≤ ((r : ℝ) + 1) * c
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right (le_of_not_ge h)]
    refine (min_le_right _ _).trans (le_of_eq ?_)
    push_cast; ring

/-- A binary partition of `v` into its heavy child `h` and light child `l`.
The two roster sizes are `A` and `B`, both nonincreasing. For at least one of them, the
children consume disjoint rosters. `P` is total energy (mass times entropy deficit). -/
structure Step {σ : Type*} (N A B : σ → ℕ) (P : σ → ℝ) (T c : ℝ) (v h l : σ) : Prop where
  size : N h + N l = N v
  nonempty : 0 < N l
  heavy : N l ≤ N h
  capAh : A h ≤ A v
  capAl : A l ≤ A v
  capBh : B h ≤ B v
  capBl : B l ≤ B v
  reuse : A h + A l ≤ A v ∨ B h + B l ≤ B v
  /-- Either stop paying for the whole node, or get the increment from its light child. -/
  pay : T * N v ≤ P v ∨ P h + P l + c * N l ≤ P v

private theorem real_reach_le {n : ℕ} {t : Tree} (ht : t.mass = (n : ℝ≥0)) (r : ℕ) :
    (t.reachable r : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast (ht ▸ t.reachable_le_mass r : t.reachable r ≤ (n : ℝ≥0))

/-- Build the counting tree and bound its tail in one finite induction. -/
theorem exists_tree {σ : Type*} (N A B : σ → ℕ) (P : σ → ℝ)
    (T c : ℝ) (L : ℝ≥0) (hT : 0 ≤ T) (hc : 0 ≤ c) (hP : ∀ s, 0 ≤ P s)
    (hA : ∀ s, N s ≤ A s ^ 2) (hB : ∀ s, N s ≤ B s ^ 2)
    (cut : ∀ v, L < (N v : ℝ≥0) → ∃ h l, Step N A B P T c v h l)
    (v : σ) :
    ∃ t : Tree, t.mass = (N v : ℝ≥0) ∧
      Admissible L ((A v : ℝ≥0) + B v) t ∧
      (∀ r : ℕ, min T (((r : ℝ) + 1) * c) * ((N v : ℝ) - t.reachable r) ≤ P v) := by
  suffices H : ∀ k v, N v = k → ∀ S : ℝ≥0, (A v : ℝ≥0) + B v ≤ S →
      ∃ t : Tree, t.mass = (N v : ℝ≥0) ∧ Admissible L S t ∧
      t.spineCost ≤ (A v : ℝ≥0) + B v ∧
      (∀ r : ℕ, rate T c r * ((N v : ℝ) - t.reachable r) ≤ P v) by
    obtain ⟨t,ht,ha,_,hp⟩ := H _ v rfl _ (le_refl _)
    exact ⟨t,ht,ha,hp⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k IH =>
    intro v hv S hS
    by_cases hvleaf : (N v : ℝ≥0) ≤ L
    · refine ⟨.leaf (N v), rfl, .leaf hvleaf, by simp, ?_⟩
      intro r
      cases r <;> simpa [Tree.reachable] using hP v
    · obtain ⟨h,l,e⟩ := cut v (lt_of_not_ge hvleaf)
      have hsh := e.size
      have hpos := e.nonempty
      have hhl := e.heavy
      have ah : (A h : ℝ≥0) ≤ A v := by exact_mod_cast e.capAh
      have al : (A l : ℝ≥0) ≤ A v := by exact_mod_cast e.capAl
      have bh : (B h : ℝ≥0) ≤ B v := by exact_mod_cast e.capBh
      have bl : (B l : ℝ≥0) ≤ B v := by exact_mod_cast e.capBl
      obtain ⟨th, mh, admh, sph, ph⟩ := IH (N h) (by omega) h rfl S ((add_le_add ah bh).trans hS)
      obtain ⟨tl, ml, adml, _, pl⟩ := IH (N l) (by omega) l rfl S ((add_le_add al bl).trans hS)
      have sp : (th.split tl).spineCost ≤ (A v : ℝ≥0) + B v := by
        rw [Tree.spineCost_split, ml]
        rcases e.reuse with hr | hr
        · have hs := NNReal.sqrt_le_iff_le_sq.mpr (show (N l : ℝ≥0) ≤ (A l : ℝ≥0)^2 by exact_mod_cast hA l)
          have hs' : (A l : ℝ≥0) + A h ≤ A v := by rw [add_comm]; exact_mod_cast hr
          calc _ ≤ (A l : ℝ≥0) + ((A h : ℝ≥0) + B h) := add_le_add hs sph
               _ = _ := (add_assoc _ _ _).symm
               _ ≤ _ := add_le_add hs' bh
        · have hs := NNReal.sqrt_le_iff_le_sq.mpr (show (N l : ℝ≥0) ≤ (B l : ℝ≥0)^2 by exact_mod_cast hB l)
          have hs' : (B h : ℝ≥0) + B l ≤ B v := by exact_mod_cast hr
          calc _ ≤ (B l : ℝ≥0) + ((A h : ℝ≥0) + B h) := add_le_add hs sph
               _ = (A h : ℝ≥0) + ((B h : ℝ≥0) + B l) := by ac_rfl
               _ ≤ _ := add_le_add ah hs'
      have mass : (th.split tl).mass = (N v : ℝ≥0) := by
        simp only [Tree.mass, mh, ml]; exact_mod_cast hsh
      refine ⟨.split th tl, mass, .split admh adml (sp.trans hS), sp, ?_⟩
      intro r
      rcases e.pay with high | pay
      · have hle := real_reach_le mass r
        have hn : 0 ≤ ((th.split tl).reachable r : ℝ) := NNReal.coe_nonneg _
        calc _ ≤ T * ((N v : ℝ) - (th.split tl).reachable r) :=
                 mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hle)
             _ ≤ T * N v := mul_le_mul_of_nonneg_left (sub_le_self _ hn) hT
             _ ≤ _ := high
      · have sum : (N v : ℝ) = (N h : ℝ) + (N l : ℝ) := by exact_mod_cast hsh.symm
        cases r with
        | zero =>
          have r0 : rate T c 0 ≤ c := by simp [rate]
          have inc := mul_le_mul_of_nonneg_right r0 (show (0:ℝ) ≤ N l by positivity)
          simp only [Tree.reachable, sum]
          linarith [ph 0,hP l]
        | succ r =>
          have incr := mul_le_mul_of_nonneg_right (rate_succ_le T c hc r)
                         (sub_nonneg.mpr (real_reach_le ml r))
          have pos := mul_nonneg hc (NNReal.coe_nonneg (tl.reachable r))
          simp only [Tree.reachable, NNReal.coe_add, sum]
          linarith [ph (r+1), pl r]

/-- Threshold version convenient for density localization, with a fixed per-roster bound `M`.
`P` is total energy, and `P root ≤ K * N root` is the only assumed initial upper bound.
It suffices to pay a light increment below the threshold `T = 2 * K + 1`.
The asymptotic threshold depends on the initial budget, charge and target density only. -/
theorem subquadratic {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ M : ℝ≥0 in Filter.atTop, ∀ (σ : Type u) (N A B : σ → ℕ) (P : σ → ℝ) (root : σ),
      (A root : ℝ≥0) ≤ M → (B root : ℝ≥0) ≤ M →
      (∀ s, 0 ≤ P s) → P root ≤ K * N root →
      (∀ s, N s ≤ A s ^ 2) → (∀ s, N s ≤ B s ^ 2) →
      (∀ v, M ^ (3 / 2 : ℝ) < (N v : ℝ≥0) → ∃ h l, Step N A B P (2*K+1) c v h l) →
      (N root : ℝ≥0) < δ * M^2 := by
  have hT : 0 < 2*K+1 := by linarith
  obtain ⟨r,hr⟩ := exists_nat_gt ((2*K+1)/c)
  have hr' : 2*K+1 ≤ ((r : ℝ)+1) * c := by
    have hlt := (div_lt_iff₀ hc).mp hr
    linarith
  have hε : 0 < δ / 2 := by positivity
  filter_upwards [LightSpine.uniform_subquadratic 2 r hε] with M hM
  intro σ N A B P root har hbr hp hbud hA hB hcut
  obtain ⟨t,ht,ha,hfee⟩ := exists_tree N A B P _ c _ hT.le hc.le hp hA hB hcut root
  have madm {L s s' : ℝ≥0} {u : Tree} (hs : s ≤ s') (had : Admissible L s u) : Admissible L s' u := by
    induction had with
    | leaf hw => exact .leaf hw
    | split _ _ hsp ih il => exact .split ih il (hsp.trans hs)
  have hh := hM t (madm (show (A root : ℝ≥0) + B root ≤ 2 * M by simpa [two_mul] using add_le_add har hbr) ha)
  have fee := hfee r
  rw [min_eq_left hr'] at fee
  have leq : (N root : ℝ) ≤ 2 * (t.reachable r : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg hK (sub_nonneg.mpr h.le),NNReal.coe_nonneg (t.reachable r)]
  have leq' : (N root : ℝ≥0) ≤ 2 * t.reachable r := by exact_mod_cast leq
  exact leq'.trans_lt <| by
    calc 2 * t.reachable r < 2 * (δ / 2 * M^2) := mul_lt_mul_of_pos_left hh (by norm_num)
         _ = δ * M^2 := by ring

/-- Adapt an unordered finset cut with two disjoint child rosters in either color.
`Ψ` is the per-event potential; the tree receives `Ψ(s) * s.card` units. -/
theorem step_of_disjoint_cut {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {RA : Finset α → Finset β} {RB : Finset α → Finset γ}
    (hA : Monotone RA) (hB : Monotone RB)
    {Ψ : Finset α → ℝ} {T charge : ℝ} {s x : Finset α} (hx : x ⊆ s)
    (hpos : x.Nonempty) (hpos' : (s \ x).Nonempty)
    (hd : Disjoint (RA x) (RA (s \ x)) ∨ Disjoint (RB x) (RB (s \ x)))
    (hfee : Ψ s ≤ T → Ψ x * x.card + Ψ (s \ x) * (s \ x).card +
        charge * min (x.card : ℝ) ((s \ x).card : ℝ) ≤ Ψ s * s.card) :
    ∃ h l : Finset α, Step Finset.card (fun v => (RA v).card) (fun v => (RB v).card)
      (fun v => Ψ v * v.card) T charge s h l := by
  let y := s \ x
  have hy : y ⊆ s := Finset.sdiff_subset
  have ax := Finset.card_le_card (hA hx)
  have ay := Finset.card_le_card (hA hy)
  have bx := Finset.card_le_card (hB hx)
  have by' := Finset.card_le_card (hB hy)
  have ds : (RA x).card + (RA y).card ≤ (RA s).card ∨ (RB x).card + (RB y).card ≤ (RB s).card := by
    rcases hd with h | h
    · left
      rw [← Finset.card_union_of_disjoint (show Disjoint (RA x) (RA y) from h)]
      exact Finset.card_le_card (Finset.union_subset (hA hx) (hA hy))
    · right
      rw [← Finset.card_union_of_disjoint (show Disjoint (RB x) (RB y) from h)]
      exact Finset.card_le_card (Finset.union_subset (hB hx) (hB hy))
  have card : y.card + x.card = s.card := Finset.card_sdiff_add_card_eq_card hx
  by_cases hxy : x.card ≤ y.card
  · refine ⟨y,x,card,Finset.card_pos.mpr hpos,hxy,ay,ax,by',bx,?_, ?_⟩
    · simpa only [add_comm (RA y).card, add_comm (RB y).card] using ds
    · by_cases hT : Ψ s ≤ T
      · right
        have h := hfee hT
        rw [min_eq_left (show (x.card : ℝ) ≤ y.card by exact_mod_cast hxy)] at h
        change Ψ y * (y.card : ℝ) + Ψ x * x.card + charge * x.card ≤ Ψ s * s.card
        simpa only [add_comm (Ψ y * (y.card : ℝ)) (Ψ x * (x.card : ℝ))] using h
      · left
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hT) (Nat.cast_nonneg _)
  · have hyx := le_of_lt (lt_of_not_ge hxy)
    refine ⟨x,y, by omega,Finset.card_pos.mpr hpos',hyx,ax,ay,bx,by',ds, ?_⟩
    by_cases hT : Ψ s ≤ T
    · right
      have h := hfee hT
      rw [min_eq_right (show (y.card : ℝ) ≤ x.card by exact_mod_cast hyx)] at h
      exact h
    · left
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hT) (Nat.cast_nonneg _)

end LightEnergy
