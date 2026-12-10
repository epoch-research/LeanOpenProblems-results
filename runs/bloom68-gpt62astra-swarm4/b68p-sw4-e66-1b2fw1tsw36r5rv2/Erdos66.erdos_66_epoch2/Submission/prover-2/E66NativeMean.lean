import Submission.E66NativeRates
import Submission.E66NativeInput

/-! The native f90 certificate and normalized one-period mean on the literal
physical dyadic band. The only policy condition on the mean is f90 `Covers`;
low-slot alignment, both dimension margins, and all arithmetic are internal. -/
set_option autoImplicit false
set_option maxRecDepth 2048
noncomputable section
namespace E66NativeMean
open E66Layout E66Cohort E66Time E66MacroMean E66MacroMean.Sites Filter Finset
open scoped Classical Topology
variable (F : DefaultFactory) (z : Policy)

private theorem slot_link {L : Layout} (i : L.slots) : ∃ e ∈ L.links, e.bits = i.val.bits := by
  rcases mem_union.mp i.property with hx|hy
  · obtain ⟨e,he,h⟩ := mem_image.mp hx; exact ⟨e,he,congrArg Slot.bits h⟩
  · obtain ⟨e,he,h⟩ := mem_image.mp hy; exact ⟨e,he,congrArg Slot.bits h⟩

/-- Not a bundle of assumptions: this proposition is *proved* simultaneously
for every original near pair below. It includes existence of an alignment and
works on every choice of aligned frame. -/
def FrameResult (k l r : ℕ) : Prop :=
  let P := F.physical z
  Nonempty (Sites.Alignment P l r) ∧ ∀ G : Sites.Alignment P l r,
    let A := frame G
    A.Widths (repeatFloor F k) ∧
    ((2:ℝ)^(2*(grid P l r).slots.card+2)*2^(grid P l r).slots.card * A.smoothRate (repeatFloor F k) ≤ smoothTol F k) ∧
    (∀ T b, A.CellBound T b (relTol F k))

/-- Working at the actual smaller tag precision, not an uncorrelated sign
sample per epoch. The estimates hold even if a pair of eras skips several
sort snapshots within the same round. -/
theorem eventually_round_frames : ∀ᶠ k : ℕ in atTop, ∀ l r : ℕ,
    firstRound F k ≤ F.schedule.roundOf l → F.schedule.roundOf l ≤ firstRound F k+1 →
    firstRound F k ≤ F.schedule.roundOf r → F.schedule.roundOf r ≤ firstRound F k+1 → FrameResult F z k l r := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 F.eventually_fit
  filter_upwards [(firstRound_atTop F).eventually_ge_atTop N,(prec_atTop F).eventually_ge_atTop 32,
    (prec_atTop F).eventually F.rows_fit,(firstRound_atTop F).eventually F.near_rows] with k hk hs32 hfit hrows l r hl hl' hr hr'
  let R := firstRound F k; let s := prec F k; let g := gain F k
  let P := F.physical z; let C := grid P l r
  let tl := F.tag (F.schedule.roundOf l); let tr := F.tag (F.schedule.roundOf r)
  let a := min tl tr; let b := max tl tr; let n := a-32
  have tl₀ : s ≤ tl := F.tag.mono hl
  have tr₀ : s ≤ tr := F.tag.mono hr
  have tl₁ : tl ≤ s+1 := F.tag.within (a:=R) (hl'.trans (by omega))
  have tr₁ : tr ≤ s+1 := F.tag.within (a:=R) (hr'.trans (by omega))
  have hsa : s ≤ a := le_min tl₀ tr₀
  have hab : a ≤ b := min_le_max ..
  have hbs : b ≤ s+1 := max_le tl₁ tr₁
  have han : 32+n = a := by dsimp only [s,prec] at hsa; dsimp only [n]; omega
  have pm : min (P.tagMod l) (P.tagMod r) = 2^a := ((pow_right_mono₀ (by decide : 1 ≤ (2:ℕ))).map_min (a:=tl) (b:=tr)).symm
  have pM : max (P.tagMod l) (P.tagMod r) = 2^b := ((pow_right_mono₀ (by decide : 1 ≤ (2:ℕ))).map_max (a:=tl) (b:=tr)).symm
  obtain ⟨w,hw,hw₀,hw₁⟩ : ∃ w, C = F.schedule.layout w ∧ R ≤ F.schedule.roundOf w ∧ F.schedule.roundOf w ≤ R+1 := by
    rcases grid_cases P l r with h|h
    · exact ⟨l,h,hl,hl'⟩
    · exact ⟨r,h,hr,hr'⟩
  have hC : C.Regular := hw ▸ F.schedule.layout_regular w
  have hpos : 0 < C.half := by rw [hw]; exact (pow_pos (by decide : 0<2) _).trans_le (F.schedule.layout_half_bounds w).1
  have seen (e : Frame.E C) : F.Seen (F.schedule.roundOf w) e.val.bits := F.seen_link (hw ▸ e.property)
  have slotSeen (i : Frame.S C) : F.Seen (F.schedule.roundOf w) i.val.bits := by
    obtain ⟨e,he,h⟩ := slot_link i; exact h ▸ seen ⟨e,he⟩
  have birth {i : ℕ} (hi : F.Seen (F.schedule.roundOf w) i) : s ≤ F.birthTag i+1 :=
    (F.tag.mono hw₀).trans (F.lookahead hi (Nat.le_succ _))
  have sized (i : Frame.S C) := (hN _ (hk.trans hw₀) _ (slotSeen i)).2
  have pad (i : Frame.S C) : 2^b * 2^s ≤ F.guard i.val.bits := by
    rw [← pow_add]; apply Nat.pow_le_pow_right (by decide)
    change b+s ≤ F.birthTag i.val.bits+4+2^(F.birthTag i.val.bits)
    have h := birth (slotSeen i); have := Nat.lt_two_pow_self (n:=F.birthTag i.val.bits); omega
  have widths (i : Frame.S C) : 2^s*(F.guard i.val.bits * F.prime i.val.bits) ≤ i.val.radix := by
    have hH : 2^s ≤ (F.spec i.val.bits).H := by
      apply le_trans _ (le_max_right ..); apply Nat.pow_le_pow_right (by decide)
      exact (birth (slotSeen i)).trans (Nat.lt_two_pow_self (n:=F.birthTag i.val.bits))
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos (F.spec _).h_pos (F.primeFact _).out.pos)).mp
      (hH.trans ((F.cohort _).repeats (sized i)).1)
  have hin : 0 < 2*C.half := by omega
  obtain ⟨u,⟨hu,hulo,_⟩,_⟩ := hC.slots_tiling.2 0 (by decide) hin
  let low : C.slots := ⟨u,hu⟩
  have hguard : 2^b ∣ F.guard u.bits := by
    apply Nat.pow_dvd_pow; change b ≤ F.birthTag u.bits+4+2^F.birthTag u.bits
    exact hbs.trans ((Nat.add_le_add_right (birth (slotSeen low)) 1).trans (le_trans (Nat.add_le_add_left (by decide : 2≤4) (F.birthTag u.bits)) (Nat.le_add_right ..)))
  constructor
  · refine ⟨⟨low,Nat.eq_zero_of_le_zero hulo,?_,?_,?_,?_⟩⟩
    · rw [pm,pM]; exact Nat.pow_dvd_pow _ hab
    · rw [pm]; positivity
    · rw [pM]; exact hguard
    · rw [pM]; exact hguard.trans ((F.cohort u.bits).guard_dvd (sized low))
  · intro G
    have wh : (frame G).Widths (repeatFloor F k) := by
      intro i; change (2:ℝ)^s * ↑(F.guard i.val.bits * F.prime i.val.bits) ≤ i.val.radix; exact_mod_cast widths i
    have hsl : C.slots.card = 2*C.links.card := hC.slots_card
    have hD : 2*C.links.card ≤ (s-32)/32 := by
      let d' := 2^(F.shape (s+4))
      have hd : C.links.card ≤ d' := by
        rw [hw]; refine (F.schedule.layout_card w).2.trans (Nat.pow_le_pow_right (by decide) (F.shape.mono ?_))
        exact (F.tag.within (a:=R) (by omega : F.schedule.roundOf w+1 ≤ R+4)).trans (by change s+1 ≤ s+4; omega)
      change 2*(4*d')^2 ≤ (s-32)/32 at hfit
      apply le_trans _ hfit; apply Nat.mul_le_mul_left; exact (hd.trans (by omega : d' ≤ 4*d')).trans (Nat.le_self_pow (by decide : 2≠0) _)
    have hm : (frame G).m = 2^(32+n) := (pm.trans (congrArg (2^·) han.symm))
    have hM : (frame G).M = 2^b := pM
    have hg : g = (s-32)/64 := rfl
    refine ⟨wh,?_,?_⟩
    · apply smooth_margin (frame G) (s:=s) (g:=g) (by change 5*C.slots.card+g ≤ s; omega) wh
      rw [hM]; apply (div_le_div_iff₀ (by exact_mod_cast (F.spec G.low.val.bits).h_pos) (by positivity)).mpr
      rw [one_mul]; exact_mod_cast pad G.low
    · apply aligned_cells G n hm
      · rw [hM,han,← pow_succ']; apply Nat.pow_le_pow_right (by decide); omega
      · intro e; exact (hrows w e.val hw₁ (hw ▸ e.property)).trans_le (by change (s-32)/32 ≤ n/32; omega)
      · intro e; rw [han,← pow_succ']; apply Nat.pow_le_pow_right (by decide)
        change a+1 ≤ F.birthTag e.val.bits+4; have := birth (seen e); omega
      · apply piece_margin (g:=g) (by change C.links.card+g ≤ n/32; omega)
        rw [hM,han]; exact Nat.pow_le_pow_right (by decide) hab

/-- Original near sites in either order; no scalar, row, or alignment inputs. -/
theorem near_frames : ∀ᶠ k : ℕ in atTop, ∀ x, nearStart k ≤ x → x < 2^(k+1) →
    ∀ y, nearStart k ≤ y → y < 2^(k+1) → FrameResult F z k (F.time.era x) (F.time.era y) := by
  filter_upwards [eventually_round_frames F z,F.near_dyads z] with k hk hd x hx hx' y hy hy'
  have hm : Monotone F.schedule.roundOf := fun i j hij => by rw [F.round_eq,F.round_eq]; exact round_mono _ hij
  have upper {v : ℕ} (hv : nearStart k ≤ v) (hv' : v < 2^(k+1)) : F.schedule.roundOf (F.time.era v) ≤ firstRound F k+1 := by
    rcases (hd v hv hv').1 with h|h
    · exact (hm h.le).trans (Nat.le_succ _)
    · exact (hm h.le).trans (F.round_next _)
  exact hk _ _ (hm (F.time.era_mono hx)) (upper hx hx') (hm (F.time.era_mono hy)) (upper hy hy')

/-- Direct deterministic near-mean check on the original normalized physical
masks. `Covers` is the only policy restriction; even the max-period bound on
the target is derived from the physical buffer. -/
theorem range_normalized_near : ∀ᶠ k : ℕ in atTop, ∀ x, nearStart k ≤ x → x < 2^(k+1) →
    ∀ y, nearStart k ≤ y → y < 2^(k+1) → ∀ n, nearStart k ≤ n →
    let P := F.physical z; let l := P.era x; let r := P.era y
    Covers P l r → let Q := max (P.layout l).period (P.layout r).period
    |(∑ a ∈ range Q, normalized P l a * normalized P r (n-a)) - Q| ≤ meanTol F k*Q := by
  filter_upwards [near_frames F z,F.near_dyads z] with k hk hd x hx hx' y hy hy' n hn P l r hc
  obtain ⟨⟨G⟩,hG⟩ := hk x hx hx' y hy hy'
  obtain ⟨hw,hS,hrel⟩ := hG G
  have hQ {v : ℕ} (h : nearStart k ≤ v) (h' : v < 2^(k+1)) : (P.layout (P.era v)).period ≤ n :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<2) (depth k))).trans (((hd v h h').2).trans hn)
  have hδ : 0 ≤ relTol F k := by unfold relTol; positivity
  have hH : 0 < repeatFloor F k := by unfold repeatFloor; positivity
  apply Sites.range_normalized (η:=relTol F k + (1+relTol F k)*smoothTol F k) G hc (F.schedule.layout_regular l) (F.schedule.layout_regular r)
    (max_le (hQ hx hx') (hQ hy hy')) hδ hH hw (fun _ _ _ _ b => hrel _ b)
  unfold Frame.budget
  have h := mul_le_mul_of_nonneg_left hS (show 0 ≤ 1+relTol F k by linarith)
  linarith only [h]

/-- Limit of f90's *own* chart budget, for arbitrary choices of original
aligned frames in the near dyads (not a convergence assumption on a model). -/
theorem frame_budget_zero (x y : ℕ → ℕ)
    (hxy : ∀ᶠ k : ℕ in atTop, nearStart k ≤ x k ∧ x k < 2^(k+1) ∧ nearStart k ≤ y k ∧ y k < 2^(k+1))
    (G : ∀ k, Sites.Alignment (F.physical z) (F.time.era (x k)) (F.time.era (y k))) :
    Tendsto (fun k => (frame (G k)).budget (relTol F k) (repeatFloor F k)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ (meanTol_zero F)
  · have hδ : 0 ≤ relTol F k := by unfold relTol; positivity
    have hH : 0 < repeatFloor F k := by unfold repeatFloor; positivity
    have := (frame (G k)).rate_nonneg hH
    unfold Frame.budget; positivity
  · filter_upwards [near_frames F z,hxy] with k hk h
    have hs := ((hk _ h.1 h.2.1 _ h.2.2.1 h.2.2.2).2 (G k)).2.1
    have hδ : 0 ≤ relTol F k := by unfold relTol; positivity
    have hS : 0 ≤ smoothTol F k := by unfold smoothTol; positivity
    have hbig := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+relTol F k by linarith)
    have hpos := mul_nonneg (show 0 ≤ 1+relTol F k by linarith) hS
    unfold meanTol Frame.budget; linarith only [hbig,hpos,hδ]

/-- Complete f59-only handoff for a prover-2 caller. Regularity and modulus
division apply at *every* era; model-price radix fit only starts eventually. -/
theorem supply : E66NativeInput.Supply (F.physical z) nearStart (meanTol F) where
  regular := F.schedule.layout_regular
  tagDiv t := by
    change 2^F.tag (F.schedule.roundOf t) ∣ 2^(2*(F.schedule.layout t).half)
    apply Nat.pow_dvd_pow
    have h := F.tag.le_round (F.schedule.roundOf t)
    have h' := (F.schedule.layout_half_bounds t).1
    change 2^F.schedule.roundOf t ≤ _ at h'
    exact (h.trans (Nat.lt_two_pow_self.le.trans h')).trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))
  unit e i := by
    intro h; exact F.den_ne e.bits (row e) i ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero h))
  prime_le := by
    filter_upwards [F.sized_sites z] with a ha e he
    have hf := ((F.spec e.bits).H_pos.trans_le (ha e he).1)
    have h := (Nat.le_div_iff_mul_le (Nat.mul_pos (F.spec e.bits).h_pos (F.primeFact _).out.pos)).mp hf
    change 1 * (F.guard e.bits * F.prime e.bits) ≤ 2^e.bits at h
    rw [one_mul] at h
    exact (Nat.le_mul_of_pos_left (F.prime e.bits) (F.spec e.bits).h_pos).trans h
  zero := meanTol_zero F
  nonneg := meanTol_nonneg F
  rangeSum := by
    have eq (P : SitePlan) (s a : ℕ) : normalized P s a = E66NativeInput.mask P s a := by
      simp only [normalized,Pass,normFactor,E66NativeInput.mask,E66NativeInput.inactive,inactive]
      congr 1; split
      · rename_i h; exact if_pos h
      · rename_i h; exact if_neg h
    filter_upwards [range_normalized_near F z] with k hk x hx hx' y hy hy' n hn hc
    simpa only [← eq] using hk x hx hx' y hy hy' n hn hc

/-- No caller-supplied factory, arithmetic lemmas, scalar bounds or witnesses. -/
theorem actual_supply (policy : Policy) : E66NativeInput.Supply (actual.physical policy) nearStart (meanTol actual) :=
  supply actual policy

end E66NativeMean
