import Submission.E66NearMeta
import Submission.E66Time

/-!
# Single-key partner eras for the literal numerical calendar

Optional adapter, so projects using a different era calendar only need
`E66NearMeta`. At a cut use `Geometry.aligned` on the *actual* periods. The
own period can be smaller or larger than the oldest partner period.
-/

namespace E66NearMeta
open E66Layout E66NearRow E66Time Finset Filter

variable {C : Calendar} {w : ℕ → ℕ}

/-- Passing a successor cut, including on the finite prefix before `cut 0`. -/
theorem time_lt_era_iff (g : C.Geometry w) (x e : ℕ) : e < C.era x ↔ C.cut (e+1) ≤ x := by
  by_cases hx : C.cut 0 ≤ x
  · exact g.le_era_iff hx
  · have he : ¬ C.cut (e+1) ≤ x := fun hc ↦ hx ((g.cut_strictMono.monotone (Nat.zero_le _)).trans hc)
    simp [g.era_initial (Nat.lt_of_not_ge hx), he]

/-- If the own era is at most one newer than the oldest partner era, **every**
relevant cut is aligned on the own grid. No global alignment of the *earlier*
cuts to that grid is asserted. The upper end of the window is arbitrary. -/
theorem time_alignedCuts (g : C.Geometry w) {lo s : ℕ} (hs : s ≤ C.era lo + 1) (hi : ℕ) :
    AlignedCuts (C.Q s) C.cut lo hi := by
  intro e hafter _
  have hle : C.era lo ≤ e := le_of_not_gt fun h ↦ hafter.not_ge ((time_lt_era_iff g lo e).mp h)
  exact (g.Q_dvd_Q (show s ≤ e+1 by omega)).trans (g.aligned e).2

/-- On the numerical calendar, an equal own-grid quotient forces equal partner
era. In particular no prior guess at the partner era is used. -/
theorem time_era_of_div (g : C.Geometry w) {s b d lo : ℕ} (hs : s ≤ C.era lo + 1)
    (hb : lo ≤ b) (hd : lo ≤ d) (he : b / C.Q s = d / C.Q s) : C.era b = C.era d :=
  era_eq_of_aligned_cuts (C.Q_pos _) (fun x _ e ↦ time_lt_era_iff g x e) (time_alignedCuts g hs (max b d))
    (mem_Icc.mpr ⟨hb, le_max_left ..⟩) (mem_Icc.mpr ⟨hd, le_max_right ..⟩) he

variable {P : SitePlan} {s t a b c d n lo : ℕ}

/-- Direct specialization of the macro result to actual plan eras from f79.
Only the period at `s` needs identifying. -/
theorem time_partner_era_of_top (g : C.Geometry w) (era : P.era = C.era)
    (period : (P.layout s).period = C.Q s) (hab : a+b=n) (hcd : c+d=n)
    (hk : P.keyAt s a = P.keyAt t c) (htop : carryAt a b (2*(P.layout s).half) = carryAt c d (2*(P.layout s).half))
    (hs : s ≤ C.era lo + 1) (hb : lo ≤ b) (hd : lo ≤ d) : P.era b = P.era d := by
  rw [era]; apply time_era_of_div g hs hb hd
  rw [← period]; exact partner_div_of_top hab hcd hk htop

/-- Use the actual f79 `near_dyad` theorem to discharge the own-era bound,
then the actual f80 top carry from the guarded own key. There is **no**
separate assumption that the partner half-open cuts do not straddle a macro. -/
theorem near_dyad_partner_era (g : C.Geometry w) (era : P.era = C.era)
    (period : (P.layout (P.era a)).period = C.Q (P.era a)) (hab : a+b=n) (hcd : c+d=n)
    (hk : P.key a = P.key c) (reg : (P.layout (P.era a)).Regular) (hg : Guarded P (P.era a) n a)
    {k depth : ℕ} (hinit : C.cut 0 ≤ 2^(k-depth)) (hwait : depth ≤ C.L (round C.N (C.era (2^(k-depth))+1)))
    (ha : 2^(k-depth) ≤ a) (ha' : a < 2^(k+1)) (hb : 2^(k-depth) ≤ b) (hd : 2^(k-depth) ≤ d) :
    P.era b = P.era d := by
  apply time_partner_era_of_top g era period hab hcd hk (carries_of_keyAt hab hcd hk reg hg).top _ hb hd
  rw [era]
  rcases g.near_dyad hinit hwait ha ha' with he | he <;> omega

/-- In f79's eventual near bands the bounded-alignment hypothesis is automatic,
for both members of its two-era menu. -/
theorem eventually_time_alignedCuts {level : ℕ → ℕ} (g : C.Geometry (width level))
    (hj : ∀ n, level n ≤ n) (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L)
    (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n) :
    ∀ᶠ k in atTop, ∀ x, nearStart k ≤ x → x < 2^(k+1) → ∀ hi,
      AlignedCuts (C.Q (C.era x)) C.cut (nearStart k) hi := by
  filter_upwards [g.eventually_near_dyads hj hd hN hL hspace] with k hk
  intro x hx hx' hi
  apply time_alignedCuts g _ hi
  rcases (hk x hx hx').1 with he | he <;> omega

end E66NearMeta
