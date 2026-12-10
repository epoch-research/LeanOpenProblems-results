import Submission.Proof.PlaceEqualBasic
import Submission.Proof.PlaceOrderChart

/-! # One common calibration and signed square coordinates -/
namespace PlaceEqual
noncomputable section
open SecantZoom PlaceOrder Audit104.Height.Valuation IsLocalRing Finset
open scoped Classical
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {T : Table}
variable {C : Clock K} {B : Bars (K:=K) T} {D : Gauge K Γ} {s : K} {t a b : ℂ → ℤ}

abbrev G (C : Clock K) := clockGauge C
abbrev off (s : K) (p : Point K) := p.1-s

/-- Derived data after choosing one reference. The `b` and `a` arguments
are **site** functions; the two low offsets have nonzero pin-specific depth. -/
structure Frame (D : Gauge K Γ) (B : Bars (K:=K) T) (s : K) (t a b : ℂ → ℤ) : Prop where
  base : ∀ h∈T.sites, D.At (a h) (off s (B.site h))
  singleton : ∀ h∈T.sites, D.At (a h) (off s (B.pin (T.w h 2)))
  high : ∀ h∈T.sites, D.At (b h) ((B.site h).1-(B.pin (T.w h 2)).1)
  gap : ∀ h∈T.sites, a h<b h
  low : ∀ h∈T.sites, ∀ i : Fin 3, i≠2 → D.At (t (T.w h i)) (off s (B.pin (T.w h i))) ∧ a h<t (T.w h i)
  unlike : ∀ h∈T.sites, t (T.w h 0)=t (T.w h 1) → D.At (t (T.w h 1)) ((B.pin (T.w h 0)).1-(B.pin (T.w h 1)).1)

def Signed (D : Gauge K Γ) (B : Bars (K:=K) T) (s : K) (a : ℂ → ℤ) :=
  ∀ h∈T.sites, ∀ g∈T.sites, D.At (min (-a h) (-a g)) (rx s (B.site h).1+rx s (B.site g).1)

theorem Frame.cut (F : Frame D B s t a b) {S : Finset ℂ} (hs : S⊆T.sites) : Frame D (B.cut S hs) s t a b :=
  ⟨fun _ hh => F.base _ (hs hh),fun _ hh => F.singleton _ (hs hh),fun _ hh => F.high _ (hs hh),fun _ hh => F.gap _ (hs hh),fun _ hh => F.low _ (hs hh),fun _ hh => F.unlike _ (hs hh)⟩
theorem Signed.cut (U : Signed D B s a) {S : Finset ℂ} (hs : S⊆T.sites) : Signed D (B.cut S hs) s a := fun _ hh _ hg => U _ (hs hh) _ (hs hg)

theorem Signed.inj (U : Signed D B s a) : Set.InjOn (fun h => rz s (B.site h).1) T.sites := by
  intro h hh g hg eq
  have z : (rx s (B.site h).1)^2-(rx s (B.site g).1)^2=0 := sub_eq_zero.mpr eq; rw [sq_sub_sq] at z
  have r := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (U _ hh _ hg).nz)
  exact B.sx hh hg (sub_left_inj.mp (inv_injective r))

theorem clock_ord {n : ℤ} {x : K} (h : (G C).At n x) : C.ord x=n := (clock_at C _ h.nz).unique h

theorem pi_scale (C : Clock K) (n : ℤ) : (G C).At n (C.π^n) := by
  have e := clock_at C (C.π^n) (zpow_ne_zero _ C.pi_ne)
  rwa [Clock.ord,ord_zpow,C.order_one,mul_one] at e

/-- A normalized residue coefficient (only used when its argument is integral). -/
def coeff (C : Clock K) (x : K) := rd C x-rd C 0

theorem coeff_res {x : K} (h : (G C).Near 0 x) : Res C x (coeff C x) := by
  have m : (G C).v x ≤ 1 := by simpa [Gauge.Near] using h
  have mem : x∈C.O := m
  have o := (mem_valuationSubring_iff_ord_nonneg C.v).mp mem
  simpa [coeff] using (rd_sub C (x:=x) (y:=0) (by simpa using o))

theorem res_add {x y : K} {c d : C.k} (h : Res C x c) (j : Res C y d) : Res C (x+y) (c+d) := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := j; exact ⟨add_mem u v,map_add _ (⟨x,u⟩ : C.O) ⟨y,v⟩⟩
theorem res_sub {x y : K} {c d : C.k} (h : Res C x c) (j : Res C y d) : Res C (x-y) (c-d) := by simpa only [sub_eq_add_neg] using res_add h j.neg

theorem deep_res {x : K} : (G C).Deep 0 x ↔ Res C x 0 := by
  change C.v x < (G C).ρ^0 ↔ _; rw [zpow_zero]; constructor
  · intro h; exact ⟨h.le,(residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff K C.v).mpr h)⟩
  · rintro ⟨u,h⟩; exact (Valuation.mem_maximalIdeal_iff K C.v).mp ((residue_eq_zero_iff _).mp h)

theorem at_res {x : K} {r : C.k} (h : Res C x r) (ne : r≠0) : (G C).At 0 x := by
  obtain ⟨u,hr⟩ := h; change C.v x = (G C).ρ^0; rw [zpow_zero]; apply le_antisymm u
  exact le_of_not_gt (fun lt => ne (hr.symm.trans ((residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff K C.v).mpr lt))))

theorem unit_res {x : K} (h : OneMod (G C) x) : Res C x 1 := by
  simpa using res_add (deep_res.mp h) (show Res C 1 1 from ⟨one_mem _,map_one _⟩)

def lc (C : Clock K) (r : ℤ) (x : K) := coeff C (x/C.π^r)

theorem lc_read {r : ℤ} {x : K} (h : (G C).Near r x) : Res C (x/C.π^r) (lc C r x) := coeff_res (by simpa using near_div h (pi_scale C r))
theorem lc_nz {r : ℤ} {x : K} (h : (G C).At r x) : lc C r x≠0 := (lc_read h.le).nz (div_ne_zero h.nz (zpow_ne_zero _ C.pi_ne)) (by simpa using clock_ord (h.div (pi_scale C r)))

/-- A signed sector with absolute loss. We only need exclusion of antipodes,
so dedicating the two names `c,-c` works in place of angular bins. -/
theorem select_signed [CharZero C.k] (F : Frame (G C) B s t a b) : ∃ S : Finset ℂ, ∃ hs : S⊆T.sites,
    T.sites.card≤4*S.card ∧ Signed (G C) (B.cut S hs) s a := by
  let x h := rx s (B.site h).1; let c h := lc C (-a h) (x h)
  have v {h} (hh : h∈T.sites) : (G C).At (-a h) (x h) := (F.base _ hh).inv
  have diff h (hh : h∈T.sites) : c h≠ -c h := by
    intro eq; have z : (2:C.k)*c h=0 := by linear_combination eq
    exact (mul_ne_zero (by norm_num) (lc_nz (v hh))) z
  obtain ⟨S,hs,cap,apart⟩ := separate T.sites c (fun h => -c h) diff
  refine ⟨S,hs,cap,fun h hh g hg => ?_⟩
  change (G C).At (min (-a h) (-a g)) (x h+x g)
  by_cases eq : -a h= -a g
  · rw [eq,min_self]; have r := res_add (lc_read (v (hs hh)).le) (lc_read (v (hs hg)).le)
    change Res C _ (c h+c g) at r; rw [eq,← add_div] at r
    have at0 := at_res r (fun e => apart _ hh _ hg (eq_neg_of_add_eq_zero_left e))
    simpa [zpow_ne_zero _ C.pi_ne] using at0.mul (pi_scale C (-a g))
  · exact sum_at_min (v (hs hh)) (v (hs hg)) eq
end
end PlaceEqual
