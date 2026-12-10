import Submission.E66RowBudget
import Submission.E66MixedGate

/-! # The bad-wide budget in the f118 physical check and expected pool mass

Numerical geometry and slope units are consequences of the cohort. The cover,
frames, distinct gate addresses and prices below are policy/matching inputs,
not assumptions about a bad cardinality, a shift expectation, or a rate.
-/
noncomputable section
namespace E66RowTags
open E66Layout E66Cohort E66NativeInput E66NearKey E66Time Finset Filter
open E66MixedBad (Geometry Units ltag rtag grid Check GateOK)
open MeasureTheory Real

theorem physical_units {q : Requests} (F : Factory q) (z : Policy) (s t M n : ℕ) :
    Units (F.physical z) s t M n := fun _ _ ↦
  ⟨fun e _ ↦ F.den_ne e.bits (row e) _,fun e _ ↦ F.den_ne e.bits (row e) _,fun e _ _ ↦ F.sum_ne e.bits (row e) _ (row e) _⟩

section
variable (F : Factory {}) (z : Policy)
local notation "P" => F.physical z

/-- On the grid chosen by f118 (including right-on-tie), the *only* input for
`Geometry` not already supplied by the physical near dyad is policy coverage. -/
theorem near_geometry : ∀ᶠ k : ℕ in atTop, ∀ x y, inBand k x → inBand k y →
    let s := (P).era x; let t := (P).era y; let L := grid P s t
    (Covered P s t → Geometry P L s t (wide P s t)) ∧ L.period ≤ nearStart k := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (F.sized_sites z)
  filter_upwards [nearStart_tendsto.eventually_ge_atTop N,F.near_tag_guards z,F.near_dyads z,near_rates F z]
    with k hk hg hp hr x y hx hy
  let s := (P).era x; let t := (P).era y; let M := wide P s t; let L := grid P s t
  have H := hr x y hx hy
  obtain ⟨w,hw,hL⟩ : ∃ w, inBand k w ∧ L=(P).layout ((P).era w) := by
    dsimp only [L,grid]; split; exacts [⟨y,hy,rfl⟩,⟨x,hx,rfl⟩]
  have slot (u : Slot) (hu : u∈L.slots) : M ∣ (P).guard u.bits ∧ (P).guard u.bits ∣ u.radix ∧
      (P).guard u.bits*(P).prime u.bits ≤ u.radix := by
    have link (e : Link) (he : e∈((P).layout ((P).era w)).links) : M ∣ (P).guard e.bits ∧
        (P).guard e.bits ∣ 2^e.bits ∧ (P).guard e.bits*(P).prime e.bits ≤ 2^e.bits := by
      have fs := hN w (hk.trans hw.1) e he
      have l := (hg w hw.1 hw.2 x hx.1 hx.2 e he).1
      have r := (hg w hw.1 hw.2 y hy.1 hy.2 e he).1
      have hM : M ∣ (P).guard e.bits := by
        rcases le_total ((P).tagMod s) ((P).tagMod t) with h|h
        · simpa only [M,wide,max_eq_right h] using r
        · simpa only [M,wide,max_eq_left h] using l
      have hpos := Nat.mul_pos ((P).guard_pos e.bits) ((P).isPrime e.bits).pos
      have one : 1 ≤ 2^e.bits / ((P).guard e.bits*(P).prime e.bits) := (F.spec e.bits).H_pos.trans_le fs.1
      exact ⟨hM,fs.2.2.1,by simpa only [one_mul] using (Nat.le_div_iff_mul_le hpos).mp one⟩
    rw [hL] at hu
    rcases mem_union.mp hu with hu|hu <;> obtain ⟨e,he,rfl⟩ := mem_image.mp hu <;> exact link e he
  have reg : L.Regular := hL ▸ F.schedule.layout_regular _
  have half : 0<L.half := hL ▸ (Nat.two_pow_pos _).trans_le (F.schedule.layout_half_bounds _).1
  obtain ⟨u,⟨hu,h0⟩,_⟩ := reg.xpos.2 0 le_rfl half
  have hmem : u∈L.slots := mem_union_left _ hu
  obtain ⟨hgh,hW,_⟩ := slot u hmem
  have hper := (hp w hw.1 hw.2).2
  refine ⟨fun cov ↦ E66MixedBad.geometry_of_covers cov reg ⟨u,hmem⟩ (Nat.eq_zero_of_le_zero h0.1)
    H.pitches.pos H.pitches.nested hgh (hgh.trans hW) (fun v hv ↦ (slot v hv).2.2),?_⟩
  change L.period ≤ nearStart k
  rw [hL]; exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hper

/-- Check for the known numerical tolerance, on every represented pair and
at every target; only f90 cover and the two f104 frames remain. -/
theorem near_check : ∀ᶠ k : ℕ in atTop, ∀ x y, inBand k x → inBand k y → ∀ n,
    let s := (P).era x; let t := (P).era y
    Covered P s t → Frame P s t → Frame P t s → Check P s t n (nearStart k) (rowTol F k) := by
  filter_upwards [near_geometry F z,near_clip_budget F z] with k geo budget x y hx hy n
  dsimp only; intro cov fr rev
  have g := geo x y hx hy
  exact ⟨_,_,g.1 cov,physical_units F z _ _ _ n,fr,rev,g.2.trans (Nat.le_succ _),budget x y hx hy n⟩

private theorem rowTol_nonneg (k : ℕ) : 0 ≤ rowTol F k := by unfold rowTol rowBadRate; positivity

/-- Covers and frames are tested only on represented pairs. For every subset
of the ordered near band, including arbitrary subwindows of a coarse block. -/
theorem near_integral : ∀ᶠ k : ℕ in atTop, ∀ n, 2^k ≤ n → n < 2^(k+1) → ∀ S : Finset ℕ,
    (∀ a∈S, nearStart k ≤ a ∧ a<n-a) →
    (∀ a∈S, let s := (P).era a; let t := (P).era (n-a); Covered P s t ∧ Frame P s t ∧ Frame P t s) →
    (∀ a∈S, (P).addr a ≠ (P).addr (n-a)) → (∀ a∈S, GateOK P a ∧ GateOK P (n-a)) →
    (∫ τ, ((P).host ((P).shift τ)).mass n (badClip P n S ∩ ((P).host ((P).shift τ)).pool n) ∂(P).tableLaw) ≤
      4 * rowTol F k * ((2*π+2)*((k:ℝ)+2)) := by
  classical
  filter_upwards [F.near_dyads z,near_check F z] with k hd hc n hn hn' S near frames adr ok
  let H := nearStart k; let u := (P).era H
  let T := ({u,u+1} : Finset ℕ) ×ˢ ({u,u+1} : Finset ℕ)
  have hm : H≤n := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le k (depth k))).trans hn
  have covers a (ha : a∈S) : inBand k a ∧ inBand k (n-a) := by have hh := near a ha; dsimp [inBand]; omega
  have inmenu p (hp : inBand k p) : (P).era p ∈ ({u,u+1} : Finset ℕ) := by
    rcases (hd p hp.1 hp.2).1 with he|he <;> simp [u,H,he]
  have sub : S ⊆ Ico H (n+1-H) := by
    intro a ha; have hh := near a ha; dsimp [H]; apply mem_Ico.mpr; omega
  have check a (ha : a∈S) := hc a (n-a) (covers a ha).1 (covers a ha).2 n (frames a ha).1 (frames a ha).2.1 (frames a ha).2.2
  have ht : T.card ≤ 4 := by simp [T]
  exact (E66MixedBad.integral_badClip_band_le S sub (H:=H) le_rfl (by omega) T
    (fun a ha ↦ mem_product.mpr ⟨inmenu a (covers a ha).1,inmenu (n-a) (covers a ha).2⟩)
    (rowTol_nonneg F k) check hn' (fun a ha ↦ (near a ha).2) adr ok).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (rowTol_nonneg F k)) (by positivity [pi_pos]))
end

/-- f118's actual master law and ordered pool. `K` is arbitrary *after* the
construction; the dyad threshold is independent of the represented clip. -/
theorem tuned_integral (inner : ℕ → ℕ) (outer : Charge {}) (z : Policy) (K : ℝ) :
    let F := tuned inner outer; let P := F.physical z
    ∀ᶠ k : ℕ in atTop, ∀ n, 2^k ≤ n → n < 2^(k+1) → ∀ S : Finset ℕ,
    (∀ a∈S, nearStart k ≤ a ∧ a<n-a) →
    (∀ a∈S, let s := P.era a; let t := P.era (n-a); Covered P s t ∧ Frame P s t ∧ Frame P t s) →
    (∀ a∈S, P.addr a ≠ P.addr (n-a)) → (∀ a∈S, GateOK P a ∧ GateOK P (n-a)) →
    (∫ τ, (P.host (P.shift τ)).mass n (badClip P n S ∩ (P.host (P.shift τ)).pool n) ∂P.tableLaw) ≤
      (k:ℝ)*Real.exp (-K*(32:ℝ)^(dim F k))/2 := by
  let F := tuned inner outer
  filter_upwards [near_integral F z,tuned_tol inner outer 8 K,eventually_ge_atTop 1] with k h ht hk n hn hn' S hs hf ha ho
  apply (h n hn hn' S hs hf ha ho).trans
  have hd : 1≤dim F k := Nat.one_le_two_pow
  have hx : (256:ℝ) ≤ 2^(8*dim F k) := by
    have he : 8≤8*dim F k := by omega
    exact (by norm_num : (256:ℝ) = 2^8).le.trans (pow_le_pow_right₀ (by norm_num) he)
  have hh := (mul_le_mul_of_nonneg_right hx (rowTol_nonneg F k)).trans ht
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hfac : 4*((2*π+2)*((k:ℝ)+2)) ≤ 128*k := by nlinarith [pi_lt_four,mul_le_mul_of_nonneg_right pi_lt_four.le (Nat.cast_nonneg k)]
  calc
    _ = (4*((2*π+2)*((k:ℝ)+2)))*rowTol F k := by ring
    _ ≤ (128*k)*rowTol F k := mul_le_mul_of_nonneg_right hfac (rowTol_nonneg F k)
    _ = (k:ℝ)/2 * (256*rowTol F k) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ)≤k/2)).trans_eq (by ring)

end E66RowTags
