import Submission.R970.FlowMarked12

/-! # Eventual power windows and extraction by list index -/
namespace LowerFlow12
open Finset Real Filter
open scoped Classical
noncomputable section
variable {S C : Type*}
namespace Flow

/-- Only the threshold (not the mass constant) depends on batch length, local success constant,
and exponents. In particular one can take a=.04, b=.07 in f167/f185. -/
theorem eventually_window {m : ℕ} {c a b : ℝ} (hm : 0 < m) (hc : 0 < c) (hab : a < b) (hb : b < 1) :
    ∀ᶠ L : ℝ in atTop, Window m c (L^a) (L^b) L := by
  have hr := rate_pos hm hc
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (log 100/(1-b)),
    Real.tendsto_log_atTop.eventually_ge_atTop ((log 3 + 2*log (B m) + 1/rate m c)/(b-a))] with L hone h1 h2
  have hL : 0 < L := zero_lt_one.trans_le hone
  have hlo := Real.rpow_pos_of_pos hL a
  have hhi := Real.rpow_pos_of_pos hL b
  have h1' := (div_le_iff₀ (sub_pos.mpr hb)).1 h1
  have h2' := (div_le_iff₀ (sub_pos.mpr hab)).1 h2
  have hB := Real.log_nonneg (B_one m)
  have hthree : 0 < 3*L^a := by positivity
  have htop : 0 < L^b/B m := div_pos hhi (B_pos m)
  have hf : 1/rate m c ≤ b*log L - log (B m) - (log 3 + a*log L) - log (B m) := by linarith only [h2']
  refine ⟨hlo,?_,?_,?_⟩
  · apply (Real.log_le_log_iff hhi (by positivity)).1
    rw [Real.log_rpow hL,Real.log_div hL.ne' (by norm_num)]; linarith only [h1']
  · apply (Real.log_lt_log_iff hthree htop).1
    rw [Real.log_div hhi.ne' (B_pos _).ne',Real.log_mul (by norm_num) hlo.ne',Real.log_rpow hL,Real.log_rpow hL]
    linarith only [hf,one_div_pos.mpr hr,hB]
  · rw [budget,Real.log_div hhi.ne' (B_pos _).ne',Real.log_mul (by norm_num) hlo.ne',Real.log_rpow hL,Real.log_rpow hL]
    have hh := (div_le_iff₀ hr).1 hf; linarith only [hh]

variable (D : Flow S C)
/-- Uniform in the actual code and even in the predicate once its local constant is supplied. -/
theorem eventually_marked_mass {m : ℕ} {c a b : ℝ} (hm : 0 < m) (hc : 0 < c) (hab : a < b) (hb : b < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (x : S), D.Y x ≤ L^a → ∀ mark : S → List C → Prop,
      (∀ z, L^a ≤ D.Y z → D.Y z ≤ L^b → c*D.t z/D.Y z ≤ D.q m mark z) →
      D.phi x/(12*L) ≤ ∑ w ∈ D.prefixes m mark (L^a) (L^b) L x, D.raw w := by
  filter_upwards [eventually_window hm hc hab hb] with L hL x hx mark hq
  exact D.marked_mass hm hc hL mark hq x hx

/-- Finite set of possible starts of a physical subword. The local predicate is not reapplied
at a hypothetical changed endpoint: `take` and `drop` use THIS returned code. -/
def starts (m : ℕ) (mark : S → List C → Prop) (lo hi : ℝ) (x : S) (w : List C) :=
  (range (w.length+1)).filter fun i =>
    let z := D.last x (w.take i)
    let b := (w.drop i).take m
    i+m ≤ w.length ∧ lo ≤ D.Y z ∧ D.Y z < hi ∧ b ∈ D.words m z ∧ mark z b ∧ D.Y (D.last z b) ≤ hi

lemma starts_nonempty {m : ℕ} {mark : S → List C → Prop} {lo hi : ℝ} {x : S} {w : List C}
    (h : D.Occurs m mark lo hi x w) : (D.starts m mark lo hi x w).Nonempty := by
  obtain ⟨u,b,v,rfl,_,hl,hh,hb,hm,he⟩ := h
  have hlen := ((D.mem_words ..).mp hb).1
  refine ⟨u.length,mem_filter.mpr ⟨mem_range.mpr (by simp),?_⟩⟩
  subst m; simpa using And.intro (show u.length+b.length ≤ (u++(b++v)).length by simp) ⟨hl,hh,hb,hm,he⟩

/-- Canonical earliest index under the supplied pattern test. If a downstream *quantized* test
contains the guaranteed narrow pattern, it can use the same minimum construction. -/
def firstStart (m : ℕ) (mark : S → List C → Prop) (lo hi : ℝ) (x : S) (w : List C) : ℕ :=
  if h : (D.starts m mark lo hi x w).Nonempty then (D.starts m mark lo hi x w).min' h else w.length
lemma firstStart_spec {m : ℕ} {mark : S → List C → Prop} {lo hi : ℝ} {x : S} {w : List C}
    (h : D.Occurs m mark lo hi x w) : D.firstStart m mark lo hi x w ∈ D.starts m mark lo hi x w ∧
    ∀ i ∈ D.starts m mark lo hi x w, D.firstStart m mark lo hi x w ≤ i := by
  simp only [firstStart,dif_pos (D.starts_nonempty h)]
  exact ⟨min'_mem _ _,fun i hi => min'_le _ i hi⟩

end Flow
end
end LowerFlow12
