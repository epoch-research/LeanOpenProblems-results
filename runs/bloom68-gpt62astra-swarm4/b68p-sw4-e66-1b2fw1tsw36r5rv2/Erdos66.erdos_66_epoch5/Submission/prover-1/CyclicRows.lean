import Submission.Precision
import Submission.NearCyclic
import Submission.GuardedRows

/-! # Central masses and relative bounds for the clipped design rows -/

noncomputable section
namespace Erdos66.Assembly.Design
open Finset Schedule NearMean Radix GuardedCell
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

abbrev Active (s f : ℕ) : Prop := W.S.start s ≤ f ∧ f < s+1
def rowLo (s t : ℕ) := min (W.S.start s) (W.S.start t)
def rowLen (s t : ℕ) := max s t + 1 - W.rowLo s t
def midWidth (s t : ℕ) := W.S.D (min s t) / W.S.U (max s t)

lemma rowLo_eq (s t : ℕ) : W.rowLo s t = W.S.start (min s t) :=
  (show Monotone W.S.start from fun _ _ h ↦ Nat.succ_le_succ (W.S.W.bottom_mono h)).map_min.symm

lemma rowLo_le (s t : ℕ) : W.rowLo s t ≤ max s t+1 := by
  rw [W.rowLo_eq, Ladder.start]; have := W.S.W.cut (min s t); omega

lemma rowLen_le {s t : ℕ} (h : Adj s t) : W.rowLen s t ≤ W.S.W.m (max s t)+1 := by
  obtain ⟨hs,ht⟩ := h
  have hm := W.S.W.length_mono (show min s t ≤ max s t by omega)
  have := W.S.W.cut (min s t); rw [rowLen,W.rowLo_eq,Ladder.start]; omega

lemma mid_dvd {s t : ℕ} (h : Adj s t) : W.S.U (max s t) ∣ W.S.D (min s t) :=
  W.S.tiered_U_dvd_near (by obtain ⟨_,_⟩ := h; omega)

lemma midWidth_pos {s t : ℕ} (h : Adj s t) : 0 < W.midWidth s t :=
  Nat.div_pos (Nat.le_of_dvd (W.S.B_pos _) (W.mid_dvd h))
    (prod_pos fun f _ ↦ W.fam.hK f)

/-- One extra test only at `d`, always on the first endpoint. Both targets are
actual digits of the sum, not digits of an independently chosen residue. -/
def badRow (s n d f i z : ℕ) : Prop := gateRow W.lay s f i z ∧
  (f = d → BadFirst W.fam f (digit W.lay.K f n) (digit W.lay.M f n) i z)

def cyclicBadFirst (s t n d : ℕ) := cyclicCount W.lay.K W.lay.M
  (W.badRow s n d) (gateRow W.lay t) (max s t+1) n

lemma badRow_miss {d f : ℕ} (s n : ℕ) (h : f ≠ d) : W.badRow s n d f = gateRow W.lay s f := by
  funext i z; simp [badRow,h]

private lemma gate_on {s f : ℕ} (h : W.Active s f) : gateRow W.lay s f = W.lay.allowed f := by
  funext i z; exact propext ⟨fun e ↦ e h.1 h.2,fun e _ _ ↦ e⟩

private lemma gate_off {s f : ℕ} (h : ¬ W.Active s f) : gateRow W.lay s f = fun _ _ ↦ True := by
  funext i z; exact propext ⟨fun _ ↦ trivial, fun _ hl hu ↦ (h ⟨hl,hu⟩).elim⟩

lemma gates_below {s t f : ℕ} (hf : f < W.rowLo s t) (i z : ℕ) :
    gateRow W.lay s f i z ∧ gateRow W.lay t f i z := by
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hf
  exact ⟨fun h _ ↦ (hs.not_ge h).elim,fun h _ ↦ (ht.not_ge h).elim⟩

/-- Inverse density contributed by one endpoint in one coordinate. -/
def rowDen (s f : ℕ) : ℝ := if W.Active s f then (W.fam.p f : ℝ) else 1

def rowMass (s t f : ℕ) : ℝ := (W.lay.K f : ℝ) * clipBase W.lay.M (W.rowLo s t) f /
  (W.rowDen s f * W.rowDen t f)

lemma rowDen_pos (s f : ℕ) : 0 < W.rowDen s f := by
  unfold rowDen; split_ifs; exact Nat.cast_pos.mpr (W.S.p_pos f); norm_num

lemma rowMass_nonneg (s t f : ℕ) : 0 ≤ W.rowMass s t f :=
  div_nonneg (by positivity) (mul_nonneg (W.rowDen_pos s f).le (W.rowDen_pos t f).le)

private lemma mass_eq {s t f : ℕ} (h : W.rowLo s t ≤ f) : W.rowMass s t f =
    (W.fam.K f:ℝ)*(W.fam.R f:ℝ)^2*(if W.Active s f then 1 else (W.fam.p f:ℝ))*
      (if W.Active t f then 1 else (W.fam.p f:ℝ)) := by
  rw [rowMass,clipBase_of_le _ h,div_eq_iff (mul_pos (W.rowDen_pos ..) (W.rowDen_pos ..)).ne']
  change (W.fam.K f:ℝ)*(((W.fam.p f * W.fam.R f)^2:ℕ):ℝ) = _
  unfold rowDen; split_ifs <;> push_cast <;> ring

/-- Use no multiplicative tolerance in the clipped prefix. -/
def rowScale (s t : ℕ) (u : ℝ) (f : ℕ) : ℝ := if f < W.rowLo s t then 1 else u

/-- The local count to which `cyclicCount_bounds` applies. -/
abbrev clippedRow (s t n f : ℕ) (L R : ℕ → ℕ → Prop) (b c : ℕ) :=
  rowCount (W.lay.K f) (clipBase W.lay.M (W.rowLo s t) f) L R (digit W.lay.K f n)
    (digit (clipBase W.lay.M (W.rowLo s t)) f (n/prodBase W.lay.M (W.rowLo s t))) b c

lemma clipped_gates_bounds {s t n f b c : ℕ} {θ : ℝ} (hb : b ≤ 1) (hc : c ≤ 1)
    (h0 : 0 ≤ θ) (hr : W.rowLo s t ≤ f → W.flatTol f ≤ θ) :
    (W.clippedRow s t n f (gateRow W.lay s f) (gateRow W.lay t f) b c : ℝ) ∈ Set.Icc
      (W.rowMass s t f * W.rowScale s t (1-θ) f) (W.rowMass s t f * W.rowScale s t (1+θ) f) := by
  by_cases h : f < W.rowLo s t
  · obtain ⟨hs,ht⟩ := lt_min_iff.mp h
    have es : ¬ W.Active s f := fun e ↦ hs.not_ge e.1
    have et : ¬ W.Active t f := fun e ↦ ht.not_ge e.1
    rw [clippedRow,rowCount_clipBase_of_lt _ _ _ _ h (W.lay.hK _) (W.lay.hM _)
      (fun i _ z _ ↦ W.gates_below h i z) n b c hb hc]
    simp [rowScale,rowMass,rowDen,es,et,h]
  have hl := not_lt.mp h
  rw [clippedRow,digit_clipBase _ hl,clipBase_of_le _ hl]
  simp only [rowScale,if_neg h]
  let u := digit W.lay.K f n; let z := digit W.lay.M f n
  have hu : u < W.fam.K f := digit_lt _ _ _ (W.lay.hK _)
  have hz : z < W.lay.M f := digit_lt _ _ _ (W.lay.hM _)
  have ex {v : ℕ} (e : (v:ℝ) = W.rowMass s t f) :
      (v:ℝ) ∈ Set.Icc (W.rowMass s t f*(1-θ)) (W.rowMass s t f*(1+θ)) := by
    rw [e]; have := mul_nonneg (W.rowMass_nonneg s t f) h0; constructor <;> linarith
  by_cases hs : W.Active s f <;> by_cases ht : W.Active t f
  · rw [W.gate_on hs,W.gate_on ht]
    have e := abs_le.mp (rowCount_both W.fam W.S.start Ladder.topEnd (W.S.occ 32) f u z b c hu hz hb hc)
    have em : W.rowMass s t f = (W.fam.K f : ℝ)*(W.fam.R f:ℝ)^2 := by simp only [W.mass_eq hl,if_pos hs,if_pos ht,mul_one]
    have hK : (W.fam.K f:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W.fam.hK f).ne'
    have hR : (W.fam.R f:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W.fam.hR f).ne'
    have he : W.rowMass s t f * W.flatTol f = 2*(W.fam.R f:ℝ)^2*W.fam.ED f + 3*W.fam.K f*W.fam.R f := by
      rw [em,flatTol]; field_simp
    have err := mul_le_mul_of_nonneg_left (hr hl) (W.rowMass_nonneg s t f)
    rw [he] at err; rw [em] at err ⊢
    change (rowCount _ _ (W.lay.allowed f) (W.lay.allowed f) u z b c : ℝ) ∈ _
    constructor <;> linarith only [e.1,e.2,err]
  · rw [W.gate_on hs,W.gate_off ht]; apply ex
    rw [rowCount_left W.fam W.S.start Ladder.topEnd (W.S.occ 32) f u z b c hu hz hb hc,W.mass_eq hl]
    simp only [if_pos hs,if_neg ht]; push_cast; ring
  · rw [W.gate_off hs,W.gate_on ht]; apply ex
    rw [rowCount_right W.fam W.S.start Ladder.topEnd (W.S.occ 32) f u z b c hu hz hb hc,W.mass_eq hl]
    simp only [if_neg hs,if_pos ht]; push_cast; ring
  · rw [W.gate_off hs,W.gate_off ht]; apply ex
    rw [rowCount_free W.fam W.S.start Ladder.topEnd (W.S.occ 32) f u z b c hu hz hb hc,W.mass_eq hl]
    change ((W.fam.K f * (W.fam.p f * W.fam.R f)^2 : ℕ):ℝ) = _
    simp only [if_neg hs,if_neg ht]; push_cast; ring

/-- At the one marked coordinate use the restricted row theorem, not flatness. -/
lemma clipped_bad_le {s t n d b c : ℕ} (hs : W.Active s d) (ht : W.Active t d) (hb : b ≤ 1) (hc : c ≤ 1) :
    (W.clippedRow s t n d (W.badRow s n d d) (gateRow W.lay t d) b c : ℝ) ≤ W.rowMass s t d * W.badTol d := by
  have hl : W.rowLo s t ≤ d := (min_le_left ..).trans hs.1
  let u := digit W.lay.K d n; let z := digit W.lay.M d n
  have eg : W.badRow s n d d = fun i v ↦ W.lay.allowed d i v ∧ BadFirst W.fam d u z i v := by
    funext i v; simp only [badRow,W.gate_on hs,forall_const,u,z]
  rw [clippedRow,digit_clipBase _ hl,clipBase_of_le _ hl,eg,W.gate_on ht]
  have e := rowCount_badFirst_le W.fam W.S.start Ladder.topEnd (W.S.occ 32) d u z b c
    (digit_lt _ _ _ (W.lay.hK _)) (digit_lt _ _ _ (W.lay.hM _)) hb hc
  apply (Nat.cast_le.mpr e : (_:ℝ) ≤ _).trans_eq
  have hK : (W.fam.K d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W.fam.hK d).ne'
  have hR : (W.fam.R d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W.fam.hR d).ne'
  simp only [W.mass_eq hl,if_pos hs,if_pos ht,mul_one,badTol]; push_cast; field_simp

end Erdos66.Assembly.Design
