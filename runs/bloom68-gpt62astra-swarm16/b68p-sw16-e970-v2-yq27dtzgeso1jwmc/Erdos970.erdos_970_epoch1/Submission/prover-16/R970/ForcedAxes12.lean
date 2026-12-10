import Submission.R970.MeshCells12

/-! # Separated requests for s short prime axes, the r axis and two guards

Every rectangular factor below is a union of intrinsically productive *full*
cells. The inner intervals tested by Mertens leave a halfwidth of rounding room.
-/
namespace Forced12
open Finset Real Flow6
open scoped Classical
noncomputable section

def width (s : ℕ) : ℝ := 1/(1000*((s:ℝ)+1))
def center (s i : ℕ) : ℝ := if i < s then 40/100+40*((i:ℝ)+1)*width s
  else if i = s then 39/80 else if i = s+1 then 117/200 else 123/200

def bot (s i : ℕ) := center s i - 2*width s
def top (s i : ℕ) := center s i + 2*width s
def axis (s : ℕ) (η Y : ℝ) (i : ℕ) := pool η (bot s i * Y) (top s i * Y)

lemma width_pos (s : ℕ) : 0 < width s := by dsimp [width]; positivity
lemma width_id (s : ℕ) : ((s:ℝ)+1)*width s = 1/1000 := by
  dsimp [width]; field_simp
lemma width_le (s : ℕ) : width s ≤ 1/1000 := by
  nlinarith only [width_id s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (width_pos s).le]
lemma short_center {s i : ℕ} (hi : i < s) : 40/100 ≤ center s i ∧ center s i ≤ 44/100 := by
  have hle : (i:ℝ)+1 ≤ (s:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hi.le 1
  have h := mul_le_mul_of_nonneg_right hle (width_pos s).le
  rw [width_id] at h; simp only [center,if_pos hi]
  constructor
  · have h0 : 0 ≤ ((i:ℝ)+1)*width s := mul_nonneg (by positivity) (width_pos s).le
    linarith only [h0]
  · linarith only [h]

/-- Bounds on the CLOSED cell hulls, strictly within the stated broad envelopes.
The short-slot halfwidth is `.002/(s+1)`, smaller than the f167 inner marker halfwidth. -/
theorem slot_spans (s i : ℕ) :
    (i < s → 39/100 < bot s i ∧ top s i < 45/100) ∧
    (i = s → 48/100 < bot s i ∧ top s i < 50/100) ∧
    (i = s+1 → 58/100 < bot s i ∧ top s i < 59/100) ∧
    (i = s+2 → 61/100 < bot s i ∧ top s i < 62/100) := by
  have h := width_le s
  refine ⟨?_,?_,?_,?_⟩
  · intro hi; obtain ⟨hl,hu⟩ := short_center hi; dsimp [bot,top]; constructor <;> linarith only [hl,hu,h]
  · rintro rfl; simp only [bot,top,center,lt_self_iff_false,if_false,if_true]; constructor <;> linarith only [h]
  · rintro rfl; simp only [bot,top,center,show ¬s+1<s by omega,show s+1≠s by omega,if_false,if_true]; constructor <;> linarith only [h]
  · rintro rfl; simp only [bot,top,center,show ¬s+2<s by omega,show s+2≠s by omega,show s+2≠s+1 by omega,if_false]; constructor <;> linarith only [h]

lemma span {s i : ℕ} (hi : i < s+3) : 39/100 ≤ bot s i ∧ top s i ≤ 62/100 := by
  obtain ⟨hs,hr,ha,hb⟩ := slot_spans s i
  rcases (show i < s ∨ i = s ∨ i = s+1 ∨ i = s+2 by omega) with h|h|h|h
  · specialize hs h; constructor <;> linarith [hs.1,hs.2]
  · specialize hr h; constructor <;> linarith [hr.1,hr.2]
  · specialize ha h; constructor <;> linarith [ha.1,ha.2]
  · specialize hb h; constructor <;> linarith [hb.1,hb.2]

/-- Different axes have disjoint closures, not merely disjoint selected vertices. -/
theorem slot_gap {s i j : ℕ} (hij : i < j) (hj : j < s+3) : top s i < bot s j := by
  obtain ⟨hs,hr,ha,_⟩ := slot_spans s i
  obtain ⟨_,hr',ha',hb'⟩ := slot_spans s j
  by_cases hj' : j < s
  · have hi' := hij.trans hj'
    have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have h := mul_le_mul_of_nonneg_right hh (width_pos s).le
    simp only [top,bot,center,if_pos hi',if_pos hj']; linarith only [h,width_pos s]
  · rcases (show j=s ∨ j=s+1 ∨ j=s+2 by omega) with h|h|h
    · linarith only [(hs (by omega)).2,(hr' h).1]
    · rcases (show i<s ∨ i=s by omega) with h'|h'
      · linarith only [(hs h').2,(ha' h).1]
      · linarith only [(hr h').2,(ha' h).1]
    · rcases (show i<s ∨ i=s ∨ i=s+1 by omega) with h'|h'|h'
      · linarith only [(hs h').2,(hb' h).1]
      · linarith only [(hr h').2,(hb' h).1]
      · linarith only [(ha h').2,(hb' h).1]

theorem axis_log {s i p : ℕ} {η Y : ℝ} (hη : 0 < η) (hp : p ∈ axis s η Y i) :
    p.Prime ∧ bot s i*Y ≤ ell p ∧ ell p < top s i*Y := by
  obtain ⟨hr,_,hl,hu⟩ := (mem_pool hη).1 hp
  obtain ⟨hl',hu'⟩ := idx_bounds hη hr
  exact ⟨hr,hl.trans hl',hu'.trans_le hu⟩

theorem axis_mass {C η Y : ℝ} (hM : MassError C) {s : ℕ} (h : Ready C (width s) η Y)
    {i : ℕ} (hi : i < s+3) : width s/2 ≤ mass (axis s η Y i) :=
  full_slot_mass hM h (width_pos s) (span hi).1 (le_trans (span hi).2 (by norm_num))

end
end Forced12
