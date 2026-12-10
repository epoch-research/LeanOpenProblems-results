import Submission.Proof.HeightCalibrateBars
import Submission.Proof.HeightCalibrateScale

/-! One pass on the projection named by `T`. All operations are on the native
field. A caller can either return to its reference bar, or compare an intrinsic
side without paying for the gauge. -/
namespace HeightCalibrate
open Finset Slots Reading MixedMinor
noncomputable section
open scoped Classical
variable {I E F : Type*} [Field F] {T : Slots I E} {S : Finset E}

def primaryHeight (G : Reading I E F) (H : HeightLaw F) (T : Slots I E) (e : E) := H.H (D (G.pin (T.q e)) (G.pin (T.r e)))

def level (i j : ℕ) := 40^i*(40*anchorCost*j)
def passCost (B : ℕ) := 40^5*level (rounds B+1) 1

theorem level_ge (i j : ℕ) : j ≤ level i j := by
  have h : 1 ≤ 40^i := one_le_pow₀ (by decide)
  dsimp [level,anchorCost]; nlinarith only [Nat.mul_le_mul_right (8000000*j) h]
theorem level_succ (i j : ℕ) : level (i+1) j = 40*level i j := by unfold level; rw [pow_succ]; ring

structure Temp (G : Reading I E F) (H : HeightLaw F) (T : Slots I E) (C : Finset E) (b : ℕ) where
  a : Pt F
  z : Pt F
  apart : z.x ≠ a.x
  pins : ∀ i ∈ used T C, Cap H b (chart a z (G.pin i))
  sites : ∀ e ∈ C, Cap H b (chart a z (G.site e))

theorem select_parent {B : ℕ} (sc : Scale B T.pins.card) (den : T.pins.card^2 ≤ B*S.card) (hb : 0 < B) :
    Nonempty (T.Parent S sc.d sc.t sc.s) := by
  apply T.chooseParent _ _ _ _ sc.pos sc.initial sc.ambient
  have h := Nat.le_of_mul_le_mul_left (sc.density.trans den) hb
  have cap : T.hubs.card ≤ T.pins.card := card_le_card subset_union_left
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right sc.s cap) _).trans (by simpa only [mul_comm T.pins.card sc.s] using h)

theorem pass {B : ℕ} (sc : Scale B T.pins.card) (P : T.Parent S sc.d sc.t sc.s)
    (X : Finset I) (Z : Finset E) (hx : X.card ≤ exceptionCap B T.pins.card) (hz : Z.card ≤ cutSize B T.pins.card)
    (G : Reading I E F) (good : G.Good T (P.C X)) (H : HeightLaw F) (j price : ℕ)
    (cheap : ∀ e ∈ P.C X \ Z, primaryHeight G H T e ≤ j)
    (wall : WallPrice (Conic G.pos) T.q T.r (P.C X \ Z) price)
    (sparse : 2*rangeDen B*(seedDen (rangeDen B))^2*price ≤ T.pins.card^2) :
    Nonempty (Temp G H T (P.C X) (passCost B*j)) := by
  let V := P.V X; let C := P.C X; let M := C \ Z; let n := T.pins.card
  have loss := T.clean_loss P.A X
  have eq := card_sdiff_add_card_eq_card (filter_subset .. : C ⊆ P.A)
  have cov := cover₂ (S := C) (A := M) (B := Z) (by intro e he; by_cases h : e ∈ Z <;> simp [M,he,h])
  have bill := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 3 hx)
  change (P.A \ C).card ≤ 3*X.card*n at loss; change (P.A \ C).card + C.card = P.A.card at eq
  have den := sc.reserve P.A.card M.card P.mass (by dsimp only [n] at *; omega)
  have inc {e : E} (he : e ∈ M) := P.inside (mem_sdiff.mp he).1
  have Dpin {i k : I} (hi : i ∈ used T C) (hk : k ∈ used T C) (ne : i ≠ k) := good.pin_sep hi hk ne
  let R := rangeDen B; let L := seedDen R
  have start (row col : E → I) (ends : ∀ e ∈ M, row e ∈ V ∧ row e ∈ used T C ∧ col e ∈ used T C)
      (dist : ∀ e ∈ M, H.H (D (G.pin (row e)) (G.pin (col e))) ≤ j)
      (A : Anchors row col M (Conic G.pos) n L) : ∃ a b : Pt F, b.x ≠ a.x ∧
        2*sc.t ≤ (V.filter (fun i => Cap H (level 0 j) (chart a b (G.pin i)))).card := by
    obtain ⟨r,hr,rank⟩ := six_rows _ _ A.full
    have read {i v : I} (hi : i ∈ A.rows) (hv : v ∈ ({A.a,A.b,A.c} : Finset I)) :
        i ∈ V ∧ v ∈ used T C ∧ H.H (D (G.pin i) (G.pin v)) ≤ j := by
      obtain ⟨e,he,rfl,rfl⟩ := A.adj i hi v hv; exact ⟨(ends e he).1,(ends e he).2.2,dist _ he⟩
    have ra {i} (hi : i ∈ A.rows) := read hi (show A.a ∈ _ by simp)
    have rb {i} (hi : i ∈ A.rows) := read hi (show A.b ∈ _ by simp)
    have rc {i} (hi : i ∈ A.rows) := read hi (show A.c ∈ _ by simp)
    have sep := Dpin (rb (hr 0)).2.1 (ra (hr 0)).2.1 A.ab.symm
    have sep' := Dpin (rc (hr 0)).2.1 (ra (hr 0)).2.1 A.ac.symm
    have sep'' := Dpin (rc (hr 0)).2.1 (rb (hr 0)).2.1 A.bc.symm
    have cap := anchor_price H (G.pin A.a) (G.pin A.b) (G.pin A.c) (G.pin ∘ r)
      (sub_ne_zero.mp (mul_ne_zero_iff.mp sep).1) (sub_ne_zero.mp (mul_ne_zero_iff.mp sep').1)
      (sub_ne_zero.mp (mul_ne_zero_iff.mp sep'').1) (rank_lift _ rank)
      (fun i => ⟨(ra (hr i)).2.2,(rb (hr i)).2.2,(rc (hr i)).2.2⟩)
    have sub : A.rows ⊆ V.filter (fun i => Cap H (level 0 j) (chart (G.pin A.a) (G.pin A.b) (G.pin i))) := by
      intro i hi; have big : j ≤ anchorCost*j := Nat.le_mul_of_pos_left _ (by decide)
      exact mem_filter.mpr ⟨(ra hi).1,by simpa [level,mul_assoc] using chart_seed H sep cap ((ra hi).2.2.trans big) ((rb hi).2.2.trans big)⟩
    have lp : 0 < L := by change 0 < (16*rangeDen B)^4; have := sc.rangePos; positivity
    have many := Nat.le_of_mul_le_mul_right (c := L) ((sc.seed.trans A.many).trans_eq (Nat.mul_comm ..)) lp
    exact ⟨_,_,sub_ne_zero.mp (mul_ne_zero_iff.mp sep).1,many.trans (card_le_card sub)⟩
  have seed : ∃ a b : Pt F, b.x ≠ a.x ∧ 2*sc.t ≤ (V.filter (fun i => Cap H (level 0 j) (chart a b (G.pin i)))).card := by
    rcases rangeSeed T M _ price wall sc.rangePos sc.large den sparse with hh|hh
    · obtain ⟨A⟩ := hh; exact start T.q T.r (fun e he => ⟨(inc he).1,(members (mem_sdiff.mp he).1).2.1,(members (mem_sdiff.mp he).1).2.2⟩) cheap A
    · obtain ⟨A⟩ := hh; apply start T.r T.q (fun e he => ⟨(inc he).2,(members (mem_sdiff.mp he).1).2.2,(members (mem_sdiff.mp he).1).2.1⟩) _ A
      intro e he; rw [D_symm]; exact cheap e he
  obtain ⟨a,b,nz,seed⟩ := seed
  let p := fun i => chart a b (G.pin i); let z := fun e => chart a b (G.site e)
  have sep (i) (hi : i ∈ used T C) (v) (hv : v ∈ used T C) (ne : i ≠ v) : D (p i) (p v) ≠ 0 := by rw [chart_D nz]; exact Dpin hi hv ne
  have cap : T.hubs.card ≤ n := card_le_card subset_union_left
  obtain ⟨K,_,rest,known⟩ := P.grow X Z sc.g sc.h sc.l (rounds B) sc.ambient
    (by have := sc.room; have := Nat.mul_le_mul_right sc.s cap; dsimp only [n] at *; omega) sc.time
    (by have := sc.degree; omega) (hz.trans_lt sc.tail) (fun i v => Cap H (level i j) (p v))
    (fun i _ h => h.mono (by rw [level_succ]; omega)) seed (by
      intro i v e he f hf ne re rf
      have read {f} (hf : f ∈ T.star M v) : H.H (D (p v) (p (T.other v f))) ≤ level i j := by
        rw [other_norm p hf,chart_D nz]; exact (cheap f (mem_filter.mp hf).1).trans (level_ge ..)
      have distinct : T.other v e ≠ T.other v f := fun eq => ne ((T.inj_other v M he hf) eq)
      rw [level_succ]; exact twoRange H (sep _ (other_used (mem_sdiff.mp (mem_filter.mp hf).1).1) _ (other_used (mem_sdiff.mp (mem_filter.mp he).1).1) distinct.symm) re rf (read he) (read hf))
  have ⟨cp,cz⟩ := complete_bars P X K sc.l rest (by have := sc.owners; omega) (by have := sc.finish; omega) p z H _ known sep
    (fun _ he _ hf ne => by rw [chart_D nz]; exact good.site_sep he hf ne) (fun e he i => by rw [chart_D nz]; exact good.bars e he i)
  have eqB : 40^5*level (rounds B+1) j = passCost B*j := by unfold passCost level; ring
  rw [eqB] at cp cz; exact ⟨⟨a,b,nz,cp,cz⟩⟩
end
end HeightCalibrate
