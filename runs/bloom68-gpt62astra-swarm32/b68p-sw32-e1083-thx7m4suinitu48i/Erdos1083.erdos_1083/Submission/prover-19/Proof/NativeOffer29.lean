import Submission.Proof.NativeScreen29
import Submission.Proof.Work.PositiveScreenTypes11

/-! .                                                                         

                                                                                        
                                                                                       
                                                                                     
                                                                                       
                                                                                        
                                              
-/

open Finset
open scoped Classical
noncomputable section
namespace Erdos1083.NativeOffer29
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SceneCover29
open RegularScreen29 Strat Safe26 PositiveScreenFold11

variable {d e f L δ θ D F : ℕ} {i : SplitInput RealCanon d e f L}
    {X Y : Finset (Space i.A.V)} {I J : Type*}
    {S : Set (SplitEndpoint32.Pt (width d (e+δ)))} {V : Set (SplitEndpoint32.Pt (width d (f+θ)))}
    {T : Charts i X Y δ θ} {E : Finset (Space i.A.V × Space i.A.V)}
    {R : Cover (RingHom.id ℝ) S I} {B : Cover (RingHom.id ℝ) V J}
    {C : NativeScreen29.Scene T E R B D F} {ij : I × J}

local notation "Fam" => splitFamily RealCanon d e f L
local notation "pc" => price (d-e) (d-f) i.R

/-- .                                                                                 
                                                                                       -/
def widthMax (d : ℕ) (g : ℕ → ℕ) := (range (2*d+2)).sup g

theorem le_widthMax (d j : ℕ) (g : ℕ → ℕ) : g (width d j) ≤ widthMax d g :=
  le_sup (f := g) (mem_range.mpr (by change 2*d+1-j < 2*d+2; omega))

def loss (D F : ℕ) := max 1 (D*F)

theorem loss_pos (D F : ℕ) : 0 < (loss D F : ℝ) := by exact_mod_cast (show 0 < loss D F from (by unfold loss; omega))
theorem loss_one (D F : ℕ) : (1 : ℝ) ≤ loss D F := by exact_mod_cast (le_max_left 1 (D*F))

def key (d D F : ℕ) : WindowKey where
  H := 2*d
  J := 2*d
  DX := widthMax d fun n => Shore.relationPrice n (max D 2)
  DY := widthMax d fun n => Shore.relationPrice n (max F 2)
  ρ := (loss D F : ℝ)⁻¹
  pos := inv_pos.mpr (loss_pos ..)
  le_one := inv_le_one_of_one_le₀ (loss_one ..)

def fullCoeff (d D F L : ℕ) : ℕ :=
  (widthMax d (fun n => maskPrice n (max D 2)) + widthMax d (fun n => maskPrice n (max F 2))) * max 2 L

/-- .                                                                                    -/
def allowance (d D F L fmt cols rows : ℕ) (col row : ℝ) : Allowance where
  fmt := fmt
  cols := cols
  rows := rows
  xwalls := 1
  ywalls := 1
  full := fullCoeff d D F L
  full_nonneg := Nat.cast_nonneg _
  col := col
  row := row
  xwall := 0
  ywall := 0
  extra := (loss D F : ℝ) * fullCoeff d D F L
  rmin := 0

/-- .                                                                          -/
theorem exists_heavy (C : NativeScreen29.Scene T E R B D F) (hE : E.Nonempty) :
    ∃ ij, ∃ _c : NativeScreen29.Cell C ij,
      (E.card : ℝ) ≤ (loss D F : ℝ) * (C.P.bin ij).card := by
  obtain ⟨e,he⟩ := hE
  obtain ⟨ij₀,hij₀,hb₀⟩ := C.P.unique_bin he
  obtain ⟨ij,hij,hm⟩ := exists_max_image (R.slots ×ˢ B.slots) (fun ij => (C.P.bin ij).card) ⟨ij₀,hij₀.1⟩
  have hc := C.P.card_le_of_bin_le (M := (C.P.bin ij).card) hm
  have hl := (Nat.mul_le_mul C.red_bounded.card_le C.blue_bounded.card_le).trans (le_max_right 1 (D*F))
  exact ⟨ij,⟨card_pos.mp ((card_pos.mpr ⟨e,hij₀.2⟩).trans_le (hm _ hij₀.1))⟩, by exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hl)⟩

private lemma power_le {ε : ℝ} (hε : 0 ≤ ε) : ((i.R ^ ((d-e)+(d-f)-1) : ℕ) : ℝ) ≤ pc ε := by
  have hr : (1:ℝ) ≤ (i.R:ℝ) := by exact_mod_cast i.R_one
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- .                                                                            -/
theorem bin_bill (c : NativeScreen29.Cell C ij) {ε : ℝ} (hε : 0 ≤ ε) :
    ((C.P.bin ij).card : ℝ) ≤ (fullCoeff d D F L : ℝ) * pc ε + c.mask.E.card := by
  have H := c.paid
  rw [← Nat.mul_assoc] at H
  have h' := H.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add (le_widthMax d (e+δ) (fun n => maskPrice n (max D 2)))
        (le_widthMax d (f+θ) (fun n => maskPrice n (max F 2))))))
  have hr : ((C.P.bin ij \ c.mask.E).card : ℝ) ≤ (fullCoeff d D F L : ℝ) * (i.R^((d-e)+(d-f)-1) : ℕ) := by
    exact_mod_cast h'
  have hy : (C.P.bin ij).card = (C.P.bin ij \ c.mask.E).card + c.mask.E.card :=
    (card_sdiff_add_card_eq_card c.mask_subset).symm
  rw [hy,Nat.cast_add]
  gcongr
  exact hr.trans (mul_le_mul_of_nonneg_left (power_le hε) (Nat.cast_nonneg _))

/-- .                                                                                      
                                                                                         
                                                                         -/
structure Arms (c : NativeScreen29.Cell C ij) (A : SourceMask Fam) (q : Allowance) (N : ℕ) (ε : ℝ) where
  col : Exit A ε i q.fmt q.cols q.col c.mask.highCol.card
  row : Exit A ε i q.fmt q.rows q.row c.mask.highRow.card
  xwall : ∀ g : Safe26.Poly c.red.h, g ≠ 0 → g.totalDegree ≤ N →
    Exit A ε i q.fmt q.xwalls q.xwall (wallMask c.mask.low Prod.fst c.red.loc g).card
  ywall : ∀ g : Safe26.Poly c.blue.h, g ≠ 0 → g.totalDegree ≤ N →
    Exit A ε i q.fmt q.ywalls q.ywall (wallMask c.mask.low Prod.snd c.blue.loc g).card

/-- .                                                                                      
                                                                                              
                                                                                           -/
theorem offers (C : NativeScreen29.Scene T E R B D F) (A : SourceMask Fam) (q : Allowance) (N : ℕ)
    {ε : ℝ} (hε : 0≤ε) (hp : 0<e+f)
    (hfull : (fullCoeff d D F L : ℝ) ≤ q.full)
    (hextra : (loss D F : ℝ) * fullCoeff d D F L ≤ q.extra)
    (arms : ∀ ij (c : NativeScreen29.Cell C ij), c.mask.E.Nonempty → Nonempty (Arms c A q N ε)) :
    Offers A (key d D F) q N ε i E := by
  have hpc : 0 ≤ pc ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hn : E.Nonempty
  · obtain ⟨ij,c,heavy⟩ := exists_heavy C hn
    have H := bin_bill c hε
    obtain hnull | pos := c.mask.E.eq_empty_or_nonempty
    · left
      rw [hnull,card_empty,Nat.cast_zero,add_zero] at H
      have he := heavy.trans (mul_le_mul_of_nonneg_left H (loss_pos ..).le)
      rw [← mul_assoc] at he
      exact ⟨(Exit.bill (L := A) (d := q.fmt) he).mono (Nat.zero_le _) (hextra.trans (le_max_left .. |>.trans (le_max_right ..))) le_rfl⟩
    · right
      obtain ⟨z⟩ := arms ij c pos
      have hkeep : (key d D F).ρ * (E.card:ℝ) ≤ (C.P.bin ij).card := by
        change (loss D F : ℝ)⁻¹ * _ ≤ _
        rw [inv_mul_le_iff₀ (loss_pos ..)]
        exact heavy
      refine ⟨{h := c.red.h, j := c.blue.h, bitX := δ, bitY := θ, m := Polar24.SplitScreen.mode e f,
               shape := c.shape hp, xpos := (c.free_pos pos).1, ypos := (c.free_pos pos).2,
               hx := c.free_bounds.1.trans (Nat.sub_le ..), hy := c.free_bounds.2.trans (Nat.sub_le ..),
               S := c.mask, eligible := c.eligible, kept := hkeep.trans (H.trans (add_le_add_left
                 (mul_le_mul_of_nonneg_right hfull hpc) _)),
               p := c.red.loc, y := c.blue.loc, lowx := ?_, lowy := ?_,
               highx := z.col, highy := z.row, wallx := z.xwall, wally := z.ywall }⟩
      · intro y _ emb
        obtain ⟨p,hp0,hd,hz⟩ := c.low.1 y emb
        exact ⟨p,hp0,hd.trans (le_widthMax d (e+δ) (fun n => Shore.relationPrice n (max D 2))),hz⟩
      · intro x _ emb
        obtain ⟨p,hp0,hd,hz⟩ := c.low.2 x emb
        exact ⟨p,hp0,hd.trans (le_widthMax d (f+θ) (fun n => Shore.relationPrice n (max F 2))),hz⟩
  · left
    have he : (E.card : ℝ) ≤ (0:ℝ)*pc ε := by simp [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨(Exit.bill (L := A) (d := q.fmt) he).mono (Nat.zero_le _) q.nonneg le_rfl⟩

end Erdos1083.NativeOffer29
end
