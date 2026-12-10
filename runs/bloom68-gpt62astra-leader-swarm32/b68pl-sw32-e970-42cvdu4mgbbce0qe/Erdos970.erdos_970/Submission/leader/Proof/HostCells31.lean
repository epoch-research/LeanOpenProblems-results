import Submission.Proof.Dyad27
import Submission.Proof.HostPay31

/-! # The paid numerical inputs on the genuine occupied host rectangles

The period decides the orientation at shell level, before varying either
coordinate. Both original arithmetic keys are recovered from one witness
in the image defining that rectangle, not from separate projected dyads.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.HostCells31
open Real Finset HostFreeze29 Volume27 HostScale31 Dyad27
noncomputable section

def mode (Y v : ℕ) (C : Palette) (z : Dyad27.Shell) : Bool :=
  decide ((Y : ℝ) ^ (1/1250 : ℝ) < (v * offMod C z.g z.r z.E z.E' : ℕ))

def box (C : Palette) (v : ℕ) (a : ℤ) (b : Rect) (large : Bool) : NatBox :=
  KeyScale31.frame C (b.a 0) (b.a 1) (b.a 2) (b.a 3)
    (if large then b.M else b.a 4) (if large then b.N else b.M)
    (b.a 5) (if large then b.a 6 else b.N) v a

def IsDirect (Y J v : ℕ) (a : ℤ) (C : Palette) (b : Rect) : Prop :=
  mode Y v C (shell b) = false ∧ (box C v a b false).LowInput Y ((log Y)^J)

def GR (rad : ℝ) (Y : ℕ) : Finset (ℕ × ℕ) :=
  Icc 1 (min (HostPay31.upper rad Y) (HostPay31.tr rad Y)) ×ˢ
    Icc 1 (min (HostPay31.upper rad Y) (HostPay31.tr rad Y))

def occ (rad : ℝ) (Y v : ℕ) (C : Palette) (A B : Arm) : Finset Rect :=
  occupied C A B (HostPay31.upper rad Y) (HostPay31.idx rad Y) (HostPay31.idx rad Y)
    (GR rad Y) (mode Y v C)

/-- Both orientations recover literally the numerical box of the original key pair. -/
theorem box_addr (C : Palette) (v : ℕ) (a : ℤ) (z : Shell) (large : Bool) (x : Quad) :
    box C v a (Dyad27.addr z large x) large =
      KeyScale31.addr large C z.g z.r z.E z.E' x.1.1 x.1.2 x.2.1 x.2.2 v a := by
  cases large <;> rfl

/-- No logarithmic inequality, cleanliness or height assumption is needed for the
joint key witness in the part of both banks selected by `occ`. -/
theorem keys_of_mem_occ {rad : ℝ} {Y v : ℕ} {C : Palette} {A B : Arm} {b : Rect}
    (hb : b ∈ occ rad Y v C A B) :
    let z := shell b
    let X := z.X (HostPay31.upper rad Y)
    z.g ≤ HostPay31.tr rad Y ∧ z.r ≤ HostPay31.tr rad Y ∧
    ∃ x : Quad, Dyad27.addr z (mode Y v C z) x = b ∧
      (z.E,x.1.1,x.1.2) ∈ keys C A z.j z.K X ∧
      (z.E',x.2.1,x.2.2) ∈ keys C B z.k z.K X := by
  obtain ⟨hs,ha⟩ := mem_occupied.mp hb
  obtain ⟨hgr,_,_,he,he'⟩ := mem_shells.mp hs
  obtain ⟨x,hx,ea⟩ := active_witness ha
  obtain ⟨hg,hr⟩ := mem_product.mp hgr
  obtain ⟨hp,hp'⟩ := mem_product.mp hx
  exact ⟨(mem_Icc.mp hg).2.trans (min_le_right ..), (mem_Icc.mp hr).2.trans (min_le_right ..),
    x,ea,KeyScale31.key_iff.mpr ⟨he,hp⟩,KeyScale31.key_iff.mpr ⟨he',hp'⟩⟩

/-- Recover the *smaller* bound needed by `Factors` from the paid run itself.
In particular, the much later direct ceiling is not used to bound these layers. -/
theorem tr_le_scale {rad δ₀ : ℝ} {Y J τ D : ℕ} (paid : HostPay31.Run rad δ₀ Y J τ D) :
    (HostPay31.tr rad Y : ℝ) ≤ (log Y)^J := by
  let l := log (Y : ℝ)
  have hl : 1 ≤ l := by dsimp only [l]; linarith only [paid.rad.l]
  apply paid.rad.tru.trans
  change l^(2*rad+8) ≤ l^J
  by_cases h : 2*rad+8 ≤ 0
  · exact ((Real.rpow_le_rpow_of_exponent_le hl h).trans_eq (Real.rpow_zero _)).trans (one_le_pow₀ hl)
  let u := l^(HostPay31.bill rad+2)
  have hpow : l^(2*rad+8) ≤ u := by
    apply Real.rpow_le_rpow_of_exponent_le hl
    unfold HostPay31.bill
    linarith only [lt_of_not_ge h]
  have hτ : 1 ≤ (τ : ℝ) := by exact_mod_cast (show 1 ≤ τ by have := paid.pay.tau; omega)
  have ht := zero_lt_one.trans_le hτ
  have hsmall : 1/(τ : ℝ) ≤ 1/u := calc
    _ ≤ 6/(τ : ℝ) := by gcongr; norm_num
    _ ≤ 6/(τ : ℝ) + 44*(τ : ℝ)^4/D := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by simpa only [one_div] using paid.pay.error
  exact hpow.trans ((le_of_one_div_le_one_div ht hsmall).trans
    ((le_self_pow₀ hτ (by decide : 4 ≠ 0)).trans paid.pay.modes))

/-- Branch receipts for the same rectangle. `low` is deliberately an inclusive
alternative: `IsDirect` may be selected first even if the far/moderate price also holds. -/
structure Inputs (Y J τ D v : ℕ) (a : ℤ) (C : Palette) (δ : ℝ) (b : Rect) : Prop where
  factors : (box C v a b (mode Y v C (shell b))).Factors Y ((log Y)^J) δ
  high : mode Y v C (shell b) = true → (box C v a b true).BigInput Y τ D
  low : mode Y v C (shell b) = false →
    (box C v a b false).Factors Y ((log Y)^J) δ ∧
    (12/25)*log Y ≤ log b.M ∧
    (((box C v a b false).FarInput Y τ D ∧ KeyScale31.AllAmplitudes (box C v a b false) Y τ D) ∨
      (box C v a b false).ModInput Y τ D ∨ (box C v a b false).LowInput Y ((log Y)^J))
  sizes : mode Y v C (shell b) = false →
    (Y : ℝ)^(12/25 : ℝ) ≤ b.M ∧ (Y : ℝ)^(12/25 : ℝ) ≤ b.N

/-- Apply the single host schedule at the two joint keys of an occupied rectangle.
The cutoff and upper radius are exactly the ones in `paid`. -/
theorem select {rad δ₀ δ : ℝ} {Y J τ D v : ℕ} {a : ℤ} {C : Palette} {A B : Arm} {b : Rect}
    (paid : HostPay31.Run rad δ₀ Y J τ D) (hlo : δ₀ ≤ δ) (hhi : δ ≤ 1/5000)
    (shelf : ∀ q ∈ C.T, (Y : ℝ)^δ ≤ q ∧ (q : ℝ) ≤ (Y : ℝ)^(1/5000 : ℝ))
    (hTag : A.tagged = true) (hcap : A.U ≤ ⌊(Y : ℝ)^(δ/200)⌋₊)
    (xl : HostPay31.cut rad Y ≤ A.mLo) (xr : HostPay31.cut rad Y ≤ B.mLo)
    (u : B.mHi ≤ HostPay31.upper rad Y)
    (vp : 0 < v) (vs : (v : ℝ) ≤ (Y : ℝ)^(δ/1000)) (num : |(a : ℝ)| ≤ (Y : ℝ)^(1+δ/1000)*v)
    (hb : b ∈ occ rad Y v C A B) : Inputs Y J τ D v a C δ b := by
  let z := shell b
  let X := z.X (HostPay31.upper rad Y)
  let m := mode Y v C z
  obtain ⟨hg,hr,x,ea,kA,kB⟩ := keys_of_mem_occ hb
  let F := fun large ↦ KeyScale31.addr large C z.g z.r z.E z.E' x.1.1 x.1.2 x.2.1 x.2.2 v a
  have eqbox : box C v a b m = F m :=
    (congrArg (fun b' ↦ box C v a b' m) ea).symm.trans (box_addr C v a z m x)
  have fl : KeyScale31.Flags (F true) (F false) (v*offMod C z.g z.r z.E z.E') Y τ D ((log Y)^J) :=
    paid.selections δ C A B hlo hhi shelf hTag hcap xl xr u z.j z.k z.g z.r X X
      z.E z.E' x.1.1 x.1.2 x.2.1 x.2.2 v a kA kB hg hr vp vs num
  have trL := tr_le_scale paid
  have hf (large : Bool) : (F large).Factors Y ((log Y)^J) δ :=
    (KeyScale31.keys_at (g:=z.g) (r:=z.r) large kA kB hTag hcap xl xr u paid.rad.Y1 shelf
      ((by exact_mod_cast hg : (z.g : ℝ) ≤ HostPay31.tr rad Y).trans trL)
      ((by exact_mod_cast hr : (z.r : ℝ) ≤ HostPay31.tr rad Y).trans trL) vp vs num).1
  constructor
  · change (box C v a b m).Factors Y ((log Y)^J) δ
    rw [eqbox]; exact hf m
  · intro hm
    change m = true at hm
    rw [hm] at eqbox
    rw [eqbox]; exact fl.1 (of_decide_eq_true hm)
  · intro hm
    change m = false at hm
    rw [hm] at eqbox
    change (box C v a b false).Factors Y ((log Y)^J) δ ∧
      (12/25)*log Y ≤ log (box C v a b false).n ∧ _
    rw [eqbox]
    obtain ⟨_,_,hl,hs⟩ := fl.2 (not_lt.mp (of_decide_eq_false hm))
    exact ⟨hf false,hl,hs⟩
  · intro hm
    change m = false at hm
    rw [hm] at eqbox
    change _ ≤ ((box C v a b false).n : ℝ) ∧ _ ≤ ((box C v a b false).t : ℝ)
    rw [eqbox]
    obtain ⟨hM,hN,_⟩ := fl.2 (not_lt.mp (of_decide_eq_false hm))
    exact ⟨hM,hN⟩

/-- Outside the direct predicate, only a physical far or moderate receipt remains in low mode. -/
theorem Inputs.low_nondirect {Y J τ D v : ℕ} {a : ℤ} {C : Palette} {δ : ℝ} {b : Rect}
    (s : Inputs Y J τ D v a C δ b) (hn : ¬ IsDirect Y J v a C b) (hm : mode Y v C (shell b) = false) :
    (box C v a b false).ModInput Y τ D ∨
      ((box C v a b false).FarInput Y τ D ∧ KeyScale31.AllAmplitudes (box C v a b false) Y τ D) := by
  rcases (s.low hm).2.2 with h|h|h
  · exact Or.inr h
  · exact Or.inl h
  · exact (hn ⟨hm,h⟩).elim

end
end Erdos970.HostCells31
