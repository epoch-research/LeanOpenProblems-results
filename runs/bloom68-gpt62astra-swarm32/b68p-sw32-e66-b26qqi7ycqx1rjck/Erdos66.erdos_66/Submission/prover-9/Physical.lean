import Submission.TileData

/-! # Flat and marked cyclic rows of a buffered tile

At a fixed low payload digit there is one ambiguous lower guard digit, for which
carry into the high coordinate can depend on that payload.  All other guard
digits produce two plane convolutions with fixed targets.  Thus arbitrary joint
nonnegative weights (including the equal-raw predicate) transfer with loss
at most `1/s`; the second, highest guard contributes an exact factor `s`.
-/
namespace Erdos66.Roll.Tile

open Finset
open scoped BigOperators
open Fin.CommRing

private abbrev pts (t : Tile) := Fin t.p × Fin t.p

private instance (t : Tile) : NeZero t.p := ⟨t.ppos.ne'⟩

private def ipayload (t : Tile) (a : ℤ) : pts t :=
  (a, ((a/((t.p:ℤ)*t.s) : ℤ) : Fin t.p))

private lemma ipayload_nat (t : Tile) (a : ℕ) : t.ipayload a = t.payload a := by
  simp only [ipayload, payload, ←Int.natCast_mul, ←Int.natCast_div, Int.cast_natCast]
  rfl

private lemma ipayload_period (t : Tile) (a k : ℤ) :
    t.ipayload (a + t.radix*k) = t.ipayload a := by
  have h : (t.p:ℤ)*t.s ≠ 0 := (mul_pos (by exact_mod_cast t.ppos) (by exact_mod_cast t.spos)).ne'
  dsimp [ipayload,radix]
  push_cast
  apply Prod.ext
  · simp
  · simp only [pow_two, mul_assoc ((t.p:ℤ)*t.s) _ k, Int.add_mul_ediv_left _ _ h]
    simp

private lemma ipayload_mod (t : Tile) (a : ℤ) : t.payload ((a % (t.radix:ℤ)).toNat) = t.ipayload a := by
  rw [← ipayload_nat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast t.toSlot.pos.ne'))]
  rw [Int.emod_def, sub_eq_add_neg, ←mul_neg]
  exact ipayload_period ..

private def pack (t : Tile) (x y : Fin t.p) (i j : Fin t.s) : ℕ :=
  x.val + t.p*i.val + t.p*t.s*(y.val + t.p*j.val)

private lemma sum_rect {M : Type*} [AddCommMonoid M] (q Q : ℕ) (F : ℕ → M) :
    (∑ a ∈ range (q*Q), F a) = ∑ i : Fin q, ∑ j : Fin Q, F (i.val+q*j.val) := by
  rw [← Fin.sum_univ_eq_sum_range, Nat.mul_comm q Q, ←finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp [finProdFinEquiv_apply_val]

private lemma sum_payloads (t : Tile) (F : ℕ → ℝ) :
    (∑ a ∈ range t.radix, F a) = ∑ x : Fin t.p, ∑ y : Fin t.p,
      ∑ i : Fin t.s, ∑ j : Fin t.s, F (t.pack x y i j) := by
  rw [radix, pow_two, sum_rect]
  have h (G : ℕ → ℝ) : (∑ i : Fin (t.p*t.s), G i.val) =
      ∑ i : Fin t.p, ∑ j : Fin t.s, G (i.val+t.p*j.val) :=
    (Fin.sum_univ_eq_sum_range G _).trans (sum_rect ..)
  rw [h (fun a => ∑ b : Fin (t.p*t.s), F (a+(t.p*t.s)*b.val))]
  apply sum_congr rfl; intro x _
  rw [sum_comm (s := (univ : Finset (Fin t.p))) (t := (univ : Finset (Fin t.s)))]
  apply sum_congr rfl; intro i _
  exact h (fun b => F (x.val+t.p*i.val+(t.p*t.s)*b))

private lemma low_lt (t : Tile) (x : Fin t.p) (i : Fin t.s) :
    ((x.val:ℤ)+t.p*i.val) < (t.p:ℤ)*t.s := by
  have h := Nat.mul_le_mul_left t.p i.isLt
  rw [Nat.mul_succ] at h
  exact_mod_cast (by have := x.isLt; omega : x.val+t.p*i.val<t.p*t.s)

private lemma ipayload_pack (t : Tile) (x y : Fin t.p) (i j : Fin t.s) :
    t.ipayload (t.pack x y i j) = (x,y) := by
  have hr : (t.p:ℤ)*t.s ≠ 0 := (mul_pos (by exact_mod_cast t.ppos) (by exact_mod_cast t.spos)).ne'
  dsimp only [ipayload,pack]; push_cast
  rw [Int.add_mul_ediv_left _ _ hr, Int.ediv_eq_zero_of_lt (by positivity) (low_lt t x i)]
  simp

private lemma ediv_sub_low {a r l : ℤ} (hr : 0<r) (hl : 0 ≤ l) (hh : l < r) :
    (a-l)/r = a/r - (if a%r < l then 1 else 0) := by
  have hz := Int.emod_nonneg a hr.ne'
  have hlt := Int.emod_lt_of_pos a hr
  have hsum := Int.emod_add_ediv_mul a r
  split_ifs with h
  · exact ((Int.ediv_emod_unique (a := a-l) (r := a%r+r-l) hr).mpr
      ⟨by linarith [show r*(a/r-1) = a/r*r-r by ring], by omega, by omega⟩).1
  · exact ((Int.ediv_emod_unique (a := a-l) (r := a%r-l) hr).mpr
      ⟨by linarith [mul_comm r (a/r)], by omega, by omega⟩).1

private lemma ipayload_compl (t : Tile) (z : ℤ) (x y : Fin t.p) (i j : Fin t.s) :
    t.ipayload (z-t.pack x y i j) = (t.ipayload z - (x,y)) -
      (0, if z%((t.p:ℤ)*t.s)<x.val+(t.p:ℤ)*i.val then 1 else 0) := by
  have hr : 0<(t.p:ℤ)*t.s := mul_pos (by exact_mod_cast t.ppos) (by exact_mod_cast t.spos)
  dsimp only [ipayload,pack]; push_cast
  apply Prod.ext
  · simp
  · simp only [← sub_sub z ((x.val:ℤ)+t.p*i.val) _, Int.sub_mul_ediv_left _ _ hr.ne',
      ediv_sub_low hr (by positivity) (low_lt t x i)]
    split_ifs <;> simp [sub_right_comm]

private lemma guard_range {s : ℕ} (g : Fin s) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (P : Fin s → Prop) [DecidablePred P]
    (hlo : ∀ i < g, ¬P i) (hhi : ∀ i, g < i → P i) :
    (g.val:ℝ)*A + ((s:ℝ)-g.val-1)*B ≤ ∑ i, (if P i then B else A) ∧
    (∑ i, (if P i then B else A)) ≤ (g.val+1:ℝ)*A+((s:ℝ)-g.val)*B := by
  have hg := g.isLt
  have h₁ : ∀ i, ((if i < g then A else 0) + (if g < i then B else 0)) ≤
      (if P i then B else A) := by
    intro i
    obtain h|h|h := lt_trichotomy i g
    · simp [h, not_lt.mpr h.le,hlo i h]
    · subst i; simp; split <;> assumption
    · simp [h, not_lt.mpr h.le,hhi i h]
  have h₂ : ∀ i, (if P i then B else A) ≤
      ((if i ≤ g then A else 0) + (if g ≤ i then B else 0)) := by
    intro i
    obtain h|h|h := lt_trichotomy i g
    · simp [h.le, not_le.mpr h,hlo i h]
    · subst i; simp; split <;> linarith
    · simp [h.le, not_le.mpr h,hhi i h]
  have H₁ := sum_le_sum (s:=univ) (fun i _ => h₁ i)
  have H₂ := sum_le_sum (s:=univ) (fun i _ => h₂ i)
  simp only [sum_add_distrib,←sum_filter, sum_const,nsmul_eq_mul,
    filter_gt_eq_Iio,filter_lt_eq_Ioi,filter_ge_eq_Iic,filter_le_eq_Ici,
    Fin.card_Iio, Fin.card_Ioi,Fin.card_Iic,Fin.card_Ici] at H₁ H₂
  rw [Nat.cast_sub (show g.val ≤ s-1 by omega), Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one, sub_right_comm] at H₁
  rw [Nat.cast_add_one, Nat.cast_sub hg.le] at H₂
  exact ⟨H₁, H₂⟩

/-- Componentwise row against an arbitrary joint two-point weight. -/
def planeWeight (t : Tile) (W : (Fin t.p × Fin t.p) → (Fin t.p × Fin t.p) → ℝ)
    (z : Fin t.p × Fin t.p) : ℝ := ∑ x, W x (z-x)

/-- Cyclic physical row in the signed-target convention of `DigitMean`/`FarDigits`. -/
def cyclicWeight (t : Tile) (W : (Fin t.p × Fin t.p) → (Fin t.p × Fin t.p) → ℝ) (z : ℤ) : ℝ :=
  ∑ a ∈ range t.radix, W (t.payload a) (t.payload (((z-a)%(t.radix:ℤ)).toNat))

/-- One free lower guard digit transfers any plane two-point weight to the cyclic row
with relative factor `1 ± 1/s`; the independent high guard gives the additional factor `s`.
The uniform plane bounds may be real-valued and `lo` need not be positive. -/
theorem weighted_transfer (t : Tile) (W : (Fin t.p × Fin t.p) → (Fin t.p × Fin t.p) → ℝ)
    (hW : ∀ x y, 0 ≤ W x y) (lo hi : ℝ) (hz : ∀ z, lo ≤ t.planeWeight W z ∧ t.planeWeight W z ≤ hi)
    (z : ℤ) : (t.s:ℝ)*(t.s-1)*lo ≤ t.cyclicWeight W z ∧ t.cyclicWeight W z ≤ (t.s:ℝ)*(t.s+1)*hi := by
  let R : ℤ := (t.p:ℤ)*t.s
  have hR : 0 < R := mul_pos (by exact_mod_cast t.ppos) (by exact_mod_cast t.spos)
  let m := (z%R).toNat
  have hm : (m:ℤ) = z%R := Int.toNat_of_nonneg (Int.emod_nonneg _ hR.ne')
  have hmr : m < t.p*t.s := by
    exact_mod_cast (show (m:ℤ)<(t.p:ℤ)*t.s from hm.trans_lt (Int.emod_lt_of_pos _ hR))
  let g : Fin t.s := ⟨m/t.p, (Nat.div_lt_iff_lt_mul t.ppos).mpr (by simpa only [mul_comm] using hmr)⟩
  have hg₁ : t.p*g.val ≤ m := Nat.mul_div_le ..
  have hg₂ : m < t.p*(g.val+1) := Nat.lt_mul_div_succ m t.ppos
  let f (v : pts t) := W v (t.ipayload z-v)
  let h (v : pts t) := W v ((t.ipayload z-(0,1))-v)
  let P (x : Fin t.p) (i : Fin t.s) := z%R < x.val+(t.p:ℤ)*i.val
  let S (v : pts t) := ∑ i, if P v.1 i then h v else f v
  have hS (v : pts t) : (g.val:ℝ)*f v + (t.s-g.val-1:ℝ)*h v ≤ S v ∧
      S v ≤ (g.val+1:ℝ)*f v+(t.s-g.val:ℝ)*h v := by
    apply guard_range g (hW ..) (hW ..) (P v.1)
    · intro i hi
      have hle := Nat.mul_le_mul_left t.p (show i.val+1 ≤ g.val from hi)
      rw [Nat.mul_succ] at hle
      have hn : v.1.val+t.p*i.val ≤ m := by have := v.1.isLt; omega
      dsimp [P]; rw [←hm]; exact_mod_cast hn.not_gt
    · intro i hi
      have hle := Nat.mul_le_mul_left t.p (show g.val+1 ≤ i.val from hi)
      have hn : m < v.1.val+t.p*i.val := by omega
      dsimp [P]; rw [←hm]; exact_mod_cast hn
  have eq : t.cyclicWeight W z = t.s * ∑ v, S v := by
    rw [cyclicWeight,sum_payloads,Fintype.sum_prod_type]
    simp_rw [ipayload_mod, ←ipayload_nat, ipayload_pack, ipayload_compl]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, S]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro i _
    dsimp only [P,R,f,h]
    split_ifs <;> simp [sub_right_comm, show ((0,0) : pts t) = 0 from rfl]
  have H₁ := sum_le_sum (s:=univ) fun v _ => (hS v).1
  have H₂ := sum_le_sum (s:=univ) fun v _ => (hS v).2
  simp only [sum_add_distrib,←mul_sum] at H₁ H₂
  have HF : lo ≤ ∑ v, f v ∧ ∑ v, f v ≤ hi := hz _
  have HH : lo ≤ ∑ v, h v ∧ ∑ v, h v ≤ hi := hz _
  have hg : (g.val:ℝ)+1 ≤ t.s := by exact_mod_cast g.isLt
  have hg₀ : (0:ℝ) ≤ g.val := Nat.cast_nonneg _
  rw [eq, mul_assoc, mul_assoc]; constructor <;> apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  · nlinarith only [H₁, mul_le_mul_of_nonneg_left HF.1 hg₀,
      mul_le_mul_of_nonneg_left HH.1 (show 0 ≤ (t.s:ℝ)-g.val-1 by linarith)]
  · nlinarith only [H₂, mul_le_mul_of_nonneg_left HF.2 (show 0 ≤ (g.val:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left HH.2 (show 0 ≤ (t.s:ℝ)-g.val by linarith)]

/-- Each payload occurs with exactly `s^2` choices of the pair of guards. -/
theorem payload_uniform (t : Tile) (f : (Fin t.p × Fin t.p) → ℝ) :
    (∑ a ∈ range t.radix, f (t.payload a)) = (t.s:ℝ)^2*∑ x, f x := by
  rw [sum_payloads, Fintype.sum_prod_type]
  simp_rw [←ipayload_nat, ipayload_pack]
  simp only [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul, mul_sum, pow_two, mul_assoc]

/-- All admitted physical digits and the digit pair sets at a signed target. -/
def liveWords (t : Tile) := (range t.radix).filter fun a => (t.wholeTag a).isSome

def comp (t : Tile) (z : ℤ) (a : ℕ) : ℕ := ((z-a)%(t.radix:ℤ)).toNat

def livePairs (t : Tile) (z : ℤ) := (range t.radix).filter fun a =>
  (t.wholeTag a).isSome ∧ (t.wholeTag (t.comp z a)).isSome

def sameRawPairs (t : Tile) (z : ℤ) := (t.livePairs z).filter fun a =>
  t.raw (((t.wholeTag a).getD 0)/t.s/t.s) = t.raw (((t.wholeTag (t.comp z a)).getD 0)/t.s/t.s)

theorem card_liveWords (t : Tile) : t.liveWords.card = t.s^2*t.points.card := by
  have h := t.payload_uniform (fun x => if x∈t.points then (1:ℝ) else 0)
  simp only [payload_mem_points] at h
  rw [sum_boole,sum_boole] at h
  exact_mod_cast (show (t.liveWords.card:ℝ) = t.s^2*(t.points.card:ℝ) from by simpa [liveWords] using h)

/-- The coarse raw class encoded in a whole-word tag agrees with the raw class
of its payload whenever the word is admitted. -/
theorem raw_unpack (t : Tile) (a : ℕ) (ha : (t.wholeTag a).isSome) :
    t.raw (((t.wholeTag a).getD 0)/t.s/t.s) = t.rawAt (t.payload a) := by
  have hx := Nat.mod_lt (a/t.p) t.spos
  have hy := Nat.mod_lt (a/(t.p*t.s*t.p)) t.spos
  cases h : t.tag (t.payload a) with
  | none => simp [wholeTag,h] at ha
  | some l =>
    simp only [wholeTag, h, Option.map_some, Option.getD_some, rawAt, packLabel]
    have hpeel (u d : ℕ) (hd : d < t.s) : (u*t.s + d)/t.s = u := by
      rw [mul_comm u _, Nat.mul_add_div t.spos, Nat.div_eq_of_lt hd,add_zero]
    dsimp only [guardX,guardY]
    rw [hpeel _ _ hy, hpeel _ _ hx]

private def totalW (t : Tile) (x y : pts t) : ℝ := if x∈t.points ∧ y∈t.points then 1 else 0
private def markedW (t : Tile) (x y : pts t) : ℝ :=
  if x∈t.points ∧ y∈t.points ∧ t.rawAt x=t.rawAt y then 1 else 0

private lemma total_component (t : Tile) (n : pts t) :
    t.planeWeight t.totalW n = (t.pairs t.points t.points n : ℝ) := by
  simp [planeWeight, totalW, sum_boole, pairs, points,filter_filter]

private lemma marked_component (t : Tile) (n : pts t) :
    t.planeWeight t.markedW n = (t.equalRawMass n : ℝ) := by
  simp [planeWeight, markedW, sum_boole, equalRawMass, points,filter_filter]

private lemma total_physical (t : Tile) (n : ℤ) : t.cyclicWeight t.totalW n = (t.livePairs n).card := by
  simp [cyclicWeight, totalW, sum_boole, livePairs, comp]

private lemma marked_physical (t : Tile) (n : ℤ) : t.cyclicWeight t.markedW n = (t.sameRawPairs n).card := by
  simp only [cyclicWeight, markedW, payload_mem_points, sum_boole,sameRawPairs,livePairs,filter_filter]
  congr 2
  apply filter_congr
  intro a _
  dsimp only [comp]
  by_cases h : (t.wholeTag a).isSome <;> by_cases h' : (t.wholeTag (((n-a)%(t.radix:ℤ)).toNat)).isSome
    <;> simp [h,h',raw_unpack, -wholeTag_isSome]

/-- The unnormalized full and marked physical rows, with the exact `1/s` guard error. -/
theorem full_marked_rows (t : Tile) {e : ℝ} (hg : t.Good e) (z : ℤ) :
    (t.s:ℝ)*(t.s-1)*((1-e)*t.mean) ≤ (t.livePairs z).card ∧
    ((t.livePairs z).card:ℝ) ≤ t.s*(t.s+1:ℝ)*((1+e)*t.mean) ∧
    ((t.sameRawPairs z).card:ℝ) ≤ t.s*(t.s+1:ℝ)*(e*t.mean) := by
  rw [←total_physical, ←marked_physical]
  have hnn (x y : pts t) : 0 ≤ t.totalW x y := by dsimp [totalW]; split <;> norm_num
  have hm (x y : pts t) : 0 ≤ t.markedW x y := by dsimp [markedW]; split <;> norm_num
  have H₁ := t.weighted_transfer t.totalW hnn ((1-e)*t.mean) ((1+e)*t.mean) (fun n => by
    rw [total_component]; obtain ⟨hl,hu⟩ := abs_le.mp (hg.flat n); constructor <;> linarith) z
  have H₂ := t.weighted_transfer t.markedW hm 0 (e*t.mean) (fun n => by
    rw [marked_component]; exact ⟨Nat.cast_nonneg _,hg.heavy _⟩) z
  exact ⟨H₁.1,H₁.2,H₂.2⟩

/-- Under `Good`, the physical support is at least of square-root size. -/
theorem radix_le_liveWords_sq (t : Tile) {e : ℝ} (hg : t.Good e) : t.radix ≤ t.liveWords.card^2 := by
  rw [radix,card_liveWords]; apply Nat.pow_le_pow_left
  calc t.p*t.s ≤ t.points.card*t.s := Nat.mul_le_mul_right _ hg.card_ge
    _ ≤ t.s^2*t.points.card := by rw [mul_comm _ t.s, pow_two]; exact Nat.mul_le_mul_right _ (Nat.le_mul_self _)

theorem plane_pair_cap (t : Tile) {e : ℝ} (hg : t.Good e) (z : Fin t.p × Fin t.p) :
    t.pairs t.points t.points z ≤ 2*t.K^2 := by
  have hraw (x) (hx : x∈t.points) : t.rawAt x < t.K := by
    have h := (mem_filter.mp hx).2
    cases hl : t.tag x with
    | none => simp [hl] at h
    | some l => simpa only [rawAt,hl,Option.getD_some] using t.raw_lt l (t.tag_lt _ _ hl)
  let S := range t.K ×ˢ range t.K
  let U (v : ℕ×ℕ) := (t.rawSet v.1).filter fun x => z-x∈t.rawSet v.2
  have hcover : (t.points.filter (fun x => z-x∈t.points)) ⊆ S.biUnion U := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    refine mem_biUnion.mpr ⟨(t.rawAt x,t.rawAt (z-x)), mem_product.mpr
      ⟨mem_range.mpr (hraw _ hx),mem_range.mpr (hraw _ hy)⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hy,rfl⟩⟩
  calc t.pairs t.points t.points z ≤ (S.biUnion U).card := card_le_card hcover
    _ ≤ ∑ u ∈ S, (U u).card := card_biUnion_le
    _ ≤ S.card • 2 := sum_le_card_nsmul S _ _ fun v _ => hg.rawRoots z v.1 v.2
    _ = _ := by simp [S,pow_two,mul_comm]

/-- Complete physical hits cost no refined-tag factors, in the form useful
for deterministic far-endpoint and loop bounds. -/
theorem fullHit_cap (t : Tile) {e : ℝ} (hg : t.Good e) (z : ℤ) :
    (t.livePairs z).card ≤ t.s*(t.s+1)*(2*t.K^2) := by
  have H := (t.weighted_transfer t.totalW (fun x y => by dsimp [totalW]; split <;> norm_num)
    0 (2*(t.K:ℝ)^2) (fun n => by
      rw [total_component]; exact ⟨Nat.cast_nonneg _,by exact_mod_cast t.plane_pair_cap hg n⟩) z).2
  rw [total_physical] at H
  exact_mod_cast H

/-- The expected full row on a uniformly populated cyclic alphabet. -/
noncomputable def calibratedMass (t : Tile) : ℝ := (t.liveWords.card:ℝ)^2/t.radix

theorem calibratedMass_eq (t : Tile) : t.calibratedMass = (t.s:ℝ)^2*t.mean := by
  have hp : (t.p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.ppos.ne'
  have hs : (t.s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.spos.ne'
  simp only [calibratedMass,card_liveWords,radix,mean, Nat.cast_pow,Nat.cast_mul]
  field_simp

/-- Relative row-error and marked fraction after transfer. -/
theorem livePairs_laws (t : Tile) {e : ℝ} (he : 0 ≤ e) (hg : t.Good e) (z : ℤ) :
    |((t.livePairs z).card:ℝ)-t.calibratedMass| ≤ (e + (1+e)/t.s)*t.calibratedMass ∧
    ((t.sameRawPairs z).card:ℝ) ≤ e*(1+1/(t.s:ℝ))*t.calibratedMass := by
  have hs : (t.s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.spos.ne'
  have hm : 0 ≤ t.mean := by dsimp [mean]; positivity
  have hz := t.full_marked_rows hg z
  rw [calibratedMass_eq, abs_le]
  constructor
  · have h₁ : (e+(1+e)/(t.s:ℝ))*((t.s:ℝ)^2*t.mean) =
        ((t.s:ℝ)^2*e + t.s*(1+e))*t.mean := by field_simp
    rw [h₁]
    constructor
    · nlinarith only [hz.1, mul_nonneg (mul_nonneg (Nat.cast_nonneg t.s) he) hm]
    · linarith only [hz.2.1]
  · have h₂ : e*(1+1/(t.s:ℝ))*((t.s:ℝ)^2*t.mean) = t.s*(t.s+1:ℝ)*(e*t.mean) := by field_simp
    rw [h₂]; exact hz.2.2

end Erdos66.Roll.Tile
