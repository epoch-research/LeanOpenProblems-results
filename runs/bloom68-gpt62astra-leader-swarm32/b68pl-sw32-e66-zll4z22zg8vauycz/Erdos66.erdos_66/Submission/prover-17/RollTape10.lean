import Submission.Base
import Submission.Tape10

/-! # Buffered product-count transfer on the rolling prime wall -/

namespace Erdos66.Buffered10
open Finset Fin.CommRing

/-- Generalize buffered transfer to an arbitrary nonnegative pair weight by encoding
it as a convolution with an extra additive coordinate. Useful for excluding bad labels. -/
theorem GridCode.pairBounds {G : Type} [Fintype G] [AddCommGroup G] (C : GridCode G)
    (J : G → G → ℤ) (hJ : ∀ u v, 0 ≤ J u v) (lo hi : ℤ)
    (hl : ∀ z, lo ≤ ∑ a, J a (z-a)) (hu : ∀ z, ∑ a, J a (z-a) ≤ hi)
    (z : Fin C.modulus) :
    C.lowGain*lo ≤ ∑ a : Fin C.modulus, J (C.decode a) (C.decode (z-a)) ∧
      (∑ a : Fin C.modulus, J (C.decode a) (C.decode (z-a))) ≤ C.highGain*hi := by
  classical
  let F := fun h a : G => if h = a then (1:ℤ) else 0
  let H := fun h b : G => J (-h) b
  have hraw (k v : G) : cross F H k v = ∑ a, J a ((v-k)-a) := by
    simp only [cross, F, H, ite_mul, one_mul, zero_mul, neg_sub]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [← Equiv.sum_comp (Equiv.addRight k) (fun a => J (a-k) (v-a))]
    refine sum_congr rfl fun a _ => ?_
    simp [sub_sub, add_comm k a]
  have ht := C.valid F H (by intro a b; simp only [F]; split <;> decide) (fun _ _ => hJ _ _)
    lo hi (fun k v => (hraw k v) ▸ hl _) (fun k v => (hraw k v) ▸ hu _) 0 z
  unfold cross at ht
  rw [sum_comm] at ht
  simpa [F,H] using ht

namespace Tape
open GridCode
variable (pre : ℕ+) (p outer mid : ℕ → ℕ+)

/-- Ordinary full period sum for a (possibly non-separable) pair weight. -/
def cycPair (M : ℕ) (J : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ a ∈ range M, J a ((M-a+n%M)%M)

lemma cycPair_eq_fin (M : ℕ) [NeZero M] (J : ℕ → ℕ → ℤ) (n : ℕ) :
    cycPair M J n = ∑ a : Fin M, J a.val (((n:Fin M)-a).val) := by
  unfold cycPair
  simp only [Fin.val_sub, Fin.val_natCast]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

theorem pairBounds (d : ℕ) (J : Grid pre p d → Grid pre p d → ℤ)
    (hJ : ∀ u v, 0 ≤ J u v) (lo hi : ℤ)
    (hl : ∀ z, lo ≤ ∑ a, J a (z-a)) (hu : ∀ z, (∑ a, J a (z-a)) ≤ hi)
    (n : ℕ) :
    (∏ i ∈ range d, ((outer i : ℕ)-1:ℤ)*((mid i : ℕ)-1:ℤ)) * lo ≤
      cycPair (modulus pre p outer mid d) (fun a b => J (data pre p outer mid d a) (data pre p outer mid d b)) n ∧
      cycPair (modulus pre p outer mid d) (fun a b => J (data pre p outer mid d a) (data pre p outer mid d b)) n ≤
        (∏ i ∈ range d, ((outer i : ℕ)+1:ℤ)*((mid i : ℕ)+1:ℤ)) * hi := by
  let C := code pre p outer mid d
  let : NeZero C.modulus := C.nz
  have ht := C.pairBounds J hJ lo hi hl hu (n:Fin C.modulus)
  have hc : (∑ a : Fin C.modulus, J (C.decode a) (C.decode ((n:Fin C.modulus)-a))) =
      cycPair C.modulus (fun a b => J (data pre p outer mid d a) (data pre p outer mid d b)) n := by
    rw [cycPair_eq_fin]
    simp only [C, code_decode]
  rw [hc] at ht
  simpa only [C, code_modulus, code_low, code_high] using ht
end Tape
end Erdos66.Buffered10

namespace Erdos66.Roll
open Finset Erdos66.Buffered10.Tape
variable (M : Model)

private theorem U_pos' (t : ℕ) : 0 < M.U t := by
  induction t with
  | zero => exact M.seed_pos
  | succ t ih => exact Nat.mul_pos ih (pow_pos (Nat.mul_pos (M.b_pos t) ((M.prime_p t).pos)) _)

/-- Unbuffered grid from index `u` through `u+d-1`. -/
abbrev WallGrid (u d : ℕ) := ZMod (M.U u) × ((c : Fin d) → ZMod (M.p (u+c)) × ZMod (M.p (u+c)))

/-- Raw (non-buffer) coordinates of an ordinary natural number. -/
def Model.gridData (u d a : ℕ) : WallGrid M u d := (a, fun c => (M.x (u+c) a, M.y (u+c) a))

instance wallU_neZero (u : ℕ) : NeZero (M.U u) := ⟨(U_pos' M u).ne'⟩
instance wallP_neZero (c : ℕ) : NeZero (M.p c) := ⟨(M.prime_p c).ne_zero⟩

private def mpre (u : ℕ) : ℕ+ := ⟨M.U u, U_pos' M u⟩
private def mprime (u c : ℕ) : ℕ+ := ⟨M.p (u+c), (M.prime_p _).pos⟩
private def mbuf (u c : ℕ) : ℕ+ := ⟨M.b (u+c), M.b_pos _⟩

private lemma modulus_grid (u d : ℕ) :
    modulus (mpre M u) (mprime M u) (mbuf M u) (mbuf M u) d = M.U (u+d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [modulus, ih, Nat.add_succ, Model.U, Model.rad]
    change M.p (u+d) * M.b (u+d) * (M.p (u+d) * M.b (u+d) * M.U (u+d)) = M.U (u+d)*(M.b (u+d)*M.p (u+d))^2
    ring

private lemma tape_to_grid (u d a : ℕ) :
    data (mpre M u) (mprime M u) (mbuf M u) (mbuf M u) d a = M.gridData u d a := by
  apply Prod.ext
  · rfl
  · funext c; apply Prod.ext <;> simp only [data, Model.gridData, xPlace, yPlace, modulus_grid, mprime, mbuf,
      Model.x, Model.y, Model.block, Nat.div_div_eq_div_mul, PNat.mk_coe, ZMod.natCast_mod] <;> congr 2 <;> ring

lemma Model.gridData_period (u d a : ℕ) : M.gridData u d (a % M.U (u+d)) = M.gridData u d a := by
  rw [← tape_to_grid, ← modulus_grid, data_mod, tape_to_grid]

/-- Periodic transfer for an arbitrary nonnegative pair condition on raw field coordinates. -/
theorem Model.grid_pair_bounds (u d : ℕ) (J : WallGrid M u d → WallGrid M u d → ℤ)
    (hJ : ∀ x y, 0 ≤ J x y) (lo hi : ℤ)
    (hl : ∀ z, lo ≤ ∑ a, J a (z-a)) (hu : ∀ z, (∑ a, J a (z-a)) ≤ hi)
    (n : ℕ) :
    (∏ i ∈ range d, ((M.b (u+i):ℤ)-1)^2)*lo ≤
      cycPair (M.U (u+d)) (fun a b => J (M.gridData u d a) (M.gridData u d b)) n ∧
      cycPair (M.U (u+d)) (fun a b => J (M.gridData u d a) (M.gridData u d b)) n ≤
        (∏ i ∈ range d, ((M.b (u+i):ℤ)+1)^2)*hi := by
  simpa only [modulus_grid, tape_to_grid, mbuf, PNat.mk_coe, sq] using pairBounds (mpre M u) (mprime M u) (mbuf M u) (mbuf M u)
    d J hJ lo hi hl hu n

/-- The deterministic left-label for a sampled grid point. -/
def Model.gridLabel {u d : ℕ} (t : ℕ) (a : WallGrid M u d) : ℕ := a.1.val % M.k t

lemma Model.gridLabel_data {u d t n : ℕ} (hk : M.k t ∣ M.U u) : M.gridLabel t (M.gridData u d n) = M.label t n := by
  change (n : ZMod (M.U u)).val % M.k t = n % M.k t
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hk]

/-- Graph condition inside the unbuffered grid. Formula is written over ZMod so that
finite-field sum counts computed there can be used directly without carries. -/
def Model.gridRaw (u d t : ℕ) (a : WallGrid M u d) : Prop := ∀ c : Fin d, u+c ∈ M.wall t →
    (a.2 c).2 * (M.slope (u+c) (M.gridLabel t a) : ZMod (M.p (u+c))) = (a.2 c).1^2

lemma Model.gridRaw_data_iff {u d t n : ℕ} (hul : u ≤ M.left t) (htu : t ≤ u+d) (hk : M.k t ∣ M.U u) :
    M.gridRaw u d t (M.gridData u d n) ↔ M.raw t n := by
  unfold Model.gridRaw Model.raw
  rw [Model.gridLabel_data M hk]
  have he (c : Fin d) :
      ((M.gridData u d n).2 c).2 * (M.slope (u+c) (M.label t n) : ZMod (M.p (u+c))) = ((M.gridData u d n).2 c).1 ^ 2 ↔
      (M.y (u+c) n * M.slope (u+c) (M.label t n)) % M.p (u+c) = (M.x (u+c) n)^2 % M.p (u+c) := by
    change (↑(M.y _ n):ZMod (M.p _))*↑(M.slope _ _) = ↑(M.x _ n)^2 ↔ _
    simpa only [← Nat.cast_mul, ← Nat.cast_pow,Nat.ModEq] using (ZMod.natCast_eq_natCast_iff (M.y (u+c) n * M.slope (u+c) (M.label t n)) ((M.x (u+c) n)^2) (M.p (u+c)))
  constructor
  · intro h j hj
    have hlt := mem_Ico.mp hj
    let c : Fin d := ⟨j-u, by omega⟩
    have hc : u + (c:ℕ) = j := by dsimp [c]; omega
    simpa only [hc] using (he c).mp (h c (hc ▸ hj))
  · exact fun h c hc => (he c).mpr (h _ hc)

/-- Optional pair label filter `B`: taking `B=fun _ _ => True` counts full raw masks;
freezing target-dependent collision sets and applying those to i,j counts bad pairs. -/
noncomputable def Model.gridWeight (u d t s : ℕ) (B : ℕ → ℕ → Prop) (a b : WallGrid M u d) : ℤ := by
  classical exact if M.gridRaw u d t a ∧ M.gridRaw u d s b ∧ B (M.gridLabel t a) (M.gridLabel s b) then 1 else 0

noncomputable def Model.rawWeight (t s : ℕ) (B : ℕ → ℕ → Prop) (a b : ℕ) : ℤ := by
  classical exact if M.raw t a ∧ M.raw s b ∧ B (M.label t a) (M.label s b) then 1 else 0

lemma Model.gridWeight_data {u d t s : ℕ} {B : ℕ → ℕ → Prop}
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u) (a b : ℕ) :
    M.gridWeight u d t s B (M.gridData u d a) (M.gridData u d b) = M.rawWeight t s B a b := by
  classical
  simp only [Model.gridWeight, Model.rawWeight, M.gridLabel_data hkt, M.gridLabel_data hks,
    M.gridRaw_data_iff hut htu hkt, M.gridRaw_data_iff hus hsu hks]

/-- Thus a bound for a cyclic count of the actual raw masks with optional pair
label restriction follows from counting in the Cartesian product of the *planes*.
This makes no root-independence assertion and encodes all period carries exactly. -/
theorem Model.gridRaw_to_cyclic {u d t s : ℕ} {B : ℕ → ℕ → Prop}
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u) (lo hi : ℤ)
    (hl : ∀ z, lo ≤ ∑ a, M.gridWeight u d t s B a (z-a)) (hu : ∀ z, (∑ a, M.gridWeight u d t s B a (z-a)) ≤ hi)
    (n : ℕ) :
    (∏ i ∈ range d, ((M.b (u+i):ℤ)-1)^2)*lo ≤ cycPair (M.U (u+d)) (M.rawWeight t s B) n ∧
      cycPair (M.U (u+d)) (M.rawWeight t s B) n ≤ (∏ i ∈ range d, ((M.b (u+i):ℤ)+1)^2)*hi := by
  have hJ : ∀ x y, 0 ≤ M.gridWeight u d t s B x y := by classical intro a b; unfold Model.gridWeight; split <;> decide
  simpa only [M.gridWeight_data hut htu hkt hus hsu hks] using
    M.grid_pair_bounds u d (M.gridWeight u d t s B) hJ lo hi hl hu n

end Erdos66.Roll

#print axioms Erdos66.Roll.Model.gridRaw_to_cyclic
