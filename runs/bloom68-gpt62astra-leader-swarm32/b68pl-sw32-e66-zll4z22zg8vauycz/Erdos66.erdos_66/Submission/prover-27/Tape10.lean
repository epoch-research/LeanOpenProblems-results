import Submission.Buffered10

/-! # Explicit buffered field tapes

Decode a natural number with low radix `pre`, then successively use the four digits
`outer`, `x`, `middle`, `y` of radices `L`, `p`, `B`, `p`. The unrestricted digits
`outer` and `middle` absorb carry between data coordinates. Pointwise convolution
bounds on the unbuffered Cartesian product lift to ordinary cyclic bounds.
-/

namespace Erdos66.Buffered10
open Finset Fin.CommRing

/-- Reindex the target group of an encoding by a subtraction-preserving bijection. -/
noncomputable def GridCode.reindex {G H : Type} [Fintype G] [Fintype H] [Sub G] [Sub H]
    (C : GridCode G) (e : G ≃ H) (hsub : ∀ a b, e (a-b) = e a - e b) : GridCode H := by
  letI := C.nz
  refine ⟨C.modulus, C.nz, e ∘ C.decode, C.lowGain, C.highGain, ?_⟩
  intro K _ _ f g hf hg lo hi hl hu k z
  let F := fun (h : K) (a : G) => f h (e a)
  let H' := fun (h : K) (a : G) => g h (e a)
  have heq (h : K) (a : G) : cross F H' h a = cross f g h (e a) := by
    unfold cross
    refine sum_congr rfl fun t _ => ?_
    exact (by simpa [F, H', hsub] using e.sum_comp (fun b => f t b * g (h-t) (e a-b)))
  exact C.valid F H' (fun h a => hf h _) (fun h a => hg h _) lo hi
    (fun h a => (heq h a) ▸ hl ..) (fun h a => (heq h a) ▸ hu ..) k z

namespace Tape
variable (pre : ℕ+) (p outer mid : ℕ → ℕ+)

/-- Ordinary prefix modulus after `d` complete fields. -/
def modulus : ℕ → ℕ
  | 0 => pre.val
  | d+1 => ((p d : ℕ) * mid d) * (((p d : ℕ) * outer d) * modulus d)

lemma modulus_pos (d : ℕ) : 0 < modulus pre p outer mid d := by
  induction d with
  | zero => exact pre.property
  | succ n ih => simp only [modulus]; positivity

/-- Unbuffered Cartesian data group: cyclic low prefix, then d planar fields. -/
abbrev Grid (d : ℕ) := ZMod (pre:ℕ) × ((c : Fin d) → ZMod (p c:ℕ) × ZMod (p c:ℕ))

private def zeroEquiv : Fin pre.val ≃ Grid pre p 0 where
  toFun a := (ZMod.finEquiv _ a, fun c => Fin.elim0 c)
  invFun g := (ZMod.finEquiv _).symm g.1
  left_inv a := (ZMod.finEquiv _).symm_apply_apply a
  right_inv g := by
    apply Prod.ext
    · exact (ZMod.finEquiv _).apply_symm_apply _
    · funext i; exact Fin.elim0 i

/-- Put the two new high data digits in their coordinate-order positions: x is low. -/
private def stepEquiv (d : ℕ) : Fin (p d:ℕ) × Fin (p d:ℕ) × Grid pre p d ≃ Grid pre p (d+1) where
  toFun a := (a.2.2.1, Fin.snoc (α := fun c : Fin (d+1) => ZMod (p c:ℕ) × ZMod (p c:ℕ)) a.2.2.2 ((ZMod.finEquiv _ a.2.1),(ZMod.finEquiv _ a.1)))
  invFun g := ((ZMod.finEquiv _).symm (g.2 (Fin.last d)).2, (ZMod.finEquiv _).symm (g.2 (Fin.last d)).1, g.1, Fin.init g.2)
  left_inv a := by simp only [Fin.snoc_last, Fin.val_last, RingEquiv.symm_apply_apply, Fin.init_snoc]
  right_inv g := by simp only [Fin.val_last, RingEquiv.apply_symm_apply, Prod.mk.eta, Fin.snoc_init_self]

private lemma stepEquiv_sub (d : ℕ) (a b : Fin (p d:ℕ) × Fin (p d:ℕ) × Grid pre p d) :
    stepEquiv pre p d (a-b) = stepEquiv pre p d a - stepEquiv pre p d b := by
  apply Prod.ext
  · rfl
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [stepEquiv]
  · simp [stepEquiv]

/-- The whole sequence of digit-code constructors. -/
noncomputable def code : (d : ℕ) → GridCode (Grid pre p d)
  | 0 => (GridCode.leaf (pre:ℕ)).reindex (zeroEquiv pre p) <| by
      intro a b; apply Prod.ext (map_sub ..); funext i; exact Fin.elim0 i
  | d+1 => (((code d).more (p d) (outer d)).more (p d) (mid d)).reindex
      (stepEquiv pre p d) (stepEquiv_sub pre p d)

lemma code_modulus (d : ℕ) : (code pre p outer mid d).modulus = modulus pre p outer mid d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [code, GridCode.more, GridCode.reindex, modulus, ih]

private lemma discard_hi {p L q : ℕ} [NeZero p] [NeZero L] [NeZero q] (z : Fin ((p*L)*q)) :
    (discard z).1.val = z.val / (q * L) := by
  obtain ⟨⟨⟨y,w⟩,x⟩,rfl⟩ := (packEquiv p L q).surjective z
  rw [packEquiv_apply, discard_pack, pack_val, ← Nat.div_div_eq_div_mul]
  have h1 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have h2 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [Nat.add_mul_div_left _ _ h1, Nat.div_eq_of_lt x.isLt, Nat.zero_add, Nat.add_mul_div_left _ _ h2,
    Nat.div_eq_of_lt w.isLt, Nat.zero_add]

private lemma discard_lo {p L q : ℕ} [NeZero p] [NeZero L] [NeZero q] (z : Fin ((p*L)*q)) :
    (discard z).2.val = z.val % q := by
  obtain ⟨⟨⟨y,w⟩,x⟩,rfl⟩ := (packEquiv p L q).surjective z
  rw [packEquiv_apply, discard_pack, pack_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

private lemma finEquiv_val {p : ℕ} [NeZero p] (a : Fin p) : ZMod.finEquiv p a = (a.val : ZMod p) := by
  rw [← map_natCast (ZMod.finEquiv p) a.val]
  simp

lemma modulus_dvd_succ (d : ℕ) : modulus pre p outer mid d ∣ modulus pre p outer mid (d+1) := by
  simp only [modulus]
  exact dvd_mul_of_dvd_right (dvd_mul_left ..) _

lemma modulus_dvd {c d : ℕ} (hc : c ≤ d) : modulus pre p outer mid c ∣ modulus pre p outer mid d := by
  induction d, hc using Nat.le_induction with
  | base => rfl
  | succ d _ ih => exact ih.trans (modulus_dvd_succ pre p outer mid d)

/-- Place value of the low data digit of one field. -/
def xPlace (c : ℕ) : ℕ := modulus pre p outer mid c * outer c

/-- Place value of the high data digit of one field. -/
def yPlace (c : ℕ) : ℕ := ((p c : ℕ) * xPlace pre p outer mid c) * mid c

lemma modulus_succ (d : ℕ) : modulus pre p outer mid (d+1) = yPlace pre p outer mid d * p d := by
  rw [modulus, yPlace, xPlace]; ring

lemma xPlace_dvd {d c : ℕ} (hc : c < d) : xPlace pre p outer mid c * (p c : ℕ) ∣ modulus pre p outer mid d := by
  refine dvd_trans ?_ (modulus_dvd pre p outer mid hc)
  rw [modulus_succ, yPlace]
  exact ⟨(mid c : ℕ)*(p c), by ring⟩

lemma yPlace_dvd {d c : ℕ} (hc : c < d) : yPlace pre p outer mid c * (p c : ℕ) ∣ modulus pre p outer mid d := by
  simpa only [← modulus_succ] using modulus_dvd pre p outer mid hc

/-- Literal field coordinates as quotients of an ordinary natural number. -/
def data (d n : ℕ) : Grid pre p d := (n, fun i => (((n / xPlace pre p outer mid i : ℕ) : ZMod (p i : ℕ)),
    ((n / yPlace pre p outer mid i : ℕ) : ZMod (p i : ℕ))))

private lemma divCast_mod {a M k : ℕ} (h : a*k ∣ M) (n : ℕ) :
    ((n % M / a : ℕ) : ZMod k) = ((n / a : ℕ) : ZMod k) := by
  apply (ZMod.natCast_eq_natCast_iff ..).2
  change n % M / a % k = n / a % k
  rw [← Nat.mod_mul_right_div_self n a k, ← Nat.mod_mod_of_dvd n h]
  rw [Nat.mod_mul_right_div_self]

lemma data_mod (d n : ℕ) : data pre p outer mid d (n % modulus pre p outer mid d) = data pre p outer mid d n := by
  apply Prod.ext
  · change ((n % modulus pre p outer mid d : ℕ) : ZMod (pre:ℕ)) = _
    apply (ZMod.natCast_eq_natCast_iff ..).2
    exact Nat.mod_mod_of_dvd n (modulus_dvd pre p outer mid (c:=0) (Nat.zero_le d))
  · funext i
    exact Prod.ext (divCast_mod (xPlace_dvd pre p outer mid i.isLt) n) (divCast_mod (yPlace_dvd pre p outer mid i.isLt) n)

lemma code_decode (d : ℕ) (a : Fin (code pre p outer mid d).modulus) :
    (code pre p outer mid d).decode a = data pre p outer mid d a.val := by
  induction d with
  | zero =>
    apply Prod.ext
    · exact finEquiv_val (p:=(pre:ℕ)) a
    · funext i; exact Fin.elim0 i
  | succ d ih =>
    let C := code pre p outer mid d
    let : NeZero C.modulus := C.nz
    let X := C.more (p d) (outer d)
    let : NeZero X.modulus := X.nz
    let xy : Fin (p d : ℕ) × Fin X.modulus := discard (p:=p d) (L:=mid d) (q:=X.modulus) a
    let xx : Fin (p d : ℕ) × Fin C.modulus := discard (p:=p d) (L:=outer d) (q:=C.modulus) xy.2
    change stepEquiv pre p d (xy.1, xx.1, C.decode xx.2) = data pre p outer mid (d+1) a.val
    have hM : C.modulus = modulus pre p outer mid d := code_modulus ..
    have hX : X.modulus = xPlace pre p outer mid d * (p d : ℕ) := by
      change (p d:ℕ) * (outer d) * C.modulus = modulus pre p outer mid d * outer d * p d
      rw [hM]; ring
    have hy : xy.1.val = a.val / yPlace pre p outer mid d := by
      have he : xy.1.val = a.val / (X.modulus * mid d) := discard_hi (q:=X.modulus) (L:=mid d) (p:=p d) a
      rw [he, hX, yPlace]; congr 2; ring
    have hlow1 : xy.2.val = a.val % X.modulus := discard_lo _
    have hx : ((xx.1.val : ℕ) : ZMod (p d : ℕ)) = ((a.val / xPlace pre p outer mid d : ℕ) : _) := by
      have he : xx.1.val = xy.2.val / (C.modulus * outer d) := discard_hi (q:=C.modulus) (L:=outer d) (p:=p d) xy.2
      rw [he, hlow1, hM]
      exact divCast_mod (hX ▸ (dvd_refl _)) _
    have hlow0 : xx.2.val = a.val % modulus pre p outer mid d := by
      have he : xx.2.val = xy.2.val % C.modulus := discard_lo (q:=C.modulus) (L:=outer d) (p:=p d) xy.2
      rw [he, hlow1, Nat.mod_mod_of_dvd, hM]
      exact dvd_mul_left ..
    have hind : C.decode xx.2 = data pre p outer mid d a.val := by
      rw [show C.decode xx.2 = data pre p outer mid d xx.2.val from ih _, hlow0, data_mod]
    rw [hind]
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [stepEquiv, Equiv.coe_fn_mk, Fin.snoc_last, data, Fin.val_last, finEquiv_val]
        exact Prod.ext hx (congrArg (Nat.cast : ℕ → ZMod (p d : ℕ)) hy)
      · simp [stepEquiv, data, Fin.val_castSucc]

lemma code_low (d : ℕ) : (code pre p outer mid d).lowGain =
    ∏ i ∈ range d, ((outer i : ℕ) - 1 : ℤ)*((mid i : ℕ) - 1 : ℤ) := by
  induction d with
  | zero => simp [code, GridCode.leaf, GridCode.reindex]
  | succ d ih =>
    rw [prod_range_succ]
    change ((mid d : ℕ)-1 : ℤ)*(((outer d : ℕ)-1:ℤ)*_) = _
    rw [ih]; ring

lemma code_high (d : ℕ) : (code pre p outer mid d).highGain =
    ∏ i ∈ range d, ((outer i : ℕ) + 1 : ℤ)*((mid i : ℕ) + 1 : ℤ) := by
  induction d with
  | zero => simp [code, GridCode.leaf, GridCode.reindex]
  | succ d ih =>
    rw [prod_range_succ]
    change ((mid d : ℕ)+1 : ℤ)*(((outer d : ℕ)+1:ℤ)*_) = _
    rw [ih]; ring

/-- Full-period cross count at an ordinary natural-number shift. -/
def cycNat (M : ℕ) (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ a ∈ range M, f a * g ((M-a+n%M)%M)

private lemma cycNat_eq_fin (M : ℕ) [NeZero M] (f g : ℕ → ℤ) (n : ℕ) :
    cycNat M f g n = ∑ a : Fin M, f a.val * g (((n : Fin M)-a).val) := by
  unfold cycNat
  simp only [Fin.val_sub, Fin.val_natCast]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

lemma cycNat_eq_zmod (M : ℕ) [NeZero M] (f g : ℕ → ℤ) (n : ℕ) :
    cycNat M f g n = ∑ a : ZMod M, f a.val * g (((n : ZMod M)-a).val) := by
  rw [cycNat_eq_fin, ←(ZMod.finEquiv M).toEquiv.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  have he (a : Fin M) : ((ZMod.finEquiv M a).val) = a.val := by
    rw [finEquiv_val, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
  change f a.val * g (((n : Fin M)-a).val) = f ((ZMod.finEquiv M a).val) * g ((↑n-ZMod.finEquiv M a).val)
  rw [he a, ←he ((n:Fin M)-a), map_sub, map_natCast]

/-- Full transfer from uniform pure-product modular counts to the ordinary tape.
`data` uses only integer division, natural prefix places and casts to the corresponding
residue fields. There are no independence hypotheses on the digit masks. -/
theorem bounds (d : ℕ) (f g : Grid pre p d → ℤ) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (lo hi : ℤ) (hl : ∀ z, lo ≤ ∑ a, f a * g (z-a)) (hu : ∀ z, (∑ a, f a * g (z-a)) ≤ hi)
    (n : ℕ) :
    (∏ i ∈ range d, ((outer i : ℕ)-1:ℤ)*((mid i : ℕ)-1:ℤ)) * lo ≤
      cycNat (modulus pre p outer mid d) (f ∘ data pre p outer mid d) (g ∘ data pre p outer mid d) n ∧
      cycNat (modulus pre p outer mid d) (f ∘ data pre p outer mid d) (g ∘ data pre p outer mid d) n ≤
        (∏ i ∈ range d, ((outer i : ℕ)+1:ℤ)*((mid i : ℕ)+1:ℤ)) * hi := by
  let C := code pre p outer mid d
  let : NeZero C.modulus := C.nz
  have ht := C.bounds f g hf hg lo hi hl hu (n : Fin C.modulus)
  have hc : (∑ a : Fin C.modulus, f (C.decode a) * g (C.decode ((n:Fin C.modulus)-a))) =
      cycNat C.modulus (f ∘ data pre p outer mid d) (g ∘ data pre p outer mid d) n := by
    rw [cycNat_eq_fin]
    simp only [C, code_decode, Function.comp_apply]
  rw [hc] at ht
  simpa only [C, code_modulus, code_low, code_high] using ht

end Tape
end Erdos66.Buffered10

#print axioms Erdos66.Buffered10.Tape.bounds
