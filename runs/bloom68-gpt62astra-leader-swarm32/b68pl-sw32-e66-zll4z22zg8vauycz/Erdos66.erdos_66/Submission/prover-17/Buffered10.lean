import FormalConjecturesUtil

/-! # Buffered cyclic encodings for finite product groups

An unconstrained buffer digit inserted between two modular coordinates lets us pack them
as a cyclic coordinate with little change in pointwise upper and lower bounds for cross
convolution. `GridCode.more` iterates this in the presence of arbitrarily coupled weights.
-/

namespace Erdos66.Buffered10
open Finset Fin.CommRing

/-- Borrow from the next higher digit when subtracting `a+e` from `x`. -/
private def borrow {m : ℕ} (x a : Fin m) (e : ℕ) : ℕ := if x.val < a.val + e then 1 else 0

private lemma borrow_small {m : ℕ} (x a : Fin m) (e : ℕ) : borrow x a e ≤ 1 := by
  simp only [borrow]; split <;> decide

private def diff {m : ℕ} (x a : Fin m) (e : ℕ) (he : e ≤ 1) : Fin m :=
  ⟨(x.val + m * borrow x a e) - (a.val + e), by dsimp [borrow]; split_ifs <;> simp <;> omega⟩

private lemma diff_add {m : ℕ} (x a : Fin m) (e : ℕ) (he : e ≤ 1) :
    (diff x a e he).val + (a.val + e) = x.val + m * borrow x a e := by
  change _ - _ + _ = _
  apply Nat.sub_add_cancel
  dsimp [borrow]; split_ifs <;> simp <;> omega

private lemma diff_eq {m : ℕ} [NeZero m] (x a : Fin m) (e : ℕ) (he : e ≤ 1) :
    diff x a e he = x - a - (e : Fin m) := by
  have h := congrArg (Nat.cast : ℕ → Fin m) (diff_add x a e he)
  push_cast at h
  simp only [Fin.natCast_self, zero_mul, add_zero] at h
  linear_combination h

/-- Flatten the successive digits high `y`, middle buffer `w`, and low `x`. -/
def pack {p L q : ℕ} (y : Fin p) (w : Fin L) (x : Fin q) : Fin ((p * L) * q) :=
  finProdFinEquiv (finProdFinEquiv (y,w), x)

lemma pack_val {p L q : ℕ} (y : Fin p) (w : Fin L) (x : Fin q) :
    (pack y w x).val = x.val + q * (w.val + L * y.val) := rfl

def packEquiv (p L q : ℕ) : (Fin p × Fin L) × Fin q ≃ Fin ((p*L)*q) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

@[simp] lemma packEquiv_apply {p L q : ℕ} (y : Fin p) (w : Fin L) (x : Fin q) :
    packEquiv p L q ((y,w),x) = pack y w x := rfl

private lemma pack_sub {p L q : ℕ} [NeZero p] [NeZero L] [NeZero q]
    (y : Fin p) (w : Fin L) (x : Fin q) (b : Fin p) (c : Fin L) (a : Fin q) :
    pack y w x - pack b c a = pack
      (diff y b (borrow w c (borrow x a 0)) (borrow_small ..))
      (diff w c (borrow x a 0) (borrow_small ..)) (diff x a 0 (by decide)) := by
  set d₁ := borrow x a 0
  set d₂ := borrow w c d₁
  set d₃ := borrow y b d₂
  set a' := diff x a 0 (by decide)
  set c' := diff w c d₁ (borrow_small ..)
  set b' := diff y b d₂ (borrow_small ..)
  have ha : a'.val + a.val = x.val + q * d₁ := by simpa using diff_add x a 0 (by decide)
  have hc : c'.val + (c.val + d₁) = w.val + L * d₂ := diff_add ..
  have hb : b'.val + (b.val + d₂) = y.val + p * d₃ := diff_add ..
  have hnat : (pack b' c' a').val + (pack b c a).val =
      (pack y w x).val + ((p*L)*q) * d₃ := by
    simp only [pack_val]; linear_combination ha + q * hc + (q*L) * hb
  have h := congrArg (Nat.cast : ℕ → Fin ((p*L)*q)) hnat
  push_cast at h
  have hz : ((p : Fin ((p * L) * q)) * (L : Fin ((p * L) * q)) * (q : Fin ((p * L) * q))) = 0 := by
    simpa only [Nat.cast_mul] using (Fin.natCast_self ((p*L)*q))
  rw [hz, zero_mul, add_zero] at h
  linear_combination -h

private lemma sum_buffer {L : ℕ} (w : Fin L) (d : ℕ) (hd : d ≤ 1) (u v : ℤ) :
    (∑ c : Fin L, if w.val < c.val + d then v else u) =
      ((w.val : ℤ) + 1 - d) * u + ((L : ℤ) - w.val - 1 + d) * v := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · simp only [Nat.add_zero, Finset.sum_ite, not_lt]
    have he1 : Finset.univ.filter (fun c : Fin L => w.val < c.val) = Finset.Ioi w := by ext z; simp only [mem_filter, mem_univ, true_and, mem_Ioi, Fin.lt_def]
    have he0 : Finset.univ.filter (fun c : Fin L => c.val ≤ w.val) = Finset.Iic w := by ext z; simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
    rw [he1, he0]
    simp only [sum_const, Fin.card_Ioi, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero, sub_zero, add_zero]
    have h : (L - 1 - w.val : ℕ) + w.val + 1 = L := by omega
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    linear_combination v * h'
  · simp only [Nat.lt_add_one_iff, Finset.sum_ite, not_le]
    have he1 : Finset.univ.filter (fun c : Fin L => w.val ≤ c.val) = Finset.Ici w := by ext z; simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def]
    have he0 : Finset.univ.filter (fun c : Fin L => c.val < w.val) = Finset.Iio w := by ext z; simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
    rw [he1, he0]
    simp only [sum_const, Fin.card_Ici, Fin.card_Iio, nsmul_eq_mul, Nat.cast_one]
    have h : (L - w.val : ℕ) + w.val = L := by omega
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    linear_combination v * h'

/-- Discard the middle buffer, returning (high,low) from an ordinary cyclic input. -/
def discard {p L q : ℕ} (z : Fin ((p*L)*q)) : Fin p × Fin q :=
  let t := (packEquiv p L q).symm z
  (t.1.1,t.2)

@[simp] lemma discard_pack {p L q : ℕ} (y : Fin p) (w : Fin L) (x : Fin q) :
    discard (pack y w x) = (y,x) := by
  simp [discard, ←packEquiv_apply]

/-- Cross-convolution of two weights on a two-factor product. -/
def cross {K G : Type*} [Fintype K] [Fintype G] [Sub K] [Sub G]
    (f g : K → G → ℤ) (k : K) (z : G) : ℤ := ∑ h, ∑ a, f h a * g (k-h) (z-a)

private lemma merge_formula {K : Type*} [Fintype K] [Sub K]
    {p L q : ℕ} [NeZero p] [NeZero L] [NeZero q]
    (f g : K → Fin p × Fin q → ℤ) (k : K) (y : Fin p) (w : Fin L) (x : Fin q) :
    cross (fun h z => f h (discard z)) (fun h z => g h (discard z)) k (pack y w x) =
      ∑ h, ∑ b : Fin p, ∑ a : Fin q,
        (((w.val:ℤ)+1-borrow x a 0) * (f h (b,a) * g (k-h) (y-b,x-a)) +
           ((L:ℤ)-w.val-1+borrow x a 0) * (f h (b,a) * g (k-h) (y-1-b,x-a))) := by
  classical
  unfold cross
  refine sum_congr rfl fun h _ => ?_
  rw [← (packEquiv p L q).sum_comp]
  simp only [Fintype.sum_prod_type, packEquiv_apply, discard_pack, pack_sub, diff_eq, Nat.cast_zero, sub_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  convert sum_buffer w (borrow x a 0) (borrow_small ..)
      (f h (b,a) * g (k-h) (y-b,x-a)) (f h (b,a) * g (k-h) (y-1-b,x-a)) using 1
  refine sum_congr rfl fun c _ => ?_
  by_cases hw : w.val < c.val + borrow x a 0
  · simp only [show borrow w c (borrow x a 0) = 1 from if_pos hw, if_pos hw, Nat.cast_one]
    rw [sub_right_comm y b]
  · simp only [show borrow w c (borrow x a 0) = 0 from if_neg hw, if_neg hw, Nat.cast_zero, sub_zero]

/-- Flatten two possibly unequal-radix coordinates with a buffer. The hypothesis is
only on the *whole* cross-convolution, including the external untouched factor K. -/
theorem merge_bounds {K : Type*} [Fintype K] [Sub K]
    {p L q : ℕ} [NeZero p] [NeZero L] [NeZero q]
    (f g : K → Fin p × Fin q → ℤ) (hf : ∀ h v, 0 ≤ f h v) (hg : ∀ h v, 0 ≤ g h v)
    (lo hi : ℤ) (hl : ∀ k v, lo ≤ cross f g k v) (hu : ∀ k v, cross f g k v ≤ hi)
    (k : K) (z : Fin ((p*L)*q)) :
    ((L:ℤ)-1) * lo ≤ cross (fun h a => f h (discard a)) (fun h a => g h (discard a)) k z ∧
    cross (fun h a => f h (discard a)) (fun h a => g h (discard a)) k z ≤ ((L:ℤ)+1) * hi := by
  classical
  obtain ⟨⟨⟨y,w⟩,x⟩,rfl⟩ := (packEquiv p L q).surjective z
  rw [packEquiv_apply, merge_formula]
  let F := fun (dy : Fin p) (h : K) (b : Fin p) (a : Fin q) =>
    f h (b,a) * g (k-h) (dy-b,x-a)
  have hF : ∀ dy h b a, 0 ≤ F dy h b a := fun _ _ _ _ => mul_nonneg (hf ..) (hg ..)
  have heq (dy : Fin p) : cross f g k (dy,x) = ∑ h, ∑ b, ∑ a, F dy h b a := by
    simp [cross, F, Fintype.sum_prod_type]
  change _ ≤ ∑ h, ∑ b, ∑ a,
    (((w.val:ℤ)+1-borrow x a 0) * F y h b a + ((L:ℤ)-w.val-1+borrow x a 0) * F (y-1) h b a) ∧ _
  have hw : (0:ℤ) ≤ w.val := by positivity
  have hL : (w.val:ℤ) < L := by exact_mod_cast w.isLt
  have hLw : (0:ℤ) ≤ (L:ℤ)-w.val-1 := by omega
  have hd : ∀ a : Fin q, (borrow x a 0 : ℤ) ≤ 1 := fun a => by exact_mod_cast borrow_small x a 0
  constructor
  · calc
      _ = w.val * lo + ((L:ℤ)-w.val-1) * lo := by ring
      _ ≤ w.val * cross f g k (y,x) + ((L:ℤ)-w.val-1)*cross f g k (y-1,x) := by gcongr <;> apply hl
      _ = ∑ h, ∑ b, ∑ a, ((w.val:ℤ) * F y h b a + ((L:ℤ)-w.val-1)*F (y-1) h b a) := by
        simp only [heq, mul_sum, sum_add_distrib]
      _ ≤ _ := by
        gcongr with h _ b _ a _ <;> first | exact hF .. | linarith [hd a, (Nat.cast_nonneg (borrow x a 0) : (0:ℤ) ≤ _)]
  · calc
      _ ≤ ∑ h, ∑ b, ∑ a, (((w.val:ℤ)+1)*F y h b a + ((L:ℤ)-w.val)*F (y-1) h b a) := by
        gcongr with h _ b _ a _ <;> first | exact hF .. | linarith [hd a, (Nat.cast_nonneg (borrow x a 0) : (0:ℤ) ≤ _)]
      _ = (w.val+1:ℤ) * cross f g k (y,x) + ((L:ℤ)-w.val) * cross f g k (y-1,x) := by
        simp only [heq, mul_sum, sum_add_distrib]
      _ ≤ (w.val+1:ℤ) * hi + ((L:ℤ)-w.val) * hi := by gcongr <;> apply hu
      _ = _ := by ring

/-- A digit code for G which transforms full convolution bounds [lo,hi] to
[lowGain * lo, highGain * hi]. The external coordinate K allows iteration on
arbitrarily coupled, rather than tensor-product, inputs. -/
structure GridCode (G : Type) [Fintype G] [Sub G] where
  modulus : ℕ
  nz : NeZero modulus
  decode : Fin modulus → G
  lowGain : ℤ
  highGain : ℤ
  valid : ∀ {K : Type} [Fintype K] [Sub K] (f g : K → G → ℤ),
    (∀ h v, 0 ≤ f h v) → (∀ h v, 0 ≤ g h v) →
    ∀ lo hi : ℤ, (∀ k v, lo ≤ cross f g k v) → (∀ k v, cross f g k v ≤ hi) →
    ∀ k z, lowGain*lo ≤ cross (fun h a => f h (decode a)) (fun h a => g h (decode a)) k z ∧
      cross (fun h a => f h (decode a)) (fun h a => g h (decode a)) k z ≤ highGain*hi

namespace GridCode


/-- A single ordinary cyclic digit does not need any buffer. -/
def leaf (q : ℕ) [NeZero q] : GridCode (Fin q) where
  modulus := q
  nz := inferInstance
  decode := id
  lowGain := 1
  highGain := 1
  valid := by
    intro K _ _ f g hf hg lo hi hl hu k z
    simpa only [id_eq, one_mul] using And.intro (hl k z) (hu k z)

/-- Append a high radix-p data digit after the current code, inserting an
unconstrained radix-L buffer. Repeated applications accumulate exactly
`∏(L-1)` and `∏(L+1)` as lower and upper bounds. -/
def more {G : Type} [Fintype G] [Sub G] (C : GridCode G)
    (p L : ℕ) [NeZero p] [NeZero L] : GridCode (Fin p × G) := by
  letI : NeZero C.modulus := C.nz
  refine ⟨(p*L)*C.modulus, inferInstance,
      fun z => ((discard z).1, C.decode (discard z).2),
      ((L:ℤ)-1)*C.lowGain, ((L:ℤ)+1)*C.highGain, ?_⟩
  intro K _ _ f g hf hg lo hi hl hu k z
  let F := fun (h : K × Fin p) (v : G) => f h.1 (h.2,v)
  let H := fun (h : K × Fin p) (v : G) => g h.1 (h.2,v)
  have hid (z : K × Fin p) (d : G) : cross F H z d = cross f g z.1 (z.2,d) := by
    simp [cross, F, H, Fintype.sum_prod_type]
  have ih := C.valid F H (fun _ _ => hf ..) (fun _ _ => hg ..) lo hi
    (fun h d => (hid h d) ▸ hl ..) (fun h d => (hid h d) ▸ hu ..)
  let f' := fun (h:K) (a:Fin p × Fin C.modulus) => f h (a.1,C.decode a.2)
  let g' := fun (h:K) (a:Fin p × Fin C.modulus) => g h (a.1,C.decode a.2)
  have hmid (h:K) (v : Fin p × Fin C.modulus) : cross f' g' h v =
    cross (fun h a => F h (C.decode a)) (fun h a => H h (C.decode a)) (h,v.1) v.2 := by
    simp [cross, f', g', F, H, Fintype.sum_prod_type]
  have h := merge_bounds f' g' (fun _ _ => hf ..) (fun _ _ => hg ..) (C.lowGain*lo) (C.highGain*hi)
    (fun h v => (hmid h v) ▸ (ih (h,v.1) v.2).1) (fun h v => (hmid h v) ▸ (ih (h,v.1) v.2).2) k z
  simpa only [mul_assoc, f', g'] using h

lemma more_decode_pack {G : Type} [Fintype G] [Sub G] (C : GridCode G) {p L : ℕ}
    [NeZero p] [NeZero L] (b : Fin p) (w : Fin L) (a : Fin C.modulus) :
    (C.more p L).decode (pack b w a) = (b, C.decode a) := by
  change ((discard (pack b w a)).1, C.decode (discard (pack b w a)).2) = _
  rw [discard_pack]

/-- The version without the extra auxiliary coefficient group. -/
theorem bounds {G : Type} [Fintype G] [Sub G] (C : GridCode G)
    (f g : G → ℤ) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (lo hi : ℤ) (hl : ∀ z, lo ≤ ∑ a, f a * g (z-a)) (hu : ∀ z, (∑ a, f a * g (z-a)) ≤ hi)
    (z : Fin C.modulus) :
    C.lowGain*lo ≤ ∑ a : Fin C.modulus, f (C.decode a) * g (C.decode (z-a)) ∧
      (∑ a : Fin C.modulus, f (C.decode a) * g (C.decode (z-a))) ≤ C.highGain*hi := by
  let F := fun (_ : Fin 1) z => f z
  let H := fun (_ : Fin 1) z => g z
  simpa only [cross, F, H, Fin.sum_univ_one] using C.valid F H (fun _ v => hf v) (fun _ v => hg v) lo hi
    (fun _ v => by simpa only [cross, F, H, Fin.sum_univ_one] using hl v)
    (fun _ v => by simpa only [cross, F, H, Fin.sum_univ_one] using hu v) 0 z

end GridCode
end Erdos66.Buffered10

#print axioms Erdos66.Buffered10.GridCode.more
#print axioms Erdos66.Buffered10.GridCode.bounds
