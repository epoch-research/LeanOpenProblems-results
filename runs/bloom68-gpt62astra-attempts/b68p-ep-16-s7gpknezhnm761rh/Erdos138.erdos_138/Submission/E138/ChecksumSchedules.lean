import Submission.E138.ChecksumBasic

/-! # A finite cover of the slow checksum schedules

The code stores only `value B a`, `value B e`, and the word of wrap
corrections. In particular one does *not* count the possible vectors `a,e`
coordinate by coordinate. The general interface `word_mem_slowCover`
accepts the signed wrap equation with any supplied finite family `W`.
-/

namespace E138.Checksum

/-- Strict magnitude bound for both scalar aggregate parameters. -/
def radius (m k Q : ℕ) : ℕ := base k ^ m * Q

theorem radius_le_poly (m k Q : ℕ) : radius m k Q ≤ 10^m * (k+1)^(2*m) * Q := by
  have hb : base k ≤ 10*(k+1)^2 := by
    rw [show 10*(k+1)^2 = base k + 20*k by unfold base; ring]
    exact Nat.le_add_right ..
  calc radius m k Q ≤ (10*(k+1)^2)^m * Q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
       _ = _ := by rw [mul_pow, pow_mul]

private theorem abs_value_lt_radius {m k Q : ℕ} {x : Fin m → ℤ} (hQ : 0 < Q)
    (h : ∀ j, |x j| ≤ (Q : ℤ)) : |value (base k) x| < (radius m k Q : ℤ) := by
  have hb : 2 ≤ base k := by simp [base]
  have hQ' : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have h' (j : Fin m) : |x j| ≤ ((base k : ℤ) - 1)*Q :=
    (h j).trans (le_mul_of_one_le_left hQ'.le (by omega))
  apply (abs_value_le_geom h').trans_lt
  unfold radius; push_cast; linarith only [hQ']

/-- For nonempty slow paths, the initial checksum is nonnegative and both
it and the absolute signed slope are strictly below `B^m * Q`.
`Q` can be any positive upper bound for the periods. -/
theorem aggregate_bounds {m k Q : ℕ} {q : Fin m → ℕ} {a e : Fin m → ℤ}
    (hk : 0 < k) (hQ : 0 < Q) (hmax : ∀ j, q j ≤ Q) (ha : InBox q a)
    (hs : ∀ j, (k : ℤ)*|e j| < (q j : ℤ)) :
    (0 ≤ value (base k) a ∧ value (base k) a < (radius m k Q : ℤ)) ∧
    |value (base k) e| < (radius m k Q : ℤ) := by
  have hnonneg : 0 ≤ value (base k) a := Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (ha j).1
  refine ⟨⟨hnonneg, ?_⟩, ?_⟩
  · rw [← abs_of_nonneg hnonneg]
    apply abs_value_lt_radius hQ
    intro j
    rw [abs_of_nonneg (ha j).1]
    exact (ha j).2.le.trans (by exact_mod_cast hmax j)
  · apply abs_value_lt_radius hQ
    intro j
    have hle : |e j| ≤ (k : ℤ)*|e j| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
    exact (hle.trans (hs j).le).trans (by exact_mod_cast hmax j)

/-- `w i j` is the signed number of periods to subtract in slot `i`.
This cover works with any family of candidate wrap-correction words. -/
noncomputable def slowCover {m : ℕ} (k Q : ℕ) (q : Fin m → ℕ) (W : Finset (Fin k → Fin m → ℤ)) :
    Finset (Fin k → ℤ) :=
  let R : ℤ := radius m k Q
  (((Finset.Ico 0 R ×ˢ Finset.Ico (-R) R) ×ˢ W).image fun p i =>
    p.1.1 + (i.val : ℤ)*p.1.2 - value (base k) (fun j => p.2 i j * (q j : ℤ)))

/-- Only the wrap word is needed from the modular motion result. The
initial scalar and the slope are formed here, not supplied as hypotheses. -/
theorem word_mem_slowCover {m k Q : ℕ} {q : Fin m → ℕ} {a e : Fin m → ℤ}
    {z : Fin k → Fin m → ℤ} {W : Finset (Fin k → Fin m → ℤ)}
    (hk : 0 < k) (hQ : 0 < Q) (hmax : ∀ j, q j ≤ Q) (ha : InBox q a)
    (hs : ∀ j, (k : ℤ)*|e j| < (q j : ℤ))
    (hw : ∃ w ∈ W, ∀ i j, z i j = a j + (i.val : ℤ)*e j - w i j * (q j : ℤ)) :
    word z ∈ slowCover k Q q W := by
  obtain ⟨w, hw, he⟩ := hw
  obtain ⟨hi, hd⟩ := aggregate_bounds hk hQ hmax ha hs
  refine Finset.mem_image.mpr ⟨((value (base k) a, value (base k) e), w),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr hi,
      Finset.mem_Ico.mpr ⟨(abs_lt.mp hd).1.le, (abs_lt.mp hd).2⟩⟩,hw⟩, ?_⟩
  funext i
  have hzi : z i = fun j => a j + (i.val : ℤ)*e j - w i j*(q j : ℤ) := funext (he i)
  simp only [word, hzi, value_sub, value_add, value_mul]

/-- Cost of the cover before pricing the wrap family. -/
theorem card_slowCover_raw {m k Q : ℕ} (q : Fin m → ℕ) (W : Finset (Fin k → Fin m → ℤ)) :
    (slowCover k Q q W).card ≤ 2 * radius m k Q ^ 2 * W.card := by
  unfold slowCover
  apply Finset.card_image_le.trans
  rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico]
  simp only [sub_zero, sub_neg_eq_add, ← Nat.cast_add, Int.toNat_natCast]
  exact le_of_eq (by ring)

/-- Polynomial loss uniform in the periods, with precisely a *square* of
the maximum period, independent of dimension. -/
theorem card_slowCover {m k Q : ℕ} (q : Fin m → ℕ) (W : Finset (Fin k → Fin m → ℤ))
    (hW : W.card ≤ ((k+1)*2)^m) :
    (slowCover k Q q W).card ≤ 2*200^m * Q^2 * (k+1)^(5*m) := by
  calc
    _ ≤ 2 * radius m k Q ^ 2 * W.card := card_slowCover_raw q W
    _ ≤ 2 * (10^m * (k+1)^(2*m) * Q)^2 * ((k+1)*2)^m :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (radius_le_poly ..) 2)) hW
    _ = _ := by
      have hC : (200 : ℕ)^m = (10^m)^2 * 2^m := by
        rw [show (200 : ℕ) = 10^2*2 by decide, mul_pow, ← pow_mul, Nat.mul_comm 2 m, pow_mul]
      have hP : (k+1)^(5*m) = ((k+1)^(2*m))^2 * (k+1)^m := by
        rw [show 5*m = (2*m)*2+m by omega, pow_add, pow_mul]
      rw [hC, hP, mul_pow (k+1) 2]; ring

/-- Exact lift from a congruence to a floor-quotient equation for a
canonical digit. This is valid for negative lifts as well. -/
theorem eq_sub_quotient {z s q : ℤ} (hz : 0 ≤ z) (hzq : z < q) (hc : z ≡ s [ZMOD q]) :
    z = s - s / q * q := by
  have he := hc.eq
  rw [Int.emod_eq_of_lt hz hzq] at he
  rw [he]; linarith only [Int.emod_add_ediv_mul s q]

/-- An equivalent input interface when the motion lemma describes quotients
instead of the wrapped digits themselves. -/
theorem word_mem_slowCover_of_quotients {m k Q : ℕ} {q : Fin m → ℕ} {a e : Fin m → ℤ}
    {z : Fin k → Fin m → ℤ} {W : Finset (Fin k → Fin m → ℤ)}
    (hk : 0 < k) (hQ : 0 < Q) (hmax : ∀ j, q j ≤ Q) (ha : InBox q a)
    (hs : ∀ j, (k : ℤ)*|e j| < (q j : ℤ)) (hz : ∀ i, InBox q (z i))
    (hc : ∀ i j, z i j ≡ a j + (i.val : ℤ)*e j [ZMOD (q j : ℤ)])
    (hw : ∃ w ∈ W, ∀ i j, (a j + (i.val : ℤ)*e j) / (q j : ℤ) = w i j) :
    word z ∈ slowCover k Q q W := by
  obtain ⟨w,hw,H⟩ := hw
  exact word_mem_slowCover hk hQ hmax ha hs ⟨w,hw,fun i j => by
    rw [← H i j]; exact eq_sub_quotient (hz i j).1 (hz i j).2 (hc i j)⟩

/-- Signed one-wrap correction, with threshold `k` meaning no wrap. -/
def cutAt {k : ℕ} (c : Fin (k+1) × Bool) (i : Fin k) : ℤ :=
  if c.1.val ≤ i.val then (if c.2 then 1 else -1) else 0

/-- Family witnessing the `2^m * (k+1)^m` cost for one wrap per coordinate. -/
def oneWrapWords (m k : ℕ) : Finset (Fin k → Fin m → ℤ) :=
  Finset.univ.image (fun c : Fin m → Fin (k+1) × Bool => fun i j => cutAt (c j) i)

theorem card_oneWrapWords (m k : ℕ) : (oneWrapWords m k).card ≤ ((k+1)*2)^m :=
  Finset.card_image_le.trans (by simp)

/-- Explicit universal cover at fixed periods. It does not depend on a
chosen initial vector, lift, or multiplier. -/
noncomputable def slowWords {m : ℕ} (k Q : ℕ) (q : Fin m → ℕ) : Finset (Fin k → ℤ) :=
  slowCover k Q q (oneWrapWords m k)

theorem card_slowWords {m : ℕ} (k Q : ℕ) (q : Fin m → ℕ) :
    (slowWords k Q q).card ≤ 2*200^m * Q^2 * (k+1)^(5*m) :=
  card_slowCover q _ (card_oneWrapWords m k)

/-- Slow mod-affine schedules belong to `slowWords`. The final hypothesis is
precisely the one-coordinate single-wrap lemma, expressed with integer
Euclidean quotients. No choice of its codes has to be shared between words. -/
theorem word_mem_slowWords {m k Q : ℕ} {q : Fin m → ℕ} {a e : Fin m → ℤ}
    {z : Fin k → Fin m → ℤ} (hk : 0 < k) (hQ : 0 < Q) (hmax : ∀ j, q j ≤ Q)
    (ha : InBox q a) (hs : ∀ j, (k : ℤ)*|e j| < (q j : ℤ)) (hz : ∀ i, InBox q (z i))
    (hc : ∀ i j, z i j ≡ a j + (i.val : ℤ)*e j [ZMOD (q j : ℤ)])
    (hcut : ∀ j, ∃ c : Fin (k+1) × Bool, ∀ i : Fin k,
      (a j + (i.val : ℤ)*e j) / (q j : ℤ) = cutAt c i) : word z ∈ slowWords k Q q := by
  choose c H using hcut
  exact word_mem_slowCover_of_quotients hk hQ hmax ha hs hz hc ⟨_,
    Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, fun i j => H j i⟩

end E138.Checksum
