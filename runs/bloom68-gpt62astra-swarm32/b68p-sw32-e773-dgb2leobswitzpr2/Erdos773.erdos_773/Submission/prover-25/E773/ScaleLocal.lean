import Submission.E773.Ensemble

/-!
# Localization of synchronized integer labels

Partitioning the original `kBox` into blocks of length `L` does not thin the angle
set: a block and its least successful label are chosen *separately* at each angle.
Subtracting this fixed label keeps the other labels distinct and doubles, rather
than multiplies by a stride, the circle error in each of the three slots.
-/

namespace E773

noncomputable section
open scoped Pointwise BigOperators

/-- A synchronized point in a single slot, with a specified absolute error. -/
def syncAtErr (eps : ℝ) (c k : ℤ) (t : T) (X : Finset Plane) : Prop :=
  ∃ x : T, (c * k, x) ∈ X ∧ ‖x - c • t‖ ≤ eps

/-- Synchronized hits in all three slots use **one** circle parameter `t`. -/
def hitErr (eps : ℝ) (a : Ang) (k : ℤ) (X Y Z : Finset Plane) : Prop :=
  ∃ t : T, syncAtErr eps (D a) k t X ∧ syncAtErr eps (U a) k t Y ∧
    syncAtErr eps (V a) k t Z

/-- Subtract the points and the parameters in the circle group. -/
theorem syncAtErr.sub {eps eps₀ : ℝ} {c k k₀ : ℤ} {t t₀ : T} {X X₀ : Finset Plane}
    (h : syncAtErr eps c k t X) (h₀ : syncAtErr eps₀ c k₀ t₀ X₀) :
    syncAtErr (eps + eps₀) c (k - k₀) (t - t₀) (X - X₀) := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨x₀, hx₀, he₀⟩ := h₀
  refine ⟨x - x₀, ?_, ?_⟩
  · simpa only [mul_sub, Prod.mk_sub_mk] using Finset.sub_mem_sub hx hx₀
  · rw [smul_sub, sub_sub_sub_comm x x₀]
    exact (norm_sub_le _ _).trans (add_le_add he he₀)

/-- The parameter of the differenced hit is the same difference in all three slots. -/
theorem hitErr.sub {eps eps₀ : ℝ} {a : Ang} {k k₀ : ℤ} {X Y Z X₀ Y₀ Z₀ : Finset Plane}
    (h : hitErr eps a k X Y Z) (h₀ : hitErr eps₀ a k₀ X₀ Y₀ Z₀) :
    hitErr (eps + eps₀) a (k - k₀) (X - X₀) (Y - Y₀) (Z - Z₀) := by
  obtain ⟨t, hx, hy, hz⟩ := h
  obtain ⟨t₀, hx₀, hy₀, hz₀⟩ := h₀
  exact ⟨t - t₀, hx.sub hx₀, hy.sub hy₀, hz.sub hz₀⟩

/-- Difference form of the original `1/P` hit. -/
theorem hit.sub {P : ℤ} {a : Ang} {k k₀ : ℤ} {X Y Z : Finset Plane}
    (h : hit P a k X Y Z) (h₀ : hit P a k₀ X Y Z) :
    hitErr (2 / (P : ℝ)) a (k - k₀) (X - X) (Y - Y) (Z - Z) := by
  have h' : hitErr (1 / (P : ℝ)) a k X Y Z := h
  have h₀' : hitErr (1 / (P : ℝ)) a k₀ X Y Z := h₀
  simpa only [← add_div, one_add_one_eq_two] using h'.sub h₀'

namespace ScaleLocal

/-- A largest fiber contains at least the average, in division-free form. -/
private theorem exists_big_fiber {α β : Type*} [DecidableEq β] {S : Finset α} {B : Finset β}
    (f : α → β) (hf : Set.MapsTo f ↑S ↑B) (hB : B.Nonempty) :
    ∃ b ∈ B, S.card ≤ B.card * (S.filter fun x => f x = b).card := by
  obtain ⟨b, hb, hm⟩ := B.exists_max_image (fun j => (S.filter fun x => f x = j).card) hB
  refine ⟨b, hb, ?_⟩
  calc
    S.card = ∑ j ∈ B, (S.filter fun x => f x = j).card := Finset.card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _j ∈ B, (S.filter fun x => f x = b).card := Finset.sum_le_sum hm
    _ = _ := by simp

/-- From a dense set of successes in `[-32 R, 32 R]`, subtract the least success in
one length-`L` block. All the counted translates are by *the same* successful pivot;
zero is excluded. No divisibility of `R` by `L` is needed. -/
theorem exists_pivot {K L R : ℕ} {S : Finset ℤ} (hK : 0 < K) (hL : 130 * K ≤ L)
    (hroom : L ≤ R) (hbox : S ⊆ box (32 * R)) (hdense : R ≤ K * S.card) :
    ∃ b ∈ S, L ≤ 130 * K * ((pos L).filter fun d => b + d ∈ S).card := by
  have hLp : 0 < L := by omega
  have hRp : 0 < R := by omega
  let n (k : ℤ) : ℕ := (k + (32 * R : ℕ)).toNat
  let block (k : ℤ) : ℕ := n k / L
  let m : ℕ := 64 * R / L + 1
  have hbounds {k : ℤ} (hk : k ∈ S) : -(32 * R : ℕ) ≤ (k : ℤ) ∧ k ≤ (32 * R : ℕ) :=
    Finset.mem_Icc.mp (hbox hk)
  have hn {k : ℤ} (hk : k ∈ S) : (n k : ℤ) = k + (32 * R : ℕ) :=
    Int.toNat_of_nonneg (by have := (hbounds hk).1; omega)
  have hmap : Set.MapsTo block ↑S ↑(Finset.range m) := by
    intro k hk
    have hlen : n k ≤ 64 * R := by
      change (k + (32 * R : ℕ)).toNat ≤ 64 * R
      rw [Int.toNat_le]
      have := (hbounds hk).2
      omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlen))
  obtain ⟨j, _, hj⟩ := exists_big_fiber block hmap Finset.nonempty_range_add_one
  let C := S.filter fun k => block k = j
  have hcard : S.card ≤ m * C.card := by simpa only [Finset.card_range] using hj
  have hm : m * L ≤ 65 * R := by
    dsimp [m]
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (64 * R) L
    omega
  have hlocal : L ≤ 65 * K * C.card := by
    apply Nat.le_of_mul_le_mul_left (c := R) _ hRp
    calc
      R * L ≤ (K * (m * C.card)) * L :=
        Nat.mul_le_mul_right L (hdense.trans (Nat.mul_le_mul_left K hcard))
      _ = (m * L) * (K * C.card) := by ring
      _ ≤ (65 * R) * (K * C.card) := Nat.mul_le_mul_right _ hm
      _ = R * (65 * K * C.card) := by ring
  have htwo : 2 ≤ C.card := by
    by_contra! hh
    have h1 : C.card ≤ 1 := by omega
    have hbad : L ≤ 65 * K := hlocal.trans (by simpa using Nat.mul_le_mul_left (65 * K) h1)
    omega
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  let b := C.min' hC
  have hb : b ∈ C := C.min'_mem hC
  obtain ⟨hbS, hbj⟩ := Finset.mem_filter.mp hb
  refine ⟨b, hbS, ?_⟩
  have hinj : (C.erase b).card ≤ ((pos L).filter fun d => b + d ∈ S).card := by
    refine Finset.card_le_card_of_injOn (fun k => k - b) ?_ sub_left_injective.injOn
    intro k hk
    obtain ⟨hkS, hkj⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hk : k ∈ C)
    have hbt : b < k := C.min'_lt_of_mem_erase_min' hC hk
    have heq : n k / L = n b / L := hkj.trans hbj.symm
    have hdk := Nat.div_add_mod (n k) L
    have hdb := Nat.div_add_mod (n b) L
    rw [heq] at hdk
    have hr := Nat.mod_lt (n k) hLp
    have hnlt : n k < n b + L := by omega
    have hz : (n k : ℤ) < (n b : ℤ) + L := by exact_mod_cast hnlt
    rw [hn hkS, hn hbS] at hz
    have hkpos : k - b ∈ pos L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_filter.mpr ⟨hkpos, by simpa only [add_sub_cancel] using hkS⟩
  have hrem : C.card ≤ 2 * (C.erase b).card := by
    rw [Finset.card_erase_of_mem hb]
    omega
  calc
    L ≤ 65 * K * C.card := hlocal
    _ ≤ 65 * K * (2 * ((pos L).filter fun d => b + d ∈ S).card) :=
      Nat.mul_le_mul_left _ (hrem.trans (Nat.mul_le_mul_left 2 hinj))
    _ = _ := by ring

/-- The full relation of kept angle/positive-label pairs at a given scale. -/
def labels (A : Finset Ang) (L : ℕ) (eps : ℝ) (X Y Z : Finset Plane) : Finset (Ang × ℤ) := by
  classical
  exact (A ×ˢ pos L).filter fun p => hitErr eps p.1 p.2 X Y Z

private theorem loss_le_pow {K : ℕ} (hK : 2 ≤ K) : 130 * K ≤ K ^ 9 :=
  calc
    130 * K ≤ K ^ 8 * K := Nat.mul_le_mul_right K
      ((show 130 ≤ (2 : ℕ) ^ 8 by decide).trans (Nat.pow_le_pow_left hK 8))
    _ = K ^ 9 := (pow_succ K 8).symm

/-- Transpose a local density lower bound on a **given** set `A`. Thus the dense
edge set at one shift can be chosen inside the same `A` as in other applications.
We keep all its successful angles, not just one representative per shift. -/
theorem dense_edge {l K L : ℕ} {A : Finset Ang} (r : Ang → ℤ → Prop) [∀ a k, Decidable (r a k)]
    (hA : framesOK l K A) (hL : 0 < L)
    (hcount : ∀ a ∈ A, L ≤ K ^ 9 * ((pos L).filter (r a)).card) :
    ∃ k ∈ pos L, ∃ F ⊆ A, height l ≤ K ^ 10 * F.card ∧ ∀ a ∈ F, r a k := by
  let B := pos L
  have hB : B.card = L := by simp [B, pos, Int.card_Icc]
  have hBp : 0 < B.card := hB.symm ▸ hL
  obtain ⟨k, hk, hmax⟩ := B.exists_max_image (fun j => (A.filter fun a => r a j).card)
    (Finset.card_pos.mp hBp)
  let F := A.filter fun a => r a k
  have hd : (∑ a ∈ A, (B.filter (r a)).card) = ∑ j ∈ B, (A.filter fun a => r a j).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  have hproj : A.card ≤ K ^ 9 * F.card := by
    apply Nat.le_of_mul_le_mul_right (c := B.card) _ hBp
    calc
      A.card * B.card = ∑ _a ∈ A, L := by simp [hB]
      _ ≤ ∑ a ∈ A, K ^ 9 * (B.filter (r a)).card := Finset.sum_le_sum hcount
      _ = K ^ 9 * (∑ j ∈ B, (A.filter fun a => r a j).card) := by rw [← Finset.mul_sum, hd]
      _ ≤ K ^ 9 * (B.card * F.card) := Nat.mul_le_mul_left _
        (by simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum hmax)
      _ = K ^ 9 * F.card * B.card := by ring
  refine ⟨k, hk, F, Finset.filter_subset _ _, ?_, fun _ ha => (Finset.mem_filter.mp ha).2⟩
  calc
    height l ≤ K * A.card := hA.1
    _ ≤ K * (K ^ 9 * F.card) := Nat.mul_le_mul_left _ hproj
    _ = _ := by ring

end ScaleLocal

open Classical in
/-- Localization on any particular original angle, retaining the explicit linear
loss `130*K`. No level, height, or precision positivity assumption is needed. -/
theorem scaleLocal_at {l K L P : ℕ} {a : Ang} {X Y Z : Finset Plane}
    (hdense : bigN l ≤ K * height l * ((kBox l).filter fun k => hit P a k X Y Z).card)
    (hK : 0 < K) (hL : 130 * K ≤ L) (hroom : L ≤ bigN l / height l) :
    L ≤ 130 * K * ((pos L).filter fun k => hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z)).card := by
  let S := (kBox l).filter fun k => hit P a k X Y Z
  have hglobal : bigN l / height l ≤ K * S.card := Nat.div_le_of_le_mul
    (calc bigN l ≤ K * height l * S.card := hdense
          _ = height l * (K * S.card) := by ring)
  obtain ⟨b, hb, hcard⟩ := ScaleLocal.exists_pivot hK hL hroom (Finset.filter_subset _ _) hglobal
  have hbHit : hit P a b X Y Z := (Finset.mem_filter.mp hb).2
  apply hcard.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro d hd
  obtain ⟨hpos, hpair⟩ := Finset.mem_filter.mp hd
  have hHit : hit P a (b + d) X Y Z := (Finset.mem_filter.mp hpair).2
  exact Finset.mem_filter.mpr ⟨hpos, by simpa using hHit.sub hbHit⟩

open Classical in
/-- One and the same full set of good angles works at every admissible scale. -/
theorem syncData.scaleLocal_uniform {l K P : ℕ} {X Y Z : Finset Plane}
    (h : syncData l K P X Y Z) (hK : 2 ≤ K) :
    ∃ A : Finset Ang, framesOK l K A ∧ ∀ a ∈ A, ∀ L : ℕ, K ^ 9 ≤ L → L ≤ bigN l / height l →
      L ≤ K ^ 9 * ((pos L).filter fun k => hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z)).card := by
  obtain ⟨A, hA, hcnt⟩ := h
  refine ⟨A, hA, ?_⟩
  intro a ha L hL hroom
  have hloss := ScaleLocal.loss_le_pow hK
  exact (scaleLocal_at (hcnt a ha) (by omega) (hloss.trans hL) hroom).trans
    (Nat.mul_le_mul_right _ hloss)

open Classical in
/-- Fixed-scale statement with the exact projected angle set: every angle in the
original `framesOK` witness still occurs in the localized relation. -/
theorem syncData.scaleLocal {l K P L : ℕ} {X Y Z : Finset Plane}
    (h : syncData l K P X Y Z) (hK : 2 ≤ K) (hL : K ^ 9 ≤ L) (hroom : L ≤ bigN l / height l) :
    ∃ A : Finset Ang, framesOK l K A ∧
      (∀ a ∈ A, L ≤ K ^ 9 * ((pos L).filter fun k =>
        hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z)).card) ∧
      (ScaleLocal.labels A L (2 / (P : ℝ)) (X - X) (Y - Y) (Z - Z)).image Prod.fst = A := by
  obtain ⟨A, hA, hall⟩ := h.scaleLocal_uniform hK
  have hLp : 0 < L := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < K)) hL
  refine ⟨A, hA, fun a ha => hall a ha L hL hroom, Finset.Subset.antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨⟨a', k⟩, hz, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  · intro a ha
    let S := (pos L).filter fun k => hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z)
    have hs : L ≤ K ^ 9 * S.card := hall a ha L hL hroom
    have hsp : 0 < S.card := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, mul_zero] at hs
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hsp
    obtain ⟨hkpos, hhit⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_image.mpr ⟨(a, k), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hkpos⟩, hhit⟩, rfl⟩

/-- At the short polynomial scale one *fixed positive shift* works throughout a
dense edge set of frames. No rectangular or independence assertion is made about `F`. -/
theorem syncData.shortEdge {l K P : ℕ} {X Y Z : Finset Plane}
    (h : syncData l K P X Y Z) (hK : 2 ≤ K) (hroom : K ^ 9 ≤ bigN l / height l) :
    ∃ A : Finset Ang, framesOK l K A ∧ ∃ k ∈ pos (K ^ 9), ∃ F ⊆ A,
      height l ≤ K ^ 10 * F.card ∧
        ∀ a ∈ F, hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z) := by
  classical
  obtain ⟨A, hA, hall⟩ := h.scaleLocal_uniform hK
  exact ⟨A, hA, ScaleLocal.dense_edge _ hA (Nat.pow_pos (by omega : 0 < K))
    (fun a ha => hall a ha (K ^ 9) le_rfl hroom)⟩

end
end E773
