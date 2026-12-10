import Submission.Proof.Dyad27
import Submission.Proof.ScaleAp28

/-!
# Ledger addresses of actual low occupied rectangles

`row` and `idx` omit just `b.a 6`. On a low address this is the dummy `1`, by
`Dyad27.low_witness`. We sum over the row image and its *actual* index fibres;
neither all levels nor a constant number of rectangles per row is assumed.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Reindex28
open Finset Filter Volume27 Dyad27 HostFreeze29 Ledger28

/-- Both tags are fixed; the two opened indices occupy the last two slots. -/
def row (b : Rect) : Row :=
  ![b.a 0, b.a 1, b.a 2, b.a 3, b.a 4, b.a 5, b.j 0, b.j 1]

/-- The exponents of the two varying cofactors, in their original order. -/
def idx (b : Rect) : ℕ × ℕ := (b.h 0, b.h 1)

/-- Reinsertion is independent of the support and involves no choice. -/
def decode (z : Row) (i : ℕ × ℕ) : Rect :=
  Rect.pack (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) 1 (z 6) (z 7) i.1 i.2

@[simp] theorem row_decode (z : Row) (i : ℕ × ℕ) : row (decode z i) = z := by
  funext k; fin_cases k <;> rfl

@[simp] theorem idx_decode (z : Row) (i : ℕ × ℕ) : idx (decode z i) = i := rfl

@[simp] theorem msize_idx (b : Rect) : msize (idx b) = b.M := rfl
@[simp] theorem nsize_idx (b : Rect) : nsize (idx b) = b.N := rfl

theorem decode_row_idx {b : Rect} (h₆ : b.a 6 = 1) : decode (row b) (idx b) = b := by
  cases b with
  | mk a j h =>
    change Rect.mk _ _ _ = Rect.mk a j h
    congr 1 <;> funext k <;> fin_cases k <;> first | rfl | exact h₆.symm

section Low
variable {C : Palette} {A B : Arm} {U J₁ J₂ : ℕ} {GR : Finset Pair} {mode : Shell → Bool}
  {z : Shell} {b : Rect}

theorem active_low (hb : b ∈ occupied C A B U J₁ J₂ GR mode) (hlow : mode (shell b) = false) :
    b ∈ active C A B U (shell b) false := hlow ▸ (mem_occupied.mp hb).2

theorem one_of_low (hb : b ∈ active C A B U z false) : b.a 6 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h₆⟩ := low_witness hb
  exact h₆

end Low

/-- No filling-in of missing rows. -/
def rows (S : Finset Rect) : Finset Row := S.image row

/-- No filling-in of unused dyads, even in a represented row. -/
def indices (S : Finset Rect) (z : Row) : Finset (ℕ × ℕ) :=
  (S.filter (fun b ↦ row b = z)).image idx

theorem mem_indices {S : Finset Rect} {z : Row} {i : ℕ × ℕ} :
    i ∈ indices S z ↔ ∃ b ∈ S, row b = z ∧ idx b = i := by
  constructor
  · intro h
    obtain ⟨b, hb, hi⟩ := mem_image.mp h
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2, hi⟩
  · rintro ⟨b, hb, hz, rfl⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hb, hz⟩)

theorem mem_indices_iff_decode {S : Finset Rect} (h₆ : ∀ b ∈ S, b.a 6 = 1) (z : Row) (i : ℕ × ℕ) :
    i ∈ indices S z ↔ decode z i ∈ S := by
  constructor
  · intro hi
    obtain ⟨b, hb, rfl, rfl⟩ := mem_indices.mp hi
    rwa [decode_row_idx (h₆ b hb)]
  · intro hb
    exact mem_indices.mpr ⟨_, hb, row_decode .., idx_decode ..⟩

private def key (b : Rect) : Σ _ : Row, ℕ × ℕ := ⟨row b, idx b⟩

private theorem key_mem {S : Finset Rect} {b : Rect} (hb : b ∈ S) :
    key b ∈ (rows S).sigma (indices S) :=
  mem_sigma.mpr ⟨mem_image_of_mem _ hb, mem_indices.mpr ⟨b, hb, rfl, rfl⟩⟩

private theorem key_decode (q : Σ _ : Row, ℕ × ℕ) : key (decode q.1 q.2) = q := by
  rcases q with ⟨z, i⟩; simp only [key, row_decode, idx_decode]

/-- Equivalence of the selected addresses with the dependent set of represented pairs. -/
def addressEquiv (S : Finset Rect) (h₆ : ∀ b ∈ S, b.a 6 = 1) :
    ↥S ≃ ↥((rows S).sigma (indices S)) where
  toFun b := ⟨key b, key_mem b.property⟩
  invFun q := ⟨decode q.val.1 q.val.2, (mem_indices_iff_decode h₆ ..).mp (mem_sigma.mp q.property).2⟩
  left_inv b := Subtype.ext (decode_row_idx (h₆ b b.property))
  right_inv q := Subtype.ext (key_decode q.val)

section Reindex
variable {C : Palette} {A B : Arm} {U J₁ J₂ : ℕ} {GR : Finset Pair} {mode : Shell → Bool}
  {S : Finset Rect}

theorem one_on (hS : S ⊆ occupied C A B U J₁ J₂ GR mode) (hlow : ∀ b ∈ S, mode (shell b) = false) :
    ∀ b ∈ S, b.a 6 = 1 := fun b hb ↦ one_of_low (active_low (hS hb) (hlow b hb))

/-- Exact reindexing of an arbitrary integrand, including signed quantities. -/
theorem sum_reindex {M : Type*} [AddCommMonoid M]
    (hS : S ⊆ occupied C A B U J₁ J₂ GR mode) (hlow : ∀ b ∈ S, mode (shell b) = false) (D : Rect → M) :
    ∑ b ∈ S, D b = ∑ z ∈ rows S, ∑ i ∈ indices S z, D (decode z i) := by
  have h₆ := one_on hS hlow
  calc _ = ∑ q ∈ (rows S).sigma (indices S), D (decode q.1 q.2) := by
         apply sum_nbij' key (fun q ↦ decode q.1 q.2)
         · exact fun _ hb ↦ key_mem hb
         · exact fun _ hq ↦ (mem_indices_iff_decode h₆ ..).mp (mem_sigma.mp hq).2
         · exact fun b hb ↦ decode_row_idx (h₆ b hb)
         · exact fun q _ ↦ key_decode q
         · exact fun b hb ↦ congrArg D (decode_row_idx (h₆ b hb)).symm
       _ = _ := sum_sigma ..

theorem sum_values (hS : S ⊆ occupied C A B U J₁ J₂ GR mode) (hlow : ∀ b ∈ S, mode (shell b) = false)
    (data : Rect → ClipCell) (Y v : ℕ) (a : ℤ) :
    ∑ b ∈ S, (data b).value Y v a (idx b) =
      ∑ z ∈ rows S, ∑ i ∈ indices S z, (data (decode z i)).value Y v a i := by
  simpa only [idx_decode] using sum_reindex hS hlow (fun b ↦ (data b).value Y v a (idx b))

end Reindex

section Geometry
variable {C : Palette} {A B : Arm} {U L R K : ℕ} {P : Finset ℕ} {b : Rect}

theorem arm1_parent (b : Rect) (n : ℕ) :
    arm1 (row b) * n = (shell b).K * ((shell b).E * (b.a 4 * n)) := by
  change b.a 0 * b.a 1 * b.a 2 * b.a 4 * n = b.a 0 * b.a 1 * (b.a 2 * (b.a 4 * n))
  simp only [Nat.mul_assoc]

theorem arm2_parent (b : Rect) (t : ℕ) :
    arm2 (row b) * t = (shell b).K * ((shell b).E' * (b.a 5 * t)) := by
  change b.a 0 * b.a 1 * b.a 3 * b.a 5 * t = b.a 0 * b.a 1 * (b.a 3 * (b.a 5 * t))
  simp only [Nat.mul_assoc]

/-- A *single actual low quadruple at this address* has both full parent sizes
in `(L,R]`. The dyadic lower corners by themselves need not be above `L`. -/
def ParentHit (C : Palette) (A B : Arm) (U L R : ℕ) (b : Rect) : Prop :=
  ∃ n t : ℕ, ((b.a 4, n), (b.a 5, t)) ∈ quads C A B U (shell b) ∧
    addr (shell b) false ((b.a 4, n), (b.a 5, t)) = b ∧
    arm1 (row b) * n ∈ Ioc L R ∧ arm2 (row b) * t ∈ Ioc L R

/-- Actual membership supplies the joint witness. On each arm the slab gives its
own strict lower cutoff and its upper cutoff intersected with the physical radius. -/
theorem parent_hit_of_low (hb : b ∈ active C A B U (shell b) false)
    (hA : L ≤ A.mLo ∧ min U A.mHi ≤ R) (hB : L ≤ B.mLo ∧ min U B.mHi ≤ R) :
    ParentHit C A B U L R b := by
  obtain ⟨p, n, p', t, hx, he, ha, hb', _, _, _, h₄, h₅, _⟩ := low_witness hb
  subst p; subst p'
  have left := (size_bounds_of_slab (R := U) ha.2.2).1
  have right := (size_bounds_of_slab (R := U) hb'.2.2).1
  refine ⟨n, t, hx, he, ?_, ?_⟩
  · rw [arm1_parent]; exact mem_Ioc.mpr ⟨hA.1.trans_lt left.1, left.2.trans hA.2⟩
  · rw [arm2_parent]; exact mem_Ioc.mpr ⟨hB.1.trans_lt right.1, right.2.trans hB.2⟩

/-- Both ledger hits use the cofactors of the witnessed address, with their actual tags. -/
theorem levels_of_parent_hit (h : ParentHit C A B U L R b) :
    idx b ∈ levels L R (arm1 (row b)) ×ˢ levels L R (arm2 (row b)) := by
  obtain ⟨n, t, hx, he, hA, hB⟩ := h
  have hlog : idx b = (Nat.log 2 n, Nat.log 2 t) := (congrArg idx he).symm
  obtain ⟨_, hn, _, ht⟩ := pos_of_mem_quads hx
  obtain ⟨hL₁, hR₁⟩ := mem_Ioc.mp hA
  obtain ⟨hL₂, hR₂⟩ := mem_Ioc.mp hB
  rw [hlog]
  exact mem_product.mpr ⟨hit (Nat.pos_of_mul_pos_right ((Nat.zero_le L).trans_lt hL₁)) hn hL₁.le hR₁,
    hit (Nat.pos_of_mul_pos_right ((Nat.zero_le L).trans_lt hL₂)) ht hL₂.le hR₂⟩

/-- When the two slab intervals fit the ledger window, no extra witness or level
hypothesis is needed. `U` need not coincide with the ledger radius `R`. -/
theorem levels_of_low (hb : b ∈ active C A B U (shell b) false)
    (hA : L ≤ A.mLo ∧ min U A.mHi ≤ R) (hB : L ≤ B.mLo ∧ min U B.mHi ≤ R) :
    idx b ∈ levels L R (arm1 (row b)) ×ˢ levels L R (arm2 (row b)) :=
  levels_of_parent_hit (parent_hit_of_low hb hA hB)

/-- In particular, at the common physical upper radius only the two actual lower
cutoffs remain to check. -/
theorem levels_of_low_radius (hb : b ∈ active C A B R (shell b) false) (hL : L ≤ min A.mLo B.mLo) :
    idx b ∈ levels L R (arm1 (row b)) ×ˢ levels L R (arm2 (row b)) :=
  levels_of_low hb ⟨hL.trans (min_le_left ..), min_le_left ..⟩
    ⟨hL.trans (min_le_right ..), min_le_left ..⟩

private theorem tag_mem {j k p : ℕ} (hp : p ∈ tagBank C A j k) (hP : C.T ⊆ P) : p ∈ insert 1 P := by
  classical
  have hm : p ∈ bank C A := (mem_filter.mp hp).1
  cases h : A.tagged with
  | false => have he : p = 1 := by simpa [bank, h] using hm
             exact he ▸ mem_insert_self ..
  | true => exact mem_insert_of_mem (hP (by simpa [bank, h] using hm))

/-- The tags (including the baseline dummy) and all lower bounds come for free
on a true low cell. Only six *upper* bounds on the non-tag coordinates are needed. -/
theorem row_allowed_of_low (hb : b ∈ active C A B U (shell b) false) (hP : C.T ⊆ P)
    (hg : b.a 0 ≤ K) (hr : b.a 1 ≤ K) (hE : b.a 2 ≤ K) (hE' : b.a 3 ≤ K)
    (hj : b.j 0 ≤ K) (hk : b.j 1 ≤ K) : ∀ k, row b k ∈ allowed K P k := by
  obtain ⟨g, r, e, e', j, k⟩ := shell_pos_of_mem_active hb
  obtain ⟨p, _, p', _, _, _, hA, hB, _, _, _, h₄, h₅, _⟩ := low_witness hb
  have tag₁ : b.a 4 ∈ insert 1 P := h₄ ▸ tag_mem hA.1 hP
  have tag₂ : b.a 5 ∈ insert 1 P := h₅ ▸ tag_mem hB.1 hP
  intro i; fin_cases i
  · exact mem_Icc.mpr ⟨g, hg⟩
  · exact mem_Icc.mpr ⟨r, hr⟩
  · exact mem_Icc.mpr ⟨e, hE⟩
  · exact mem_Icc.mpr ⟨e', hE'⟩
  · exact tag₁
  · exact tag₂
  · exact mem_Icc.mpr ⟨j, hj⟩
  · exact mem_Icc.mpr ⟨k, hk⟩

end Geometry

/-- Pull a hypothesis on the selected boxes to the represented pairs only. -/
theorem on_indices {S : Finset Rect} (h₆ : ∀ b ∈ S, b.a 6 = 1)
    {Q : Rect → Row → (ℕ × ℕ) → Prop} (h : ∀ b ∈ S, Q b (row b) (idx b))
    {z : Row} {i : ℕ × ℕ} (hi : i ∈ indices S z) : Q (decode z i) z i := by
  simpa only [row_decode, idx_decode] using h (decode z i) ((mem_indices_iff_decode h₆ z i).mp hi)

theorem indices_subset_levels {S : Finset Rect} {L R : ℕ}
    (h : ∀ b ∈ S, idx b ∈ levels L R (arm1 (row b)) ×ˢ levels L R (arm2 (row b))) (z : Row) :
    indices S z ⊆ levels L R (arm1 z) ×ˢ levels L R (arm2 z) := by
  intro i hi
  obtain ⟨b, hb, rfl, rfl⟩ := mem_indices.mp hi
  exact h b hb

/-- The sourced ledger bound for *any* selected low occupied subfamily. Inputs on
`data` are imposed only on `S`, not on an ambient grid; `D` may be the physical
signed bill via its actual per-cell identity. Supply `levels_of_low`, or locally
`levels_of_parent_hit`, for the two full parents. No CRT/value identity, source
estimate, or scheduler hypothesis is manufactured by this reindexing. -/
theorem sourced_sum_low {ι : Type*} (f : ι → ℤ → ℝ) (s κ : ℝ) (hs : 0 < s) (hκ : 0 < κ)
    (hap : UniformAP f s) (T J : ℕ) (δ c ε : ℝ) (hδ : 0 < δ) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Y v : ℕ, 1 < Y → 0 < v → ∀ a : ℤ, ∀ K L R : ℕ,
      0 < K → (K : ℝ) ≤ X ^ T → R ≤ L * K → (R : ℝ) ^ 2 ≤ Y * X ^ T → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (Y : ℝ) ^ δ ≤ p ∧ p ≤ Y) →
      ∀ (C : Palette) (A B : Arm) (U J₁ J₂ : ℕ) (GR : Finset Pair) (mode : Shell → Bool) (S : Finset Rect),
      S ⊆ occupied C A B U J₁ J₂ GR mode → (∀ b ∈ S, mode (shell b) = false) →
      (∀ b ∈ S, ∀ k, row b k ∈ allowed K P k) →
      (∀ b ∈ S, idx b ∈ levels L R (arm1 (row b)) ×ˢ levels L R (arm2 (row b))) →
      ∀ (data : Rect → ClipCell) (D : Rect → ℝ),
      (∀ b ∈ S, (data b).Sourced f κ X c Y v a (row b) (idx b) T J) →
      (∀ b ∈ S, D b = (data b).value Y v a (idx b)) → |∑ b ∈ S, D b| ≤ ε * Y := by
  filter_upwards [Ledger28.sourced_sum f s κ hs hκ hap T J δ c ε hδ hc hε] with X hbound
  intro Y v hY hv a K L R hK hKT hRL hR₂ P hP C A B U J₁ J₂ GR mode S hS hlow hrow hlev data D hsrc hval
  rw [sum_congr rfl hval, sum_values hS hlow data]
  refine hbound Y v hY hv a K L R hK hKT hRL hR₂ P hP (rows S) ?_ (indices S)
    (fun z _ ↦ indices_subset_levels hlev z) (fun z i ↦ data (decode z i)) ?_
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    exact hrow b hb
  · intro z _ i hi
    exact on_indices (one_on hS hlow) (Q := fun b z i ↦ (data b).Sourced f κ X c Y v a z i T J) hsrc hi

end Erdos970.Reindex28
