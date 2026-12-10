import Submission.SceneBase4
import Submission.BSG5

/-! Small doubling is incompatible with a uniform line cap, in any real vector space.
This gives the restricted-difference input `Scene4.NoDiff` for the scene argument. -/

open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Scene4

private theorem iterated_diff_le {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}
    (hs : S.Nonempty) {K : ℕ} (hK : (S + S).card ≤ K * S.card) (p q : ℕ) :
    (p • S - q • S).card ≤ K ^ (p + q) * S.card := by
  have hn : 0 < (S.card : ℚ≥0) := by exact_mod_cast card_pos.mpr hs
  have hr : ((S + S).card : ℚ≥0) / S.card ≤ K := (div_le_iff₀ hn).2 (by exact_mod_cast hK)
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hs S p q
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _)
    hn.le)

private theorem exists_progression_in_diff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {q c : ℕ} (hsize : c ^ q < S.card)
    (hbound : ∀ i : Fin q, (S - (i.val + 2) • S).card ≤ c * S.card) :
    ∃ v : G, v ≠ 0 ∧ ∀ i : Fin (q + 1), (i.val + 1) • v ∈ S - S := by
  classical
  let B (i : Fin q) := S - (i.val + 2) • S
  let f (x : S × (Fin q → S)) (i : Fin q) : B i :=
    ⟨(x.2 i : G) - (i.val + 2) • (x.1 : G), sub_mem_sub (x.2 i).2 (nsmul_mem_nsmul x.1.2)⟩
  have hcard : Fintype.card (∀ i, ↥(B i)) < Fintype.card (S × (Fin q → S)) := calc
    _ = ∏ i, (B i).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _i : Fin q, c * S.card := prod_le_prod' fun i _ ↦ hbound i
    _ = c ^ q * S.card ^ q := by simp [mul_pow]
    _ < S.card * S.card ^ q := Nat.mul_lt_mul_of_pos_right hsize (pow_pos (by omega) _)
    _ = _ := by simp
  obtain ⟨⟨a, x⟩, ⟨b, y⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have he (i : Fin q) : (x i : G) - (i.val + 2) • (a : G) =
      (y i : G) - (i.val + 2) • (b : G) := congrArg Subtype.val (congrFun heq i)
  have hab : (a : G) ≠ (b : G) := by
    intro hab
    apply hne
    exact Prod.ext (Subtype.ext hab) (funext fun i ↦ Subtype.ext (sub_left_inj.mp (hab ▸ he i)))
  refine ⟨(a : G) - (b : G), sub_ne_zero.mpr hab, Fin.cases ?_ fun i ↦ ?_⟩
  · simpa using sub_mem_sub a.2 b.2
  · change (i.val + 2) • ((a : G) - (b : G)) ∈ S - S
    rw [nsmul_sub, ← sub_eq_sub_iff_sub_eq_sub.mp (he i)]
    exact sub_mem_sub (x i).2 (y i).2

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

private theorem count_translates {S : Finset W} {m : ℕ} (hS : Cap S) {v : W} (hv : v ≠ 0)
    (hD : ∀ i : Fin m, (i.val + 1) • v ∈ S - S) :
    S.card * m ≤ 4 * (S + S - S).card := by
  classical
  let F : Finset (W × Fin m) := S ×ˢ univ
  let f (p : W × Fin m) := p.1 + (p.2.val + 1) • v
  have hf : ∀ p ∈ F, f p ∈ S + S - S := by
    intro p hp
    obtain ⟨a, ha, b, hb, he⟩ := mem_sub.mp (hD p.2)
    dsimp [f]
    rw [← he, ← add_sub_assoc]
    exact sub_mem_sub (add_mem_add (mem_product.mp hp).1 ha) hb
  have hi : Function.Injective (fun i : Fin m ↦ (i.val + 1) • v) := by
    intro i j hij
    have hreal : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) :=
      smul_left_injective ℝ hv (by simpa only [Nat.cast_smul_eq_nsmul] using hij)
    exact Fin.ext (Nat.add_right_cancel (by exact_mod_cast hreal : i.val + 1 = j.val + 1))
  have hcount := card_le_mul_card_image_of_maps_to hf 4 fun z _ ↦ ?_
  · simpa [F] using hcount
  · let T := F.filter (fun p ↦ f p = z)
    have hinj : Set.InjOn Prod.fst (T : Set (W × Fin m)) := by
      intro p hp q hq he
      apply Prod.ext he
      apply hi
      have h : p.1 + (p.2.val + 1) • v = q.1 + (q.2.val + 1) • v :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      rwa [he, add_right_inj] at h
    change T.card ≤ 4
    rw [← card_image_of_injOn hinj]
    apply le_trans _ (hS z v)
    apply card_le_card
    rintro s hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, -((p.2.val + 1 : ℕ) : ℝ), ?_⟩
    have he : p.1 + (p.2.val + 1) • v = z := (mem_filter.mp hp).2
    rw [neg_smul, Nat.cast_smul_eq_nsmul, ← he]
    abel

/-- In any real vector space a capped set must grow superlinearly under self-addition. -/
theorem cap_growth (K : ℕ) : ∃ N : ℕ, ∀ S : Finset W,
    Cap S → N ≤ S.card → K * S.card < (S + S).card := by
  classical
  let k := max 1 K
  let q := 4 * k ^ 3
  let c := k ^ (q + 2)
  refine ⟨c ^ q + 1, ?_⟩
  intro S hS hsize
  by_contra! hsmall
  have hpos : 0 < S.card := by omega
  have hK : (S + S).card ≤ k * S.card := hsmall.trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have hk : k > 0 := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hpr := iterated_diff_le (card_pos.mp hpos) hK
  obtain ⟨v, hv, hd⟩ := exists_progression_in_diff (show c ^ q < S.card by omega) fun i ↦ by
    have h := hpr 1 (i.val + 2)
    rw [one_nsmul] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk
      (show 1 + (i.val + 2) ≤ q + 2 by have := i.isLt; omega)))
  have h := count_translates hS hv hd
  have ht : (S + S - S).card ≤ k ^ 3 * S.card := by simpa [two_nsmul] using hpr 2 1
  have hle := h.trans (Nat.mul_le_mul_left 4 ht)
  have hlt : 4 * (k ^ 3 * S.card) < S.card * (q + 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (4 * k ^ 3)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self q) hpos
  exact hlt.not_ge hle

/-- A dense graph of allowed differences into a small target contradicts a line-cap on `Y`. -/
theorem noDiff (W : Type*) [AddCommGroup W] [Module ℝ W] : NoDiff W := by
  classical
  intro K hK
  let L := K^3
  let M := ((4*L)^2 * (64*L^2)^2)^2
  obtain ⟨R, hR⟩ := cap_growth (W := W) M
  refine ⟨(4*L)*R+1, ?_⟩
  intro n hn X Y T hX hY hT hcap
  by_contra! hd
  have hL : 0 < L := pow_pos hK 3
  have hnpos : 0 < n := by omega
  let E := (X ×ˢ Y).filter fun xy ↦ xy.2-xy.1 ∈ T
  let E' := (Y ×ˢ (-X)).filter fun yx ↦ yx.1+yx.2 ∈ T
  have he : E.card ≤ E'.card := by
    refine card_le_card_of_injOn (fun xy : W × W ↦ (xy.2, -xy.1)) ?_ ?_
    · rintro ⟨x,y⟩ hp
      obtain ⟨hxy,hdif⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_neg.mpr ⟨x,hx,rfl⟩⟩,
        by simpa only [sub_eq_add_neg] using hdif⟩
    · rintro ⟨x,y⟩ hxy ⟨w,z⟩ hwz h
      exact Prod.ext (neg_inj.mp (congrArg Prod.snd h)) (congrArg Prod.fst h)
  have hsum : (K*n)^2 ≤ L * E'.card := calc
    _ = K^2 * n^2 := mul_pow K n 2
    _ ≤ K^2 * (K * E.card) := Nat.mul_le_mul_left _ hd
    _ = L * E.card := by dsimp [L]; ring
    _ ≤ _ := Nat.mul_le_mul_left L he
  obtain ⟨S,hSY,hSc,hS⟩ := Erdos101.BSG.subset_small_doubling (Nat.mul_pos hK hnpos) hL Y (-X) T
    hY (by simpa using hX) hT hsum
  have hRc : R ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*L by positivity)
    have hKN := Nat.le_mul_of_pos_left n hK
    omega
  have hc : Cap S := fun p v ↦ (card_le_card (filter_subset_filter _ hSY)).trans (hcap p v)
  exact (hR _ hc hRc).not_ge hS

end Scene4
