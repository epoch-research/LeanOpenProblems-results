import Submission.FloorPatterns

/-! Families of sampled carry shapes. -/
namespace Erdos138.ShapeFamilies

private lemma some_floor_approx {ι : Type*} [Fintype ι] {k q r : ℕ}
    (hq : 0 < q) (t : ι → ℕ) (ht : ∀ j, t j ≤ k) (u : ℕ) :
    ∃ H : Finset (ι → ℤ), H.card ≤ (Fintype.card ι * (4*r+1) + 1)^3 ∧
      ∀ α β : ℝ, 0 ≤ α → α ≤ 1 → k * |q*β-u| ≤ 2*r →
        (fun j => ⌊α + β*(t j)⌋) ∈ H := by
  let c (j : ι) : ℝ := (u:ℝ)/q * (t j)
  let lo (j : ι) : ℤ := ⌊c j⌋ - ↑(2*r)
  obtain ⟨H,hcard,hH⟩ := FloorPatterns.floor_cover (fun j => (t j : ℝ)) c lo (4*r+1)
  use H,hcard
  intro α β ha ha' hb
  have he (j : ι) : c j + α + t j*(β-u/q) = α + β*t j := by dsimp [c]; ring
  simp_rw [← he]
  apply hH
  intro j
  rw [he]
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  have ht' : (t j : ℝ) ≤ k := by exact_mod_cast ht j
  have H1 : (t j : ℝ) * |q*β-u| ≤ 2*r :=
    (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans hb
  have H2 : |q*β-u| / q ≤ |q*β-u| := by
    apply (div_le_iff₀ hqpos).mpr
    exact le_mul_of_one_le_right (abs_nonneg _) hq'
  have hab : |β-u/q| = |q*β-u| / q := by
    have hnum : β-u/q = (q*β-u)/q := by field_simp
    rw [hnum, abs_div, abs_of_pos hqpos]
  have H3 : |β-u/q| * (t j) ≤ 2*r := by
    rw [hab,mul_comm]
    exact (mul_le_mul_of_nonneg_left H2 (by positivity)).trans H1
  have H4 := abs_le.mp (show |(β-(u:ℝ)/q)*(t j)| ≤ 2*r by
    simpa only [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ t j)] using H3)
  have hcj : α + β*(t j) = c j + α + (β-u/q)*(t j) := by dsimp [c]; ring
  rw [hcj]
  constructor
  · change ⌊c j⌋-(_ : ℤ) ≤ ⌊_⌋
    rw [← Int.floor_sub_natCast]
    apply Int.floor_mono
    push_cast; linarith [H4.1]
  · have hceil : c j + α + (β-u/q)*(t j) ≤ c j + ((2*r+1 : ℕ) : ℝ) := by
      push_cast; linarith [H4.2]
    have hh := Int.floor_mono hceil
    rw [Int.floor_add_natCast] at hh
    dsimp only [lo]
    push_cast at *
    omega

theorem sample_shapes_cover {J γ : Type*} [Fintype J] {D q k r : ℕ}
    (hq : 0 < q) (t : J → ℕ) (ht : ∀ j, t j ≤ k)
    (process : (Fin D → Fin (q+1)) → (Fin D → J → ℤ) → γ) :
    ∃ F : Finset γ, F.card ≤ (q+1)^D * (((Fintype.card J * (4*r+1) + 1)^3)^D) ∧
      ∀ (u : Fin D → Fin (q+1)) (α β : Fin D → ℝ),
        (∀ i, 0 ≤ α i ∧ α i ≤ 1) → (∀ i, k * |(q:ℝ)*β i-(u i).val| ≤ 2*r) →
        process u (fun i j => ⌊α i + β i*(t j)⌋) ∈ F := by
  classical
  let U := Fin D → Fin (q+1)
  choose H hH hF using (fun u : Fin (q+1) => some_floor_approx (r := r) hq t ht u.val)
  let family (u : U) : Finset γ := (Fintype.piFinset (fun i => H (u i))).image (process u)
  use Finset.univ.biUnion family
  constructor
  · calc _ ≤ ∑ u : U, (family u).card := Finset.card_biUnion_le
         _ ≤ ∑ _u : U, ((Fintype.card J * (4*r+1) + 1)^3)^D := by
           apply Finset.sum_le_sum
           intro u _
           dsimp only [family]
           apply Finset.card_image_le.trans
           rw [Fintype.card_piFinset]
           exact (Finset.prod_le_prod' (fun i _ => hH (u i))).trans_eq (by simp)
         _ = _ := by simp [U]
  · intro u α β ha hb
    apply Finset.mem_biUnion.mpr
    exact ⟨u,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨_,Fintype.mem_piFinset.mpr (fun i => hF (u i) _ _ (ha i).1 (ha i).2 (hb i)),rfl⟩⟩

/-- Unions all denominators `q=i+1` for `i:Fin r` with sample count ≤`L*r`. -/
theorem all_shapes_cover {γ : Type*} {D k r L : ℕ} (hD : 1 ≤ D)
    (J : Fin r → Type*) [∀ i, Fintype (J i)] (hcard : ∀ i, Fintype.card (J i) ≤ L*r)
    (t : ∀ i, J i → ℕ) (ht : ∀ i j, t i j ≤ k)
    (process : ∀ i : Fin r, (Fin D → Fin ((i.val+1)+1)) → (Fin D → J i → ℤ) → γ) :
    ∃ F : Finset γ, F.card ≤ (4*(L+1)*(r+2))^(8*D) ∧
      ∀ (i : Fin r) (u : Fin D → Fin ((i.val+1)+1)) (α β : Fin D → ℝ),
        (∀ j, 0 ≤ α j ∧ α j ≤ 1) →
        (∀ j, k * |((i.val+1:ℕ):ℝ)*β j - (u j).val| ≤ 2*r) →
        process i u (fun j l => ⌊α j + β j*(t i l)⌋) ∈ F := by
  classical
  choose F hF hcover using (fun i : Fin r =>
    sample_shapes_cover (r := r) (q := i.val+1) (by omega) (t i) (ht i) (process i))
  let g := 4*(L+1)*(r+2)
  have hpos : 0 < g := by dsimp [g]; positivity
  have h1 : r+1 ≤ g := by dsimp [g]; nlinarith
  have h2 : L*r+1 ≤ g := by dsimp [g]; nlinarith
  have h3 : 4*r+1 ≤ g := by dsimp [g]; nlinarith
  have h4 (i : Fin r) : Fintype.card (J i)*(4*r+1)+1 ≤ g^2 := by
    calc _ ≤ (Fintype.card (J i)+1)*(4*r+1) := by nlinarith
         _ ≤ g*g := Nat.mul_le_mul (by have := hcard i; omega) h3
         _ = _ := by ring
  have h7 (i : Fin r) : (F i).card ≤ g^(7*D) := by
    apply (hF i).trans
    calc _ ≤ g^D * ((g^2)^3)^D := Nat.mul_le_mul (Nat.pow_le_pow_left (by have := i.isLt; omega) D)
               (Nat.pow_le_pow_left (Nat.pow_le_pow_left (h4 i) 3) D)
         _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  use Finset.univ.biUnion F
  constructor
  · have hr : r ≤ g^D := calc r ≤ g := by omega
                             _ = g^1 := (pow_one _).symm
                             _ ≤ g^D := Nat.pow_le_pow_right hpos hD
    calc _ ≤ ∑ i, (F i).card := Finset.card_biUnion_le
         _ ≤ ∑ _i : Fin r, g^(7*D) := Finset.sum_le_sum (fun i _ => h7 i)
         _ = r*g^(7*D) := by simp
         _ ≤ g^D * g^(7*D) := Nat.mul_le_mul_right _ hr
         _ = _ := by rw [← pow_add]; congr 1; ring
  · intro i u α β ha hb
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hcover i _ _ _ ha hb⟩

theorem full_shapes_cover {J γ : Type*} [Fintype J] {D k : ℕ}
    (t : J → ℕ) (ht : ∀ j, t j ≤ k) (process : (Fin D → J → ℤ) → γ) :
    ∃ F : Finset γ, F.card ≤ (Fintype.card J * (k+1) + 1)^(3*D) ∧
      ∀ (α β : Fin D → ℝ), (∀ i, 0 ≤ α i ∧ α i ≤ 1) → (∀ i, 0 ≤ β i ∧ β i ≤ 1) →
        process (fun i j => ⌊α i + β i*(t j)⌋) ∈ F := by
  classical
  obtain ⟨H,hcard,hH⟩ := FloorPatterns.floor_cover (fun j => (t j : ℝ))
    (fun _=>0) (fun _=>0) (k+1)
  let W := Fintype.piFinset (fun _ : Fin D => H)
  use W.image process
  constructor
  · apply Finset.card_image_le.trans
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
    rw [pow_mul]
    exact Nat.pow_le_pow_left hcard D
  · intro α β ha hb
    apply Finset.mem_image.mpr
    use (fun i j => ⌊α i + β i*t j⌋)
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_),rfl⟩
    have := hH (α i) (β i)
    simp only [zero_add, mul_comm (t _ : ℝ) (β i)] at this
    apply this
    intro j
    have hm := mul_le_mul_of_nonneg_right (hb i).2 (show 0≤(t j : ℝ) by positivity)
    have hh : (t j : ℝ) ≤ k := by exact_mod_cast ht j
    constructor
    · apply Int.floor_nonneg.mpr
      exact add_nonneg (ha i).1 (mul_nonneg (hb i).1 (by positivity))
    · have hle : α i + β i*(t j) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith [(ha i).2]
      simpa only [Int.floor_natCast] using Int.floor_mono hle
end Erdos138.ShapeFamilies
