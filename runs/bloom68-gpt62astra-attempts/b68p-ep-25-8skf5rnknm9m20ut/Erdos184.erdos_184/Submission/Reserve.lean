import Submission.Interfaces
import Submission.RSRounding
import Submission.RSSelection

/-! Construction of a bounded-degree intergroup reserve, with a large core
whose internal demands fit the surviving rows. -/
namespace EG184
open Finset RS

/-- The degree-saturated vertices and the fractional rounding loss can each
consume at most a quarter of the mass budget. -/
private theorem reserveMass {t N k X S Z A : ℕ} (ht : 1024 ≤ t) (hN : t^100 ≤ N)
    (hk : k ≤ t^18) (hx : N ≤ 32 * X) (hpart : Z + S = X)
    (hs : S * t^25 ≤ 2 * (k * (4 * N))) (ha : Z ≤ 4 * A + 4 * (k + 1)) : N ≤ 256 * A := by
  have htpos : 0 < t := by omega
  have hgap : 1024 * t^18 ≤ t^25 := calc
    _ ≤ t * t^18 := Nat.mul_le_mul_right _ ht
    _ = t^19 := by rw [pow_succ t 18, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right htpos (by decide)
  have hsat : 128 * S ≤ N := Nat.le_of_mul_le_mul_right (c := t^25) (calc
    _ = 128 * (S * t^25) := Nat.mul_assoc ..
    _ ≤ 128 * (2 * (k * (4 * N))) := Nat.mul_le_mul_left 128 hs
    _ = N * (1024 * k) := by ring
    _ ≤ N * t^25 := Nat.mul_le_mul_left N ((Nat.mul_le_mul_left 1024 hk).trans hgap))
    (pow_pos htpos _)
  have hround : 512 * (k + 1) ≤ N := calc
    _ ≤ 1024 * t^18 := by have := pow_pos htpos 18; omega
    _ ≤ t^25 := hgap
    _ ≤ t^100 := Nat.pow_le_pow_right htpos (by decide)
    _ ≤ N := hN
  omega

/-- Reserve enough edges of each intergroup row while keeping a large set of
terminals available as the core. -/
theorem reserveGoal : ReserveGoal := by
  classical
  refine ⟨1024, ?_⟩
  intro V X I g E t ht hlo _hhi _hE hXV hmass hfew hlabel
  let J := I.sym2
  let U := (ind X E).filter fun e => ¬(Sym2.map g e).IsDiag
  obtain ⟨B, hBU, hdeg, hrow, hmax⟩ := select U g (t^25) (4 * V.card)
  have hBX : B ⊆ ind X E := hBU.trans (filter_subset ..)
  have hBE : B ⊆ E := hBX.trans (filter_subset ..)
  have hJ : J.card ≤ t^18 := calc
    _ ≤ (I ×ˢ I).card := by rw [show J = I.sym2 from rfl, sym2_eq_image]; exact card_image_le
    _ = I.card^2 := by simp [pow_two]
    _ ≤ (t^9)^2 := Nat.pow_le_pow_left hfew _
    _ = t^18 := (Nat.pow_mul t 9 2).symm
  have hBJ : Set.MapsTo (Sym2.map g) (B : Set _) (J : Set _) := by
    rintro ⟨a,b⟩ he
    obtain ⟨_, ha, hb⟩ := mem_ind.mp (hBX he)
    exact mk_mem_sym2_iff.mpr ⟨hlabel a ha, hlabel b hb⟩
  have hcount : B.card ≤ J.card * (4 * V.card) := calc
    _ = ∑ q ∈ J, (fiber g q B).card := card_eq_sum_card_fiberwise hBJ
    _ ≤ ∑ _q ∈ J, 4 * V.card := sum_le_sum fun q _ => hrow q
    _ = _ := by simp
  let S := X.filter fun x => t^25 ≤ (inc B x).card
  let Z := X \ S
  have hsat : S.card * t^25 ≤ 2 * (J.card * (4 * V.card)) := calc
    _ = ∑ _x ∈ S, t^25 := by simp
    _ ≤ ∑ x ∈ S, (inc B x).card := sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ ≤ 2 * B.card := sum_inc_le S B
    _ ≤ _ := Nat.mul_le_mul_left 2 hcount
  obtain ⟨A, hAZ, hsize, hquota⟩ := thin Z J (fun q x => (inc (fiber g q B) x).card)
  have hAX : A ⊆ X := hAZ.trans sdiff_subset
  have hAmass := reserveMass ht hlo hJ hmass
    (show Z.card + S.card = X.card from card_sdiff_add_card_eq_card (filter_subset ..)) hsat hsize
  have hcharge (q : Sym2 ℕ) : 2 * (∑ x ∈ A, (inc (fiber g q B) x).card) ≤ (fiber g q B).card := by
    by_cases hq : q ∈ J
    · have hh := (hquota q hq).trans (sum_inc_le Z (fiber g q B))
      omega
    · have hem : fiber g q B = ∅ := filter_eq_empty_iff.mpr fun _ he heq => hq (heq ▸ hBJ he)
      simp [hem, inc]
  let F := ind (X \ A) B
  have hFB : F ⊆ B := filter_subset ..
  refine ⟨{
    A := A, F := F, Asub := hAX, mass := hAmass
    Fsub := filter_subset_filter _ hBE
    degree := fun x => (nbr_le_inc V F x).trans
      ((card_le_card (filter_subset_filter _ hFB)).trans (hdeg x))
    capacity := ?_ }⟩
  intro i j hij
  let q := s(i,j)
  change min (2 * A.card) (fiber g q (ind A E)).card ≤ (fiber g q F).card
  have hleft := residual (A := A) (q := q) (g := g) hBX
  change (fiber g q B).card ≤ (fiber g q F).card + _ at hleft
  have hchg := hcharge q
  by_cases hfull : (fiber g q B).card = 4 * V.card
  · -- Even after the deletion, a full row pays the vertex cap.
    apply (min_le_left ..).trans
    have hAV := card_le_card (hAX.trans hXV)
    omega
  · -- In a non-full row every demanded edge could be inserted, so it was selected.
    have hsub : fiber g q (ind A E) ⊆ fiber g q B := by
      intro e he
      obtain ⟨heA, heq⟩ := mem_filter.mp he
      obtain ⟨heE, hends⟩ := mem_filter.mp heA
      have heU : e ∈ U := mem_filter.mpr ⟨mem_filter.mpr ⟨heE, hends.trans hAX⟩, by
        rw [heq]; exact mt Sym2.mk_isDiag_iff.mp hij⟩
      refine mem_filter.mpr ⟨hmax e heU ?_ ?_, heq⟩
      · intro x hx
        obtain ⟨hxX, hxS⟩ := mem_sdiff.mp (hAZ (hends hx))
        exact lt_of_not_ge fun h => hxS (mem_filter.mpr ⟨hxX, h⟩)
      · rw [heq]; exact lt_of_le_of_ne (hrow q) hfull
    have hdemand := demand hsub
    apply (min_le_right ..).trans
    omega

end EG184
