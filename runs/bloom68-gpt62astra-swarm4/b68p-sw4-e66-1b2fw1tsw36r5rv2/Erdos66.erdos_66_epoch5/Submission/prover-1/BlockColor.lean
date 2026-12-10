import FormalConjecturesUtil

/-!
# A scalar color that splits opposite branches of finite-field lines

Embed the vector space into the product of extensions of odd degrees `1, 3, …, 2h-1`
(the sum of these dimensions is `h²`), and add the field norms of its blocks. On a
nonconstant line the largest moving block gives the restriction polynomial its exact degree.
-/

namespace Erdos66

open Polynomial Finset

/-- The norm on one affine line in an extension. For `w ≠ 0`, divide by `w` and use
    the characteristic polynomial of multiplication by `-(c/w)`. -/
private theorem norm_on_line (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [DecidableEq E] (c w : E) :
    ∃ P : Polynomial F, (∀ s : F, Algebra.norm F (c + s • w) = P.eval s) ∧
      P.natDegree = (if w = 0 then 0 else Module.finrank F E) := by
  classical
  by_cases hw : w = 0
  · refine ⟨Polynomial.C (Algebra.norm F c), ?_, ?_⟩ <;> simp [hw]
  · refine ⟨Polynomial.C (Algebra.norm F w) * ((Algebra.lmul F E) (-(c / w))).charpoly, ?_, ?_⟩
    · intro s
      have he : c + s • w = w * (algebraMap F E s - (-(c / w))) := by
        rw [Algebra.smul_def, sub_neg_eq_add, mul_add, mul_comm w (c / w), div_mul_cancel₀ _ hw]
        ring
      rw [he, map_mul, eval_mul, eval_C, LinearMap.eval_charpoly,
        Algebra.norm_apply F (_ - _), map_sub, AlgHom.commutes]
    · rw [natDegree_C_mul (Algebra.norm_ne_zero_iff.mpr hw), LinearMap.charpoly_natDegree,
        if_neg hw]

private theorem sum_block_dimensions (h : ℕ) : (∑ j : Fin h, (2 * j.val + 1)) = h ^ 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin h, (2 * j.val + 1)) + (2 * h + 1) = (h + 1) ^ 2
    rw [ih]
    ring

/-- A color defined over the prime field itself. One polynomial represents the entire line,
    including both signs of every parameter. -/
theorem exists_blockColor_polynomial {r h d : ℕ} [Fact r.Prime] (hd : d ≤ h ^ 2) :
    ∃ f : (Fin d → ZMod r) → ZMod r,
      ∀ C W : Fin d → ZMod r, ∃ P : Polynomial (ZMod r),
        P.natDegree ≤ 2 * h - 1 ∧ (W ≠ 0 → Odd P.natDegree) ∧
        ∀ s : ZMod r, f (C + s • W) = P.eval s := by
  classical
  let E (j : Fin h) := GaloisField r (2 * j.val + 1)
  have hrank (j : Fin h) : Module.finrank (ZMod r) (E j) = 2 * j.val + 1 :=
    GaloisField.finrank r (by omega)
  obtain ⟨L, hL⟩ : ∃ L : (Fin d → ZMod r) →ₗ[ZMod r] ((j : Fin h) → E j),
      Function.Injective L := by
    apply finrank_le_iff_exists_linearMap.mp
    rwa [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype,
      Finset.sum_congr rfl (fun j _ => hrank j), sum_block_dimensions]
  let f (v : Fin d → ZMod r) : ZMod r := ∑ j, Algebra.norm (ZMod r) (L v j)
  refine ⟨f, ?_⟩
  intro c w
  by_cases hw : w = 0
  · refine ⟨Polynomial.C (f c), ?_, ?_, ?_⟩ <;> simp [hw]
  choose p heval hdeg using fun j => norm_on_line (ZMod r) (E j) (L c j) (L w j)
  let A := Finset.univ.filter (fun j : Fin h => L w j ≠ 0)
  have hA : A.Nonempty := by
    by_contra hempty
    apply hw
    apply hL
    ext j
    rw [map_zero]
    change L w j = 0
    by_contra hj
    exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let k := A.max' hA
  have hk : L w k ≠ 0 := (Finset.mem_filter.mp (A.max'_mem hA)).2
  have hpk : (p k).natDegree = 2 * k.val + 1 := by rw [hdeg, if_neg hk, hrank]
  have hsmall {j : Fin h} (hj : j ≠ k) : (p j).natDegree ≤ 2 * k.val := by
    rw [hdeg]
    by_cases hjw : L w j = 0
    · simp [hjw]
    · rw [if_neg hjw, hrank]
      have hle : j ≤ k := A.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjw⟩)
      have hlt : j.val < k.val := (show j < k from lt_of_le_of_ne hle hj)
      omega
  have hrest : (∑ j ∈ Finset.univ.erase k, p j).natDegree ≤ 2 * k.val :=
    natDegree_sum_le_of_forall_le _ _ (fun _ hj => hsmall (Finset.mem_erase.mp hj).1)
  have hsum : (∑ j, p j).natDegree = 2 * k.val + 1 := by
    rw [← Finset.sum_erase_add Finset.univ p (Finset.mem_univ k),
      natDegree_add_eq_right_of_natDegree_lt (by omega : _ < (p k).natDegree), hpk]
  refine ⟨∑ j, p j, ?_, ?_, ?_⟩
  · have := k.isLt
    omega
  · exact fun _ => ⟨k.val, hsum⟩
  · intro s
    dsimp only [f]
    rw [map_add, map_smul, eval_finsetSum]
    exact Finset.sum_congr rfl (fun j _ => heval j s)

/-- In odd characteristic, opposite evaluations of an odd-degree polynomial agree on
    at most its degree many elements of the field (including `0`). -/
theorem blockColor_card_eval_eq_neg_le {r : ℕ} [Fact r.Prime] (hr : r ≠ 2)
    (P : Polynomial (ZMod r)) (hP : Odd P.natDegree) :
    (Finset.univ.filter (fun s : ZMod r => P.eval s = P.eval (-s))).card ≤ P.natDegree := by
  classical
  let Q := P - P.comp (-X)
  have hp0 : P ≠ 0 := by
    rintro rfl
    simpa using hP.pos
  have hQ : Q ≠ 0 := by
    intro h
    have he := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp h)
    rw [comp_neg_X_leadingCoeff_eq, hP.neg_one_pow, neg_one_mul] at he
    exact ZMod.ne_neg_self ((Fact.out : r.Prime).odd_of_ne_two hr) (leadingCoeff_ne_zero.mpr hp0) he
  calc
    _ ≤ Q.natDegree := by
      apply card_le_degree_of_subset_roots
      intro a ha
      have h := (Finset.mem_filter.mp (Finset.mem_val.mp ha)).2
      apply (mem_roots hQ).mpr
      change Q.eval a = 0
      simpa [Q, eval_comp] using sub_eq_zero.mpr h
    _ ≤ P.natDegree := (natDegree_sub_le _ _).trans (by simp [natDegree_comp])

/-- The block-norm branch-splitting color: exact positive odd degree on every nonconstant
    line, and at most `2*h-1` colliding parameters on that line. -/
theorem exists_blockColor {r h d : ℕ} [Fact r.Prime]
    (hr : r ≠ 2) (_hh : 0 < h) (hd : d ≤ h ^ 2) :
    ∃ f : (Fin d → ZMod r) → ZMod r,
      ∀ C W : Fin d → ZMod r, W ≠ 0 →
        (∃ P : Polynomial (ZMod r),
          P.natDegree ≤ 2 * h - 1 ∧ Odd P.natDegree ∧
          ∀ s : ZMod r, f (C + s • W) = P.eval s) ∧
        (Finset.univ.filter (fun s : ZMod r =>
          f (C + s • W) = f (C + (-s) • W))).card ≤ 2 * h - 1 := by
  obtain ⟨f, hf⟩ := exists_blockColor_polynomial (r := r) hd
  refine ⟨f, fun c w hw => ?_⟩
  obtain ⟨P, hle, hodd, he⟩ := hf c w
  refine ⟨⟨P, hle, hodd hw, he⟩, ?_⟩
  simpa only [he] using (blockColor_card_eval_eq_neg_le hr P (hodd hw)).trans hle

/-- Passing from signed parameters to their nonzero squares halves the collision bound:
    `0` is a collision, and every remaining fiber contains the distinct parameters `s,-s`. -/
theorem blockColor_bad_squares_le {r h : ℕ} [Fact r.Prime] (hr : r ≠ 2)
    {α : Type*} [DecidableEq α] (g : ZMod r → α)
    (hc : (Finset.univ.filter (fun s : ZMod r => g s = g (-s))).card ≤ 2 * h - 1) :
    (((Finset.univ.filter (fun s : ZMod r => g s = g (-s))).erase 0).image
      (fun s => s ^ 2)).card ≤ h - 1 := by
  classical
  let B := Finset.univ.filter (fun s : ZMod r => g s = g (-s))
  change B.card ≤ 2 * h - 1 at hc
  change ((B.erase 0).image (fun s => s ^ 2)).card ≤ h - 1
  have hz : (0 : ZMod r) ∈ B := by simp [B]
  suffices 2 * ((B.erase 0).image (fun s => s ^ 2)).card ≤ (B.erase 0).card by
    rw [Finset.card_erase_of_mem hz] at this
    omega
  apply Finset.mul_card_image_le_card _ 2
  intro y hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hs0, hsB⟩ := Finset.mem_erase.mp hs
  have hpair := ZMod.ne_neg_self ((Fact.out : r.Prime).odd_of_ne_two hr) hs0
  have he := (Finset.mem_filter.mp hsB).2
  have hneg : -s ∈ B.erase 0 := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hs0,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he.symm⟩⟩
  conv_lhs => rw [← Finset.card_pair hpair]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_filter.mpr ⟨hs, rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hx
    exact Finset.mem_filter.mpr ⟨hneg, neg_sq s⟩

/-- For tags with distinct nonzero squared radii the bound counts *tags*, not just scalars. -/
theorem blockColor_badTags_le {r h : ℕ} [Fact r.Prime] (hr : r ≠ 2)
    {α ι : Type*} [DecidableEq α] (g : ZMod r → α)
    (hc : (Finset.univ.filter (fun s : ZMod r => g s = g (-s))).card ≤ 2 * h - 1)
    (I : Finset ι) (ρ : ι → ZMod r) (hn : ∀ i ∈ I, ρ i ≠ 0)
    (hi : Set.InjOn (fun i => ρ i ^ 2) (I : Set ι)) :
    (I.filter (fun i => g (ρ i) = g (-ρ i))).card ≤ h - 1 := by
  apply le_trans _ (blockColor_bad_squares_le hr g hc)
  apply Finset.card_le_card_of_injOn (fun i => ρ i ^ 2)
  · intro i hiI
    obtain ⟨hi', hg⟩ := Finset.mem_filter.mp hiI
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hn i hi',
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩)
  · exact hi.mono (Finset.filter_subset _ _)

/-- The joint response array on any fixed family of radii needs at most `2*h` prime-field
    coefficients. This remains true for arbitrarily many radii and includes both signs. -/
theorem blockColor_response_palette {r h : ℕ} [Fact r.Prime] (hh : 0 < h)
    {ι : Type*} (ρ : ι → ZMod r) :
    ∃ T : Finset (ι → ZMod r × ZMod r), T.card ≤ r ^ (2 * h) ∧
      ∀ P : Polynomial (ZMod r), P.natDegree ≤ 2 * h - 1 →
        (fun i => (P.eval (ρ i), P.eval (-ρ i))) ∈ T := by
  classical
  let e := degreeLTEquiv (ZMod r) (2 * h)
  let array (P : Polynomial (ZMod r)) := fun i => (P.eval (ρ i), P.eval (-ρ i))
  refine ⟨Finset.univ.image (fun a => array (e.symm a).1), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [ZMod.card])
  · intro P hp
    have hm : P ∈ degreeLT (ZMod r) (2 * h) :=
      mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by omega : P.natDegree < 2 * h)))
    refine Finset.mem_image.mpr ⟨e ⟨P, hm⟩, Finset.mem_univ _, ?_⟩
    simp [array]

/-- Operational version for a common-center pencil: use one color for all radii and centers.
    A fixed radius family has a small response palette even allowing zero directions. Within
    any subfamily with distinct nonzero squares a nonzero direction has few colliding tags. -/
theorem exists_blockColor_compressed {r h d : ℕ} [Fact r.Prime]
    (hr : r ≠ 2) (hh : 0 < h) (hd : d ≤ h ^ 2) :
    ∃ f : (Fin d → ZMod r) → ZMod r, ∀ {ι : Type*} (ρ : ι → ZMod r),
      (∃ T : Finset (ι → ZMod r × ZMod r), T.card ≤ r ^ (2 * h) ∧
        ∀ C W : Fin d → ZMod r,
          (fun i => (f (C + ρ i • W), f (C + (-ρ i) • W))) ∈ T) ∧
      (∀ (C W : Fin d → ZMod r), W ≠ 0 → ∀ I : Finset ι, (∀ i ∈ I, ρ i ≠ 0) →
        Set.InjOn (fun i => ρ i ^ 2) (I : Set ι) →
        (I.filter (fun i => f (C + ρ i • W) = f (C + (-ρ i) • W))).card ≤ h - 1) := by
  obtain ⟨f, hf⟩ := exists_blockColor_polynomial (r := r) hd
  refine ⟨f, fun {ι} ρ => ?_⟩
  obtain ⟨T, hT, hmem⟩ := blockColor_response_palette hh ρ
  constructor
  · refine ⟨T, hT, fun c w => ?_⟩
    obtain ⟨P, hle, _, he⟩ := hf c w
    simpa only [he] using hmem P hle
  · intro c w hw I hn hi
    obtain ⟨P, hle, hodd, he⟩ := hf c w
    simpa only [he] using blockColor_badTags_le hr (fun s => P.eval s)
      ((blockColor_card_eval_eq_neg_le hr P (hodd hw)).trans hle) I ρ hn hi

end Erdos66
