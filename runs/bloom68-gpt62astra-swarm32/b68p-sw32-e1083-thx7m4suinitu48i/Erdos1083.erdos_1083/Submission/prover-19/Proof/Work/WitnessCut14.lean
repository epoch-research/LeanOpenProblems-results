import Submission.Proof.Work.HamSandwich

/-!
# A witness cut with arbitrary and possibly unequal endpoint budgets

Labels `e` are selected incidences and may have coincident locations `p e`. A caller supplies
one projected witness location for each selected incidence. In positive dimension the ham
cut balances their multiplicities, *not* the number of distinct witness locations. Both
shores of every surviving strict cell shrink at one prescribed radius. Wall occurrences
retain their original location relation and are not counted as strict. This is a geometric
and counting ingredient of a scale induction, not a distinct-distance estimate on its own.
-/

namespace Erdos1083.WitnessCut14

open Finset HamCut.Partition

noncomputable section

variable {ι α β : Type*} {z t : ℕ}

abbrev Code (t : ℕ) := Fin t → Bool

open Classical in
/-- Assigned occurrences in one open sign condition. -/
def part (E : Finset ι) (p : ι → Point z) (F : Fin t → Poly z) (s : Code t) : Finset ι :=
  E.filter fun e ↦ InSignCell F s (p e)

open Classical in
/-- All occurrences assigned to the cut's polynomial wall. -/
def wall (E : Finset ι) (p : ι → Point z) (F : Fin t → Poly z) : Finset ι :=
  E.filter fun e ↦ MvPolynomial.eval (p e) (∏ i, F i) = 0

open Classical in
/-- The actual incident endpoints, not an arbitrary extension of a cell's crossing list. -/
def shore (E : Finset ι) (p : ι → Point z) (F : Fin t → Poly z) (v : ι → α)
    (s : Code t) : Finset α := (part E p F s).image v

open Classical in
/-- Nonempty strict patterns realized on a finite point sample. -/
def codes (P : Finset (Point z)) (F : Fin t → Poly z) : Finset (Code t) :=
  univ.filter fun s ↦ ∃ x ∈ P, InSignCell F s x

/-- A dimension-power crossing input for a fixed sample with a uniform format constant. -/
def TracePower (P : Finset (Point z)) (j C : ℕ) : Prop :=
  ∀ (t : ℕ) (F : Fin t → Poly z),
    (codes P F).card ≤ C * ((∏ i, F i).totalDegree + 1)^j

open Classical in
/-- Restricting the finite sample only loses its attained sign conditions. -/
theorem TracePower.mono {P P' : Finset (Point z)} {j C : ℕ} (h : TracePower P j C)
    (hs : P' ⊆ P) : TracePower P' j C := by
  intro t F
  refine (card_le_card (show codes P' F ⊆ codes P F from ?_)).trans (h t F)
  intro s hs'
  have h := (mem_filter.mp hs').2
  obtain ⟨x,hx,hc⟩ := h
  exact mem_filter.mpr ⟨mem_univ _, x, hs hx,hc⟩

open Classical in
/-- Each strict occurrence belongs to exactly one code; this also includes zero factors,
empty samples, and an empty list of factors. -/
theorem card_decomposition (E : Finset ι) (p : ι → Point z) (F : Fin t → Poly z) :
    E.card = (wall E p F).card + ∑ s, (part E p F s).card := by
  let f (e : ι) : Code t := fun i ↦ decide (0 < MvPolynomial.eval (p e) (F i))
  let P := E.filter fun e ↦ MvPolynomial.eval (p e) (∏ i, F i) ≠ 0
  have hc (s : Code t) : part E p F s = P.filter fun e ↦ f e = s := by
    ext e
    simp only [part, P, mem_filter, and_assoc]
    refine and_congr_right fun _ ↦ ?_
    rw [eval_prod_ne_zero_iff_existsUnique_sign]
    constructor
    · intro hs
      have he : f e = s := funext fun i ↦ (strictSide_iff.1 (hs i)).2.symm
      exact ⟨⟨s,hs,fun u hu ↦ funext fun i ↦ (strictSide_iff.1 (hu i)).2.trans
        (strictSide_iff.1 (hs i)).2.symm⟩,he⟩
    · rintro ⟨⟨u,hu,_⟩,he⟩
      have : u = f e := funext fun i ↦ (strictSide_iff.1 (hu i)).2
      simpa only [this,he] using hu
  simp_rw [hc]
  rw [sum_card_fiberwise_eq_card_filter]
  simpa only [mem_univ, filter_true, P, wall] using
    (card_filter_add_card_filter_not (s := E)
      (p := fun e ↦ MvPolynomial.eval (p e) (∏ i, F i) = 0)).symm

open Classical in
/-- Sum of the strict endpoint populations is bounded by the sum of sign-pattern
multiplicities of the corresponding witness fibers. -/
theorem sum_shore_le (E : Finset ι) (p : ι → Point z) (F : Fin t → Poly z)
    (v : ι → α) (X : Finset α) (hx : ∀ e ∈ E, v e ∈ X) {N : ℕ}
    (hn : ∀ x ∈ X, (codes ((E.filter fun e ↦ v e = x).image p) F).card ≤ N) :
    ∑ s, (shore E p F v s).card ≤ X.card * N := by
  let R (s : Code t) (x : α) := x ∈ shore E p F v s
  have hs (s : Code t) : shore E p F v s = X.bipartiteAbove R s := by
    ext x
    simp only [bipartiteAbove, mem_filter, R]
    constructor
    · intro hx'
      obtain ⟨e, he, hve⟩ := mem_image.mp hx'
      exact ⟨hve ▸ hx e (mem_filter.mp he).1,hx'⟩
    · exact fun h ↦ h.2
  have ht (x : α) : (univ : Finset (Code t)).bipartiteBelow R x =
      codes ((E.filter fun e ↦ v e = x).image p) F := by
    ext s
    simp only [bipartiteBelow, R, mem_univ, mem_filter, true_and, shore, part, codes, mem_image]
    aesop
  simp_rw [hs]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  simp_rw [ht]
  exact (sum_le_sum hn).trans_eq (by simp)

/-- The integer dyadic crossing calculation. At `z>0` use degree `2^(k H)`;
then `2^(z*k*H)` cells is exactly `(2^(k*z))^H`. -/
theorem trace_factor {z j H a C k : ℕ} (ha : a ≤ H) (htrace : j * H ≤ z * (H-a))
    {t : ℕ} {F : Fin t → Poly z} (hd : (∏ i, F i).totalDegree ≤ 2*z^2 * 2^(H*k)) :
    C * ((∏ i, F i).totalDegree + 1)^j * (2^(z*k))^a ≤
      C * (2*z^2+1)^j * (2^(z*k))^H := by
  have hpow : (1:ℕ) ≤ 2^(H*k) := Nat.one_le_pow _ _ (by decide)
  have h1 : (∏ i, F i).totalDegree + 1 ≤ (2*z^2+1) * 2^(H*k) := by
    simpa only [add_mul, one_mul] using Nat.add_le_add hd hpow
  have hr : H*k*j + z*k*a ≤ z*k*H := by
    have h := Nat.mul_le_mul_right k htrace
    have hs := Nat.sub_add_cancel ha
    calc H*k*j + z*k*a = j*H*k + z*a*k := by ring
         _ ≤ z*(H-a)*k + z*a*k := Nat.add_le_add_right h _
         _ = z*k*((H-a)+a) := by ring
         _ = _ := by rw [hs]
  calc C * ((∏ i, F i).totalDegree + 1)^j * (2^(z*k))^a
      ≤ C * ((2*z^2+1) * 2^(H*k))^j * (2^(z*k))^a := by gcongr
    _ = C * (2*z^2+1)^j * 2^(H*k*j + z*k*a) := by rw [mul_pow, pow_add]; simp_rw [← pow_mul]; ring
    _ ≤ C * (2*z^2+1)^j * 2^(z*k*H) := by gcongr; norm_num
    _ = _ := by rw [pow_mul]

open Classical in
/-- If the total shore population is at most its average allowance, at most one eighth
of the selected edges are in cells over eight times that allowance. Stated with exact
integer products; no hypothesis on nonemptiness of either the selected edge set or its shore. -/
theorem heavy_mass {σ : Type*} [Fintype σ] (m n : σ → ℕ) {M L U T : ℕ}
    (hU : 0 < U) (hm : ∀ s, m s * U ≤ M) (hT : 0 < T)
    (hn : (∑ s, n s) * T ≤ L * U) {cap : ℕ} (hc : 8*L ≤ cap*T) :
    8 * ∑ s : σ with cap < n s, m s ≤ M := by
  let bad := univ.filter fun s : σ ↦ cap < n s
  by_cases hL : L=0
  · have hz : ∑ s, n s = 0 := by simpa [hL, hT.ne'] using hn
    have hb : bad=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      have := (Finset.sum_eq_zero_iff.mp hz) s (mem_univ s)
      have := (Finset.mem_filter.mp hs).2
      omega
    change 8 * ∑ s ∈ bad, m s ≤ M
    simp [hb]
  have hbad : bad.card * cap ≤ ∑ s, n s := by
    calc bad.card * cap = ∑ _s ∈ bad, cap := by simp
         _ ≤ ∑ s ∈ bad, n s := sum_le_sum fun _ hs ↦ (mem_filter.mp hs).2.le
         _ ≤ ∑ s, n s := sum_le_univ_sum_of_nonneg fun s ↦ Nat.zero_le _
  have hb' : 8 * bad.card ≤ U := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero hL)
    calc 8*bad.card*L = bad.card*(8*L) := by ring
         _ ≤ bad.card*(cap*T) := Nat.mul_le_mul_left _ hc
         _ ≤ (∑ s, n s)*T := by rw [← mul_assoc]; gcongr
         _ ≤ U*L := hn.trans_eq (mul_comm ..)
  change 8 * ∑ s ∈ bad, m s ≤ M
  refine Nat.le_of_mul_le_mul_right ?_ hU
  calc 8 * (∑ s ∈ bad, m s) * U = 8 * ∑ s ∈ bad, m s*U := by rw [mul_assoc, sum_mul]
       _ ≤ 8 * ∑ _s ∈ bad, M := by gcongr with s; exact hm s
       _ = (8*bad.card)*M := by simp [mul_assoc]
       _ ≤ M*U := (Nat.mul_le_mul_right _ hb').trans_eq (mul_comm ..)

/-- Exact number of Boolean sign patterns for the dyadic schedule. -/
@[simp] theorem card_code (z H k : ℕ) : Fintype.card (Code (z * (H*k))) = (2^(z*k))^H := by
  simp only [Code, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
  congr 1; ring

/-- Integer padding avoids ceiling, logarithm and empty-scale exceptions. -/
def padded (M R T : ℕ) : ℕ := M * (R / T + 1)

theorem pad_budget {a c T M : ℕ} (ha : 0 < a) (hT : 0 < T) (hc : 8*c ≤ M)
    (_hM : 1 ≤ M) (R : ℕ) : 8*(R^a*c) ≤ (padded M R T)^a*T^a := by
  have h1 : R ≤ (R/T+1)*T := by
    have := Nat.mod_lt R hT
    have := Nat.div_add_mod R T
    rw [add_mul, mul_comm (R/T) T, one_mul]; omega
  have h2 : M ≤ M^a := Nat.le_self_pow ha.ne' _
  calc 8*(R^a*c) = (8*c)*R^a := by ring
       _ ≤ M^a*((R/T+1)*T)^a := by gcongr; omega
       _ = _ := by simp only [padded, mul_pow]; ring

/-- A cut certificate exposes ALL open pieces, the surviving codes and the exact wall.
No arithmetic bound on the as-yet-unassigned wall incidences is required. -/
structure Cut (E : Finset ι) (p : ι → Point z) (x : ι → α) (y : ι → β)
    (a b H k r : ℕ) where
  F : Fin (z*(H*k)) → Poly z
  poly_ne_zero : (∏ i, F i) ≠ 0
  degree_le : (∏ i, F i).totalDegree ≤ 2*z^2*2^(H*k)
  good : Finset (Code (z*(H*k)))
  fanout : good.card ≤ (2^(z*k))^H
  left_le : ∀ s ∈ good, (shore E p F x s).card ≤ r^a
  right_le : ∀ s ∈ good, (shore E p F y s).card ≤ r^b
  mass : 3*E.card ≤ 4*((wall E p F).card + ∑ s ∈ good, (part E p F s).card)

open Classical in
/-- Construct the simultaneous cut at every integer dyadic refinement. The trace input is
only asked for the positions of occurrences actually selected, over each endpoint. -/
theorem cut_at {z a b H jx jy Cx Cy M : ℕ} (hz : 0 < z) (ha : 0 < a) (hb : 0 < b)
    (haH : a ≤ H) (hbH : b ≤ H) (hex : jx*H ≤ z*(H-a)) (hey : jy*H ≤ z*(H-b))
    (hM : 1 ≤ M) (hxM : 8*(Cx*(2*z^2+1)^jx) ≤ M) (hyM : 8*(Cy*(2*z^2+1)^jy) ≤ M)
    (k R : ℕ) (X : Finset α) (Y : Finset β) (E : Finset ι) (p : ι → Point z)
    (x : ι → α) (y : ι → β) (hX : X.card ≤ R^a) (hY : Y.card ≤ R^b)
    (hx : ∀ i ∈ E, x i ∈ X) (hy : ∀ i ∈ E, y i ∈ Y)
    (hTx : ∀ u ∈ X, TracePower ((E.filter fun i ↦ x i = u).image p) jx Cx)
    (hTy : ∀ v ∈ Y, TracePower ((E.filter fun i ↦ y i = v).image p) jy Cy) :
    Nonempty (Cut E p x y a b H k (padded M R (2^(z*k)))) := by
  obtain ⟨F, hF, hdF, hcF⟩ := exists_sign_partition_blocks HamCut.sandwichOracle hz
    (fun e : E ↦ p e.1) (H*k)
  let T := 2^(z*k)
  let r := padded M R T
  let m (s : Code (z*(H*k))) := (part E p F s).card
  let A (s : Code (z*(H*k))) := (shore E p F x s).card
  let B (s : Code (z*(H*k))) := (shore E p F y s).card
  have hT : 0 < T := by dsimp [T]; positivity
  have hm (s) : m s * T^H ≤ E.card := by
    have hc := hcF s
    have ht : 2^(z*(H*k)) = T^H := by dsimp [T]; rw [← pow_mul]; congr 1; ring
    simpa only [cellLabels, univ_eq_attach, filter_attach (fun e ↦ InSignCell F s (p e)),
      card_map, card_attach, Fintype.card_coe, part, ht, Nat.le_div_iff_mul_le (pow_pos hT H), m] using hc
  have sumX : (∑ s, A s) * T^a ≤ (R^a*(Cx*(2*z^2+1)^jx)) * T^H := calc
    _ ≤ (X.card * (Cx*((∏ i, F i).totalDegree+1)^jx))*T^a := by
      apply Nat.mul_le_mul_right
      exact sum_shore_le _ _ F _ X hx (fun u hu ↦ hTx u hu _ F)
    _ = X.card * ((Cx*((∏ i, F i).totalDegree+1)^jx)*T^a) := by ring
    _ ≤ R^a * (Cx*(2*z^2+1)^jx*T^H) := Nat.mul_le_mul hX (trace_factor haH hex hdF)
    _ = _ := by ring
  have sumY : (∑ s, B s) * T^b ≤ (R^b*(Cy*(2*z^2+1)^jy)) * T^H := calc
    _ ≤ (Y.card * (Cy*((∏ i, F i).totalDegree+1)^jy))*T^b := by
      apply Nat.mul_le_mul_right
      exact sum_shore_le _ _ F _ Y hy (fun v hv ↦ hTy v hv _ F)
    _ = Y.card * ((Cy*((∏ i, F i).totalDegree+1)^jy)*T^b) := by ring
    _ ≤ R^b * (Cy*(2*z^2+1)^jy*T^H) := Nat.mul_le_mul hY (trace_factor hbH hey hdF)
    _ = _ := by ring
  let G := univ.filter fun s ↦ A s ≤ r^a ∧ B s ≤ r^b
  refine ⟨⟨F,hF,hdF,G,card_code z H k ▸ G.card_le_univ,?_,?_,?_⟩⟩
  · exact fun s hs ↦ (mem_filter.mp hs).2.1
  · exact fun s hs ↦ (mem_filter.mp hs).2.2
  have hbadX := heavy_mass m A (pow_pos hT _) hm (pow_pos hT _) sumX (pad_budget ha hT hxM hM R)
  have hbadY := heavy_mass m B (pow_pos hT _) hm (pow_pos hT _) sumY (pad_budget hb hT hyM hM R)
  have hsum : ∑ s, m s ≤ (∑ s ∈ G, m s) + (∑ s with r^a < A s, m s) + ∑ s with r^b < B s, m s := by
    simp only [G, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro s _; by_cases h₁ : A s ≤ r^a <;> by_cases h₂ : B s ≤ r^b <;> simp [h₁,h₂,lt_iff_not_ge]
  have htotal : E.card = (wall E p F).card + ∑ s, m s := card_decomposition E p F
  change 3*E.card ≤ 4*((wall E p F).card + ∑ s ∈ G, m s)
  change 8*(∑ s with r^a < A s, m s) ≤ E.card at hbadX
  change 8*(∑ s with r^b < B s, m s) ≤ E.card at hbadY
  omega

end
end Erdos1083.WitnessCut14
