import Submission.ArithmeticDefs

/-!
# Testing a family of rows along a common arithmetic progression

Overlapping rows prescribe compatible residues on the shared factors. We solve
one congruence per factor, then divide the translates by the row products.
-/

namespace Erdos172.Avg

noncomputable def row (n : ℕ) (m : ℕ → ℕ) : Finset ℕ := (Finset.range n).image m
noncomputable def pool {J : Type} (n : ℕ) (B : Finset J) (m : J → ℕ → ℕ) : Finset ℕ :=
  B.biUnion (fun j ↦ row n (m j))
noncomputable def volume (S : Finset ℕ) := ∏ x ∈ S, x

open Finset

namespace TestCRT

/-- Solve the congruences on `S` and modulo `L`, with an arbitrary lower bound. -/
private lemma large_crt {L : ℕ} {S : Finset ℕ} (hL : 0 < L)
    (hm : ∀ x ∈ S, 1 < x ∧ x ≡ 1 [MOD L])
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y)
    (a : ℕ → ℤ) (H : ℕ) :
    ∃ z : ℕ, H ≤ z ∧ z ≡ 1 [MOD L] ∧ ∀ x ∈ S, (z : ℤ) ≡ a x [ZMOD x] := by
  have hpos (x : ℕ) (hx : x ∈ S) : 0 < x := Nat.zero_lt_one.trans (hm x hx).1
  let r (x : ℕ) := (a x % (x : ℤ)).toNat
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r id S (fun x hx ↦ (hpos x hx).ne')
    (fun {x} hx {y} hy hne ↦ hcop x hx y hy hne)
  have hvol : volume S ≡ 1 [MOD L] := Nat.ModEq.prod_one fun x hx ↦ (hm x hx).2
  have hcopL : Nat.Coprime (volume S) L := hvol.gcd_eq.trans (Nat.gcd_one_left _)
  obtain ⟨t, ht, htL⟩ := Nat.chineseRemainder hcopL b 1
  let z := t + L * volume S * H
  have hzt : z ≡ t [MOD L * volume S] := Nat.add_mul_mod_self_left _ _ _
  refine ⟨z, ?_, (hzt.of_mul_right _).trans htL, fun x hx ↦ ?_⟩
  · have hv : 0 < volume S := prod_pos hpos
    exact (Nat.le_mul_of_pos_left H (Nat.mul_pos hL hv)).trans (Nat.le_add_left _ _)
  · have hz : z ≡ b [MOD volume S] := (hzt.of_mul_left _).trans ht
    have hxr : z ≡ r x [MOD x] := (hz.of_dvd (dvd_prod_of_mem id hx)).trans (hb x hx)
    refine (Int.natCast_modEq_iff.mpr hxr).trans ?_
    dsimp only [r]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hpos x hx).ne'))]
    exact Int.mod_modEq _ _

/-- A nonnegative translate divisible by all factors of a row has a natural
quotient, with unchanged residue modulo `L`. -/
private lemma factor_row {L : ℕ} {R : Finset ℕ} {t : ℤ} (ht : 0 ≤ t)
    (htL : t ≡ 1 [ZMOD L]) (hm : ∀ x ∈ R, x ≡ 1 [MOD L])
    (hcop : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Nat.Coprime x y)
    (hd : ∀ x ∈ R, (x : ℤ) ∣ t) :
    ∃ v : ℕ, v ≡ 1 [MOD L] ∧ (volume R : ℤ) * v = t := by
  have hdv : volume R ∣ t.toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg ht, volume, Nat.cast_prod]
    exact prod_dvd_of_coprime (fun {x} hx {y} hy hne ↦ (hcop x hx y hy hne).isCoprime) hd
  obtain ⟨v, hv⟩ := hdv
  have heq : (volume R : ℤ) * v = t := by
    rw [← Nat.cast_mul, ← hv, Int.toNat_of_nonneg ht]
  have hprod : volume R * v ≡ 1 [MOD L] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_mul, heq, Nat.cast_one]
    exact htL
  have hvol : volume R ≡ 1 [MOD L] := Nat.ModEq.prod_one hm
  refine ⟨v, ?_, heq⟩
  simpa only [one_mul] using (hvol.symm.mul_right v).trans hprod

private lemma translation {J : Type} {n L : ℕ} {B : Finset J} {m : J → ℕ → ℕ}
    {U : J → ℤ} (hL : 0 < L) (hb : B.Nonempty)
    (hm : ∀ x ∈ pool n B m, 1 < x ∧ Nat.ModEq L x 1)
    (hcop : ∀ x ∈ pool n B m, ∀ y ∈ pool n B m, x ≠ y → Nat.Coprime x y)
    (hU : ∀ j ∈ B, (L : ℤ) ∣ U j)
    (hmod : ∀ j ∈ B, ∀ k ∈ B, ∀ x ∈ row n (m j), x ∈ row n (m k) → (x : ℤ) ∣ U j - U k) :
    ∃ z : ℤ, ∀ j ∈ B, ∃ v : ℕ, v ≡ 1 [MOD L] ∧ (volume (row n (m j)) : ℤ) * v = z + U j := by
  classical
  -- Each shared modulus needs only one residue, independent of the chosen row.
  have hres (x : ℕ) (hx : x ∈ pool n B m) :
      ∃ a : ℤ, ∀ j ∈ B, x ∈ row n (m j) → a ≡ -U j [ZMOD x] := by
    obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp hx
    exact ⟨-U k, fun j hj hxj ↦ (Int.modEq_iff_dvd.mpr (hmod j hj k hk x hxj hxk)).neg⟩
  choose! a ha using hres
  obtain ⟨z, hz, hzL, hza⟩ := large_crt hL hm hcop a (B.sup' hb (fun j ↦ (-U j).toNat))
  refine ⟨z, fun j hj ↦ ?_⟩
  have hs : row n (m j) ⊆ pool n B m := subset_biUnion_of_mem (fun i ↦ row n (m i)) hj
  refine factor_row ?_ ?_ (fun x hx ↦ (hm x (hs hx)).2)
    (fun x hx y hy ↦ hcop x (hs hx) y (hs hy)) (fun x hx ↦ ?_)
  · exact neg_le_iff_add_nonneg.mp (Int.toNat_le.mp ((le_sup' (fun i ↦ (-U i).toNat) hj).trans hz))
  · simpa only [Nat.cast_one, add_zero] using
      (Int.natCast_modEq_iff.mpr hzL).add (hU j hj).modEq_zero_int
  · have hxz := (hza x (hs hx)).trans (ha x (hs hx) j hj hx)
    simpa only [sub_neg_eq_add] using hxz.symm.dvd

/-- If every parameter passes at least one test, the sum of the probabilities
is at least one. Average the pointwise lower bound on the sum of indicators. -/
private lemma cover {J : Type} {B : Finset J} (P : J → ℕ → Prop)
    (h : ∀ k, ∃ j ∈ B, P j k) : 1 ≤ ∑ j ∈ B, prob (P j) := by
  classical
  let F (j : J) (k : ℕ) := if P j k then (1 : ℝ) else 0
  have hb (j : J) (k : ℕ) : |F j k| ≤ 1 := by
    unfold F
    split <;> norm_num
  have hsum (s : Finset J) : Bd (fun k ↦ ∑ j ∈ s, F j k) ∧
      μ (fun k ↦ ∑ j ∈ s, F j k) = ∑ j ∈ s, prob (P j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact ⟨⟨|0|, fun _ ↦ le_rfl⟩, mu_const 0⟩
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      have hbj : Bd (F j) := ⟨1, hb j⟩
      refine ⟨?_, (mu_add hbj ih.1).trans (congrArg (prob (P j) + ·) ih.2)⟩
      obtain ⟨C, hC⟩ := ih.1
      exact ⟨1+C, fun k ↦ (abs_add_le _ _).trans (add_le_add (hb j k) (hC k))⟩
  rw [← (hsum B).2]
  refine (mu_const 1).symm.le.trans (mu_mono ⟨|1|, fun _ ↦ le_rfl⟩ (hsum B).1 ?_)
  refine .of_forall fun k ↦ ?_
  obtain ⟨j, hj, hp⟩ := h k
  calc
    (1 : ℝ) = F j k := (if_pos hp).symm
    _ ≤ ∑ i ∈ B, F i k := single_le_sum (f := fun i ↦ F i k)
      (fun i _ ↦ by unfold F; split <;> norm_num) hj

end TestCRT

/-- Translate the integer window test to progressions starting at `1` modulo `L`.
Dividing out a row leaves exactly the factors outside that row in the common step. -/
theorem testCRT {J : Type} (n L : ℕ) (hL : 0 < L) (B : Finset J) (hb : B.Nonempty)
    (m : J → ℕ → ℕ) (U : J → ℤ)
    (hm : ∀ x ∈ pool n B m, 1 < x ∧ Nat.ModEq L x 1)
    (hcop : ∀ x ∈ pool n B m, ∀ y ∈ pool n B m, x ≠ y → Nat.Coprime x y)
    (hinj : ∀ j ∈ B, Set.InjOn (m j) (Finset.range n))
    (hU : ∀ j ∈ B, (L:ℤ) ∣ U j)
    (hmod : ∀ j ∈ B, ∀ k ∈ B, ∀ x ∈ row n (m j), x ∈ row n (m k) → (x:ℤ) ∣ U j - U k)
    (f : J → ℕ → Prop)
    (hwin : ∀ z : ℤ, ∃ j ∈ B, ∀ q : ℕ,
      ((∏ i ∈ Finset.range n, m j i) : ℕ) * (q:ℤ) = z + U j → f j q) :
    ∃ v : J → ℕ, (∀ j ∈ B, Nat.ModEq L (v j) 1) ∧
      1 ≤ ∑ j ∈ B, prob (fun k ↦ f j (v j + L * volume (pool n B m \ row n (m j)) * k)) := by
  classical
  obtain ⟨z, hz⟩ := TestCRT.translation hL hb hm hcop hU hmod
  choose! v hvL hv using hz
  refine ⟨v, hvL, ?_⟩
  apply TestCRT.cover
  intro k
  obtain ⟨j, hj, htest⟩ := hwin (z + (L : ℤ) * volume (pool n B m) * k)
  refine ⟨j, hj, htest _ ?_⟩
  have hrow : volume (row n (m j)) = ∏ i ∈ range n, m j i :=
    prod_image (f := id) (hinj j hj)
  have hs : row n (m j) ⊆ pool n B m := subset_biUnion_of_mem (fun i ↦ row n (m i)) hj
  have hsplit : volume (pool n B m \ row n (m j)) * volume (row n (m j)) =
      volume (pool n B m) := prod_sdiff (f := id) hs
  rw [← hrow, ← hsplit, Nat.cast_add, mul_add, hv j hj]
  simp only [Nat.cast_mul]
  ring

end Erdos172.Avg
