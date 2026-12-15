import Submission.Compress
import Submission.Select

/-!
# Routing the choices through the blocks of bits

The compression means that all possible color tables, with only one block
varying, can be treated by a single selection of options on that block.
At each step the loss in the fraction of surviving label strings is controlled
by averaging over a free block, using the permutation which exchanges it
with a new copy of itself.
-/

namespace Erdos172.Grid
open Finset Function

lemma Same.mono {Y : Type} {a b : ℕ → Y} {i j : ℕ} (h : Same i a b) (hji : j ≤ i) :
    Same j a b := fun k hk ↦ h k (lt_of_lt_of_le hk hji)

lemma Same.update (i : ℕ) {Y : Type} (u : ℕ → Y) (v : Y) :
    Same i u (Function.update u i v) := fun _ hk ↦ (update_of_ne hk.ne _ _).symm

namespace RouteAux

variable {E Q K : Type} [Fintype E] [Nonempty E] [Fintype K] [Nonempty K]
variable (T : ℕ → (ℕ → E) → (Q → K) → Prop)

private def Good (i : ℕ) (r : ℕ → E) (F : ℕ → Q → K) := ∀ j < i, T j r (F j)

omit [Fintype E] [Nonempty E] [Fintype K] [Nonempty K] in
private lemma good_congr {n : ℕ}
    (hloc : ∀ i < n, ∀ r s, Same (i+1) r s → ∀ f, T i r f ↔ T i s f)
    {i : ℕ} (hi : i ≤ n) {r s : ℕ → E} {F G : ℕ → Q → K}
    (hr : Same i r s) (hF : Same i F G) : Good T i r F ↔ Good T i s G := by
  unfold Good
  exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by
    rw [hF j hj, hloc _ (hj.trans_le hi) _ _ (hr.mono hj)]

open scoped Classical in
private lemma selectLevels {n : ℕ}
    (hloc : ∀ i < n, ∀ r s, Same (i+1) r s → ∀ f, T i r f ↔ T i s f)
    (hext : ∀ i < n, ∀ r f, ∃ e, T i (Function.update r i e) f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ i < n, ∀ (B : Finset (Finset ℕ)) (M : Finset (Finset ℕ → Q → K)) (L : ℕ),
      0 < L → m * L ≤ B.card → M.card ≤ (Fintype.card K + 1) ^ L →
      ∃ P : Finset ℕ → E, ∀ (r : ℕ → E) (F : ℕ → Finset ℕ → Q → K),
        (∀ j, F j ∈ M) →
        (∑ v ∈ B, if Good T i r (fun j ↦ F j v) then (1:ℝ) else 0) ≤
          2 * (Fintype.card E : ℝ) * (∑ v ∈ B,
            if Good T (i+1) (Function.update r i (P v)) (fun j ↦ F j v) then (1:ℝ) else 0) +
          ε * (B.card : ℝ) := by
  let b := (Fintype.card E * (Fintype.card K + 1)) ^ n
  obtain ⟨m, h⟩ := Grid.select E b hε
  refine ⟨m, ?_⟩
  intro i hi B M L hL hm hc
  let Codes := Fin n → E × (Finset ℕ → Q → K)
  let A : Finset Codes := Fintype.piFinset fun _ ↦ univ ×ˢ M
  have hA : A.card ≤ b ^ L := by
    unfold A Codes
    rw [Fintype.card_piFinset]
    simp only [card_product, card_univ, prod_const, Fintype.card_fin]
    unfold b
    rw [pow_right_comm, mul_pow (Fintype.card E) (_+1) L]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_self_pow hL.ne' _) hc) _
  let R (a : Codes) (k : ℕ) := if h : k < n then (a ⟨k,h⟩).1 else Classical.arbitrary E
  let C (a : Codes) (v : Finset ℕ) (k : ℕ) :=
    if h : k < n then (a ⟨k,h⟩).2 v else Classical.arbitrary (Q → K)
  let old (a : Codes) (v : Finset ℕ) := Good T i (R a) (C a v)
  let test (a : Codes) (v : Finset ℕ) (e : E) :=
    Good T (i+1) (Function.update (R a) i e) (C a v)
  obtain ⟨P,hP⟩ := h B A L hL hm hA old test (by
    intro a _ y _ hg
    obtain ⟨e,he⟩ := hext i hi (R a) (C a y i)
    refine ⟨e, fun j hj ↦ ?_⟩
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hj'
    · exact he
    · exact (hloc j (hj'.trans hi) _ _ ((Same.update i (R a) e).mono hj') _).mp (hg j hj'))
  refine ⟨P, fun r F hF ↦ ?_⟩
  let a : Codes := fun j ↦ (r j, F j)
  have mem : a ∈ A := Fintype.mem_piFinset.mpr fun j ↦ mem_product.mpr ⟨mem_univ _, hF j⟩
  have hr : Same n r (R a) := by intro j hj; simp [R, hj, a]
  have hf (v : Finset ℕ) : Same n (fun k ↦ F k v) (C a v) := by intro j hj; simp [C, hj, a]
  have hr' (v : Finset ℕ) : Same n (Function.update r i (P v))
      (Function.update (R a) i (P v)) := by
    intro j hj; by_cases e : j = i
    · simp [e]
    · simp [update_of_ne e, hr _ hj]
  have ho (v : Finset ℕ) : Good T i r (fun j ↦ F j v) ↔ old a v :=
    good_congr T hloc hi.le (hr.mono hi.le) ((hf v).mono hi.le)
  have hn (v : Finset ℕ) : Good T (i+1) (Function.update r i (P v)) (fun j ↦ F j v) ↔
      test a v (P v) := good_congr T hloc hi ((hr' v).mono hi) ((hf v).mono hi)
  simpa only [ho, hn] using hP a mem

private lemma updateSum (box : Finset Lab) (i : ℕ) (B : Finset (Finset ℕ))
    (hb : ∀ u ∈ box, u i ∈ B ∧ ∀ v ∈ B, Function.update u i v ∈ box) (f : Lab → ℝ) :
    (∑ u ∈ box, ∑ v ∈ B, f (Function.update u i v)) = (∑ u ∈ box, f u) * B.card := by
  let swap : Lab × Finset ℕ → Lab × Finset ℕ := fun ⟨u,v⟩ ↦ (Function.update u i v,u i)
  have invol : Function.Involutive swap := by
    rintro ⟨u,v⟩; simp [swap]
  have mp (a) (ha : a ∈ box ×ˢ B) : swap a ∈ box ×ˢ B := by
    obtain ⟨hu,hv⟩ := mem_product.mp ha
    exact mem_product.mpr ⟨(hb _ hu).2 _ hv,(hb _ hu).1⟩
  calc
    _ = ∑ a ∈ box ×ˢ B, f (swap a).1 := by rw [sum_product]
    _ = ∑ a ∈ box ×ˢ B, f a.1 := sum_bij (fun a _ ↦ swap a) mp
      (fun _ _ _ _ h ↦ invol.injective h) (fun a ha ↦ ⟨_,mp a ha,invol a⟩) (fun _ _ ↦ rfl)
    _ = _ := by simp only [sum_product, sum_const, nsmul_eq_mul, ← mul_sum, mul_comm _ (B.card:ℝ)]

private lemma stepSum {box : Finset Lab} {i : ℕ} {B : Finset (Finset ℕ)} (hB : B.Nonempty)
    (hb : ∀ u ∈ box, u i ∈ B ∧ ∀ v ∈ B, Function.update u i v ∈ box)
    {I J : Lab → ℝ} {a ε : ℝ}
    (h : ∀ u ∈ box, (∑ v ∈ B, I (Function.update u i v)) ≤
      a * (∑ v ∈ B, J (Function.update u i v)) + ε * B.card) :
    (∑ u ∈ box, I u) ≤ a * (∑ u ∈ box, J u) + ε * box.card := by
  have ht := Finset.sum_le_sum h
  rw [updateSum box i B hb, sum_add_distrib, ← mul_sum, updateSum box i B hb, sum_const,
    nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < B.card by exact_mod_cast hB.card_pos)
  linarith

open scoped Classical in
private lemma survive {box : Finset Lab} (hbox : box.Nonempty) {n : ℕ}
    (I : ℕ → Lab → Prop) (h0 : ∀ u, I 0 u) (a : ℝ) (ha : 1 ≤ a)
    (h : ∀ i < n, (∑ u ∈ box, if I i u then (1:ℝ) else 0) ≤
      a * (∑ u ∈ box, if I (i+1) u then (1:ℝ) else 0) + (2*a)⁻¹ ^ (n+1) * box.card) :
    ∃ u ∈ box, I n u := by
  have ha' : 0 < a := by linarith
  let b := (2*a)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc : (0:ℝ) < box.card := by exact_mod_cast hbox.card_pos
  have bound (i : ℕ) (hi : i ≤ n) : b ^ i * box.card ≤
      ∑ u ∈ box, if I i u then (1:ℝ) else 0 := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have ht := le_trans (ih (by omega)) (h i hi)
      have hε : b ^ (n+1) * box.card ≤ b^(i+1) * box.card :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.le hb' (by omega)) hc.le
      have hab : 2*a*(b^(i+1) * box.card) = b^i * box.card := by
        rw [pow_succ]; dsimp [b]; field_simp
      apply le_of_mul_le_mul_left _ ha'
      change _ ≤ _ + b^(n+1) * _ at ht
      have hab' : b^(i+1) * box.card ≤ a * (b^(i+1) * box.card) := le_mul_of_one_le_left (by positivity) ha
      linarith
  by_contra! hbad
  have hsum : (∑ u ∈ box, if I n u then (1:ℝ) else 0) = 0 :=
    sum_eq_zero (fun u hu ↦ if_neg (hbad u hu))
  exact (not_lt.mpr ((bound n le_rfl).trans hsum.le)) (by positivity)

end RouteAux

open RouteAux in
theorem route (n d : ℕ) (E Q K : Type) [Fintype E] [Nonempty E] [Fintype Q]
    [Fintype K] [Nonempty K] (T : ℕ → (ℕ → E) → (Q → K) → Prop)
    (hloc : ∀ i < n, ∀ r s, Same (i+1) r s → ∀ f, T i r f ↔ T i s f)
    (hext : ∀ i < n, ∀ r f, ∃ e, T i (Function.update r i e) f) :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (plan : Lab → ℕ → E),
      (∀ u v i, u i = v i → plan u i = plan v i) ∧
      ∀ g : Q → Lab → ℤ, (∀ q, Low d (g q)) →
        ∃ W : Lab → ℤ, Cong n g W ∧
        ∀ f : ℕ → Lab → ℤ → K, (∀ i < n, ∀ u v, Same i u v → f i u = f i v) →
          ∃ u ∈ box, ∀ i < n, T i (plan u) (fun q ↦ f i u (W u + g q u)) := by
  classical
  let a := 2 * (Fintype.card E : ℝ)
  have ha : 1 ≤ a := by
    have : (1:ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos (α := E)
    dsimp [a]; linarith
  let ε := (2*a)⁻¹ ^ (n+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨m,hm⟩ := selectLevels T hloc hext ε hε
  obtain ⟨box,hbox,B,M,L,hB,hboxB,hpack⟩ := compress n d m Q K
  choose! P hP using fun i (hi : i < n) ↦
    hm i hi (B i) (M i) (L i) (hB i hi).2.1 (hB i hi).2.2.1 (hB i hi).2.2.2
  let plan (u : Lab) (i : ℕ) := P i (u i)
  refine ⟨box,hbox,plan,fun u v i h ↦ congrArg (P i) h, fun g hg ↦ ?_⟩
  obtain ⟨W,hW,hcomp⟩ := hpack g hg
  refine ⟨W,hW,fun f hf ↦ ?_⟩
  let table (u : Lab) (j : ℕ) (q : Q) := f j u (W u + g q u)
  let I (i : ℕ) (u : Lab) := Good T i (plan u) (table u)
  refine survive (n := n) hbox I (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim) a ha ?_
  intro i hi
  refine stepSum (hB i hi).1 (fun u hu ↦ hboxB u hu i hi) (fun u hu ↦ ?_)
  choose F hF hFc using fun j ↦ hcomp u hu i hi (f j u)
  have ht (v) (hv : v ∈ B i) :
      Same (i+1) (table (Function.update u i v)) (fun j ↦ F j v) := by
    intro j hj; funext q
    unfold table
    rw [← hf _ (lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hi) _ _
        ((Same.update i u v).mono (Nat.lt_succ_iff.mp hj))]
    exact hFc j v hv q
  have ho (v) (hv : v ∈ B i) : I i (Function.update u i v) ↔
      Good T i (plan u) (fun j ↦ F j v) := by
    apply good_congr T hloc hi.le _ ((ht v hv).mono (by omega))
    exact fun j hj ↦ congrArg (P j) (update_of_ne hj.ne v u)
  have hn (v) (hv : v ∈ B i) : I (i+1) (Function.update u i v) ↔
      Good T (i+1) (Function.update (plan u) i (P i v)) (fun j ↦ F j v) := by
    apply good_congr T hloc hi _ (ht v hv)
    intro j hj; by_cases h : j = i
    · simp [h,plan]
    · simp [plan,update_of_ne h]
  rw [Finset.sum_congr rfl (fun v hv ↦ if_congr (ho v hv) rfl rfl),
      Finset.sum_congr rfl (fun v hv ↦ if_congr (hn v hv) rfl rfl)]
  exact hP i hi (plan u) F hF

end Erdos172.Grid
