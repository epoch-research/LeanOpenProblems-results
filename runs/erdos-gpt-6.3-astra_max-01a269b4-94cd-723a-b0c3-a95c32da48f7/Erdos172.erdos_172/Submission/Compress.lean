import Submission.GridDefs

/-!
# Compression on a box of labels

Pack the last block first. Its integer translation is a linear combination of
*differences* within that block, so it preserves congruences on earlier prefixes.
Once the last block is fixed, each translated query is still of low degree in
all the other blocks and can be used in the inductive compression.
-/

set_option autoImplicit false

namespace Erdos172.Grid
namespace CompressAux

open Function

variable {Q K : Type} {d n : ℕ} {V : Finset (Finset ℕ)}

private lemma low_const (d : ℕ) (c : ℤ) : Low d (fun _ ↦ c) :=
  fun _ _ ↦ ⟨fun _ ↦ c, (Pack.Deg.const c).mono (Nat.zero_le _), fun _ ↦ rfl⟩

private lemma low_add {f g : Lab → ℤ} (hf : Low d f) (hg : Low d g) :
    Low d (fun u ↦ f u + g u) := by
  intro i u
  obtain ⟨P, hP, eP⟩ := hf i u
  obtain ⟨R, hR, eR⟩ := hg i u
  exact ⟨_, hP.add hR, fun v ↦ congrArg₂ (· + ·) (eP v) (eR v)⟩

private lemma low_mul (c : ℤ) {f : Lab → ℤ} (hf : Low d f) :
    Low d (fun u ↦ c * f u) := by
  intro i u
  obtain ⟨P, hP, eP⟩ := hf i u
  refine ⟨_, hP.mul (Pack.Deg.const c), ?_⟩
  intro v
  simp only [eP, mul_comm c]

private lemma low_sub {f g : Lab → ℤ} (hf : Low d f) (hg : Low d g) :
    Low d (fun u ↦ f u - g u) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using low_add hf (low_mul (-1) hg)

private lemma low_sum {I : Type} [Fintype I] {f : I → Lab → ℤ} (hf : ∀ j, Low d (f j)) :
    Low d (fun u ↦ ∑ j, f j u) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact low_const d 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact low_add (hf j) ih

private lemma low_fix {f : Lab → ℤ} (hf : Low d f) (n : ℕ) (v : Finset ℕ) :
    Low d (fun u ↦ f (update u n v)) := by
  intro i u
  by_cases h : i = n
  · subst i
    simp only [update_idem]
    exact low_const d (f (update u n v)) n u
  · obtain ⟨P, hP, eP⟩ := hf i (update u n v)
    refine ⟨P, hP, ?_⟩
    intro w
    simp only [update_comm h, eP]

private lemma same_update {i : ℕ} {u v : Lab} (h : Same i u v) (hi : i ≤ n) (x : Finset ℕ) :
    Same i u (update v n x) := by
  intro k hk
  rw [update_of_ne (ne_of_lt (hk.trans_le hi)), h k hk]

/-- Apply a congruence to two continuations of the given prefix. -/
private lemma cong_from {g : Q → Lab → ℤ} {W : Lab → ℤ} (hW : Cong n g W)
    {i : ℕ} (hi : i ≤ n) {u a b : Lab} (ha : Same i u a) (hb : Same i u b) (m : ℤ)
    (hm : ∀ q x y, Same i u x → Same i u y → m ∣ g q x - g q y) : m ∣ W a - W b :=
  hW i hi a b (fun k hk ↦ (ha k hk).symm.trans (hb k hk)) m
    (fun q x y hx hy ↦ hm q x y (fun k hk ↦ (ha k hk).trans (hx k hk))
      (fun k hk ↦ (ha k hk).trans (hy k hk)))

/-- The enlarged queries for the induction, indexed by the fixed last block. -/
private def query (n : ℕ) (R : Lab → ℤ) (g : Q → Lab → ℤ) (p : Q × V) (u : Lab) :=
  R (update u n p.2.val) + g p.1 (update u n p.2.val)

private lemma combine_cong {R W : Lab → ℤ} {g : Q → Lab → ℤ} (hR : Cong n g R)
    (hW : Cong n (query (V := V) n R g) W) :
    Cong n g (fun u ↦ W (update u n ∅) + R u) := by
  intro i hi u v huv m hm
  rw [add_sub_add_comm]
  have hu : Same i u u := fun _ _ ↦ rfl
  refine dvd_add (cong_from hW hi (same_update hu hi ∅) (same_update huv hi ∅) m ?_)
    (hR i hi u v huv m hm)
  intro p a b ha hb
  have ha' := same_update ha hi p.2.val
  have hb' := same_update hb hi p.2.val
  unfold query
  rw [add_sub_add_comm]
  exact dvd_add (cong_from hR hi ha' hb' m hm) (hm p.1 _ _ ha' hb')

/-- At prefix length `n+1`, changing block `n` would no longer preserve the
prefix. Ignore the unused tail instead, which leaves every box value unchanged. -/
private lemma trim_cong {g : Q → Lab → ℤ} {W : Lab → ℤ} (hW : Cong n g W) :
    ∃ Z : Lab → ℤ, Cong (n+1) g Z ∧ ∀ u : Lab, (∀ k ≥ n+1, u k = ∅) → Z u = W u := by
  let trim (u : Lab) : Lab := fun k ↦ if k < n+1 then u k else ∅
  refine ⟨fun u ↦ W (trim u), ?_, ?_⟩
  · intro i hi u v huv m hm
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · refine cong_from hW (Nat.le_of_lt_succ hi) ?_ ?_ m hm
      · intro k hk
        simp only [trim, if_pos (hk.trans hi)]
      · intro k hk
        simp only [trim, if_pos (hk.trans hi), huv k hk]
    · have he : trim u = trim v := by
        funext k
        by_cases h : k < n+1
        · simp only [trim, if_pos h, huv k h]
        · simp only [trim, if_neg h]
      simp only [he, sub_self, dvd_zero]
  · intro u hu
    apply congrArg W
    funext k
    by_cases h : k < n+1
    · simp only [trim, if_pos h]
    · simp only [trim, if_neg h, hu k (le_of_not_gt h)]

/-- Arbitrary colors of the packed values are encoded by one table with `l`
slots per query. Off the support set, the decoded function is immaterial. -/
private lemma tables [Fintype Q] (K : Type) [Fintype K] [Nonempty K] {l : ℕ}
    (p : Q → V → Fin l) :
    ∃ M : Finset (Finset ℕ → Q → K),
      M.card ≤ (Fintype.card K + 1) ^ ((Fintype.card Q + 1) * l) ∧
      ∀ F : Q → Finset ℕ → K, (∀ q (x y : V), p q x = p q y → F q x.val = F q y.val) →
        ∃ h ∈ M, ∀ v ∈ V, ∀ q, F q v = h v q := by
  classical
  let k₀ : K := Classical.choice inferInstance
  let read (t : Q → Fin l → K) (v : Finset ℕ) (q : Q) : K :=
    if hv : v ∈ V then t q (p q ⟨v, hv⟩) else k₀
  refine ⟨Finset.univ.image read, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      ← pow_mul, Nat.mul_comm l]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right l (Nat.le_succ _)))
  · intro F hF
    let t (q : Q) := extend (p q) (fun x ↦ F q x.val) (fun _ ↦ k₀)
    refine ⟨read t, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    intro v hv q
    have hf : FactorsThrough (fun x : V ↦ F q x.val) (p q) := hF q
    simp only [read, dif_pos hv]
    exact (hf.extend_apply (fun _ ↦ k₀) ⟨v, hv⟩).symm

/-- Absorb the choice of a projection into the larger exponent. -/
private lemma projected_card {a b l v : ℕ} (hb : 2 ≤ b) (hl : 0 < l) (ha : a ≤ b ^ l) :
    v * a ≤ b ^ ((v + 1) * l) := by
  rw [Nat.add_mul, one_mul, pow_add]
  refine Nat.mul_le_mul ?_ ha
  calc
    v ≤ 2 ^ v := Nat.lt_two_pow_self.le
    _ ≤ b ^ v := Nat.pow_le_pow_left hb _
    _ ≤ b ^ (v * l) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hl)

section Recipe

variable [Fintype Q]

private def linear (n : ℕ) (A : V → Q → V → ℤ) (g : Q → Lab → ℤ) (x : V) (u : Lab) : ℤ :=
  ∑ q : Q, ∑ y : V, A x q y * (g q (update u n y.val) - g q (update u n ∅))

private def shift (n : ℕ) (A : V → Q → V → ℤ) (g : Q → Lab → ℤ) (u : Lab) : ℤ :=
  if h : u n ∈ V then linear n A g ⟨u n, h⟩ u else 0

private lemma shift_eval (n : ℕ) (A : V → Q → V → ℤ) (g : Q → Lab → ℤ) (u : Lab) (x : V) :
    shift n A g (update u n x.val) = linear n A g x u := by
  simp only [shift, update_self, dif_pos x.property, linear, update_idem]

private lemma shift_cong (n : ℕ) (A : V → Q → V → ℤ) (g : Q → Lab → ℤ) :
    Cong n g (shift n A g) := by
  intro i hi u v huv m hm
  have hdiv (w : Lab) (hw : Same i u w) : m ∣ shift n A g w := by
    unfold shift
    split
    · apply Finset.dvd_sum
      intro q _
      apply Finset.dvd_sum
      intro y _
      exact dvd_mul_of_dvd_right (hm q _ _ (same_update hw hi y.val) (same_update hw hi ∅)) _
    · exact dvd_zero _
  exact dvd_sub (hdiv u (fun _ _ ↦ rfl)) (hdiv v huv)

private lemma query_low (n : ℕ) (A : V → Q → V → ℤ) {g : Q → Lab → ℤ}
    (hg : ∀ q, Low d (g q)) (p : Q × V) : Low d (query n (shift n A g) g p) := by
  unfold query
  simp only [shift_eval, linear]
  apply low_add _ (low_fix (hg p.1) _ _)
  apply low_sum
  intro q
  apply low_sum
  intro y
  exact low_mul _ (low_sub (low_fix (hg q) _ _) (low_fix (hg q) _ _))

end Recipe

/-- Compress one block for every setting of all the other blocks. -/
private lemma last_block (n d m : ℕ) (Q K : Type) [Fintype Q] [Fintype K] [Nonempty K] :
    ∃ (V : Finset (Finset ℕ)) (M : Finset (Finset ℕ → Q → K)) (L : ℕ),
      V.Nonempty ∧ 0 < L ∧ m * L ≤ V.card ∧ M.card ≤ (Fintype.card K + 1) ^ L ∧
      ∀ g : Q → Lab → ℤ, (∀ q, Low d (g q)) →
        ∃ R : Lab → ℤ, Cong n g R ∧ (∀ p : Q × V, Low d (query n R g p)) ∧
          ∀ (u : Lab) (f : ℤ → K), ∃ h ∈ M, ∀ v ∈ V,
            ∀ q, f (R (update u n v) + g q (update u n v)) = h v q := by
  classical
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · -- With no queries the packing theorem need not supply any slots.
    refine ⟨(Finset.range m).powerset, {fun _ q ↦ isEmptyElim q}, 1, ⟨∅, by simp⟩,
      zero_lt_one, ?_, ?_, ?_⟩
    · rw [mul_one, Finset.card_powerset, Finset.card_range]
      exact Nat.lt_two_pow_self.le
    · simp
    · intro g _
      refine ⟨fun _ ↦ 0, ?_, fun p ↦ isEmptyElim p.1, ?_⟩
      · intro i hi u v huv a ha
        simp
      · exact fun _ _ ↦ ⟨_, Finset.mem_singleton_self _, fun _ _ q ↦ isEmptyElim q⟩
  obtain ⟨V, hV, l, p, A, hc, hpack⟩ := Pack.uniform Q d (m * (Fintype.card Q + 1))
  have hl : 0 < l := by
    obtain ⟨x, hx⟩ := hV
    exact (p (Classical.choice hQ) ⟨x, hx⟩).pos
  obtain ⟨M, hM, htab⟩ := tables K p
  refine ⟨V, M, (Fintype.card Q + 1) * l, hV, Nat.mul_pos (Nat.succ_pos _) hl,
    by rwa [← Nat.mul_assoc], hM, ?_⟩
  intro g hg
  refine ⟨shift n A g, shift_cong n A g, query_low n A hg, ?_⟩
  intro u f
  refine htab (fun q v ↦ f (shift n A g (update u n v) + g q (update u n v))) ?_
  -- Center at the empty block before applying the uniform linear recipe.
  choose P hP eP using fun q ↦ low_sub (hg q) (low_const d (g q (update u n ∅))) n u
  intro q x y h
  apply congrArg f
  rw [shift_eval, shift_eval]
  simpa only [← eP, ← add_sub_assoc, sub_left_inj, linear] using hpack P hP q x y h

/-- Keep the unused blocks empty. In particular, erasing the new block of an
extended label recovers a point in the old box. -/
private lemma build (n d m : ℕ) (Q K : Type) [Fintype Q] [Fintype K] [Nonempty K] :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (B : ℕ → Finset (Finset ℕ))
      (M : ℕ → Finset (Finset ℕ → Q → K)) (L : ℕ → ℕ),
      (∀ u ∈ box, ∀ k ≥ n, u k = ∅) ∧
      (∀ i < n, (B i).Nonempty ∧ 0 < L i ∧ m * L i ≤ (B i).card ∧
        (M i).card ≤ (Fintype.card K + 1) ^ (L i)) ∧
      (∀ u ∈ box, ∀ i < n, u i ∈ B i ∧ ∀ v ∈ B i, update u i v ∈ box) ∧
      ∀ g : Q → Lab → ℤ, (∀ q, Low d (g q)) →
        ∃ W : Lab → ℤ, Cong n g W ∧
        ∀ u ∈ box, ∀ i < n, ∀ f : ℤ → K, ∃ h ∈ M i, ∀ v ∈ B i,
          ∀ q, f (W (update u i v) + g q (update u i v)) = h v q := by
  classical
  induction n generalizing m Q with
  | zero =>
    refine ⟨{fun _ ↦ ∅}, ⟨_, Finset.mem_singleton_self _⟩, fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ 0,
      ?_, ?_, ?_, ?_⟩
    · intro u hu k _
      rw [Finset.mem_singleton.mp hu]
    · exact fun i hi ↦ (Nat.not_lt_zero i hi).elim
    · exact fun _ _ i hi ↦ (Nat.not_lt_zero i hi).elim
    · intro g _
      refine ⟨fun _ ↦ 0, ?_, fun _ _ i hi ↦ (Nat.not_lt_zero i hi).elim⟩
      intro i hi u v huv a ha
      simp
  | succ n ih =>
    obtain ⟨V, H, l, hV, hl, hc, hH, hlast⟩ := last_block n d m Q K
    obtain ⟨box, hbox, B, M, L, htail, hsize, hclosed, hold⟩ :=
      ih (m * (V.card + 1)) (Q × V)
    let box' := (box ×ˢ V).image (fun p ↦ update p.1 n p.2)
    let B' := update B n V
    let L' := update (fun i ↦ (V.card + 1) * L i) n l
    -- A table for an earlier block is projected at a single last-block value.
    let M' := update (fun i ↦ ((Finset.univ : Finset V) ×ˢ M i).image
      (fun z v q ↦ z.2 v (q, z.1))) n H
    have extend_box (u : Lab) (hu : u ∈ box) (x : Finset ℕ) (hx : x ∈ V) :
        update u n x ∈ box' :=
      Finset.mem_image.mpr ⟨(u, x), Finset.mem_product.mpr ⟨hu, hx⟩, rfl⟩
    have unpack {u : Lab} (hu : u ∈ box') : ∃ a ∈ box, ∃ x ∈ V, update a n x = u := by
      obtain ⟨⟨a, x⟩, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨ha, hx⟩ := Finset.mem_product.mp hp
      exact ⟨a, ha, x, hx, rfl⟩
    have htail' (u : Lab) (hu : u ∈ box') : ∀ k ≥ n+1, u k = ∅ := by
      obtain ⟨a, ha, x, hx, rfl⟩ := unpack hu
      intro k hk
      have hnk := Nat.lt_of_succ_le hk
      rw [update_of_ne hnk.ne', htail a ha k hnk.le]
    refine ⟨box', (hbox.product hV).image _, B', M', L', htail', ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨hB, hL, hcard, hM⟩ := hsize i hi
        simp only [B', M', L', update_of_ne hi.ne]
        refine ⟨hB, Nat.mul_pos (Nat.succ_pos _) hL, by rwa [← Nat.mul_assoc],
          Finset.card_image_le.trans ?_⟩
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe]
        exact projected_card (Nat.succ_le_succ (Fintype.card_pos (α := K))) hL hM
      · simp only [B', M', L', update_self]
        exact ⟨hV, hl, hc, hH⟩
    · intro u hu i hi
      obtain ⟨a, ha, x, hx, rfl⟩ := unpack hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨hai, hup⟩ := hclosed a ha i hi
        simp only [B', update_of_ne hi.ne]
        refine ⟨hai, ?_⟩
        intro v hv
        rw [update_comm hi.ne']
        exact extend_box _ (hup v hv) x hx
      · simp only [B', update_self, update_idem]
        exact ⟨hx, extend_box a ha⟩
    · intro g hg
      obtain ⟨R, hR, hlow, hnew⟩ := hlast g hg
      obtain ⟨U, hU, htest⟩ := hold (query n R g) hlow
      obtain ⟨W, hW, he⟩ := trim_cong (combine_cong hR hU)
      have eval (a : Lab) (ha : a ∈ box) (x : Finset ℕ) (hx : x ∈ V) (q : Q) :
          W (update a n x) + g q (update a n x) =
            U a + (R (update a n x) + g q (update a n x)) := by
        have hz : update a n ∅ = a := update_eq_self_iff.mpr (htail a ha n le_rfl).symm
        rw [he _ (htail' _ (extend_box a ha x hx))]
        simp only [update_idem, hz, add_assoc]
      refine ⟨W, hW, ?_⟩
      intro u hu i hi f
      obtain ⟨a, ha, x, hx, rfl⟩ := unpack hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨h, hm, ht⟩ := htest a ha i hi f
        let y : V := ⟨x, hx⟩
        simp only [B', M', update_of_ne hi.ne]
        refine ⟨fun v q ↦ h v (q, y), Finset.mem_image.mpr
          ⟨(y, h), Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩, ?_⟩
        intro v hv q
        rw [update_comm hi.ne', eval _ ((hclosed a ha i hi).2 v hv) x hx]
        exact ht v hv (q, y)
      · -- The earlier translation is constant along the last block.
        obtain ⟨h, hm, ht⟩ := hnew a (fun z ↦ f (U a + z))
        simp only [B', M', update_self, update_idem]
        refine ⟨h, hm, ?_⟩
        intro v hv q
        rw [eval a ha v hv]
        exact ht v hv q

end CompressAux

/-- Compress every block of a box simultaneously by a common, congruence-preserving
translation. The finite menus are chosen before the queries and colors. -/
theorem compress (n d m : ℕ) (Q K : Type) [Fintype Q] [Fintype K] [Nonempty K] :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (B : ℕ → Finset (Finset ℕ))
      (M : ℕ → Finset (Finset ℕ → Q → K)) (L : ℕ → ℕ),
      (∀ i < n, (B i).Nonempty ∧ 0 < L i ∧ m * L i ≤ (B i).card ∧
        (M i).card ≤ (Fintype.card K + 1) ^ (L i)) ∧
      (∀ u ∈ box, ∀ i < n, u i ∈ B i ∧ ∀ v ∈ B i, Function.update u i v ∈ box) ∧
      ∀ g : Q → Lab → ℤ, (∀ q, Low d (g q)) →
        ∃ W : Lab → ℤ, Cong n g W ∧
        ∀ u ∈ box, ∀ i < n, ∀ f : ℤ → K, ∃ h ∈ M i, ∀ v ∈ B i,
          ∀ q, f (W (Function.update u i v) + g q (Function.update u i v)) = h v q := by
  obtain ⟨box, hbox, B, M, L, -, hrest⟩ := CompressAux.build n d m Q K
  exact ⟨box, hbox, B, M, L, hrest⟩

end Erdos172.Grid
