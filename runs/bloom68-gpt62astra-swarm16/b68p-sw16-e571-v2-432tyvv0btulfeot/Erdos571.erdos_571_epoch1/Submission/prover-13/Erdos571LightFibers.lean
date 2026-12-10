import Submission.Erdos571PathDefs

/-! # Endpoint multiplicities of clean paths

A blocking set at the full length meets every path in its interior. Cutting a
path at such a hit gives two shorter clean paths; for each fixed cut and hit
vertex this is an injection into a product of endpoint fibers.
-/

noncomputable section
namespace Erdos571.PathCount

/-- Uniform upper bound for one endpoint fiber of clean paths. -/
def bnd (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => (j+2) * (M (j+1) + 1) * (bnd M j)^2

@[simp] lemma bnd_zero (M : ℕ → ℕ) : bnd M 0 = 1 := rfl

@[simp] lemma bnd_succ (M : ℕ → ℕ) (j : ℕ) :
    bnd M (j+1) = (j+2) * (M (j+1) + 1) * (bnd M j)^2 := rfl

lemma bnd_mono (M : ℕ → ℕ) : Monotone (bnd M) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [bnd_succ]
  exact (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by positivity))

variable {V : Type*} {n : ℕ}

/-- A prefix and a suffix meeting at the cut recover the original tuple. -/
lemma pair_seg_injective (i : ℕ) (hi : i ≤ n) :
    Function.Injective (fun p : Seq V n =>
      (seg p 0 i (by omega), seg p i (n-i) (by omega))) := by
  intro p q h
  obtain ⟨hl, hr⟩ := Prod.mk.inj h
  apply Function.Embedding.ext
  intro x
  by_cases hx : x.val ≤ i
  · have he := DFunLike.congr_fun hl (⟨x.val, by omega⟩ : Fin (i+1))
    simpa only [seg_apply, Nat.zero_add] using he
  · have he := DFunLike.congr_fun hr (⟨x.val-i, by omega⟩ : Fin (n-i+1))
    simpa only [seg_apply, Nat.add_sub_of_le (le_of_not_ge hx)] using he

variable [Fintype V]

open scoped Classical in
/-- With a position and its vertex fixed, prefix/suffix splitting bounds the
fiber by the product of the two shorter endpoint fibers. -/
lemma clean_pivot_card_le (G : SimpleGraph V) (M : ℕ → ℕ) {k n : ℕ} (i : Fin (n+1))
    (hl : i.val ≤ k) (hr : n-i.val ≤ k) (u v z : V) :
    ((endpoints (cleanChains G M k n) u z).filter (fun p => p i = v)).card ≤
      (endpoints (cleanChains G M i.val i.val) u v).card *
      (endpoints (cleanChains G M (n-i.val) (n-i.val)) v z).card := by
  classical
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hleft : 0 + i.val ≤ n := by omega
  have hright : i.val + (n-i.val) ≤ n := by omega
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn _ _ (pair_seg_injective i.val hi).injOn
  intro p hp
  obtain ⟨hp, hpv⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp, hp0, hpn⟩ := mem_endpoints.mp hp
  obtain ⟨hpath, hclean⟩ := mem_cleanChains.mp hp
  apply Finset.mem_product.mpr
  constructor
  · exact mem_endpoints.mpr ⟨mem_cleanChains.mpr ⟨hpath.seg hleft, (hclean.seg hleft).mono hl⟩,
      by simpa using hp0, by simpa using hpv⟩
  · exact mem_endpoints.mpr ⟨mem_cleanChains.mpr ⟨hpath.seg hright, (hclean.seg hright).mono hr⟩,
      by simpa using hpv, by simpa [Fin.last, Nat.add_sub_of_le hi] using hpn⟩

private lemma short_endpoints_card_le (s : Finset (Seq V n)) (u z : V) (hn : n ≤ 1) :
    (endpoints s u z).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hp0, hpn⟩ := mem_endpoints.mp hp
  obtain ⟨_, hq0, hqn⟩ := mem_endpoints.mp hq
  apply Function.Embedding.ext
  intro i
  have hi : i = 0 ∨ i = Fin.last n := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
  rcases hi with rfl | rfl
  · exact hp0.trans hq0.symm
  · exact hpn.trans hqn.symm

omit [Fintype V] in
open scoped Classical in
/-- Choose one hit per tuple, and count the resulting disjoint fibers. -/
private lemma card_le_of_internal_hits (S : Finset (Seq V n)) (B : Finset V) (R : ℕ)
    (hhit : ∀ p ∈ S, ∃ i : Fin (n+1), 0 < i.val ∧ i.val < n ∧ p i ∈ B)
    (hfiber : ∀ (i : Fin (n+1)), 0 < i.val → i.val < n → ∀ v ∈ B,
      (S.filter (fun p => p i = v)).card ≤ R) : S.card ≤ (n+1) * B.card * R := by
  classical
  let I := (Finset.univ : Finset (Fin (n+1))).filter fun i => 0 < i.val ∧ i.val < n
  let cut (p : Seq V n) := if h : p ∈ S then (hhit p h).choose else 0
  let label (p : Seq V n) := (cut p, p (cut p))
  have hmaps : ∀ p ∈ S, label p ∈ I ×ˢ B := by
    intro p hp
    obtain ⟨hpos, hlt, hB⟩ := (hhit p hp).choose_spec
    simpa [label, cut, hp, I] using And.intro (And.intro hpos hlt) hB
  have hsize (x : Fin (n+1) × V) (hx : x ∈ I ×ˢ B) :
      (S.filter (fun p => label p = x)).card ≤ R := by
    obtain ⟨hi, hv⟩ := Finset.mem_product.mp hx
    obtain ⟨hpos, hlt⟩ := (Finset.mem_filter.mp hi).2
    refine (Finset.card_le_card ?_).trans (hfiber x.1 hpos hlt x.2 hv)
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    have h₁ : cut p = x.1 := congrArg Prod.fst he
    have h₂ : p (cut p) = x.2 := congrArg Prod.snd he
    exact Finset.mem_filter.mpr ⟨hp, h₁ ▸ h₂⟩
  have hI : I.card ≤ n+1 := by simpa [I] using (Finset.card_filter_le _ _ : I.card ≤ _)
  calc
    S.card = ∑ x ∈ I ×ˢ B, (S.filter (fun p => label p = x)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ (I ×ˢ B).card * R := Finset.sum_le_card_nsmul _ _ _ hsize
    _ ≤ (n+1) * B.card * R := by rw [Finset.card_product]; gcongr

/-- The multiplicity of fixed endpoints among paths clean up to their entire
length is bounded uniformly, without any degree or richness assumptions. -/
theorem clean_endpoints_le (G : SimpleGraph V) (M : ℕ → ℕ) (n : ℕ) (u z : V) :
    (endpoints (cleanChains G M n n) u z).card ≤ bnd M n := by
  classical
  induction n using Nat.strong_induction_on generalizing u z with
  | h n ih =>
    by_cases hs : n ≤ 1
    · exact (short_endpoints_card_le _ u z hs).trans (bnd_mono M (Nat.zero_le n))
    by_cases ha : Avoid G n (M n) u z
    · have he : endpoints (cleanChains G M n n) u z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp, hp0, hpn⟩ := mem_endpoints.mp hp
        apply (mem_cleanChains.mp hp).2 0 n (by omega) le_rfl (by omega)
        rw [← hp0, ← hpn] at ha
        simpa [Fin.last] using ha
      simp [he]
    · unfold Avoid at ha
      push Not at ha
      obtain ⟨B, hB, hhit⟩ := ha
      refine (card_le_of_internal_hits _ B ((bnd M (n-1))^2) ?_ ?_).trans ?_
      · intro p hp
        obtain ⟨hp, hp0, hpn⟩ := mem_endpoints.mp hp
        exact hhit p hp0 hpn (mem_cleanChains.mp hp).1
      · intro i hi0 hin v _
        refine (clean_pivot_card_le G M i (by omega) (by omega) u v z).trans ?_
        rw [pow_two]
        exact Nat.mul_le_mul ((ih i.val hin u v).trans (bnd_mono M (by omega)))
          ((ih (n-i.val) (by omega) v z).trans (bnd_mono M (by omega)))
      · cases n with
        | zero => omega
        | succ j =>
          rw [bnd_succ]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hB.trans (Nat.le_succ _)))

end Erdos571.PathCount
