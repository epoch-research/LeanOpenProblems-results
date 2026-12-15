import Submission.Risk

/-! The physical masks agree with the factorial stamps away from flagged collisions. -/
namespace E821.Band
open Finset
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma marked_slots {A : Finset ι} {s : b.Labels ι} {u : ℕ} (hd : b.prod A s ∣ u) :
    b.primes s A ⊆ b.marks u := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact (b.marks_mem u _).mpr ((dvd_prod_of_mem (fun j => (s j).val) hi).trans hd)

/-- Pulling out the unchanged slots leaves a ticket, damped only on unused primes. -/
private lemma split_mask (A : Finset ι) (s : b.Labels ι) (u : ℕ) (hs : Function.Injective s) :
    (b.prod A s : ℝ) * b.mask s (b.prod Aᶜ s * u : ℕ) ∈ Set.Icc 0 (b.ticket A s u) ∧
    (Disjoint (b.primes s Aᶜ) (b.marks u) →
      (b.prod A s : ℝ) * b.mask s (b.prod Aᶜ s * u : ℕ) = b.stamp A s u) := by
  have ht : b.hit (b.active s) (b.prod Aᶜ s * u : ℕ) ↔ b.prod A s ∣ u := by
    rw [← mul_dvd_mul_iff_left (b.prod_pos Aᶜ s).ne', mul_comm (b.prod Aᶜ s) (b.prod A s),
      b.prod_union_comp, ← b.prod_active s hs, b.cardP_dvd]
    simp only [hit, Pi.natCast_apply, ZMod.natCast_eq_zero_iff, Finset.subset_iff, b.marks_mem]
  by_cases hd : b.prod A s ∣ u
  · simp only [mask, stamp, ticket, if_pos (ht.mpr hd), if_pos (And.intro hs.injOn hd)]
    refine ⟨⟨by positivity, mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))⟩, fun hc => ?_⟩
    have ha : b.active s = b.primes s A ∪ b.primes s Aᶜ := by
      rw [active, primes, primes, ← image_union, union_compl]
    have he : b.hits (b.active s)ᶜ (b.prod Aᶜ s * u : ℕ) = b.marks u \ b.primes s A := by
      ext p
      have hp : p.val ∣ b.prod Aᶜ s ↔ p ∈ b.primes s Aᶜ := by
        rw [← b.prod_primes s hs, cardP, (b.pr p).prime.dvd_finsetProd_iff]
        simp [fun q : b.Pr => Nat.prime_dvd_prime_iff_eq (b.pr p) (b.pr q)]
      have hn : p ∈ b.primes s Aᶜ → ¬p.val ∣ u := fun h d =>
        disjoint_left.mp hc h ((b.marks_mem u p).mpr d)
      simp only [hits, mem_filter, mem_compl, ha, mem_union, Pi.natCast_apply,
        ZMod.natCast_eq_zero_iff, (b.pr p).dvd_mul, hp, mem_sdiff, b.marks_mem]
      tauto
    have hz : Law.zeros (0 : b.Res) (b.active s)ᶜ (b.prod Aᶜ s * u : ℕ) =
        (b.marks u).card - A.card := by
      change (b.hits _ _).card = _
      rw [he, card_sdiff_of_subset (b.marked_slots hd), primes, card_image_of_injective _ hs]
    rw [hz]
  · rw [mask, if_neg (mt ht.mp hd)]
    simp [stamp, ticket, hd]

private lemma unflagged (l h : ℕ) (T I : Finset ι) (hi : Disjoint T I) (s z : b.Labels ι)
    (hs : b.same (T∪I) s z) (w u : ℕ) (ht : b.tickets h T I s z w u ≠ 0)
    (hf : b.flags l h T I s z w u < 1) :
    b.cool l (T∪I) s z ∧ Disjoint (b.primes s Tᶜ) (b.marks u) ∧
    Disjoint (b.primes z (T∪I)ᶜ) (b.marks (b.dest h I s w u)) := by
  let x := b.dest h I s w u
  have ds : b.prod T s ∣ u := by by_contra hn; simp [tickets, ticket, hn] at ht
  have dz : b.prod (T∪I) z ∣ x := by
    by_contra hn
    dsimp [x] at hn
    simp [tickets, ticket, hn] at ht
  unfold flags at hf
  have hc : b.clear T s u x := by
    by_contra hn
    rw [if_neg hn] at hf
    split at hf <;> linarith [b.trouble_nn l s, b.trouble_nn l z]
  have hz := b.marked_slots dz
  have cp : (b.prod I s).Coprime (b.prod (T∪I) z) := by
    unfold prod
    refine Nat.Coprime.prod_left fun i hi' => Nat.Coprime.prod_right fun j hj => ?_
    apply (Nat.coprime_primes (b.pr (s i)) (b.pr (z j))).mpr
    intro he
    have hiT : i ∈ Tᶜ := mem_compl.mpr fun h => disjoint_left.mp hi h hi'
    exact disjoint_left.mp hc.2 (mem_union_left _ (mem_image_of_mem s hiT))
      (hz (mem_image.mpr ⟨j, hj, (Subtype.ext he).symm⟩))
  rw [if_pos cp, if_pos hc, add_zero] at hf
  have hg : b.generic l s ∧ b.generic l z := by
    unfold trouble at hf
    split_ifs at hf <;> first | exact ⟨by assumption, by assumption⟩ | norm_num at hf
  have sep : Disjoint (b.active s) (b.marks x) := by
    refine hc.2.mono_left ?_
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    by_cases hi : i ∈ T
    · exact mem_union_right _ (b.marked_slots ds (mem_image_of_mem s hi))
    · exact mem_union_left _ (mem_image_of_mem s (mem_compl.mpr hi))
  have fresh := sep.mono_right hz
  refine ⟨⟨hg.1, hg.2, ?_, fresh.symm⟩, hc.1, sep.mono_left ?_⟩
  · rw [disjoint_left]
    intro p hp hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, hj⟩ := mem_image.mp hq
    by_cases hj' : j ∈ T∪I
    · exact disjoint_left.mp fresh (mem_image_of_mem s (mem_univ i)) (mem_image.mpr ⟨j,hj',hj⟩)
    · exact hj' (hg.1.1 ((hs j hj').trans hj) ▸ hi)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨i, mem_univ _, hs i (mem_compl.mp hi)⟩

theorem flags_bound (l h : ℕ) (T I : Finset ι) (hi : Disjoint T I) (s z : b.Labels ι)
    (hs : b.same (T∪I) s z) (w u : ℕ) :
    |b.pigment l h T I s z w u - b.pureMark h T I s z w u| ≤
      b.tickets h T I s z w u * b.flags l h T I s z w u := by
  let x := b.dest h I s w u
  have ts := b.ticket_nn T s u
  have tz := b.ticket_nn (T∪I) z x
  have tn : 0 ≤ b.tickets h T I s z w u := mul_nonneg ts tz
  have he : b.pigment l h T I s z w u = if b.cool l (T∪I) s z then
      ((b.prod T s : ℝ) * b.mask s (b.prod Tᶜ s * u : ℕ)) *
        ((b.prod (T∪I) z : ℝ) * b.mask z (b.prod (T∪I)ᶜ z * x : ℕ)) else 0 := by
    rw [pigment, b.prod_congr (S := (T∪I)ᶜ) (x := s) (y := z) fun i h => hs i (mem_compl.mp h),
      mul_mul_mul_comm]
  have hp : b.pigment l h T I s z w u ∈ Set.Icc 0 (b.tickets h T I s z w u) := by
    rw [he]; split
    · rename_i hc
      have m := (b.split_mask T s u hc.1.1).1
      have n := (b.split_mask (T∪I) z x hc.2.1.1).1
      exact ⟨mul_nonneg m.1 n.1, mul_le_mul m.2 n.2 n.1 ts⟩
    · exact ⟨le_rfl, tn⟩
  have sm (A : Finset ι) (y : b.Labels ι) (n : ℕ) : b.stamp A y n ≤ b.ticket A y n :=
    mul_le_of_le_one_right (b.ticket_nn ..) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have hm : b.pureMark h T I s z w u ∈ Set.Icc 0 (b.tickets h T I s z w u) :=
    ⟨mul_nonneg (b.stamp_nn ..) (b.stamp_nn ..), mul_le_mul (sm ..) (sm ..) (b.stamp_nn ..) ts⟩
  have bound : |b.pigment l h T I s z w u - b.pureMark h T I s z w u| ≤ b.tickets h T I s z w u :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ hm.1).trans hp.2, (sub_le_self _ hp.1).trans hm.2⟩
  by_cases ht : b.tickets h T I s z w u = 0
  · simpa only [ht, zero_mul] using bound
  rcases le_or_gt 1 (b.flags l h T I s z w u) with hf | hf
  · exact bound.trans (le_mul_of_one_le_right tn hf)
  obtain ⟨hc, cs, cz⟩ := b.unflagged l h T I hi s z hs w u ht hf
  rw [he, if_pos hc, (b.split_mask T s u hc.1.1).2 cs,
    (b.split_mask (T∪I) z x hc.2.1.1).2 cz, pureMark, sub_self, abs_zero]
  apply mul_nonneg tn
  unfold flags
  split_ifs <;> linarith [b.trouble_nn l s, b.trouble_nn l z]
end E821.Band
