import Mathlib

/-!
# Small finite multitransversals

The greedy proof uses only natural-number cardinalities. At each step we choose a vertex
of maximum incidence among the sets still unhit. If the sets have size at least `s` and
`V.card ≤ s*b`, each block of `b` choices at least halves the number of unhit sets.
-/

namespace Erdos184.Router

variable {α ι : Type*} [DecidableEq α]

/-- Some vertex belongs to at least a `1/b` fraction of the indexed sets. -/
private theorem exists_dense_vertex (V : Finset α) (I : Finset ι) (S : ι → Finset α)
    {s b : ℕ} (hV : V.Nonempty) (hs : 0 < s) (hb : V.card ≤ s * b)
    (hsub : ∀ i ∈ I, S i ⊆ V) (hsize : ∀ i ∈ I, s ≤ (S i).card) :
    ∃ x ∈ V, I.card ≤ b * (I.filter fun i => x ∈ S i).card := by
  classical
  let deg := fun x : α => (I.filter fun i => x ∈ S i).card
  obtain ⟨x, hx, hmax⟩ := V.exists_max_image deg hV
  refine ⟨x, hx, Nat.le_of_mul_le_mul_right (c := s) ?_ hs⟩
  calc
    I.card * s ≤ V.card * deg x := by
      apply Finset.card_mul_le_card_mul (fun i y => y ∈ S i) (s := I) (t := V) _ hmax
      intro i hi
      simpa only [Finset.bipartiteAbove, Finset.filter_mem_eq_of_subset (hsub i hi)]
        using hsize i hi
    _ ≤ (s * b) * deg x := Nat.mul_le_mul_right _ hb
    _ = (b * deg x) * s := by ac_rfl

/-- Indices whose set is still disjoint from the chosen vertices. -/
private def missed (I : Finset ι) (S : ι → Finset α) (U : Finset α) : Finset ι :=
  I.filter fun i => Disjoint (S i) U

/-- If a step hits `h` and misses `u` of the `a` remaining sets, the multiplier in the
potential bound can be increased by one. -/
private theorem potential_step {a h u b t : ℕ} (hsplit : h + u = a) (hdense : a ≤ b * h) :
    (b + (t + 1)) * u ≤ (b + t) * a := by
  have hu : u ≤ (b + t) * h := calc
    u ≤ a := by omega
    _ ≤ b * h := hdense
    _ ≤ (b + t) * h := Nat.mul_le_mul_right h (Nat.le_add_right b t)
  calc
    (b + (t + 1)) * u = (b + t) * u + u := by ring
    _ ≤ (b + t) * u + (b + t) * h := Nat.add_le_add_left hu _
    _ = (b + t) * a := by rw [← Nat.mul_add, Nat.add_comm u h, hsplit]

private theorem greedy_block (V : Finset α) (I : Finset ι) (S : ι → Finset α)
    {s b : ℕ} (hV : V.Nonempty) (hs : 0 < s) (hb : V.card ≤ s * b)
    (hsub : ∀ i ∈ I, S i ⊆ V) (hsize : ∀ i ∈ I, s ≤ (S i).card) (t : ℕ) :
    ∃ U ⊆ V, U.card ≤ t ∧ (b + t) * (missed I S U).card ≤ b * I.card := by
  classical
  induction t with
  | zero => exact ⟨∅, by simp, by simp, by simp [missed]⟩
  | succ t ih =>
    obtain ⟨U, hUV, hc, hp⟩ := ih
    let J := missed I S U
    have hJI : J ⊆ I := Finset.filter_subset _ _
    obtain ⟨x, hx, hdense⟩ := exists_dense_vertex V J S hV hs hb
      (fun i hi => hsub i (hJI hi)) (fun i hi => hsize i (hJI hi))
    refine ⟨insert x U, Finset.insert_subset hx hUV,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc), ?_⟩
    have heq : missed I S (insert x U) = J.filter fun i => x ∉ S i := by
      ext i
      simp [missed, J, Finset.disjoint_insert_right, and_comm, and_left_comm, and_assoc]
    rw [heq]
    exact (potential_step (Finset.card_filter_add_card_filter_not (s := J) (fun i => x ∈ S i))
      hdense).trans hp

/-- Deterministic transversal bound: `r` greedy blocks of size `b` suffice when there
are fewer than `2^r` indexed sets, each of size at least `s`, and `V.card ≤ s*b`. -/
theorem exists_transversal_pow (V : Finset α) (I : Finset ι) (S : ι → Finset α)
    {s b r : ℕ} (hs : 0 < s) (hb : V.card ≤ s * b) (hr : I.card < 2 ^ r)
    (hsub : ∀ i ∈ I, S i ⊆ V) (hsize : ∀ i ∈ I, s ≤ (S i).card) :
    ∃ U ⊆ V, U.card ≤ b * r ∧ ∀ i ∈ I, (S i ∩ U).Nonempty := by
  classical
  induction r generalizing I with
  | zero =>
    have hI : I = ∅ := Finset.card_eq_zero.mp (by simpa using hr)
    subst I
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    have hV := (Finset.card_pos.mp (hs.trans_le (hsize j hj))).mono (hsub j hj)
    have hbpos : 0 < b := Nat.pos_of_mul_pos_left ((Finset.card_pos.mpr hV).trans_le hb)
    obtain ⟨U, hUV, hUc, hblock⟩ := greedy_block V I S hV hs hb hsub hsize b
    let J := missed I S U
    have hhalf : 2 * J.card ≤ I.card := by
      apply Nat.le_of_mul_le_mul_left (c := b) _ hbpos
      simpa only [← Nat.mul_assoc, Nat.mul_two] using hblock
    have hr' : J.card < 2 ^ r := by rw [pow_succ] at hr; omega
    have hJI : J ⊆ I := Finset.filter_subset _ _
    obtain ⟨W, hWV, hWc, hWhit⟩ := ih J hr'
      (fun i hi => hsub i (hJI hi)) (fun i hi => hsize i (hJI hi))
    refine ⟨U ∪ W, Finset.union_subset hUV hWV, ?_, ?_⟩
    · calc
        (U ∪ W).card ≤ U.card + W.card := Finset.card_union_le _ _
        _ ≤ b + b * r := Nat.add_le_add hUc hWc
        _ = b * (r + 1) := by ring
    · intro i hi
      by_cases hd : Disjoint (S i) U
      · exact (hWhit i (Finset.mem_filter.mpr ⟨hi, hd⟩)).mono
          (Finset.inter_subset_inter_left Finset.subset_union_right)
      · exact (Finset.not_disjoint_iff_nonempty_inter.mp hd).mono
          (Finset.inter_subset_inter_left Finset.subset_union_left)

/-- Granular multitransversal bound. With fewer than `2^r` sets, each of size at least
`s`, and `V.card ≤ s*b`, at most `2*k*b*r` vertices suffice for `k` distinct hits per set. -/
theorem exists_multitransversal_pow (V : Finset α) (I : Finset ι) (S : ι → Finset α)
    {s k b r : ℕ} (hs : 0 < s) (hk : 2 * k ≤ s) (hb : V.card ≤ s * b)
    (hr : I.card < 2 ^ r) (hsub : ∀ i ∈ I, S i ⊆ V) (hsize : ∀ i ∈ I, s ≤ (S i).card) :
    ∃ U ⊆ V, U.card ≤ 2 * k * b * r ∧ ∀ i ∈ I, k ≤ (S i ∩ U).card := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨U, hUV, hUc, hUhit⟩ := ih (by omega)
    -- Only sets with exactly `t` hits need a new vertex. Outside `U`, each still
    -- has at least `s-t` vertices, so the single-hit block size need only double.
    let J := I.filter fun i => (S i ∩ U).card = t
    let T := fun i => S i \ U
    have hJI : J ⊆ I := Finset.filter_subset _ _
    have hTsize : ∀ i ∈ J, s - t ≤ (T i).card := by
      intro i hi
      have heq : (S i ∩ U).card = t := (Finset.mem_filter.mp hi).2
      have := Finset.card_sdiff_add_card_inter (S i) U
      have := hsize i (hJI hi)
      dsimp [T]
      omega
    have hb' : V.card ≤ (s - t) * (2 * b) := calc
      V.card ≤ s * b := hb
      _ ≤ ((s - t) * 2) * b := Nat.mul_le_mul_right _ (by omega)
      _ = (s - t) * (2 * b) := Nat.mul_assoc ..
    obtain ⟨W, hWV, hWc, hWhit⟩ := exists_transversal_pow V J T (by omega) hb'
      ((Finset.card_le_card hJI).trans_lt hr)
      (fun i hi => Finset.sdiff_subset.trans (hsub i (hJI hi))) hTsize
    refine ⟨U ∪ W, Finset.union_subset hUV hWV, ?_, ?_⟩
    · calc
        (U ∪ W).card ≤ U.card + W.card := Finset.card_union_le _ _
        _ ≤ 2 * t * b * r + (2 * b) * r := Nat.add_le_add hUc hWc
        _ = 2 * (t + 1) * b * r := by ring
    · intro i hi
      have hmono : S i ∩ U ⊆ S i ∩ (U ∪ W) :=
        Finset.inter_subset_inter_left Finset.subset_union_left
      by_cases heq : (S i ∩ U).card = t
      · obtain ⟨x, hx⟩ := hWhit i (Finset.mem_filter.mpr ⟨hi, heq⟩)
        obtain ⟨hxT, hxW⟩ := Finset.mem_inter.mp hx
        obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hxT
        have hstrict : S i ∩ U ⊂ S i ∩ (U ∪ W) := (Finset.ssubset_iff_of_subset hmono).mpr
          ⟨x, Finset.mem_inter.mpr ⟨hxS, Finset.mem_union_right _ hxW⟩,
            fun h => hxU (Finset.mem_inter.mp h).2⟩
        exact heq ▸ Finset.card_lt_card hstrict
      · have := hUhit i hi
        have := Finset.card_le_card hmono
        omega

/-- Finite deterministic multitransversal. For at most `m` sets, the size bound is
`2*k*⌈V.card/s⌉*(Nat.log2 m + 1)`; no exceptional terms are needed at zero. -/
theorem exists_multitransversal (V : Finset α) (I : Finset ι) (S : ι → Finset α)
    {s k m : ℕ} (hs : 0 < s) (hk : 2 * k ≤ s) (hm : I.card ≤ m)
    (hsub : ∀ i ∈ I, S i ⊆ V) (hsize : ∀ i ∈ I, s ≤ (S i).card) :
    ∃ U ⊆ V, U.card ≤ 2 * k * (V.card ⌈/⌉ s) * (Nat.log2 m + 1) ∧
      ∀ i ∈ I, k ≤ (S i ∩ U).card :=
  exists_multitransversal_pow V I S hs hk ((ceilDiv_le_iff_le_mul hs).mp le_rfl)
    (hm.trans_lt Nat.lt_log2_self) hsub hsize

end Erdos184.Router
