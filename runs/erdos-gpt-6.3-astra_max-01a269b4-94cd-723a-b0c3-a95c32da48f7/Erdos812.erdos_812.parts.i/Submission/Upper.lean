import Submission.Growth

/-!
# A comparison in the upper direction for consecutive Ramsey numbers

To find a large degree in a prescribed colour we count neighbourhoods of large
subsets of a maximum clique in the other colour. Applying this inside a first
neighbourhood gives the upper ratio bound of Conlon, Fox and Sudakov.
-/

open Combinatorics Finset Filter

namespace Erdos812
local notation "R" => hypergraphRamsey 2

/-- Monochromatic on pairs, expressed with vertex quantifiers. -/
def Solid {α : Type} [DecidableEq α] (c : Finset α → Bool) (b : Bool) (S : Finset α) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c {x,y} = b

section
variable {α : Type} [DecidableEq α] {c : Finset α → Bool} {b : Bool} {S T : Finset α}

theorem solid_iff : Solid c b S ↔ ∀ e ⊆ S, e.card = 2 → c e = b := by
  constructor
  · intro h e he hc
    obtain ⟨x, y, hn, rfl⟩ := card_eq_two.mp hc
    exact h x (he (by simp)) y (he (by simp)) hn
  · intro h x hx y hy hn
    exact h {x,y} (by simp [insert_subset_iff, singleton_subset_iff, hx, hy]) (by simp [hn])

theorem Solid.subset (h : Solid c b S) (hT : T ⊆ S) : Solid c b T :=
  fun x hx y hy hxy => h x (hT hx) y (hT hy) hxy

theorem Solid.union (h : Solid c b S) (hT : Solid c b T)
    (hST : ∀ x ∈ S, ∀ y ∈ T, c {x,y} = b) : Solid c b (S ∪ T) := by
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact h x hx y hy hxy
  · exact hST x hx y hy
  · rw [pair_comm]; exact hST y hy x hx
  · exact hT x hx y hy hxy

theorem Solid.insert (h : Solid c b S) {x : α} (hx : ∀ y ∈ S, c {x,y} = b) :
    Solid c b (insert x S) := by
  have hs : Solid c b {x} := by simp [Solid]
  simpa using hs.union h (by simpa)

end

variable {m k : ℕ} {c : Finset (Fin m) → Bool}

/-- Bounding all monochromatic clique sizes is equivalent to avoiding a fixed size. -/
def Bounded (c : Finset (Fin m) → Bool) (k : ℕ) :=
  ∀ b S, Solid c b S → S.card ≤ k

lemma not_forces_iff : ¬Forces (k+1) m ↔ ∃ c : Finset (Fin m) → Bool, Bounded c k := by
  constructor
  · intro h
    unfold Forces at h
    push Not at h
    obtain ⟨c,hc⟩ := h
    refine ⟨c, fun b S hS => ?_⟩
    by_contra! hh
    obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hh)
    obtain ⟨e, he, h2, hb⟩ := hc T ht b
    exact hb (solid_iff.mp (hS.subset hT) e he h2)
  · rintro ⟨c,hc⟩ h
    obtain ⟨S,hS,b,hb⟩ := h c
    have := hc b S (solid_iff.mpr hb)
    omega

lemma solid_of_large (k : ℕ) (c : Finset (Fin m) → Bool) (V : Finset (Fin m))
    (h : R k ≤ V.card) : ∃ S ⊆ V, S.card = k ∧ ∃ b, Solid c b S := by
  let i : Fin V.card ↪ Fin m := V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨s, hs, b, hb⟩ := forces_mono (forces_R k) h (fun e => c (e.map i))
  refine ⟨s.map i, ?_, by simpa, b, solid_iff.mpr ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact (V.equivFin.symm y).property
  · intro e he hc
    obtain ⟨u, hu, rfl⟩ := subset_map_iff.mp he
    exact hb u hu (by simpa using hc)

lemma solid_off_diagonal (s t : ℕ) (b : Bool) (c : Finset (Fin m) → Bool) (V : Finset (Fin m))
    (h : (s+t).choose s ≤ V.card) :
    (∃ S ⊆ V, S.card = s ∧ Solid c b S) ∨ (∃ T ⊆ V, T.card = t ∧ Solid c (!b) T) := by
  cases b
  · simpa [solid_iff] using Diagonal.hasRamseyProperty_choose s t c V h
  · rw [Nat.choose_symm_add, Nat.add_comm s] at h
    simpa [solid_iff] using (Diagonal.hasRamseyProperty_choose t s c V h).symm

/-- An elementary bound from the binomial theorem, for small indices. -/
private lemma choose_small {n t : ℕ} (ht : t ≤ n) :
    (n.choose t : ℝ) ^ 64 ≤ 2 ^ (4*n + 320*t) := by
  have h : (n.choose t : ℝ) ≤ 32 ^ t * (33/32 : ℝ)^n := by
    have aux : (1/32 : ℝ)^t * 1^(n-t) * n.choose t ≤ ((1/32 : ℝ)+1)^n := by
      rw [add_pow]
      exact single_le_sum (f := fun i => (1/32 : ℝ)^i * 1^(n-i) * n.choose i)
        (fun i _ => by positivity) (mem_range.mpr (by omega))
    rw [one_pow, mul_one, one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at aux
    rw [show (33/32 : ℝ) = 32⁻¹ + 1 by norm_num]
    exact aux
  calc
    _ ≤ (32 ^ t * (33/32 : ℝ)^n) ^ 64 := pow_le_pow_left₀ (by positivity) h _
    _ = ((33/32 : ℝ)^64)^n * ((32:ℝ)^64)^t := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm t, Nat.mul_comm n, mul_comm]
    _ ≤ ((2:ℝ)^4)^n * ((2:ℝ)^320)^t := by
      rw [show 320 = 5*64 by rfl, pow_mul (2:ℝ) 5, show (2:ℝ)^5 = 32 by norm_num]
      gcongr; norm_num
    _ = _ := by rw [pow_add, pow_mul, pow_mul]

private lemma choose_product {n r : ℕ} (hn : n ≤ k) (hr : r ≤ n) (hr' : 64 * (r+1) ≤ k)
    (hk : Real.sqrt 2 ^ k < (R k : ℝ)) :
    n.choose r * (r+1+(k+1)).choose (r+1) ≤ R k := by
  suffices h : (n.choose r : ℝ) * (r+1+(k+1)).choose (r+1) ≤ (R k : ℝ) by exact_mod_cast h
  apply le_trans _ hk.le
  apply le_of_pow_le_pow_left₀ (n := 64) (by norm_num) (by positivity)
  rw [mul_pow]
  calc
    _ ≤ _ := mul_le_mul (choose_small hr) (choose_small (Nat.le_add_right (r+1) (k+1)))
      (by positivity) (by positivity)
    _ ≤ (2:ℝ) ^ (32*k) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (Real.sqrt 2 ^ k) ^ 64 := by
      rw [← pow_mul, Nat.mul_comm k, show 64 = 2*32 by rfl, Nat.mul_assoc,
        pow_mul (Real.sqrt 2) 2, Real.sq_sqrt (by norm_num)]

/-- In a sufficiently large part of a colouring of bounded rank, some vertex
has many neighbours of a prescribed colour. -/
theorem large_opposite_degree (h : Bounded c k) (hk : 128 ≤ k)
    (hk' : Real.sqrt 2 ^ k < (R k : ℝ)) (b : Bool) (U : Finset (Fin m))
    (hU : 129 * R k < U.card) :
    ∃ x ∈ U, R k ≤ #((U.erase x).filter fun y => c {x,y} = !b) := by
  classical
  by_contra! hdeg
  -- Let S be a maximum b-clique in U.
  let Q := U.powerset.filter (Solid c b)
  have ne : Q.Nonempty := ⟨∅, by simp [Q, Solid]⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image Q card ne
  have hSU := mem_powerset.mp (mem_filter.mp hS).1
  have hSc := (mem_filter.mp hS).2
  have hSk := h b S hSc
  -- Group points that miss few vertices of S by small subsets D of S.
  let a := min (k/128) S.card
  have ha : a ≤ S.card := min_le_right _ _
  have hak : 64 * (a+1) ≤ k := by dsimp [a]; omega
  let W (D : Finset (Fin m)) := U.filter fun x => ∀ y ∈ S \ D, x ≠ y ∧ c {y,x} = b
  have small (D : Finset (Fin m)) (hD : D ∈ S.powersetCard a) :
      (W D).card ≤ (a+1+(k+1)).choose (a+1) := by
    suffices (W D).card < (a+1+(k+1)).choose (a+1) from this.le
    by_contra! hh
    rcases solid_off_diagonal (a+1) (k+1) b c (W D) hh with
      ⟨T, ht, htc, hb⟩ | ⟨T, _, htc, hb⟩
    · have hd : Disjoint (S \ D) T := by
        exact disjoint_left.mpr fun x hx hxt => ((mem_filter.mp (ht hxt)).2 x hx).1 rfl
      have hgood : Solid c b ((S \ D) ∪ T) := (hSc.subset sdiff_subset).union hb
        (fun y hy x hx => ((mem_filter.mp (ht hx)).2 y hy).2)
      have hsub : S \ D ∪ T ⊆ U := union_subset (sdiff_subset.trans hSU)
        (ht.trans (filter_subset _ _))
      have hle := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hsub, hgood⟩)
      rw [card_union_of_disjoint hd, card_sdiff_of_subset (mem_powersetCard.mp hD).1,
        (mem_powersetCard.mp hD).2] at hle
      omega
    · have := h _ T hb
      omega
  let A := (S.powersetCard a).biUnion W
  have hA : A.card ≤ R k := calc
    _ ≤ ∑ D ∈ S.powersetCard a, (W D).card := card_biUnion_le
    _ ≤ ∑ _D ∈ S.powersetCard a, (a+1+(k+1)).choose (a+1) := sum_le_sum small
    _ = S.card.choose a * (a+1+(k+1)).choose (a+1) := by simp
    _ ≤ R k := choose_product hSk ha hak hk'
  -- Each of the remaining vertices must miss more than k/128 vertices of S.
  let miss (x y : Fin m) := ¬(x ≠ y ∧ c {y,x} = b)
  have many x (hx : x ∈ U \ A) : k ≤ 128 * (S.filter (miss x)).card := by
    have hn : a < (S.filter (miss x)).card := by
      by_contra! hle
      obtain ⟨D, hD, hDS, hcD⟩ := exists_subsuperset_card_eq (filter_subset _ _) hle ha
      refine (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨D, mem_powersetCard.mpr ⟨hDS, hcD⟩,
        mem_filter.mpr ⟨(mem_sdiff.mp hx).1, ?_⟩⟩)
      intro y hy
      by_contra hbad
      exact (mem_sdiff.mp hy).2 (hD (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, fun h1 h2 => hbad ⟨h1,h2⟩⟩))
    dsimp [a] at hn
    have := card_filter_le S (miss x)
    omega
  have few y (hy : y ∈ S) : #((U \ A).filter fun x => miss x y) ≤ R k := by
    have hsub : ((U \ A).filter fun x => miss x y) ⊆
        insert y ((U.erase y).filter fun x => c {y,x} = !b) := by
      intro x hx
      obtain ⟨hh, hc⟩ := mem_filter.mp hx
      by_cases he : x = y
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (mem_filter.mpr
          ⟨mem_erase.mpr ⟨he, (mem_sdiff.mp hh).1⟩, Bool.eq_not_of_ne fun hh => hc ⟨he, hh⟩⟩)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (hdeg y (hSU hy)))
  have htotal : #(U \ A) * k ≤ 128 * R k * k := calc
    _ = ∑ _x ∈ U \ A, k := by simp
    _ ≤ ∑ x ∈ U \ A, 128 * (S.filter (miss x)).card := sum_le_sum many
    _ = 128 * ∑ y ∈ S, #((U \ A).filter fun x => miss x y) := by
      rw [← mul_sum]
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ 128 * ∑ _y ∈ S, R k := Nat.mul_le_mul_left _ (sum_le_sum few)
    _ = 128 * R k * S.card := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hSk
  have hrest := le_of_mul_le_mul_right htotal (by omega)
  have hcard : U.card ≤ #(U \ A) + A.card := by
    have hsub : U ⊆ U \ A ∪ A := by
      intro x hx
      by_cases he : x ∈ A <;> simp [he, hx]
    exact (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- Eventual upper comparison for consecutive diagonal Ramsey numbers. -/
theorem eventually_R_upper : ∀ᶠ k in atTop, R (k+1) ≤ 260 * R k := by
  filter_upwards [eventually_ge_atTop 128, eventual_geometric 1 (by norm_num)] with k hk hr
  rw [one_mul] at hr
  by_contra! h
  obtain ⟨c,hc⟩ := not_forces_iff.mp (not_forces_of_lt_R h)
  have hp : 0 < 260 * R k := by have := self_le_R k; omega
  let v : Fin (260 * R k) := ⟨0,hp⟩
  let nbr (b : Bool) := (univ.erase v).filter fun u => c {v,u} = b
  have large : ∃ b, 129 * R k < (nbr b).card := by
    have he := Diagonal.card_false_true_split c univ (mem_univ v)
    rw [card_univ, Fintype.card_fin] at he
    by_contra! hh
    have h₁ := hh true
    have h₂ := hh false
    dsimp [nbr] at h₁ h₂
    omega
  obtain ⟨b,hb⟩ := large
  obtain ⟨x, hx, hd⟩ := large_opposite_degree hc hk hr b (nbr b) hb
  obtain ⟨S, hS, hs, a, hsa⟩ := solid_of_large k c _ hd
  have extend : ∃ y ∉ S, ∀ z ∈ S, c {y,z} = a := by
    by_cases ha : a = b
    · subst a
      have hsub : S ⊆ nbr b := hS.trans ((filter_subset _ _).trans (erase_subset _ _))
      exact ⟨v, fun hv => (mem_erase.mp (mem_filter.mp (hsub hv)).1).1 rfl,
        fun _ hz => (mem_filter.mp (hsub hz)).2⟩
    · rw [Bool.eq_not_of_ne ha]
      exact ⟨x, fun hy => (mem_erase.mp (mem_filter.mp (hS hy)).1).1 rfl,
        fun _ hz => (mem_filter.mp (hS hz)).2⟩
  obtain ⟨y,hy,hsy⟩ := extend
  have hu := hc a _ (hsa.insert hsy)
  rw [card_insert_of_notMem hy, hs] at hu
  omega

/-- For any fixed threshold below √2 and above 1, a positive fraction of
the first `n` jumps exceed that threshold, for all sufficiently large `n`. -/
theorem positive_density_jumps (a : ℝ) (ha : 1 ≤ a) (ha' : a < Real.sqrt 2) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in atTop,
      n < d * #{k ∈ range n | a < (R (k+1) : ℝ) / (R k : ℝ)} := by
  let p (k : ℕ) := a < (R (k+1) : ℝ) / (R k : ℝ)
  let _ : DecidablePred p := fun k => inferInstanceAs (Decidable (a < (R (k+1) : ℝ) / (R k : ℝ)))
  let A (n : ℕ) := (range n).filter p
  have hpos : 0 < a := by linarith
  have hq : 1 < Real.sqrt 2 / a := (one_lt_div hpos).mpr ha'
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (260:ℝ) hq
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun he => by norm_num [he] at hd
  refine ⟨d, hdpos, ?_⟩
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (eventually_R_upper.and (eventually_ge_atTop 1))
  have bound (k : ℕ) (hk : k₀ ≤ k) : (R k : ℝ) ≤ (R k₀ : ℝ) * a^k * 260^(A k).card := by
    induction k, hk using Nat.le_induction with
    | base =>
      exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    | succ k hk ih =>
      have hp : (0:ℝ) < R k := by
        exact_mod_cast (show 0 < R k from (hk₀ k hk).2.trans (self_le_R _))
      have he : k ∉ A k := by simp [A]
      by_cases h : p k
      · have hr : (R (k+1) : ℝ) ≤ 260 * R k := by exact_mod_cast (hk₀ k hk).1
        have hA : A (k+1) = insert k (A k) := by unfold A; rw [range_add_one, filter_insert, if_pos h]
        rw [hA, card_insert_of_notMem he, pow_succ, pow_succ]
        calc
          _ ≤ 260 * (R k : ℝ) := hr
          _ ≤ 260 * (R k₀ * a^k * 260^(A k).card : ℝ) := by gcongr
          _ ≤ 260 * (R k₀ * a^k * 260^(A k).card : ℝ) * a := le_mul_of_one_le_right (by positivity) ha
          _ = _ := by ring
      · have hr : (R (k+1) : ℝ) ≤ a * R k := (div_le_iff₀ hp).mp (le_of_not_gt h)
        have hA : A (k+1) = A k := by unfold A; rw [range_add_one, filter_insert, if_neg h]
        rw [hA, pow_succ]
        calc
          _ ≤ a * R k := hr
          _ ≤ a * (R k₀ * a^k * 260^(A k).card : ℝ) := by gcongr
          _ = _ := by ring
  filter_upwards [eventually_ge_atTop k₀, eventual_geometric (R k₀) (by positivity)] with n hn hr
  change n < d * (A n).card
  by_contra! he
  have hpow : (260:ℝ) ^ (A n).card ≤ (Real.sqrt 2 / a)^n := calc
    _ ≤ ((Real.sqrt 2 / a)^d) ^ (A n).card := pow_le_pow_left₀ (by norm_num) hd.le _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hq.le he
  apply hr.not_ge
  calc
    _ ≤ _ := bound n hn
    _ ≤ R k₀ * a^n * (Real.sqrt 2 / a)^n := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hpos.ne']

end Erdos812
