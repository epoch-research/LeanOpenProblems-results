import Submission.E713.FanEquality

/-! # Disjoint blocks from saturated two-paths

A block has five members and nearly `h` common neighbors. The certificate
in `Block` ensures two overlapping candidates are equal: their two common
neighborhoods meet in a large set inside the neighborhood of the shared
member. Some pair in this intersection has exactly five witnesses.
-/
namespace E713.Fan
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def kernel (C : Finset V) := univ.filter fun a => ∀ x ∈ C, G.Adj x a
@[simp] theorem mem_kernel {G : SimpleGraph V} {C : Finset V} {a : V} : a ∈ kernel G C ↔ ∀ x ∈ C, G.Adj x a := by simp [kernel]
theorem kernel_sub {x : V} {C : Finset V} (hx : x ∈ C) : kernel G C ⊆ N G x := fun _ h => (G.mem_neighborFinset _ _).mpr (mem_kernel.mp h x hx)

def Clean (k : ℕ) (x : V) := ∀ P ⊆ N G x, k < P.card → ∃ a ∈ P, ∃ b ∈ P, w G a b = 5

structure Block (h k : ℕ) (C : Finset V) : Prop where
  small : 5*k < h
  five : C.card = 5
  large : h ≤ (kernel G C).card + 2*k
  witness : ∃ x ∈ C, Clean G k x

noncomputable def blocks (h k : ℕ) := univ.filter (Block G h k)
abbrev Base (h k : ℕ) := ↥(blocks G h k)
@[simp] theorem mem_blocks {h k : ℕ} {C : Finset V} : C ∈ blocks G h k ↔ Block G h k C := by simp [blocks]

theorem block_eq {h k : ℕ} (cap : ∀ x, G.degree x ≤ h) {C D : Finset V} (c : Block G h k C) (d : Block G h k D)
    {y : V} (hy : y ∈ C) (hy' : y ∈ D) : C = D := by
  let P := kernel G C ∩ kernel G D
  have u : (kernel G C ∪ kernel G D).card ≤ h := (card_le_card (union_subset (kernel_sub G hy) (kernel_sub G hy'))).trans (cap y)
  have ci := card_union_add_card_inter (kernel G C) (kernel G D)
  have hp : k < P.card := by dsimp [P]; have := c.small; have := c.large; have := d.large; omega
  obtain ⟨x,hx,hcl⟩ := c.witness
  obtain ⟨a,ha,b,hb,he⟩ := hcl P (inter_subset_left.trans (kernel_sub G hx)) hp
  obtain ⟨hc₁,hd₁⟩ := mem_inter.mp ha; obtain ⟨hc₂,hd₂⟩ := mem_inter.mp hb
  have sub {S : Finset V} (s₁ : a ∈ kernel G S) (s₂ : b ∈ kernel G S) : S ⊆ common G a b := fun z hz =>
    mem_common.mpr ⟨(mem_kernel.mp s₁ z hz).symm,(mem_kernel.mp s₂ z hz).symm⟩
  exact (eq_of_subset_of_card_le (sub hc₁ hc₂) (le_of_eq (he.trans c.five.symm))).trans
    (eq_of_subset_of_card_le (sub hd₁ hd₂) (le_of_eq (he.trans d.five.symm))).symm

theorem blocks_disjoint {h k : ℕ} (cap : ∀ x, G.degree x ≤ h) :
    ((blocks G h k : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  intro C hc D hd ne; exact disjoint_left.mpr fun _ hx hy => ne (block_eq G cap ((mem_blocks G).mp hc) ((mem_blocks G).mp hd) hx hy)

noncomputable def covered (h k : ℕ) := (blocks G h k).biUnion id
noncomputable def uncovered (h k : ℕ) := univ \ covered G h k

theorem coverage_size {h k : ℕ} (cap : ∀ x, G.degree x ≤ h) :
    5*Fintype.card (Base G h k) + (uncovered G h k).card = Fintype.card V := by
  have eq : (covered G h k).card = 5*Fintype.card (Base G h k) := by
    rw [covered,card_biUnion (blocks_disjoint G cap)]
    calc
      _ = ∑ _ ∈ blocks G h k, 5 := sum_congr rfl (fun _ hi => ((mem_blocks G).mp hi).five)
      _ = _ := by simp only [Base,Fintype.card_coe,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm 5]
  rw [← eq,uncovered,card_sdiff_of_subset (subset_univ _)]; simpa using Nat.add_sub_of_le (card_le_univ (covered G h k))

private theorem bad_counts (A : Finset V) (L : ℕ) (x a : V) : bad G A L x a =
    ((N G x).filter fun b => ¬(T G A L x a = 5 ∧ common G a b = slots G A L x a)).card := by
  by_cases e : T G A L x a = 5 <;> simp [bad,mismatch,e]

private theorem clean_of_bad {A : Finset V} {L k : ℕ} {x : V} (hh : badAt G A L x ≤ k^2) : Clean G k x := by
  intro P sub hp; by_contra! hn
  have low (a : V) (ha : a ∈ P) : P.card ≤ bad G A L x a := by
    rw [bad_counts]; apply card_le_card
    intro b hb; exact mem_filter.mpr ⟨sub hb,fun ⟨he,hc⟩ => hn a ha b hb ((congrArg card hc).trans he)⟩
  have lo := (sum_le_sum low).trans (sum_le_sum_of_subset (f := bad G A L x) sub)
  simp only [sum_const,nsmul_eq_mul] at lo
  have hgt := Nat.mul_self_lt_mul_self hp
  change (∑ a ∈ N G x, bad G A L x a) ≤ _ at hh
  change P.card * P.card ≤ ∑ a ∈ N G x, bad G A L x a at lo
  rw [sq] at hh; omega

/-- Every center with small local error and near-maximum degree belongs to
one of the certified blocks. -/
theorem good_covered {A : Finset V} {L h k : ℕ} {x : V} (hk : 5*k<h) (hd : h ≤ G.degree x + k)
    (hh : badAt G A L x ≤ k^2) : x ∈ covered G h k := by
  have dgt : k < G.degree x := by omega
  obtain ⟨a,ha,hle⟩ : ∃ a ∈ N G x, bad G A L x a ≤ k := by
    by_contra! hn
    have h₁ := sum_le_sum (s := N G x) (f := fun _ => k+1) (g := bad G A L x) (fun a ha => hn a ha)
    simp only [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree] at h₁
    change (∑ a ∈ N G x, bad G A L x a) ≤ _ at hh
    nlinarith only [Nat.mul_le_mul_right (k+1) dgt,h₁,hh]
  let C := slots G A L x a
  have he : T G A L x a = 5 := by by_contra ne; simp [bad,ne] at hle; omega
  let S := (N G x) \ mismatch G A L x a
  have sub : S ⊆ kernel G C := by
    intro b hb; obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
    have eq : common G a b = C := by by_contra ne; exact hn (mem_filter.mpr ⟨hb,ne⟩)
    exact mem_kernel.mpr fun z hz => ((mem_common.mp (eq ▸ hz)).2).symm
  have hS : S.card + (mismatch G A L x a).card = G.degree x := card_sdiff_add_card_eq_card (filter_subset ..)
  have hsc := card_le_card sub
  have hc : x ∈ C := mem_insert_self ..
  have candidate : Block G h k C := ⟨hk,he,by simp only [bad,if_pos he] at hle; omega,⟨x,hc,clean_of_bad G hh⟩⟩
  exact mem_biUnion.mpr ⟨C,(mem_blocks G).mpr candidate,hc⟩

/-- Quantitative count of uncovered vertices for a fixed tolerance. -/
theorem uncovered_bound {A : Finset V} {L h k : ℕ} (hk : 5*k<h) :
    ((uncovered G h k).card : ℝ)*k^2 ≤ variance G h + badTotal G A L := by
  let S := uncovered G h k
  have point (x : V) (hx : x ∈ S) : (k:ℝ)^2 ≤ (G.degree x - (h:ℝ))^2 + badAt G A L x := by
    have hn := (mem_sdiff.mp hx).2
    by_cases hh : badAt G A L x ≤ k^2
    · have lo : G.degree x+k < h := lt_of_not_ge (fun hd => hn (good_covered G hk hd hh))
      have lo' : (G.degree x:ℝ) + k < h := by exact_mod_cast lo
      have := sq_le_sq₀ (Nat.cast_nonneg k) (show 0 ≤ (h:ℝ)-G.degree x by linarith [Nat.cast_nonneg (α := ℝ) k])
      nlinarith only [this.mpr (by linarith), Nat.cast_nonneg (α := ℝ) (badAt G A L x)]
    · have hi : (k:ℝ)^2 ≤ badAt G A L x := by exact_mod_cast (le_of_lt (lt_of_not_ge hh))
      linarith only [hi,sq_nonneg ((G.degree x:ℝ)-h)]
  have tot := (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  simpa only [S,sum_const,nsmul_eq_mul,sum_add_distrib,badTotal,Nat.cast_sum,variance] using tot
end E713.Fan
