import Submission.EGOuterBase

/-! # The filtration by original degree

`high i` is the tail of bands starting at `i`. Splitting its induced graph
exposes two disjoint batches and the induced graph on `high (i+1)`.
Counting by stars costs only the size of the *low* shore in a far batch.
-/
namespace EG.Outer.Bands
open Thin Finset

def D (i : ℕ) : ℕ := 2^(50*2^i)
def K (i : ℕ) : ℕ := 2^(i+8)

theorem D_succ (i : ℕ) : D (i+1) = D i ^ 2 := by
  simp only [D, pow_succ (2:ℕ) i, ← pow_mul, Nat.mul_assoc]

theorem D_two (i : ℕ) : D (i+2) = D i ^ 4 := by
  rw [D_succ (i+1), D_succ i, ← pow_mul]

theorem D_min (i : ℕ) : 2^50 ≤ D i := by
  apply Nat.pow_le_pow_right (by decide)
  have : 0 < (2:ℕ)^i := by positivity
  omega

theorem D_le_succ (i : ℕ) : D i ≤ D (i+1) := by
  rw [D_succ]; exact Nat.le_self_pow (by decide) _

theorem index_lt_D (i : ℕ) : i < D i := by
  apply i.lt_two_pow_self.trans_le
  apply Nat.pow_le_pow_right (by decide)
  have := i.lt_two_pow_self
  omega

theorem K_succ (i : ℕ) : K (i+1) = 2*K i := by
  simp only [K, show i+1+8 = i+8+1 by omega, pow_succ, Nat.mul_comm]

theorem K_pos (i : ℕ) : 1 ≤ K i := Nat.one_le_two_pow

theorem scale (i : ℕ) : 4096*K i ^ 2 ≤ D i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [K_succ, D_succ]
    calc 4096*(2*K i)^2 = 4*(4096*K i^2) := by ring
         _ ≤ D i * D i := Nat.mul_le_mul ((by decide : 4 ≤ 2^50).trans (D_min i)) ih
         _ = _ := (sq _).symm

theorem K_le_sqrt (i : ℕ) : K i ≤ (D i).sqrt := by
  apply Nat.le_sqrt'.mpr
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4096)).trans (scale i)

variable {V : Type*} [DecidableEq V]

def high (S : Finset V) (h : V → ℕ) (i : ℕ) := S.filter fun v ↦ D i ≤ h v

def band (S : Finset V) (h : V → ℕ) (i : ℕ) := high S h i \ high S h (i+1)

def nearSupport (S : Finset V) (h : V → ℕ) (i : ℕ) := band S h i ∪ band S h (i+1)

omit [DecidableEq V] in
theorem high_sub (S : Finset V) (h : V → ℕ) (i : ℕ) : high S h i ⊆ S := filter_subset ..

omit [DecidableEq V] in
theorem nested (S : Finset V) (h : V → ℕ) (i : ℕ) : high S h (i+1) ⊆ high S h i := by
  intro v hv; obtain ⟨hs,hd⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hs,(D_le_succ i).trans hd⟩

theorem band_high (S : Finset V) (h : V → ℕ) (i : ℕ) : band S h i ∪ high S h (i+1) = high S h i :=
  sdiff_union_of_subset (nested S h i)

theorem band_card (S : Finset V) (h : V → ℕ) (i : ℕ) :
    (band S h i).card + (high S h (i+1)).card = (high S h i).card :=
  card_sdiff_add_card_eq_card (nested S h i)

theorem band_upper {S : Finset V} {h : V → ℕ} {i : ℕ} {v : V} (hv : v ∈ band S h i) : h v < D (i+1) := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
  exact lt_of_not_ge fun b ↦ hb (mem_filter.mpr ⟨high_sub S h i ha,b⟩)

theorem support_sub (S : Finset V) (h : V → ℕ) (i : ℕ) : nearSupport S h i ⊆ high S h i :=
  union_subset sdiff_subset (sdiff_subset.trans (nested S h i))

theorem support_upper {S : Finset V} {h : V → ℕ} {i : ℕ} {v : V} (hv : v ∈ nearSupport S h i) : h v ≤ D i ^ 4 := by
  rw [← D_two]; rcases mem_union.mp hv with hx|hx
  · exact (band_upper hx).le.trans (D_le_succ (i+1))
  · exact (band_upper hx).le

abbrev tailEdges (S : Finset V) (h : V → ℕ) (H : Edges V) (i : ℕ) := inside H (high S h i)
abbrev nearEdges (S : Finset V) (h : V → ℕ) (H : Edges V) (i : ℕ) := cross H (band S h i) (nearSupport S h i)
abbrev farEdges (S : Finset V) (h : V → ℕ) (H : Edges V) (i : ℕ) := cross H (band S h i) (high S h (i+2))

theorem tail_split (S : Finset V) (h : V → ℕ) (H : Edges V) (i : ℕ) : tailEdges S h H i =
    nearEdges S h H i ∪ (farEdges S h H i ∪ tailEdges S h H (i+1)) := by
  have part (j : ℕ) (v : V) : v ∈ high S h j ↔ v ∈ band S h j ∨ v ∈ high S h (j+1) := by
    rw [← mem_union,band_high]
  apply edge_ext; intro x y
  have := part i x; have := part i y; have := part (i+1) x; have := part (i+1) y
  simp only [tailEdges,nearEdges,farEdges,mem_inside,mem_union,mem_cross,nearSupport]
  grind only

theorem tail_disj (S : Finset V) (h : V → ℕ) (H : Edges V) (i : ℕ) :
    Disjoint (nearEdges S h H i) (farEdges S h H i ∪ tailEdges S h H (i+1)) ∧
    Disjoint (farEdges S h H i) (tailEdges S h H (i+1)) := by
  have excl (v : V) : (v ∈ band S h i → v ∉ high S h (i+1)) ∧
      (v ∈ band S h i → v ∉ high S h (i+2)) ∧ (v ∈ band S h (i+1) → v ∉ high S h (i+2)) :=
    ⟨fun hv ↦ (mem_sdiff.mp hv).2,fun hv hh ↦ (mem_sdiff.mp hv).2 (nested S h (i+1) hh),fun hv ↦ (mem_sdiff.mp hv).2⟩
  constructor <;> apply disjoint_left.mpr <;> intro e <;> induction e using Sym2.inductionOn with
  | _ x y =>
    have := excl x; have := excl y
    simp only [tailEdges,nearEdges,farEdges,mem_inside,mem_union,mem_cross,nearSupport]; grind only

/-- Count edges touching a set `X` by the degrees on `X` alone. -/
theorem count_stars {S X : Finset V} {F H : Edges V} {d : ℕ} (sub : F ⊆ H) (ac : Across F X S)
    (bd : ∀ v ∈ X, (nbr H S v).card ≤ d) : F.card ≤ X.card*d := by
  have hs : F ⊆ X.biUnion (fun v ↦ cross H {v} S) := by
    apply edge_sub; intro x y he; rcases ac x y he with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact mem_biUnion.mpr ⟨x,hx, mem_cross.mpr ⟨sub he,Or.inl ⟨mem_singleton_self _,hy⟩⟩⟩
    · exact mem_biUnion.mpr ⟨y,hy, mem_cross.mpr ⟨sub he,Or.inr ⟨mem_singleton_self _,hx⟩⟩⟩
  calc F.card ≤ ∑ v ∈ X, (cross H {v} S).card := (card_le_card hs).trans card_biUnion_le
       _ ≤ ∑ _v ∈ X, d := sum_le_sum fun v hv ↦ (star_card H S v).le.trans (bd v hv)
       _ = _ := by simp

theorem far_card (S : Finset V) (H : Edges V) (i : ℕ) :
    let h := fun v ↦ (nbr H S v).card;
    (farEdges S h H i).card ≤ (band S h i).card * D i ^ 2 := by
  intro h
  apply count_stars (H := H) (S := S) (cross_sub ..)
  · intro x y he
    rcases across_cross H (band S h i) (high S h (i+2)) x y he with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact Or.inl ⟨hx,high_sub _ _ _ hy⟩
    · exact Or.inr ⟨high_sub _ _ _ hx,hy⟩
  · intro v hv; rw [← D_succ]; exact (band_upper hv).le

theorem low_card (S : Finset V) (H : Edges V) (hH : On H S) :
    let h := fun v ↦ (nbr H S v).card;
    (H \ tailEdges S h H 0).card ≤ 2^50*S.card := by
  intro h
  let X := S \ high S h 0
  have ac : Across (H \ tailEdges S h H 0) X S := by
    intro x y he; obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨hx,hy,_⟩ := hH _ _ he
    by_cases hx' : x ∈ high S h 0
    · exact Or.inr ⟨hx,mem_sdiff.mpr ⟨hy,fun hy' ↦ hn (mem_inside.mpr ⟨he,hx',hy'⟩)⟩⟩
    · exact Or.inl ⟨mem_sdiff.mpr ⟨hx,hx'⟩,hy⟩
  calc _ ≤ X.card * D 0 := count_stars sdiff_subset ac (fun v hv ↦ by
          obtain ⟨hs,hn⟩ := mem_sdiff.mp hv
          exact (lt_of_not_ge fun hd ↦ hn (mem_filter.mpr ⟨hs,hd⟩)).le)
       _ ≤ S.card * D 0 := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
       _ = _ := by rw [Nat.mul_comm]; rfl

end EG.Outer.Bands
