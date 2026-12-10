import FormalConjecturesUtil

/-! # Balanced discrete grids with disjoint supporting real intervals -/
noncomputable section
open Finset
namespace Erdos104.RankGrid

/-- Closed disjoint coordinate intervals supporting at most `b` of the labels. -/
structure Axis (A : Finset ℝ) (b : ℕ) where
  I : Finset ℕ
  bin : ℝ → ℕ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  card_le : I.card ≤ A.card/b+1
  small : ∀i∈I,(A.filter fun x => bin x=i).card≤b
  index : ∀x∈A,bin x∈I
  supports : ∀x∈A,x∈Set.Icc (lo (bin x)) (hi (bin x))
  unique_bin : ∀ {i}, i∈I → ∀ {j}, j∈I → ∀ {x}, x∈Set.Icc (lo i) (hi i) → x∈Set.Icc (lo j) (hi j) → i=j

def rank (A : Finset ℝ) (x : ℝ) := (A.filter (·<x)).card

private lemma rank_mono (A : Finset ℝ) : Monotone (rank A) := by
  intro x y h; apply card_le_card; exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,((mem_filter.mp ha).2.trans_le h)⟩

private lemma rank_inj (A : Finset ℝ) : Set.InjOn (rank A) A := by
  have h : StrictMonoOn (rank A) A := by
    intro x hx y hy hxy; apply card_lt_card; apply ssubset_iff_subset_ne.mpr
    refine ⟨fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hxy⟩,?_⟩
    intro e; have hh : x∈A.filter (· < y) := mem_filter.mpr ⟨hx,hxy⟩; rw [← e] at hh; exact ((mem_filter.mp hh).2.false)
  exact h.injOn

def partition (A : Finset ℝ) (b : ℕ) (hb : 0<b) : Axis A b := by
  classical
  let bin (x : ℝ) := rank A x/b
  let I := A.image bin
  let Q (i : ℕ) := A.filter (bin · = i)
  have hne {i} (hi : i∈I) : (Q i).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi; exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  let lo i := if h : (Q i).Nonempty then (Q i).min' h else 0
  let hi i := if h : (Q i).Nonempty then (Q i).max' h else 0
  have hl {i} (h:i∈I) : lo i ∈ Q i := by simp only [lo,dif_pos (hne h)]; exact min'_mem _ _
  have hu {i} (h:i∈I) : hi i ∈ Q i := by simp only [hi,dif_pos (hne h)]; exact max'_mem _ _
  have hm : Monotone bin := fun _ _ h => Nat.div_le_div_right (rank_mono A h)
  refine ⟨I,bin,lo,hi,?_,?_,fun _ hx => mem_image_of_mem _ hx,?_,?_⟩
  · rw [←card_range (A.card/b+1)]; apply card_le_card
    intro i h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le ..)))
  · intro i h; rw [←card_range b]; apply card_le_card_of_injOn (fun x => rank A x % b)
    · intro x hx; exact mem_range.mpr (Nat.mod_lt _ hb)
    · intro x hx y hy he; obtain ⟨hx,hX⟩ := mem_filter.mp hx; obtain ⟨hy,hY⟩ := mem_filter.mp hy
      have hd : rank A x/b=rank A y/b := hX.trans hY.symm
      dsimp only at he; apply rank_inj A hx hy; rw [← Nat.div_add_mod (rank A x) b,← Nat.div_add_mod (rank A y) b,he,hd]
  · intro x hx; have h := hne (mem_image_of_mem bin hx); have hx' : x∈Q (bin x) := mem_filter.mpr ⟨hx,rfl⟩
    simp only [lo,hi,dif_pos h,Set.mem_Icc]; exact ⟨min'_le _ _ hx',le_max' _ _ hx'⟩
  · intro i hI j hJ x hi' hj'
    have ha := hm (show lo i ≤ hi j from hi'.1.trans hj'.2)
    have he := hm (show lo j ≤ hi i from hj'.1.trans hi'.2)
    rw [(mem_filter.mp (hl hI)).2,(mem_filter.mp (hu hJ)).2] at ha
    rw [(mem_filter.mp (hl hJ)).2,(mem_filter.mp (hu hI)).2] at he
    exact ha.antisymm he

end Erdos104.RankGrid
