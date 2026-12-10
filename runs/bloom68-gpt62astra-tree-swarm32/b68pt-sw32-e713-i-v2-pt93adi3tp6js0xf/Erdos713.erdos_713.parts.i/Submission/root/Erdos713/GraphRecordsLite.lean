import Submission.Erdos713.Link

/-! Graph-derived rich pins and expected cost of a forbidden spectator on a mate. -/
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
namespace E713.Fine
open Finset
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq W]

structure Records (ι : V ↪ W) (D: SimpleGraph V) (G: SimpleGraph W) (q:ℕ) where
  link : ∀ x u,D.Adj x u → LinkConfig G q (ι x) (ι u)
  pin : V → V → Finset W
  inL : ∀ x u (h:D.Adj x u) i,(link x u h).left i∈pin x u
  inR : ∀ x u (h:D.Adj x u) i,(link x u h).right i∈pin x u
  width : ∀ x u,(pin x u).card≤2*q
  localize : ∀ x u w,w∈pin x u→G.Adj (ι x) w ∨ G.Adj (ι u) w

def makeRecords (ι : V ↪ W) (D:SimpleGraph V) (G:SimpleGraph W) (q:ℕ) (big:∀x u,D.Adj x u→HasLink G q (ι x) (ι u)) :
    Records ι D G q := by
  let M (x u : V) (h:D.Adj x u) := Classical.choice (big x u h)
  let pin x u := if h : D.Adj x u then univ.image (M x u h).left ∪ univ.image (M x u h).right else ∅
  refine ⟨M,pin,?_,?_,?_,?_⟩
  · intro x u h i; simp [pin,dif_pos h]
  · intro x u h i; simp [pin,dif_pos h]
  · intro x u; dsimp only [pin]; split
    · rename_i h; trans (univ.image (M x u h).left).card + (univ.image (M x u h).right).card
      · exact card_union_le _ _
      · have hL : (univ.image (M x u h).left).card ≤ q := by simpa using card_image_le (s := (univ : Finset (Fin q))) (f := (M x u h).left)
        have hR : (univ.image (M x u h).right).card ≤ q := by simpa using card_image_le (s := (univ : Finset (Fin q))) (f := (M x u h).right)
        omega
    · simp
  · intro x u w; dsimp only [pin]; split
    · rename_i h; intro hw; rcases mem_union.mp hw with hl|hr
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hl; exact .inl ((M x u h).ax i)
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hr; exact .inr ((M x u h).ay i)
    · simp

noncomputable def certBadMates (D : SimpleGraph V) (pin : V→V→Finset W) (near : W→Finset V) (u x:V) :=
  (D.neighborFinset u).filter (fun z=>∃ w∈pin u z,x∈near w)

/-- Counting bad mates over every spectator role vertex. -/
lemma total_badMates (D:SimpleGraph V) (pin : V→V→Finset W) (near : W→Finset V) {ℓ B:ℕ}
    (hp : ∀x u,(pin x u).card≤ℓ) (hn : ∀w,(near w).card≤B) (a:V) :
    ∑x, (certBadMates D pin near a x).card ≤ D.degree a * (ℓ*B) := by
  have h1 (u:V) : (∑x:V, if ∃w∈pin a u,x∈near w then 1 else (0:ℕ)) ≤ ℓ*B := by
    rw [Finset.sum_boole]
    have he : Finset.univ.filter (fun x:V=>∃w∈pin a u,x∈near w) = (pin a u).biUnion near := by
      apply ext; intro v; constructor
      · intro hv; exact mem_biUnion.mpr (mem_filter.mp hv).2
      · intro hv; exact mem_filter.mpr ⟨mem_univ _,mem_biUnion.mp hv⟩
    rw [he]; apply card_biUnion_le.trans
    calc
      _ ≤ ∑_w∈pin a u,B := sum_le_sum fun w _=>hn w
      _ ≤ _ := by simpa using Nat.mul_le_mul_right B (hp a u)
  calc
    _ = ∑x:V,∑u∈D.neighborFinset a, if ∃w∈pin a u,x∈near w then 1 else 0 :=
      sum_congr rfl fun x _=>Finset.card_filter ..
    _ = ∑u∈D.neighborFinset a, ∑x:V, if ∃w∈pin a u,x∈near w then 1 else 0 := sum_comm
    _ ≤ ∑_u∈D.neighborFinset a,ℓ*B := sum_le_sum fun u _=>h1 u
    _ = _ := by simp

lemma mean_badMates (D:SimpleGraph V) (pin : V→V→Finset W) (near : W→Finset V) {ℓ B:ℕ}
    (hp : ∀x u,(pin x u).card≤ℓ) (hn : ∀w,(near w).card≤B) {Δ:ℝ} (hΔ : 0<Δ) (hmax : ∀ a,(D.degree a:ℝ)≤Δ) (a:V) :
    (𝔼 x : V,  (certBadMates D pin near a x).card / Δ) ≤ ((ℓ*B:ℕ):ℝ) / Fintype.card V := by
  rw [Fintype.expect_eq_sum_div_card,←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); apply (div_le_iff₀ hΔ).mpr
  calc
    _ ≤ ((D.degree a * (ℓ*B):ℕ):ℝ) := by exact_mod_cast total_badMates D pin near hp hn a
    _ ≤ _ := by rw [Nat.cast_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (hmax a) (Nat.cast_nonneg _)

end
end E713.Fine
