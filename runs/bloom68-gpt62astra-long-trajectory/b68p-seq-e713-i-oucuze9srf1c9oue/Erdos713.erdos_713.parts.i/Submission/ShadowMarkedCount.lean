import Submission.ShadowMomentSampling
import Submission.ShadowLiftAPI

namespace Shadow713.Marked
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

/-- A uniform fibre bound, with a possibly proper finite set of codes. -/
theorem by_fibres {X Y : Type*} (A : Finset X) (B : Finset Y) (f : X → Y) (n : ℕ)
    (hf : ∀ a ∈ A, f a ∈ B) (hc : ∀ b ∈ B, (A.filter fun a ↦ f a = b).card ≤ n) : A.card ≤ B.card*n := by
  rw [card_eq_sum_card_fiberwise hf]; exact (sum_le_sum hc).trans_eq (by simp)

theorem by_cover {X Y : Type*} (A : Finset X) (B : Finset Y) (F : Y → Finset X) (n : ℕ)
    (hf : ∀ a ∈ A, ∃ b ∈ B, a ∈ F b) (hc : ∀ b ∈ B, (F b).card ≤ n) : A.card ≤ B.card*n :=
  (card_le_card fun a ha ↦ mem_biUnion.mpr (hf a ha)).trans (card_biUnion_le_card_mul B F n hc)

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def nbr (G : SimpleGraph V) (x : V) := univ.filter (G.Adj x)
@[simp] theorem mem_nbr (x y : V) : y ∈ nbr G x ↔ G.Adj x y := by simp [nbr]
@[simp] theorem card_nbr (x : V) : (nbr G x).card = deg G x := rfl

def ball₂ (G : SimpleGraph V) (x : V) := (nbr G x).biUnion (nbr G)

theorem mem_ball₂ {x y h : V} (hx : G.Adj x h) (hy : G.Adj y h) : y ∈ ball₂ G x :=
  mem_biUnion.mpr ⟨h,(mem_nbr ..).mpr hx,(mem_nbr ..).mpr hy.symm⟩

theorem ball₂_card {d : ℕ} (hd : ∀ v, deg G v ≤ d) (x : V) : (ball₂ G x).card ≤ d^2 := by
  exact (card_biUnion_le_card_mul _ _ d fun h _ ↦ hd h).trans (by rw [card_nbr,sq]; gcongr; exact hd x)

/-- Bad paths retain their two internal labels. -/
def tailPaths (G : SimpleGraph V) (s : ℕ) (p : V × V) := if s < P3 G p.1 p.2 then paths3 G p.1 p.2 else ∅

def heavy (G : SimpleGraph V) (s : ℕ) := univ.sigma (tailPaths G s)

theorem heavy_card (s : ℕ) : (heavy G s).card = tail3 G s := by
  rw [heavy,card_sigma,Fintype.sum_prod_type]; unfold tail3
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  dsimp [tailPaths]; split <;> simp [P3]

theorem mem_paths3 {a i j b : V} : (i,j) ∈ paths3 G a b ↔ Path3 G a i j b := by simp [paths3]

theorem mem_heavy {a i j b : V} {s : ℕ} (hp : Path3 G a i j b) (hs : s < P3 G a b) :
    ⟨(a,b),(i,j)⟩ ∈ heavy G s := by simp [heavy,tailPaths,hs,mem_paths3.mpr hp]

/-- Encode a partial record by two keys. For fixed first key only the
specified second codes are available, each with bounded completions. -/
theorem two_keys {A X Y : Type*} (S : Finset A) (U : Finset X) (W : X → Finset Y)
    (f : A → X) (g : A → Y) {m n : ℕ}
    (h : ∀ a ∈ S, f a ∈ U ∧ g a ∈ W (f a)) (hw : ∀ x ∈ U, (W x).card ≤ m)
    (hc : ∀ x y, (S.filter (fun a ↦ f a = x ∧ g a = y)).card ≤ n) : S.card ≤ U.card * (m*n) := by
  apply by_fibres S U f _ (fun a ha ↦ (h a ha).1); intro x hx
  refine (by_fibres _ (W x) g n ?_ ?_).trans (Nat.mul_le_mul_right n (hw x hx))
  · intro a ha; obtain ⟨hm,he⟩ := mem_filter.mp ha; exact he ▸ (h a hm).2
  · intro y _; simpa only [filter_filter] using hc x y

end
end Shadow713.Marked
