import Submission.ExtractFanRectangle

namespace E571.Extracting
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (Z : Finset W)

/-- Number of unrestricted walks to the pool. -/
def ways : ℕ → W → ℕ
  | 0, x => if x ∈ Z then 1 else 0
  | h+1, x => ∑ y ∈ G.neighborFinset x, ways h y

/-- At every step one can choose among `K` distinct viable neighbors, and all
viable depth-zero vertices belong to the target pool. -/
def Viable (K : ℕ) : ℕ → W → Prop
  | 0, x => x ∈ Z
  | h+1, x => K ≤ ((G.neighborFinset x).filter (Viable K h)).card

/-- Counting all continuations is an upper bound for any family of distinct simple paths. -/
theorem card_le_ways (h : ℕ) (x : W) (s : Finset (Vec W h))
    (hs : ∀ p ∈ s, IsPath G p ∧ p 0 = x ∧ p (Fin.last h) ∈ Z) :
    s.card ≤ ways G Z h x := by
  induction h generalizing x with
  | zero =>
    by_cases hx : x ∈ Z
    · rw [ways,if_pos hx]
      apply card_le_one.mpr
      intro p hp q hq; funext i; rw [show i = 0 by apply Fin.ext; have := i.isLt; change i.val = 0; omega]
      exact (hs p hp).2.1.trans (hs q hq).2.1.symm
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => hx (by
        have h := hs p hp; simpa [h.2.1] using h.2.2)
      simp [he]
  | succ h ih =>
    let step (p : Vec W (h+1)) := p (0 : Fin (h+1)).succ
    let tail (p : Vec W (h+1)) : Vec W h := fun i => p i.succ
    have hmap : Set.MapsTo step ↑s ↑(G.neighborFinset x) := by
      intro p hp
      apply (G.mem_neighborFinset ..).mpr
      rw [← (hs p hp).2.1]; exact (hs p hp).1.2 0
    rw [card_eq_sum_card_fiberwise hmap, ways]
    apply sum_le_sum
    intro y _
    let F := s.filter fun p => step p = y
    have hi : Set.InjOn tail ↑F := by
      intro p hp q hq eq; funext j; induction j using Fin.cases with
      | zero => exact (hs p (mem_filter.mp hp).1).2.1.trans (hs q (mem_filter.mp hq).1).2.1.symm
      | succ j => exact congrFun eq j
    change F.card ≤ _
    rw [← card_image_of_injOn hi]
    apply ih; intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hps := hs p hp
    exact ⟨⟨hps.1.1.comp (Fin.succ_injective _),fun i => hps.1.2 i.succ⟩,he,hps.2.2⟩

/-- Distinct rich witnesses at one pair are distinguished by their internal vertex
at position one. Witnesses for different columns have different endpoints. -/
theorem rich_ways {l M : ℕ} (hl : 2 ≤ l) (x : W) (hr : ∀ y ∈ Z, Rich G l M x y) :
    M * Z.card ≤ ways G Z l x := by
  let s := univ.filter fun p : Vec W l => IsPath G p ∧ p 0 = x ∧ p (Fin.last l) ∈ Z
  have hs (p) (hp : p ∈ s) := (mem_filter.mp hp).2
  apply le_trans _ (card_le_ways G Z l x s hs)
  apply mul_card_image_le_card_of_maps_to (f := fun p : Vec W l => p (Fin.last l)) (fun p hp => (hs p hp).2.2)
  intro y hy
  obtain ⟨f,hf,hdis⟩ := hr y hy
  let i : Fin (l+1) := ⟨1,by omega⟩
  have hi : i ≠ 0 := fun e => by have h := congrArg Fin.val e; change 1 = 0 at h; omega
  have hi' : i ≠ Fin.last l := fun e => by have h := congrArg Fin.val e; change 1 = l at h; omega
  have hinj : Function.Injective f := by
    intro a b eq; by_contra hn; exact hdis a b hn i i hi hi' (congrFun eq i)
  calc
    M = (univ : Finset (Fin M)).card := by simp
    _ ≤ _ := by
      apply card_le_card_of_injOn f _ hinj.injOn
      intro a _
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hf a).1,(hf a).2.1,(hf a).2.2 ▸ hy⟩,(hf a).2.2⟩

theorem ways_upper {D : ℕ} (hD : ∀ w, G.degree w ≤ D) (h : ℕ) (x : W) :
    ways G Z h x ≤ D^h := by
  induction h generalizing x with
  | zero => simp only [ways,pow_zero]; split <;> omega
  | succ h ih =>
    calc
      _ ≤ ∑ _y ∈ G.neighborFinset x, D^h := sum_le_sum fun y _ => ih y
      _ = G.degree x * D^h := by simp
      _ ≤ D * D^h := Nat.mul_le_mul_right _ (hD x)
      _ = _ := by rw [pow_succ']

/-- A nonviable vertex loses a power of the degree in the walk count. The
factor of `D` on the left makes the depth-zero induction case uniform. -/
theorem ways_of_not_viable {D : ℕ} (hD : ∀ w, G.degree w ≤ D) (K h : ℕ) (x : W)
    (hn : ¬Viable G Z K h x) : D * ways G Z h x ≤ h*K*D^h := by
  induction h generalizing x with
  | zero => change x ∉ Z at hn; simp [ways,hn]
  | succ h ih =>
    let N := G.neighborFinset x
    let P := Viable G Z K h
    have hk : (N.filter P).card ≤ K := (Nat.lt_of_not_ge hn).le
    have hN : N.card ≤ D := hD x
    calc
      D * ways G Z (h+1) x = ∑ y ∈ N, D * ways G Z h y := by rw [ways,mul_sum]
      _ ≤ (N.filter P).card * (D*D^h) + N.card * (h*K*D^h) :=
        split_sum_bound N P _ _ _ (fun y _ _ => Nat.mul_le_mul_left _ (ways_upper G Z hD h y)) (fun y _ hb => ih y hb)
      _ ≤ K * (D*D^h) + D * (h*K*D^h) := Nat.add_le_add (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul_right _ hN)
      _ = _ := by rw [pow_succ]; ring

end
end E571.Extracting
