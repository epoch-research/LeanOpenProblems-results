import Submission.Line

/-!
# Counting rows of walks by their restrictions
-/
namespace Erdos571
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type} {s : Finset (ℕ → V)} {i j L D : ℕ}

theorem representatives {A B : Type} [DecidableEq B] (s : Finset A) (f : A → B) :
    ∃ t ⊆ s, Set.InjOn f ↑t ∧ #t = #(s.image f) := by
  let r := s.image f
  have hx (b : r) : ∃ x ∈ s, f x = b.val := mem_image.mp b.property
  choose g hgs hfg using hx
  have hg : Function.Injective g := by
    intro b b' h
    exact Subtype.ext ((hfg b).symm.trans ((congrArg f h).trans (hfg b')))
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact hgs b
  · intro x hx y hy h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b',_,rfl⟩ := mem_image.mp hy
    exact congrArg g (Subtype.ext ((hfg b).symm.trans (h.trans (hfg b'))))
  · rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe]

/-- Compress a family of rows to the window `[i,j]`: `t` contains one
representative per distinct window, and the factor lost is bounded by counting
families identical on that window. -/
theorem window (s : Finset (ℕ → V)) (i j : ℕ) {m b : ℕ}
    (h : ∀ t ⊆ s, ∀ p ∈ t,
      (∀ q ∈ t, ∀ a, i ≤ a → a ≤ j → q a = p a) → m * #t ≤ b) :
    ∃ t ⊆ s, Dist t i j ∧ m * #s ≤ b * #t := by
  let code (p : ℕ → V) := fun k : {a : ℕ // i ≤ a ∧ a ≤ j} => p k.val
  obtain ⟨t, ht, hinj, hcard⟩ := representatives s code
  refine ⟨t, ht, fun p hp q hq e => hinj hp hq (funext (fun k => e _ k.2.1 k.2.2)), ?_⟩
  rw [hcard, Nat.mul_comm b]
  refine count_fibers_mul code (fun p hp => mem_image_of_mem code hp) ?_
  intro c hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  refine h _ (filter_subset _ _) p (mem_filter.mpr ⟨hp,rfl⟩) ?_
  intro q hq a ai aj
  exact congrFun (mem_filter.mp hq).2 ⟨a,ai,aj⟩

theorem Dist.point {a : ℕ} (hd : Dist s a a) : Set.InjOn (fun p : ℕ → V => p a) ↑s := by
  intro p hp q hq e
  apply hd p hp q hq
  intro i hi hi'
  rwa [le_antisymm hi' hi]

theorem Dist.right (hd : Dist s i (j+1))
    {p : ℕ → V} (h : ∀ q ∈ s, ∀ a, i ≤ a → a ≤ j → q a = p a) :
    Set.InjOn (fun q : ℕ → V => q (j+1)) ↑s := by
  intro q hq r hr e
  apply hd _ hq _ hr
  intro a ai aj
  rcases eq_or_lt_of_le aj with rfl|ha
  · exact e
  · exact (h q hq a ai (Nat.le_of_lt_succ ha)).trans (h r hr a ai (Nat.le_of_lt_succ ha)).symm

theorem Dist.left (hd : Dist s i j)
    {p : ℕ → V} (h : ∀ q ∈ s, ∀ a, i+1 ≤ a → a ≤ j → q a = p a) :
    Set.InjOn (fun q : ℕ → V => q i) ↑s := by
  intro q hq r hr e
  apply hd _ hq _ hr
  intro a ai aj
  rcases eq_or_lt_of_le ai with rfl|ha
  · exact e
  · exact (h q hq a ha aj).trans (h r hr a ha aj).symm

variable [Fintype V] {G : SimpleGraph V}

theorem shrink_right (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p)
    (hd : Dist s i (j+1)) (hij : i ≤ j) (hj : j < L) :
    ∃ t ⊆ s, Dist t i j ∧ #s ≤ D * #t := by
  have w := window s i j (m := 1) (b := D) (by
    intro t ht p _ eq
    rw [one_mul]
    refine le_trans (card_le_card_of_injOn (fun q => q (j+1)) ?_ ((hd.subset ht).right eq)) (hD (p j))
    intro q hq
    apply (mem_ng ..).mpr
    rw [← eq q hq j hij le_rfl]
    exact hs _ (ht hq) j hj)
  simpa only [one_mul] using w

theorem shrink_left (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p)
    (hd : Dist s i j) (hij : i < j) (hi : i < L) :
    ∃ t ⊆ s, Dist t (i+1) j ∧ #s ≤ D * #t := by
  have w := window s (i+1) j (m := 1) (b := D) (by
    intro t ht p _ eq
    rw [one_mul]
    refine le_trans (card_le_card_of_injOn (fun q => q i) ?_ ((hd.subset ht).left eq)) (hD (p (i+1)))
    intro q hq
    apply (mem_ng ..).mpr
    rw [← eq q hq (i+1) le_rfl hij]
    exact (hs _ (ht hq) i hi).symm)
  simpa only [one_mul] using w

theorem shrink (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p)
    (hd : Dist s i j) (hj : j ≤ L) {a b : ℕ} (ha : i ≤ a) (hab : a ≤ b) (hb : b ≤ j) :
    ∃ t ⊆ s, Dist t a b ∧ #s ≤ D ^ ((j-i) - (b-a)) * #t := by
  induction eq : j-i generalizing i j s with
  | zero =>
    have : i = j := by omega
    obtain rfl : a = i := by omega
    obtain rfl : b = j := by omega
    exact ⟨s,Subset.rfl,hd,by simp⟩
  | succ n ih =>
    by_cases h : i < a
    · obtain ⟨u, hu, du, cu⟩ := shrink_left hD hs hd (by omega) (by omega)
      obtain ⟨t, ht, dt, ct⟩ := ih (s := u) (i := i+1) (j := j)
        (fun _ hx => hs _ (hu hx)) du hj h hb (by omega)
      refine ⟨t, ht.trans hu, dt, cu.trans ?_⟩
      rw [show n+1-(b-a) = (n-(b-a))+1 by omega, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left D ct
    by_cases h' : b < j
    · cases j with
      | zero => omega
      | succ j =>
        obtain ⟨u, hu, du, cu⟩ := shrink_right hD hs hd (by omega) (by omega)
        obtain ⟨t, ht, dt, ct⟩ := ih (s := u) (i := i) (j := j)
          (fun _ hx => hs _ (hu hx)) du (by omega) ha (by omega) (by omega)
        refine ⟨t, ht.trans hu, dt, cu.trans ?_⟩
        rw [show n+1-(b-a) = (n-(b-a))+1 by omega, pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left D ct
    obtain rfl : a = i := by omega
    obtain rfl : b = j := by omega
    exact ⟨s,Subset.rfl,hd,by rw [show n+1-(b-a) = 0 by omega]; simp⟩

theorem rows_le (hD : ∀ x, #(ng G x) ≤ D) (hs : ∀ p ∈ s, Steps G L p)
    (hd : Dist s i j) (hij : i ≤ j) (hj : j ≤ L) :
    #s ≤ Fintype.card V * D ^ (j-i) := by
  obtain ⟨t, _, ht, hc⟩ := shrink hD hs hd hj le_rfl le_rfl hij
  have hle : #t ≤ Fintype.card V := by
    simpa using card_le_card_of_injOn _ (fun _ _ => mem_univ _) ht.point
  rw [tsub_self, tsub_zero] at hc
  rw [Nat.mul_comm]
  exact hc.trans (Nat.mul_le_mul_left _ hle)

end
end Erdos571
