import Submission.AgentAK_LimDensity

/-!
A finite Sidon seed can be insulated from any Sidon source by putting the
source into a suitable residue class. This does not produce a near-half
source, but it shows that no fixed finite seed alone blocks such an extension.
-/
namespace Erdos39Seed

private lemma image_sidon {S : Set ℕ} (hS : IsSidon S) (q t : ℕ) (hq : 0 < q) :
    IsSidon ((fun n => q*n+t) '' S) := by
  intro a ha c hc b hb d hd heq
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨d, hd, rfl⟩ := hd
  have hmul : q * (a+b) = q * (c+d) := by nlinarith
  have heq' : a+b = c+d := Nat.eq_of_mul_eq_mul_left hq hmul
  rcases hS a ha c hc b hb d hd heq' with h | h
  · left; rcases h with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · right; rcases h with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

/-- The seed is untouched, and every new element is above its upper bound. -/
theorem seed_union_sidon (B S : Set ℕ) (M : ℕ) (hB : IsSidon B)
    (hS : IsSidon S) (hM : ∀ b ∈ B, b ≤ M) :
    IsSidon (B ∪ ((fun n => (4*M+3)*n+(2*M+1)) '' S)) := by
  let q := 4*M+3
  let t := 2*M+1
  let T := (fun n : ℕ => q*n+t) '' S
  have hq : 0 < q := by dsimp [q]; omega
  have h2t : 2*t < q := by dsimp [q,t]; omega
  have hs : IsSidon T := image_sidon hS q t hq
  have hbmod : ∀ a ∈ B, ∀ b ∈ B, (a+b)%q = a+b := by
    intro a ha b hb
    apply Nat.mod_eq_of_lt
    have := hM a ha; have := hM b hb
    dsimp [q]; omega
  have hmixmod : ∀ a ∈ B, ∀ u ∈ T, (a+u)%q = a+t := by
    intro a ha u hu
    obtain ⟨x, hx, rfl⟩ := hu
    have hat : a+t < q := by have := hM a ha; dsimp [q,t]; omega
    rw [show a + (q*x+t) = q*x+(a+t) by omega]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hat]
  have hnewmod : ∀ u ∈ T, ∀ v ∈ T, (u+v)%q = 2*t := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    rw [show q*x+t+(q*y+t) = q*(x+y)+2*t by ring]
    simp [Nat.add_mod, Nat.mod_eq_of_lt h2t]
  have hbbmix : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ u ∈ T,
      a+b ≠ c+u := by
    intro a ha b hb c hc u hu he
    have hm := congrArg (fun x : ℕ => x%q) he
    rw [hbmod a ha b hb, hmixmod c hc u hu] at hm
    have := hM a ha; have := hM b hb
    dsimp [t] at hm; omega
  have hbbnew : ∀ a ∈ B, ∀ b ∈ B, ∀ u ∈ T, ∀ v ∈ T,
      a+b ≠ u+v := by
    intro a ha b hb u hu v hv he
    have hm := congrArg (fun x : ℕ => x%q) he
    rw [hbmod a ha b hb, hnewmod u hu v hv] at hm
    have := hM a ha; have := hM b hb
    dsimp [t] at hm; omega
  have hmixnew : ∀ a ∈ B, ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T,
      a+u ≠ v+w := by
    intro a ha u hu v hv w hw he
    have hm := congrArg (fun x : ℕ => x%q) he
    rw [hmixmod a ha u hu, hnewmod v hv w hw] at hm
    have := hM a ha
    dsimp [t] at hm; omega
  have hmix : ∀ a ∈ B, ∀ b ∈ B, ∀ u ∈ T, ∀ v ∈ T,
      a+u = b+v → a=b ∧ u=v := by
    intro a ha b hb u hu v hv he
    have hm := congrArg (fun x : ℕ => x%q) he
    rw [hmixmod a ha u hu, hmixmod b hb v hv] at hm
    constructor <;> omega
  change IsSidon (B ∪ T)
  intro a ha c hc b hb d hd he
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals first | exact hB a ha c hc b hb d hd he | exact hs a ha c hc b hb d hd he | skip
  all_goals first
    | have h := hmix a ha c hc b hb d hd (by omega); omega
    | have h := hmix a ha d hd b hb c hc (by omega); omega
    | have h := hmix b hb c hc a ha d hd (by omega); omega
    | have h := hmix b hb d hd a ha c hc (by omega); omega
    | skip
  all_goals first
    | exact (hbbmix a ha b hb c hc d hd (by omega)).elim
    | exact (hbbmix a ha b hb d hd c hc (by omega)).elim
    | exact (hbbmix c hc d hd a ha b hb (by omega)).elim
    | exact (hbbmix c hc d hd b hb a ha (by omega)).elim
    | exact (hbbnew a ha b hb c hc d hd (by omega)).elim
    | exact (hbbnew c hc d hd a ha b hb (by omega)).elim
    | exact (hmixnew a ha b hb c hc d hd (by omega)).elim
    | exact (hmixnew b hb a ha c hc d hd (by omega)).elim
    | exact (hmixnew c hc d hd a ha b hb (by omega)).elim
    | exact (hmixnew d hd c hc a ha b hb (by omega)).elim

/-- Under a positive affine embedding, each original point in `[1,N]` is
visible at the corresponding linearly rescaled endpoint. -/
theorem affine_window_bound (B S : Set ℕ) (M N : ℕ) :
    (Set.Icc 1 N ∩ S).ncard ≤
      (Set.Icc 1 ((4*M+3)*N+(2*M+1)) ∩
        (B ∪ ((fun n => (4*M+3)*n+(2*M+1)) '' S))).ncard := by
  let q := 4*M+3
  let t := 2*M+1
  let f : ℕ → ℕ := fun n => q*n+t
  have hq : 0 < q := by dsimp [q]; omega
  have hinj : Function.Injective f := by
    intro a b he
    have hh : q*a = q*b := by dsimp [f] at he; omega
    exact Nat.mul_left_cancel hq hh
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    rcases hx with ⟨hx, hxS⟩
    have hxN := hx.2
    constructor
    · constructor
      · dsimp [f,t]; omega
      · dsimp [f]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left q hxN) t
    · right
      exact ⟨x, hxS, rfl⟩
  · exact hinj.injOn

/-- Any bounded Sidon seed occurs as the entire initial interval of a
single Sidon set which inherits the verified critical-minus-epsilon
lower bounds from the source at linearly rescaled endpoints. -/
theorem seed_extends_to_subcritical (B : Set ℕ) (M : ℕ)
    (hB : IsSidon B) (hM : ∀ b ∈ B, b ≤ M) :
    ∃ A : Set ℕ, B ⊆ A ∧ A.Infinite ∧ IsSidon A ∧
      (Set.Icc 0 M ∩ A = B) ∧
      ∀ s : ℝ, s < Real.sqrt 2 - 1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (N : ℝ)^s ≤
          (((Set.Icc 1 ((4*M+3)*N+(2*M+1))) ∩ A).ncard : ℝ) := by
  obtain ⟨S, hSi, hSs, hSd⟩ := AgentAKLim.exists_sidon_eventually_below_critical
  let q := 4*M+3
  let t := 2*M+1
  let f : ℕ → ℕ := fun n => q*n+t
  let A : Set ℕ := B ∪ f '' S
  have hq : 0 < q := by dsimp [q]; omega
  have hinj : Function.Injective f := by
    intro a b he
    have hh : q*a = q*b := by dsimp [f] at he; omega
    exact Nat.mul_left_cancel hq hh
  refine ⟨A, Set.subset_union_left, ?_, ?_, ?_, ?_⟩
  · exact (hSi.image hinj.injOn).mono Set.subset_union_right
  · exact seed_union_sidon B S M hB hSs hM
  · ext x
    constructor
    · rintro ⟨hx, hxB | hxS⟩
      · exact hxB
      · obtain ⟨y, hy, rfl⟩ := hxS
        have hxM := hx.2
        dsimp [f,t] at hxM
        omega
    · intro hx
      exact ⟨⟨Nat.zero_le x, hM x hx⟩, Or.inl hx⟩
  · intro s hs
    obtain ⟨N₀, hN₀⟩ := hSd s hs
    refine ⟨N₀, ?_⟩
    intro N hN
    have hc := affine_window_bound B S M N
    exact le_trans (hN₀ N hN) (by exact_mod_cast hc)

#print axioms seed_union_sidon
#print axioms seed_extends_to_subcritical

end Erdos39Seed
