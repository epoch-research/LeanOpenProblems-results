import Submission.HeavyBookCount713

/-! Root an ordinary square at a directed edge and bound the mass of all such
records whose two diagonals have bounded codegree. A cover of the interior
edges comes from BookFree alone; no bipartition or inducedness is needed. -/
namespace HeavyTag713
open SimpleGraph Finset Core
open scoped Classical
variable {V : Type*} [Fintype V]

/-- `x-u-v-y` is a genuine bypass of the oriented edge `xy`. The two full
diagonal codegrees are at most `D`. -/
structure SmallPage (G : SimpleGraph V) (D : ℕ) (x y u v : V) : Prop where
  xy : G.Adj x y
  xu : G.Adj x u
  uv : G.Adj u v
  vy : G.Adj v y
  uy : u ≠ y
  vx : v ≠ x
  cutV : cn G x v ≤ D
  cutU : cn G y u ≤ D

/-- Arbitrary diagonal cutoff; each small bypass touches the same set of at
most `2M` internal labels at this oriented spine. -/
theorem smallPage_cover (G : SimpleGraph V) (M D : ℕ) (hf : BookFree G M) (x y : V) :
    ∃ S : Finset V, S.card ≤ 2*M ∧ ∀ u v, SmallPage G D x y u v → u ∈ S ∨ v ∈ S := by
  classical
  by_cases hxy : G.Adj x y
  · let : Nonempty V := ⟨x⟩
    by_contra! hn
    apply hf hxy
    obtain ⟨f,fi,_,h⟩ := chooseBlocks (B := Fin M) (Q := Bool) (∅ : Finset V)
      (fun _ g => SmallPage G D x y (g false) (g true)) (by
        intro _ S hc
        obtain ⟨u,v,h,hu,hv⟩ := hn S (by simpa [mul_comm] using hc)
        let g : Bool → V := fun b => if b then v else u
        refine ⟨g,?_,?_,h⟩
        · rintro (_|_) (_|_) he
          · rfl
          · exact (h.uv.ne he).elim
          · exact (h.uv.ne he.symm).elim
          · rfl
        · rintro (_|_); exacts [hu,hv])
    let u (i : Fin M) := f (i,false)
    let v (i : Fin M) := f (i,true)
    have ui : Function.Injective u := fun _ _ e => congrArg Prod.fst (fi e)
    have vi : Function.Injective v := fun _ _ e => congrArg Prod.fst (fi e)
    have sep (i j : Fin M) : u i ≠ v j := fun e => Bool.false_ne_true (congrArg Prod.snd (fi e))
    exact ⟨u,v,ui.sumElim vi sep,fun i => ⟨(h i).xu.ne.symm,(h i).uy,(h i).vx,(h i).vy.ne,
      (h i).xu,(h i).uv,(h i).vy⟩⟩
  · exact ⟨∅,by simp,fun _ _ h => (hxy h.xy).elim⟩

private theorem left_mass_le (R : V → V → Prop) (D : ℕ) (S : Finset V)
    (hr : ∀ u, (∑ v, bit (R u v)) ≤ D) :
    mass (fun u v => u ∈ S ∧ R u v) ≤ S.card*D := calc
  _ ≤ ∑ u, bit (u ∈ S) * D := by
    simp only [mass,bit_and,← mul_sum]
    exact sum_le_sum fun u _ => Nat.mul_le_mul_left _ (hr u)
  _ = _ := by rw [← sum_mul,sum_bit_mem]

private theorem smallPage_left (G : SimpleGraph V) (D : ℕ) (x y u : V) :
    (∑ v, bit (SmallPage G D x y u v)) ≤ D := by
  by_cases hc : cn G y u ≤ D
  · apply le_trans _ hc
    rw [cn_eq_wedges]
    apply sum_le_sum; intro v _
    rw [← bit_and]; exact bit_le fun h => ⟨h.vy.symm,h.uv.symm⟩
  · have hn (v : V) : ¬ SmallPage G D x y u v := fun h => hc h.cutU
    simp [bit,hn]

private theorem smallPage_right (G : SimpleGraph V) (D : ℕ) (x y v : V) :
    (∑ u, bit (SmallPage G D x y u v)) ≤ D := by
  by_cases hc : cn G x v ≤ D
  · apply le_trans _ hc
    rw [cn_eq_wedges]
    apply sum_le_sum; intro u _
    rw [← bit_and]; exact bit_le fun h => ⟨h.xu,h.uv⟩
  · have hn (u : V) : ¬ SmallPage G D x y u v := fun h => hc h.cutV
    simp [bit,hn]

/-- No factor of `D²`: the cover has `≤2M` labels, each with at most `D`
partners in each of the two orientations. -/
theorem smallPage_mass_le (G : SimpleGraph V) (M D : ℕ) (hf : BookFree G M) (x y : V) :
    mass (SmallPage G D x y) ≤ bit (G.Adj x y) * (4*M*D) := by
  classical
  by_cases hxy : G.Adj x y
  · obtain ⟨S,hS,hcov⟩ := smallPage_cover G M D hf x y
    let R := SmallPage G D x y
    calc
      _ ≤ mass (fun u v => (u ∈ S ∧ R u v) ∨ (v ∈ S ∧ R u v)) := mass_mono fun u v h =>
        (hcov u v h).elim (fun hu => Or.inl ⟨hu,h⟩) (fun hv => Or.inr ⟨hv,h⟩)
      _ ≤ _ := mass_or_le _ _
      _ ≤ S.card*D + S.card*D := by
        apply Nat.add_le_add (left_mass_le R D S (smallPage_left G D x y))
        rw [← mass_swap]; exact left_mass_le _ D S (smallPage_right G D x y)
      _ ≤ (2*M)*D + (2*M)*D := Nat.add_le_add (Nat.mul_le_mul_right _ hS) (Nat.mul_le_mul_right _ hS)
      _ = _ := by simp [bit,hxy]; ring
  · have hn (u v : V) : ¬ SmallPage G D x y u v := fun h => hxy h.xy
    simp [mass,bit,hxy,hn]

/-- Count all ordered records, indexed here by the endpoints `x,z` of one
diagonal and then by their common neighbors `r,u`. With `D=2M+5` this
includes the all-low-square estimate. -/
theorem smallSquare_count (G : SimpleGraph V) (M D : ℕ) (hf : BookFree G M) :
    (∑ x, ∑ z, ∑ r, ∑ u, bit (SmallPage G D x r u z)) ≤ (4*M*D)*(2*G.edgeFinset.card) := calc
  _ = ∑ x, ∑ r, mass (SmallPage G D x r) := by
    unfold mass
    apply sum_congr rfl; intro x _
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  _ ≤ ∑ x, ∑ r, bit (G.Adj x r) * (4*M*D) := sum_le_sum fun x _ => sum_le_sum fun y _ => smallPage_mass_le G M D hf x y
  _ = _ := by simp only [← sum_mul,bit_degree,sum_degrees_eq_twice_card_edges]; ring

end HeavyTag713
