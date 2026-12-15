import Submission.Window

/-!
# Interpolation and counting finite intersections

Find a finite window interpolating a given list of points.  A multiplier that
is injective on the window and vanishes on the list must increase the window's
size by at least the length of the list.
-/
namespace Erdos478.Win
noncomputable section
open Finset Module
variable {Ω K : Type*} [Field K] {x y z e f : Ω → K} {n h g d b i j : ℕ}

lemma mul_mask {e' : Ω → K} (hf : f ∈ win x y z e n h g) :
    e'*f ∈ win x y z (e'*e) n h g := by
  apply mul_terms _ _ hf
  intro a s t ha hs ht
  convert mem (x := x) (y := y) (z := z) (e := e'*e) ha hs ht using 1
  simp only [term];ring

lemma change_mask {e' : Ω → K} (hf : f ∈ win x y z (e'*e) n h g) :
    ∃ u ∈ win x y z e n h g, f = e'*u := by
  induction hf using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨⟨a,b,c⟩,rfl⟩ := hu
    exact ⟨_,mem a.isLt b.isLt c.isLt,by unfold term;ring⟩
  | zero => exact ⟨_,Submodule.zero_mem _,(mul_zero _).symm⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨u,hu,rfl⟩ := hi
    obtain ⟨v,hv,rfl⟩ := hj
    exact ⟨_,Submodule.add_mem _ hu hv,(mul_add _ _ _).symm⟩
  | smul a _ _ hi =>
    obtain ⟨u,hu,rfl⟩ := hi
    exact ⟨_,Submodule.smul_mem _ a hu,(mul_smul_comm _ _ _).symm⟩

lemma start (hh : 0 < h) (hg : 0 < g) : e ∈ win x y z e 1 h g := by
  have h₀ (v : Ω → K) : P 0 v = 1 := by ext; simp [P]
  simpa only [term,h₀,pow_zero,one_mul] using
    (mem (x := x) (y := y) (z := z) (e := e) Nat.zero_lt_one hh hg)

private lemma separate (hh : 0 < h) (hg : 0 < g)
    (hy : P h y = P d (fun t => x t + (i:K)))
    (hz : P g z = P b (fun t => x t + (j:K)))
    (hu : ∀ u v, x u = x v → y u = y v → z u = z v → u = v)
    {α : Type*} (S : Finset α) {p : α → Ω} (a : α) (hp : Function.Injective p)
    (he : e (p a) ≠ 0) :
    ∃ f ∈ win x y z e (1+#S*(1+d*(1/h+1)+b*(1/g+1))) h g,
      f (p a) ≠ 0 ∧ ∀ r ∈ S, r ≠ a → f (p r) = 0 := by
  classical
  let L := 1+d*(1/h+1)+b*(1/g+1)
  induction S using Finset.induction_on with
  | empty => exact ⟨e,by simpa using (start (x := x) (y := y) (z := z) (e := e) hh hg),he,by simp⟩
  | @insert t S ht ih =>
    obtain ⟨f,hf,hfa,hS⟩ := ih
    rw [card_insert_of_notMem ht, Nat.succ_mul, ← Nat.add_assoc]
    let n := 1+#S*L
    have hd : d*(1/h+1) ≤ L := by unfold L; omega
    have hb : b*(1/g+1) ≤ L := by unfold L; omega
    have hx : 1 ≤ L := by unfold L; omega
    have hm : f ∈ win x y z e (n+L) h g := mono (Nat.le_add_right _ _) hf
    by_cases ha : t = a
    · exact ⟨_,hm,hfa,fun r hr h => hS r ((mem_insert.mp hr).resolve_left (by grind)) h⟩
    have hφ : ∃ v : Ω → K, v (p a) ≠ v (p t) ∧ v*f ∈ win x y z e (n+L) h g := by
      by_cases h : x (p a) = x (p t)
      · by_cases h' : y (p a) = y (p t)
        · exact ⟨z, fun e => ha (hp (hu _ _ h h' e)).symm,
            mono (Nat.add_le_add_left hb n) (mul_z hf hg hz)⟩
        · exact ⟨y,h',mono (Nat.add_le_add_left hd n) (mul_y hf hh hy)⟩
      · exact ⟨x,h,mono (Nat.add_le_add_left hx n) (mul_x hf)⟩
    obtain ⟨v,hv,hvf⟩ := hφ
    refine ⟨_,Submodule.sub_mem _ hvf (Submodule.smul_mem _ (v (p t)) hm),?_,?_⟩
    · change v (p a) * f (p a) - v (p t) * f (p a) ≠ 0
      rw [←sub_mul]; exact mul_ne_zero (sub_ne_zero.mpr hv) hfa
    · intro r hr h
      change v (p r) * f (p r) - v (p t) * f (p r) = 0
      rcases mem_insert.mp hr with rfl|hr
      · exact sub_self _
      · rw [hS r hr h,mul_zero,mul_zero,sub_self]

/-- Each zero costs a dimension of growth in the polynomial window. -/
theorem count {α : Type*} [Fintype α] {p : α → Ω}
    (hh : 0 < h) (hg : 0 < g)
    (hy : P h y = P d (fun t => x t + (i:K)))
    (hz : P g z = P b (fun t => x t + (j:K)))
    (hu : ∀ u v, x u = x v → y u = y v → z u = z v → u = v)
    (hp : Function.Injective p) (he : ∀ a, e (p a) ≠ 0)
    {Q : Ω → K} (hQ : ∀ a, Q (p a) = 0) {L : ℕ}
    (hM : ∀ n f, f ∈ win x y z e n h g → Q*f ∈ win x y z e (n+L) h g)
    (hN : ∀ n f, f ∈ win x y z e n h g → Q*f = 0 → f = 0) :
    Fintype.card α ≤ L*h*g := by
  classical
  let n := 1 + Fintype.card α * (1+d*(1/h+1)+b*(1/g+1))
  let V := win x y z e n h g
  let U := win x y z e (n+L) h g
  let R : U →ₗ[K] (α → K) := {
    toFun := fun f a => f.val (p a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hR : R.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro u
    choose F hF hne h0 using fun a => separate hh hg hy hz hu univ a hp (he a)
    let G : α → U := fun a => ⟨F a,mono (Nat.le_add_right n L) (hF a)⟩
    refine ⟨∑ a, (u a / F a (p a)) • G a, ?_⟩
    ext a
    rw [map_sum,Finset.sum_apply,sum_eq_single a]
    · rw [map_smul]
      change u a / F a (p a) * F a (p a) = u a
      exact div_mul_cancel₀ _ (hne a)
    · intro r _ h
      rw [map_smul]
      change u r / F r (p r) * F r (p a) = 0
      rw [h0 r a (mem_univ _) (Ne.symm h),mul_zero]
    · simp
  let A : V →ₗ[K] U := {
    toFun := fun f => ⟨Q*f.val,hM _ _ f.prop⟩
    map_add' := fun f g => Subtype.ext (mul_add _ _ _)
    map_smul' := fun r f => Subtype.ext (mul_smul_comm _ _ _) }
  have hA : ∀ f, A f ∈ R.ker := fun f => by
    rw [LinearMap.mem_ker]
    ext a
    change Q (p a) * _ = 0
    rw [hQ a,zero_mul]
  have hI : Function.Injective (A.codRestrict R.ker hA) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    exact hN n _ f.prop (congrArg (fun u : R.ker => u.val.val) hf)
  have hD := LinearMap.finrank_le_finrank_of_injective hI
  have hE := R.finrank_range_add_finrank_ker
  rw [hR, finrank_top,finrank_pi] at hE
  have hG : finrank K U ≤ finrank K V + L*h*g := growth _ _ _ _ _ _ _ _
  omega

end
end Erdos478.Win
