import Submission.E101.Additive.SamplerWalk

/-! # Genericity before pinning the steps

The polynomial is tested on *real scalar* steps and starts, not on names.
All those variables range over a single list of size `O(L^d)`. Thus
Schwartz-Zippel applies directly, even to a polynomial with real
coefficients; no degree or height bound on the incoming names is needed.
-/
noncomputable section
open Finset MvPolynomial
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

private theorem discard_zeros {α : Type*} {N C Q a : ℕ} (hN : 0 < N) (T : Finset ℝ)
    (W : Finset α) (f : α → Fin a → ℝ) (inj : Function.Injective f)
    (bounds : N ≤ T.card ∧ T.card ≤ C*N) (inside : ∀ w ∈ W, f w ∈ cube T a)
    (mass : N^a ≤ Q*W.card) {P : MvPolynomial (Fin a) ℝ} (hp : P ≠ 0)
    (large : 2*Q*P.totalDegree*C^a ≤ N) :
    N^a ≤ (2*Q)*(W.filter (fun w => eval (f w) P ≠ 0)).card := by
  let bad := W.filter (fun w => ¬ eval (f w) P ≠ 0)
  let Z := (cube T a).filter (fun x => eval x P = 0)
  have bz : bad.card ≤ Z.card := card_le_card_of_injOn f (fun _ h =>
    mem_filter.mpr ⟨inside _ (mem_filter.mp h).1,not_not.mp (mem_filter.mp h).2⟩) inj.injOn
  have tpos := hN.trans_le bounds.1
  have zi : Z.card*T.card ≤ P.totalDegree*T.card^a := by
    have e := schwartz_zippel_totalDegree hp T
    exact_mod_cast (div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr tpos : (0 : ℚ≥0) < T.card) _) (Nat.cast_pos.mpr tpos)).mp e
  have bd : (2*Q)*bad.card ≤ N^a := by
    apply Nat.le_of_mul_le_mul_right (c := N) _ hN
    calc _ = (2*Q)*(bad.card*N) := Nat.mul_assoc ..
         _ ≤ (2*Q)*(P.totalDegree*T.card^a) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul bz bounds.1).trans zi)
         _ ≤ (2*Q)*(P.totalDegree*(C*N)^a) := by gcongr; exact bounds.2
         _ = (2*Q*P.totalDegree*C^a)*N^a := by rw [mul_pow]; ring
         _ ≤ _ := (Nat.mul_le_mul_right _ large).trans_eq (mul_comm ..)
  have split := W.card_filter_add_card_filter_not (fun w => eval (f w) P ≠ 0)
  change _+bad.card = W.card at split
  have e := congrArg (Q*·) split
  simp only [mul_add] at e
  rw [mul_assoc] at bd ⊢; omega

/-- A single common tuple of nonzero steps and many distinct start tuples.
Every word on all triangles tests **every** left/right assigned pair. `P`
may be the product of any finite menu of proper exceptional polynomials. -/
structure Family {r q : ℕ} (B : Finset ℝ) (E : Finset (ℝ × ℝ))
    (u v : Fin q → Fin (r+r) → ℝ) (P : MvPolynomial (Fin (q+(r+r))) ℝ) (M : ℕ) where
  steps : Fin q → ℝ
  step_mem : ∀ i, steps i ∈ B-B
  nonzero : ∀ i, steps i ≠ 0
  starts : Finset (Fin (r+r) → ℝ)
  start_mem : starts ⊆ cube B (r+r)
  count : B.card^(r+r) ≤ M*starts.card
  generic : ∀ s ∈ starts, eval (Fin.append steps s) P ≠ 0
  assigned : ∀ s ∈ starts, ∀ (w : Fin q → Fin 3) (i j : Fin r),
    let x := s+Displacement u v steps w
    (x (i.castAdd r),x (Fin.natAdd r j)) ∈ E

/-- Uniform density of generic occurrences. Order of choices: density and
displacements, then a positive reciprocal output density `M`, then a
polynomial and a sufficiently large side, and only then the assigned table. -/
theorem fixed_steps {t : ℝ} (alg : IsIntegral ℚ t) {r q : ℕ} (u v : Fin q → Fin (r+r) → ℝ)
    (hu : ∀ i j, u i j ∈ Coeff t) (hv : ∀ i j, v i j ∈ Coeff t) {K : ℕ} (hK : 0 < K) :
    ∃ M : ℕ, 0 < M ∧ ∀ P : MvPolynomial (Fin (q+(r+r))) ℝ, P ≠ 0 → ∃ L₀ : ℕ, 0 < L₀ ∧
    ∀ L ≥ L₀, let B := powerBox t (minpoly ℚ t).natDegree L
    ∀ E ⊆ B ×ˢ B, B.card^2 ≤ K*E.card → Nonempty (Family B E u v P M) := by
  let m := r+r
  obtain ⟨C,hC,geometry⟩ := walk_geometry alg u v hu hv
  obtain ⟨Q,hQ,all⟩ := walk_mass m q C hC (completeCost K r) (by unfold completeCost; positivity)
  let M := 2*Q*C^q
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro P hp
  let R : MvPolynomial (Fin (q+m)) ℝ := P*∏ i : Fin q, MvPolynomial.X (i.castAdd m)
  have hR : R ≠ 0 := mul_ne_zero hp (prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)
  let L₀ := 2*Q*R.totalDegree*(C+1)^(q+m)+1
  refine ⟨L₀,Nat.succ_pos _,?_⟩
  intro L hL B E sub mass
  have posL : 0 < L := (Nat.succ_pos _).trans_le hL
  have posB : 0 < B.card := by dsimp [B]; rw [powerBox_card]; positivity
  have Lb : L ≤ B.card := by dsimp [B]; rw [powerBox_card]; exact Nat.le_self_pow (minpoly.natDegree_pos alg).ne' _
  let A := (cube B m).filter fun s => ∀ i j : Fin r, (s (i.castAdd r),s (Fin.natAdd r j)) ∈ E
  have aDense := complete_starts B r E posB sub mass
  let H := B-B
  let W := walks A H u v
  have geo := geometry L posL
  have wmass : B.card^(q+m) ≤ Q*W.card := by rw [pow_add]; exact all B A u v geo posB (filter_subset ..) aDense
  let T := H ∪ B
  have ts : T.card ≤ (C+1)*B.card := (card_union_le ..).trans (by rw [add_one_mul]; exact Nat.add_le_add_right geo.minus _)
  let join := @Fin.appendEquiv ℝ q m
  have into (w) (hw : w ∈ W) : join w ∈ cube T (q+m) := by
    obtain ⟨hh,hs,_⟩ := mem_walks.mp hw
    apply mem_cube.mpr; apply Fin.addCases
    · intro i; change Fin.append w.1 w.2 (i.castAdd m) ∈ T; rw [Fin.append_left]; exact mem_union_left _ (mem_cube.mp hh i)
    · intro i; change Fin.append w.1 w.2 (Fin.natAdd q i) ∈ T; rw [Fin.append_right]; exact mem_union_right _ (mem_cube.mp (mem_filter.mp hs).1 i)
  let Good := W.filter fun w => eval (join w) R ≠ 0
  have good : B.card^(q+m) ≤ (2*Q)*Good.card := discard_zeros posB T W join join.injective
    ⟨card_le_card subset_union_right,ts⟩ into wmass hR ((Nat.le_succ _).trans (hL.trans Lb))
  have gp : Good.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pow_pos posB).trans_le good))
  have steps_mem (w) (hw : w ∈ Good) := (mem_walks.mp (mem_filter.mp hw).1).1
  obtain ⟨w,hw⟩ := gp
  obtain ⟨h,hh,fib⟩ := heavy_fiber Good (cube H q) ⟨_,steps_mem w hw⟩ Prod.fst steps_mem
  let S := A.filter fun s => (h,s) ∈ Good
  have le : (Good.filter (Prod.fst · = h)).card ≤ S.card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨h',s⟩ hs; obtain ⟨hm,rfl⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨(mem_walks.mp (mem_filter.mp hm).1).2.1,hm⟩
    · intro a ha b hb e; exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  have cnt : B.card^m ≤ M*S.card := by
    apply Nat.le_of_mul_le_mul_left (c := B.card^q) _ (Nat.pow_pos posB)
    calc _ = B.card^(q+m) := (pow_add ..).symm
         _ ≤ (2*Q)*((cube H q).card*S.card) := good.trans (Nat.mul_le_mul_left _ (fib.trans (Nat.mul_le_mul_left _ le)))
         _ ≤ (2*Q)*((C*B.card)^q*S.card) := by rw [card_cube]; gcongr; exact geo.minus
         _ = _ := by rw [mul_pow]; dsimp [M]; ring
  have reg s (hs : s ∈ S) : eval (Fin.append h s) P ≠ 0 ∧ ∀ i, h i ≠ 0 := by
    have e := (mem_filter.mp (mem_filter.mp hs).2).2
    change eval (Fin.append h s) (P * ∏ i : Fin q, X (i.castAdd m)) ≠ 0 at e
    simpa only [map_mul,map_prod,eval_X,Fin.append_left,mul_ne_zero_iff,prod_ne_zero_iff,mem_univ,true_implies] using e
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pow_pos posB).trans_le cnt))
  refine ⟨⟨h,mem_cube.mp hh,(reg s hs).2,S,(filter_subset ..).trans (filter_subset ..),cnt,
    fun s hs => (reg s hs).1,?_⟩⟩
  intro z hz w i j
  have hw := (mem_walks.mp (mem_filter.mp (mem_filter.mp hz).2).1).2.2 w
  exact (mem_filter.mp hw).2 i j

end E101.Terminal.Sampler
