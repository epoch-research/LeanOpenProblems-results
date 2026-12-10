import Submission.Proof.FiberSweepChart
import Submission.Proof.FiberSweepClip

/-! Input adapter for an actual Cartesian cut and distinct complex rational
graphs. Derive the split coefficient nondivisibility and the simultaneous
Taylor tests from an actual nonzero fiber value. Poles are included in the
per-graph bill. No frequency of false scalar ties enters the result. -/
namespace Research104.FiberSweep
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

private def lin (a b : ℂ) : Bi := C (C a)*C X+C (C b)*X
private theorem lin_box (a b : ℂ) : Box 1 (lin a b) := by
  have h : Box 1 (C X) := by constructor; simp; intro j; simp [coeff_C]; split <;> simp
  have k : Box 1 X := by constructor; simp; intro j; simp [coeff_X]; split <;> simp
  simpa [lin] using ((Box.scalar a).mul h).add ((Box.scalar b).mul k)
private theorem lin_val (a b x : ℂ) : atBase x (lin a b)=a*x+b*conj x := by simp [lin,atBase]

private def A : ℂ := 2⁻¹
private def B : ℂ := (2*Complex.I)⁻¹
private theorem re_read (z : ℂ) : A*z+A*conj z=z.re := by rw [Complex.re_eq_add_conj]; unfold A; ring
private theorem im_read (z : ℂ) : B*z+(-B)*conj z=z.im := by rw [Complex.im_eq_sub_conj]; unfold B; ring

def Graph.cart (f : Graph) := f.chart A A B (-B)
private theorem cart_val (f : Graph) (z : ℂ) (den : f.den.eval z≠0) : f.cart.Read z (f.val z).re (f.val z).im := by simpa only [Graph.cart,re_read,im_read] using f.chart_read A A B (-B) z den

def rayPoint (x y : ℂ) (c : ℝ) : Polar.Point := ![x.re,x.im,y.im-c*y.re,y.re]

/-- `q` is the irreducible base equation in `(z,conj z)`. The nonzero
cylinder test is a value at an actual base, and `contained` means genuine
nonpole graph evaluations on that component. The `E` for the parts and
poles is per graph over the WHOLE component, while `scalar` is used only
for separation. `p` has no fiber regularity assumption. -/
theorem cartesian_cuts {G : Type*} [Fintype G] (q : Bi) (p : Polar.P4) (f : G → Graph) {d L D : ℕ}
    (irr : Irreducible q) (deg : 0<q.natDegree) (hq : Box d q) (arc : Set.Infinite {x : ℂ | atBase x q=0})
    (dp : p.totalDegree ≤ L) (genuine : ∃ (x : ℂ) (u v : ℝ), atBase x q=0 ∧ MvPolynomial.eval ![x.re,x.im,u,v] p≠0)
    (hd : ∀ i, (f i).num.natDegree≤D ∧ (f i).den.natDegree≤D) (den : ∀ i, (f i).den≠0)
    (dist : ∀ i j, i≠j → (f i).Distinct (f j))
    (contained : ∀ i x, atBase x q=0 → (f i).den.eval x≠0 → MvPolynomial.eval ![x.re,x.im,((f i).val x).re,((f i).val x).im] p=0) :
    ∃ (c : ℝ) (k : G → ℕ) (E : G → Finset ℂ) (scalar : Finset ℂ),
      (∀ i, 0<k i ∧ (E i).card ≤ 2*d*(L+L*D)+D ∧ ∀ x ∉ E i, atBase x q=0 →
        (f i).den.eval x≠0 ∧ First (k i) (Polar.profile (rayPoint x ((f i).val x) c) (straighten c p))) ∧
      ∀ i j x, i≠j → atBase x q=0 → (f i).den.eval x≠0 → (f j).den.eval x≠0 →
        ((f i).val x).im-c*((f i).val x).re=((f j).val x).im-c*((f j).val x).re → x ∈ scalar := by
  let s := lin A A; let t := lin B (-B); let P := collectWall p s t
  have rs (x : ℂ) : atBase x s=x.re := (lin_val ..).trans (re_read _)
  have rt (x : ℂ) : atBase x t=x.im := (lin_val ..).trans (im_read _)
  have cP := collect_bounded p (lin_box A A) (lin_box B (-B)) dp
  have value (x : ℂ) (u v : ℝ) : P.value x u v=(MvPolynomial.eval ![x.re,x.im,u,v] p : ℝ) := collect_eval p s t x x.re x.im u v (rs x) (rt x)
  have gen : ∃ j ∈ P.terms, ¬q ∣ P.base j := by
    obtain ⟨x,u,v,hqv,h⟩ := genuine; by_contra! all
    have zero : P.value x u v=0 := by
      apply sum_eq_zero; intro j hj; obtain ⟨a,e⟩ := all _ hj; rw [e,map_mul,hqv]; ring
    rw [value] at zero; exact h (Complex.ofReal_eq_zero.mp zero)
  obtain ⟨x₀,hx₀,w,n₀,i₀⟩ := regular_test_base irr deg hq arc P cP gen f den dist
  have inj : Function.Injective (fun i => (((f i).val x₀).re,((f i).val x₀).im)) := fun _ _ eq => i₀ (Complex.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  obtain ⟨c,ray,sep⟩ := common_direction P x₀ _ _ w inj
  let poles (i : G) := (f i).den.roots.toFinset
  have outside (i : G) (x : ℂ) (hx : x ∉ poles i) : (f i).den.eval x≠0 := fun e => hx (Multiset.mem_toFinset.mpr ((mem_roots (den i)).mpr e))
  have box (i : G) : (f i).cart.bounded D := (f i).chart_bounded _ _ _ _ (hd i)
  have inf (i : G) : Set.Infinite {x | atBase x q=0 ∧ atBase x ((P.cleared L (f i).cart c).coeff 0)=0} := by
    apply (arc.sdiff (poles i).finite_toSet).mono; intro x hx; have nz := outside i x hx.2; refine ⟨hx.1,?_⟩
    have eq := congrArg (fun h : Polynomial ℂ => h.coeff 0) (specialize_ray P (f i).cart c x _ _ cP (cart_val _ _ nz))
    simp only [coeff_map,coeff_C_mul] at eq; rw [eq,coeff_zero_eq_eval_zero,Wall.eval_ray]; simp only [add_zero,mul_zero]; rw [value,contained i x hx.1 nz]; simp
  have test (i : G) := first_off_cuts irr deg hq P (f i).cart c cP (box i) (inf i) ⟨x₀,_,_,hx₀,cart_val _ _ (n₀ i),ray i⟩
  choose k hk E bill good using test
  have compare (i j : G) (ne : i≠j) := scalar_pool irr deg hq (f i).cart (f j).cart (box i) (box j) (c:ℂ)
    ⟨x₀,_,_,_,_,hx₀,cart_val _ _ (n₀ i),cart_val _ _ (n₀ j),by exact_mod_cast sep.ne ne⟩
  let pairs := (univ : Finset (G×G)).filter (fun e => e.1≠e.2)
  choose pool _ hit using fun e : pairs => compare e.val.1 e.val.2 (mem_filter.mp e.property).2
  refine ⟨c,k,fun i => E i ∪ poles i,univ.biUnion pool,?_,?_⟩
  · intro i; refine ⟨hk i,(card_union_le ..).trans (Nat.add_le_add (bill i) ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hd i).2))),?_⟩
    intro x bad hx; have nz := outside i x (fun h => bad (mem_union_right _ h)); refine ⟨nz,?_⟩
    have H := good i x (fun h => bad (mem_union_left _ h)) _ _ hx (cart_val _ _ nz)
    have eq := same_ray p s t x x.re x.im ((f i).val x).re ((f i).val x).im c (rs x) (rt x)
    change First _ ((collectWall p s t).ray _ _ _ _) at H; rw [←eq] at H
    let R := Polar.profile (rayPoint x ((f i).val x) c) (straighten c p)
    change First (k i) (R.map Complex.ofRealHom) at H
    refine ⟨fun e => H.1 (by rw [coeff_map]; exact (congrArg Complex.ofRealHom e).trans (map_zero _)),?_⟩
    intro j hj; apply Complex.ofReal_injective; have z := H.2 j hj; rw [coeff_map] at z; exact z
  · intro i j x ne hx ni nj same; let e : pairs := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩⟩
    apply mem_biUnion.mpr; refine ⟨e,mem_univ _,hit e x _ _ _ _ hx (cart_val _ _ ni) (cart_val _ _ nj) ?_⟩; exact_mod_cast same

/-- On a connected clip of a good graph, the sign of the actual first
coefficient is constant. Return one of the two signed real equations so
that `shared_surface` can be used on all clips of that sign at once. -/
theorem signed_clip {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] (x : S → Polar.Point) (cx : Continuous x)
    (p : Polar.P4) (k : ℕ) (h : ∀ s, First k (Polar.profile (x s) p)) :
    ∃ P ∈ ({p,-p} : Finset Polar.P4), (∀ s j, j<k → (Polar.profile (x s) P).coeff j=0) ∧ ∀ s, 0<(Polar.profile (x s) P).coeff k := by
  let a (s : S) := (Polar.profile (x s) p).coeff k
  have ca : Continuous a := (Polar.profile_family x cx p).2 k
  by_cases good : ∀ s, 0<a s
  · exact ⟨p,mem_insert_self ..,fun s => (h s).2,good⟩
  · push Not at good; obtain ⟨s,neg⟩ := good
    have all (u : S) : a u<0 := by
      by_contra! ge; obtain ⟨v,hv⟩ := intermediate_value_univ s u ca ⟨neg,ge⟩; exact (h v).1 hv
    exact ⟨-p,mem_insert_of_mem (mem_singleton_self _),fun u j hj => by simp [(h u).2 j hj],fun u => by simpa [a] using all u⟩

end
end Research104.FiberSweep
