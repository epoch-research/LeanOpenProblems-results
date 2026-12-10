import Submission.Proof.VerticalCutContact

/-! A nonzero plane carrier per graph charging the wall intersections. The
order is taken before the marks are inspected, among *fiber* partials only. -/
namespace Research104.VerticalCut
noncomputable section
open MvPolynomial Finset Filter HamPartition
open scoped Classical Topology

def jet (p : P4) : List (Fin 2) → P4
  | [] => p
  | i::l => pderiv (if i=0 then 2 else 3) (jet p l)

private theorem jet_degree (p : P4) (l : List (Fin 2)) : (jet p l).totalDegree ≤ p.totalDegree := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact (PacketBlock.partial_degree ..).trans ih

private theorem strict_degree {p : P4} {j : Fin 4} (non : pderiv j p≠0) : (pderiv j p).totalDegree < p.totalDegree := by
  have pos : 0<p.totalDegree := by
    by_contra! e; have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero e); apply non; rw [h,pderiv_C]
  apply Finset.sup_lt_iff pos |>.mpr; intro s hs
  have h := mem_support_iff.mp hs; rw [coeff_pderiv] at h
  have H := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul h)); rw [Finsupp.sum_add_index' (by simp) (by simp)] at H; simpa using H

/-- If no fiber partial is nonzero on this fiber, the evaluations on it
are constant. Uses only the one-coordinate real mean value theorem. -/
private theorem nonconst {p : P4} {x y z : ℂ} (neq : eval (point x y) p ≠ eval (point x z) p) :
    ∃ j : Fin 2, ∃ v : ℂ, eval (point x v) (pderiv (if j=0 then 2 else 3) p)≠0 := by
  by_contra! all
  have line (b : V 4) (i : Fin 4) (h : ∀ t, eval (Function.update b i t) (pderiv i p)=0) (t : ℝ) : eval (Function.update b i t) p=eval b p := by
    let F (s : ℝ) := eval (Function.update b i s) p
    have der (s : ℝ) : HasDerivAt F 0 s := by
      have d := PacketBlock.partial_deriv p (Function.update b i s) i
      simpa [F,Function.update_idem,h] using d
    simpa [F] using is_const_of_deriv_eq_zero (fun s ↦ (der s).differentiableAt) (fun s ↦ (der s).deriv) t (b i)
  have u (x y : ℂ) (r : ℝ) : Function.update (point x y) 2 r=point x ⟨r,y.im⟩ := by funext j; fin_cases j <;> rfl
  have v (x y : ℂ) (r : ℝ) : Function.update (point x y) 3 r=point x ⟨y.re,r⟩ := by funext j; fin_cases j <;> rfl
  have a := line (point x z) 2 (fun s ↦ by rw [u]; exact all 0 _) y.re
  have b := line (point x ⟨y.re,z.im⟩) 3 (fun s ↦ by rw [v]; exact all 1 _) y.im
  rw [u] at a; rw [v] at b; exact neq (b.trans a)

private theorem jets_at (p : P4) {x y z : ℂ} (h : eval (point x z) p≠0) :
    ∃ l, eval (point x y) (jet p l)≠0 := by
  by_cases hy : eval (point x y) p≠0
  · exact ⟨[],hy⟩
  obtain ⟨j,w,hs⟩ := nonconst (show eval (point x y) p ≠ eval (point x z) p by rw [not_not.mp hy]; exact h.symm)
  let q := pderiv (if j=0 then 2 else 3) p
  obtain ⟨l,hl⟩ := jets_at (y := y) q hs
  have join (l : List (Fin 2)) : jet p (l++[j])=jet q l := by induction l with | nil => rfl | cons a as ih => simp [jet,ih]
  exact ⟨l++[j],(join l).symm ▸ hl⟩
termination_by p.totalDegree
decreasing_by exact strict_degree (fun e ↦ hs (by rw [e,map_zero]))

private theorem some_jet (p : P4) (np : p≠0) (f : G) (den : f.den≠0) : ∃ l, ¬Contains (jet p l) f := by
  obtain ⟨v,hv⟩ : ∃ v : V 4, eval v p≠0 := by by_contra! bad; exact np (MvPolynomial.funext fun v ↦ (bad v).trans (map_zero _).symm)
  let z : ℂ := ⟨v 2,v 3⟩; let x : ℂ := ⟨v 0,v 1⟩
  have ve : point x z=v := by funext j; fin_cases j <;> rfl
  have c : Continuous (fun t : ℂ ↦ point t z) := by apply continuous_pi; intro j; fin_cases j <;> dsimp [point] <;> fun_prop
  have near := (p.continuous_eval.comp c).continuousAt.eventually_ne (ve ▸ hv : eval (point x z) p ≠ 0)
  have poles : ∀ᶠ u in (Filter.cofinite : Filter ℂ), u ∉ f.den.roots.toFinset := f.den.roots.toFinset.finite_toSet.compl_mem_cofinite
  obtain ⟨u,hu,hp⟩ := ((near.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] x ≤ 𝓝 x)).and (poles.filter_mono (nhdsNE_le_cofinite x))).exists
  obtain ⟨l,hl⟩ := jets_at (y := f.val u) p hu; exact ⟨l,fun cont ↦ hl (cont u (fun he ↦ hp (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots den).mpr he))))⟩

/-- One nonzero carrier of controlled degree per graph. At each actual
wall hit with distinct names at least ONE of the two preselected carriers
vanishes. In particular a contained graph is not discarded wholesale. -/
theorem wall_carriers {A : Type*} (f : A → G) {D : ℕ} (hd : ∀ i,bounded (f i) D) (den : ∀ i,(f i).den≠0)
    (p : P4) (np : p≠0) : ∃ F : A → PP, (∀ i, F i≠0 ∧ (F i).totalDegree≤(2*D+1)*p.totalDegree) ∧
    ∀ i j x, (f i).Distinct (f j) → (f i).Hit (f j) x → eval (point x ((f i).val x)) p=0 →
      eval (xy x) (F i)=0 ∨ eval (xy x) (F j)=0 := by
  have ex (i : A) : ∃ k : ℕ, ∃ l, l.length=k ∧ ¬Contains (jet p l) (f i) := by
    obtain ⟨l,hl⟩ := some_jet p np _ (den i); exact ⟨l.length,l,rfl,hl⟩
  let k (i : A) := Nat.find (ex i)
  choose path len nc using fun i ↦ Nat.find_spec (ex i)
  choose F deg rd using fun i ↦ graph_pull _ (hd i) (jet p (path i))
  refine ⟨F,fun i ↦ ⟨?_,(deg i).trans (Nat.mul_le_mul_left _ (jet_degree ..))⟩,?_⟩
  · intro z; apply nc i; intro x nx; obtain ⟨c,cp,h⟩ := rd i x nx; rw [z,map_zero] at h; exact (mul_eq_zero.mp h.symm).resolve_left cp.ne'
  · have charge (i j : A) (ord : k i ≤ k j) (x : ℂ) (dif : (f i).Distinct (f j)) (hit : (f i).Hit (f j) x) (wall : eval (point x ((f i).val x)) p=0) : eval (xy x) (F i)=0 := by
      obtain ⟨c,_,eq⟩ := rd i x hit.1; rw [eq]; apply mul_eq_zero_of_right
      cases el : path i with
      | nil => exact wall
      | cons a l =>
        have lt : l.length<k i := by have := len i; rw [el,List.length_cons] at this; change l.length< Nat.find (ex i); omega
        have con (u : A) (small : l.length<k u) : Contains (jet p l) (f u) := not_not.mp (fun bad ↦ Nat.find_min (ex u) small ⟨l,rfl,bad⟩)
        have h := contact _ dif hit (con i lt) (con j (lt.trans_le ord)); fin_cases a; exact h.1; exact h.2
    intro i j x d hit eq; rcases le_total (k i) (k j) with h|h
    · exact Or.inl (charge i j h x d hit eq)
    · exact Or.inr (charge j i h x (Ne.symm d) ⟨hit.2.1,hit.1,hit.2.2.symm⟩ (hit.2.2 ▸ eq))

end
end Research104.VerticalCut
