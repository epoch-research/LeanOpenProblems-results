import Submission.Proof.FiberSweepRay

/-! Choosing a SINGLE real ray, including its transverse scalar test. The
only use of the scalar coincidence sets is their finiteness, not their size
as a crossing bill. -/
namespace Research104.FiberSweep
noncomputable section
open Polynomial Finset
open scoped Classical
set_option linter.unusedSimpArgs false

private theorem avoid (S : Finset (Polynomial ℂ)) (hn : ∀ p ∈ S, p ≠ 0) :
    ∃ c : ℝ, ∀ p ∈ S, p.eval (c:ℂ) ≠ 0 := by
  let B := S.biUnion (fun p => p.roots.toFinset)
  have hb := B.finite_toSet.preimage Complex.ofReal_injective.injOn
  obtain ⟨c,hc⟩ := hb.exists_notMem
  refine ⟨c,fun p hp he => hc ?_⟩
  exact mem_biUnion.mpr ⟨p,hp,Multiset.mem_toFinset.mpr ((mem_roots (hn p hp)).mpr he)⟩

/-- Value in real fiber coordinates, viewed in the split complex coefficient ring. -/
def Wall.value (P : Wall) (x u v : ℂ) := ∑ j ∈ P.terms, atBase x (P.base j)*u^j.1*v^j.2

theorem Wall.eval_ray (P : Wall) (x u v c r : ℂ) : (P.ray x u v c).eval r = P.value x (u+r) (v+c*r) := by
  simp [Wall.ray,Wall.value,eval_finsetSum]

/-- One fiber coefficient really is nonzero. Its polynomial in two REAL
variables cannot vanish on the real plane, even with complex coefficients. -/
theorem Wall.real_witness (P : Wall) (x : ℂ) (j : ℕ × ℕ) (hj : j ∈ P.terms) (nz : atBase x (P.base j) ≠ 0) :
    ∃ u v : ℝ, P.value x u v ≠ 0 := by
  let f : Bi := ∑ k ∈ P.terms, C (monomial k.1 (atBase x (P.base k)))*X^k.2
  have coeff : (f.coeff j.2).coeff j.1 = atBase x (P.base j) := by
    simp only [f,finsetSum_coeff,coeff_C_mul_X_pow]; rw [sum_eq_single j]
    · simp [coeff_monomial]
    · intro k _ h; split_ifs with he <;> simp [coeff_monomial]; grind
    · simp [hj]
  have ne : f.coeff j.2 ≠ 0 := fun e => nz (coeff ▸ (by simp [e] : (f.coeff j.2).coeff j.1=0))
  obtain ⟨u,hu⟩ := avoid {f.coeff j.2} (by simpa)
  let g := f.map (evalRingHom (u:ℂ))
  have neu : g ≠ 0 := fun e => hu _ (mem_singleton_self _) (by simpa [g] using congrArg (fun p : Polynomial ℂ => p.coeff j.2) e)
  obtain ⟨v,hv⟩ := avoid {g} (by simpa)
  refine ⟨u,v,?_⟩
  have hh := hv g (mem_singleton_self _)
  simpa only [g,f,Wall.value,Polynomial.map_sum,Polynomial.map_mul,map_C,map_X,Polynomial.map_pow,eval_finsetSum,
    eval_mul,eval_C,eval_pow,eval_X,coe_evalRingHom,eval_monomial] using hh

/-- Pick a regular test base for *all* finite graphs at once, not a fresh
zero-count per window. Vertical-only `q` is excluded by the genuine arc and
positive outer degree interface. -/
theorem regular_test_base {G : Type*} [Fintype G] {q : Bi} {d L : ℕ} (hi : Irreducible q)
    (pos : 0<q.natDegree) (hq : Box d q) (arc : Set.Infinite {x : ℂ | atBase x q=0})
    (P : Wall) (hP : P.Bounded L) (genuine : ∃ j ∈ P.terms, ¬q ∣ P.base j)
    (f : G → Graph) (den : ∀ i, (f i).den ≠ 0)
    (ne : ∀ i j, i≠j → (f i).Distinct (f j)) :
    ∃ x, atBase x q=0 ∧ (∃ u v : ℝ, P.value x u v ≠ 0) ∧
      (∀ i, (f i).den.eval x ≠ 0) ∧ Function.Injective (fun i => (f i).val x) := by
  obtain ⟨j,hj,non⟩ := genuine
  obtain ⟨E,_,cover⟩ := base_eliminant hi pos hq (hP j hj).2 non
  let poles := univ.biUnion fun i => (f i).den.roots.toFinset
  let cross := fun ij : G × G => (f ij.1).num*(f ij.2).den-(f ij.2).num*(f ij.1).den
  let meets := univ.biUnion fun ij => (cross ij).roots.toFinset
  obtain ⟨x,hx,bad⟩ := arc.exists_notMem_finset (E ∪ poles ∪ meets)
  have no (i : G) : (f i).den.eval x ≠ 0 := fun e => bad (by
    apply mem_union_left; apply mem_union_right; exact mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots (den i)).mpr e)⟩)
  refine ⟨x,hx,P.real_witness _ _ hj (fun e => bad (by simp [cover _ hx e])),no,?_⟩
  intro i k eq; by_contra neq
  have nonz : cross (i,k) ≠ 0 := sub_ne_zero.mpr (ne i k neq)
  have he : (cross (i,k)).eval x=0 := by
    simpa [cross,sub_eq_zero] using (div_eq_div_iff (no i) (no k)).mp eq
  exact bad (mem_union_right _ (mem_biUnion.mpr ⟨(i,k),mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots nonz).mpr he)⟩))

private theorem slope_test (P : Wall) (x : ℂ) (u v : ℝ) (witness : ∃ y z : ℝ, P.value x y z ≠ 0) :
    ∃ B : Polynomial ℂ, B ≠ 0 ∧ ∀ c : ℝ, B.eval (c:ℂ) ≠ 0 → P.ray x u v c ≠ 0 := by
  obtain ⟨y,z,hn⟩ := witness
  let Q : Polynomial ℂ := ∑ j ∈ P.terms, C (atBase x (P.base j)*(z:ℂ)^j.2)*X^j.1
  have Qeval (a : ℂ) : Q.eval a=P.value x a z := by simp [Q,Wall.value,eval_finsetSum,mul_right_comm]
  have nz : Q ≠ 0 := fun e => hn (by rw [←Qeval,e,eval_zero])
  obtain ⟨a,ha⟩ := avoid {Q,X-C (u:ℂ)} (by simpa using And.intro nz (X_sub_C_ne_zero (u:ℂ)))
  have ha' : a ≠ u := fun eq => ha _ (mem_insert_of_mem (mem_singleton_self _)) (by simp [eq])
  let B : Polynomial ℂ := ∑ j ∈ P.terms, C (atBase x (P.base j)*(a:ℂ)^j.1)*(C (v:ℂ)+X*C ((a:ℂ)-u))^j.2
  have Beval (c : ℂ) : B.eval c=P.value x a (v+c*((a:ℂ)-u)) := by simp [B,Wall.value,eval_finsetSum]
  have Bne : B ≠ 0 := by
    intro zero; have e := Beval (((z:ℂ)-v)/(a-u)); rw [zero,eval_zero,div_mul_cancel₀ _ (sub_ne_zero.mpr (Complex.ofReal_injective.ne ha'))] at e
    exact ha Q (mem_insert_self ..) (by rw [Qeval]; simpa using e.symm)
  refine ⟨B,Bne,fun c e he => e ?_⟩
  rw [Beval]
  have eq := P.eval_ray x u v c ((a:ℂ)-u); simpa [he] using eq.symm

/-- One real direction common to all graph rays, also separating every pair
of different positions at the test base in the perpendicular coordinate. -/
theorem common_direction {G : Type*} [Fintype G] (P : Wall) (x : ℂ) (u v : G → ℝ)
    (w : ∃ y z : ℝ, P.value x y z ≠ 0) (inj : Function.Injective fun i => (u i,v i)) :
    ∃ c : ℝ, (∀ i, P.ray x (u i) (v i) c ≠ 0) ∧ Function.Injective (fun i => v i-c*u i) := by
  choose B non ok using fun i => slope_test P x (u i) (v i) w
  let diff (z : G × G) : Polynomial ℂ := C ((v z.1:ℂ)-v z.2)-X*C ((u z.1:ℂ)-u z.2)
  have diffNe (i j : G) (h : i≠j) : diff (i,j) ≠ 0 := by
    intro eq; have e := congrArg (fun p : Polynomial ℂ => p.coeff 0) eq
    have e' := congrArg (fun p : Polynomial ℂ => p.coeff 1) eq
    simp [diff,coeff_X_mul,coeff_C,sub_eq_zero] at e e'
    exact h (inj (Prod.ext e'.symm e))
  let pair := (univ : Finset (G×G)).filter fun z => z.1 ≠ z.2
  obtain ⟨c,hc⟩ := avoid ((univ.image B) ∪ pair.image diff) (by
    intro b hb; rcases mem_union.mp hb with hb|hb
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb; exact non i
    · obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp hb; exact diffNe i j (mem_filter.mp hm).2)
  refine ⟨c,fun i => ok i _ (hc _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))),?_⟩
  intro i j eq; by_contra n
  have h := hc (diff (i,j)) (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,n⟩)))
  apply h; simp only [diff,eval_sub,eval_C,eval_mul,eval_X]; norm_cast; linarith

private theorem box_sub {A B : Bi} {n : ℕ} (h : Box n A) (k : Box n B) : Box n (A-B) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.1 k.1),fun i => ?_⟩
  rw [coeff_sub]; exact (natDegree_sub_le ..).trans (max_le (h.2 i) (k.2 i))

/-- Finite projected coincidences, only used to choose a separation radius.
This bill must NOT be used as the number of swaps in `Movie`. -/
theorem scalar_pool {q : Bi} {d D : ℕ} (hi : Irreducible q) (pos : 0<q.natDegree) (hq : Box d q)
    (A B : Coord) (a : A.bounded D) (b : B.bounded D) (c : ℂ)
    (sep : ∃ x u v U V, atBase x q=0 ∧ A.Read x u v ∧ B.Read x U V ∧ v-c*u ≠ V-c*U) :
    ∃ E : Finset ℂ, E.card ≤ 2*d*(D+D) ∧ ∀ x u v U V, atBase x q=0 → A.Read x u v → B.Read x U V →
      v-c*u=V-c*U → x ∈ E := by
  let F := (A.vert*B.den-B.vert*A.den)-C (C c)*(A.hor*B.den-B.hor*A.den)
  have box : Box (D+D) F := box_sub (box_sub (a.2.2.mul b.1) (b.2.2.mul a.1))
    (by simpa using (Box.scalar c).mul (box_sub (a.2.1.mul b.1) (b.2.1.mul a.1)))
  have ev (x u v U V : ℂ) (h : A.Read x u v) (k : B.Read x U V) :
      atBase x F=atBase x A.den*atBase x B.den*((v-c*u)-(V-c*U)) := by
    have sc : atBase x (C (C c)) = c := by simp [atBase]
    simp only [F,map_sub,map_mul,sc,h.2.1,h.2.2,k.2.1,k.2.2]; ring
  obtain ⟨x,u,v,U,V,hx,ha,hb,hn⟩ := sep
  have non : ¬ q ∣ F := by
    rintro ⟨g,e⟩; have eq := ev x u v U V ha hb; rw [e,map_mul,hx,zero_mul] at eq
    exact (mul_ne_zero (mul_ne_zero ha.1 hb.1) (sub_ne_zero.mpr hn)) eq.symm
  obtain ⟨E,sz,hit⟩ := base_eliminant hi pos hq box non
  exact ⟨E,sz,fun z u v U V hqz ha hb e => hit _ hqz (by rw [ev z u v U V ha hb,e,sub_self,mul_zero])⟩

end
end Research104.FiberSweep
