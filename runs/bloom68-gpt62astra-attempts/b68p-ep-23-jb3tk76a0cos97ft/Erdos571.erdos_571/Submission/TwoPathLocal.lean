import Submission.RegCounting

/-! # From oriented two-path counts to a local heavy relation

A pair is ordered; a path has distinct endpoints. The count sums over its
actual middle in the host. No balance between the two host sides is assumed.
-/
namespace E571.TwoPath
open Finset SimpleGraph
noncomputable section
variable {n : ℕ} (H : Host n)

open scoped Classical in
def middles (x y : Fin n) : Finset (Fin n) := H.G.neighborFinset x ∩ H.G.neighborFinset y

@[simp] theorem mem_middles {x y z : Fin n} : z ∈ middles H x y ↔ H.G.Adj x z ∧ H.G.Adj y z := by
  classical simp [middles]

theorem middles_comm (x y : Fin n) : middles H x y = middles H y x := inter_comm ..

/-- The (symmetric) heavy-pair graph on the specified end side. -/
def heavy (s : Bool) (M : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ H.side x = s ∧ H.side y = s ∧ M ≤ #(middles H x y)
  symm := ⟨fun x y ⟨hne,hx,hy,hm⟩ => ⟨hne.symm,hy,hx,middles_comm H x y ▸ hm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open scoped Classical in
def pathsAt (s : Bool) (M : ℕ) (z : Fin n) : ℕ :=
  ∑ x ∈ H.G.neighborFinset z, #((H.G.neighborFinset z).filter ((heavy H s M).Adj x))

def heavyPaths (s : Bool) (M : ℕ) : ℕ := ∑ z, pathsAt H s M z

/-- `L * heavyPaths ≥ n*d²`, without natural-number division or rounding. -/
def Abundant (s : Bool) (M d L : ℕ) := n*d^2 ≤ L * heavyPaths H s M

section Observations
variable (s : Bool) (M : ℕ)

open scoped Classical in
/-- Oriented paths written in their traversal order `(x,z,y)`. -/
def triples : Finset (Fin n × Fin n × Fin n) :=
  univ.filter fun p => H.G.Adj p.2.1 p.1 ∧ H.G.Adj p.2.1 p.2.2 ∧ (heavy H s M).Adj p.1 p.2.2

@[simp] lemma mem_triples {x z y : Fin n} : (x,z,y) ∈ triples H s M ↔
    H.G.Adj x z ∧ H.G.Adj z y ∧ x ≠ y ∧ H.side x = s ∧ H.side y = s ∧ M ≤ #(middles H x y) := by
  classical
  change (_ ∈ univ.filter _) ↔ _
  rw [mem_filter]; simp [heavy,adj_comm (u := z) (v := x)]

lemma card_triples : #(triples H s M) = heavyPaths H s M := by
  classical
  simp only [triples,card_filter,Fintype.sum_prod_type,heavyPaths,pathsAt,neighborFinset_eq_filter,sum_filter]
  rw [sum_comm]; apply sum_congr rfl; intro z _; apply sum_congr rfl; intro x _
  by_cases hx : H.G.Adj z x
  · simp only [hx,true_and,if_true,ite_and]
  · simp [hx]

/-- Thus a lower bound can be supplied by any injectively labelled family
of observed paths; it need not be an enumeration of *all* heavy paths. -/
lemma abundant_of_observations {O : Type*} [Fintype O] (t : O → Fin n × Fin n × Fin n)
    (inj : Function.Injective t) (valid : ∀ i, t i ∈ triples H s M) {d L : ℕ}
    (many : n*d^2 ≤ L * Fintype.card O) : Abundant H s M d L := by
  classical
  apply many.trans; apply Nat.mul_le_mul_left
  rw [← card_triples,← card_univ (α := O),← card_image_of_injective _ inj]
  exact card_le_card (by rintro _ hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact valid i)

lemma abundant_iff_div_le {d L : ℕ} (hL : 0 < L) : Abundant H s M d L ↔
    (n:ℝ) * d^2 / L ≤ heavyPaths H s M := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hL),mul_comm (heavyPaths H s M : ℝ)]
  unfold Abundant; norm_cast

end Observations

/-- Local density parameter. We use successors to cover even the vacuous
cases `L=0` and `K=0` without a separate choice of constants. -/
def density (K L : ℕ) : ℝ := 1 / (4 * ((K:ℝ)+1)^2 * ((L:ℝ)+1))

theorem density_pos (K L : ℕ) : 0 < density K L := by unfold density; positivity

/-- A local end pool and a relation on it of large minimum degree. `D` is
the degree upper bound in the host, not the number of host vertices. -/
structure Pool (s : Bool) (M D : ℕ) (a : ℝ) where
  U : Finset (Fin n)
  nonempty : U.Nonempty
  size : #U ≤ D
  side : ∀ x ∈ U, H.side x = s
  N : Fin n → Finset (Fin n)
  sub : ∀ x, N x ⊆ U
  out : ∀ x ∉ U, N x = ∅
  many : ∀ x ∈ U, a*D ≤ (#(N x) : ℝ)
  ample : ∀ x y, y ∈ N x → M ≤ #(middles H x y)

open scoped Classical in
lemma localize {s : Bool} {M d K L : ℕ} (hn : 0 < n) (hd : 0 < d) (hK : 0 < K)
    (reg : H.Regular d K) (ab : Abundant H s M d L) :
    Nonempty (Pool H s M (K*d) (density K L)) := by
  classical
  let R := heavy H s M
  let D := K*d
  let a := density K L
  have hD : 0 < (D:ℝ) := by dsimp [D]; positivity
  have ha := density_pos K L
  obtain ⟨z,_,hz⟩ := exists_max_image univ (pathsAt H s M) ⟨⟨0,hn⟩, mem_univ _⟩
  let W := H.G.neighborFinset z
  have hW : #W ≤ D := by simpa [W,D] using (reg z).2
  have hsum : heavyPaths H s M ≤ n * pathsAt H s M z := by
    simpa [heavyPaths] using sum_le_sum (s := univ) (fun x hx => hz x hx)
  have hlocal : d^2 ≤ L * pathsAt H s M z := Nat.le_of_mul_le_mul_left
    (ab.trans ((Nat.mul_le_mul_left L hsum).trans_eq (by ring))) hn
  have roweq (u : Finset (Fin n)) (x : Fin n) : Reg.row R u x = (#(u.filter (R.Adj x)) : ℝ) := by
    simp only [Reg.row, Reg.entry, natCast_card_filter]
  have hcast : Reg.mass R W W = (pathsAt H s M z : ℝ) := by simp [Reg.mass,pathsAt,W,R,roweq]
  have hm : 4*a*D^2 ≤ Reg.mass R W W := by
    have h : (d:ℝ)^2 ≤ L * Reg.mass R W W := by rw [hcast]; exact_mod_cast hlocal
    have hm₀ : 0 ≤ Reg.mass R W W := by rw [hcast]; positivity
    have h' : (d:ℝ)^2 ≤ ((L:ℝ)+1) * Reg.mass R W W := by nlinarith only [hm₀,h]
    have hk' : (K:ℝ)^2 * (d:ℝ)^2 ≤ ((K:ℝ)+1)^2 * (d:ℝ)^2 := by gcongr; linarith
    have hc := hk'.trans (mul_le_mul_of_nonneg_left h' (sq_nonneg ((K:ℝ)+1)))
    dsimp [a,density,D]; push_cast
    field_simp [show (K:ℝ)+1 ≠ 0 by positivity,show (L:ℝ)+1 ≠ 0 by positivity]; nlinarith only [hc]
  let val (u : Finset (Fin n)) := Reg.mass R u u - 2*a*D*#u
  obtain ⟨U,hUW,hmax⟩ := exists_max_image W.powerset val W.powerset_nonempty
  simp only [mem_powerset] at hUW hmax
  have hv : 0 < val U := by
    apply lt_of_lt_of_le _ (hmax W Subset.rfl); unfold val
    have hcost := mul_le_mul_of_nonneg_left (show (#W:ℝ) ≤ D by exact_mod_cast hW)
      (show 0 ≤ 2*a*D by positivity)
    nlinarith only [hm,hcost,show 0 < a*(D:ℝ)^2 by positivity]
  have hne : U.Nonempty := by
    apply nonempty_iff_ne_empty.mpr; rintro rfl; simp [val,Reg.mass] at hv
  have hmin (x : Fin n) (hx : x ∈ U) : a*D ≤ (#(U.filter (R.Adj x)) : ℝ) := by
    have h := hmax (U.erase x) ((erase_subset ..).trans hUW)
    have hc : (#(U.erase x) : ℝ) + 1 = #U := by exact_mod_cast card_erase_add_one hx
    dsimp only [val] at h; rw [← hc] at h; rw [← roweq]
    nlinarith only [h, Reg.mass_erase R hx]
  refine ⟨⟨U,hne,(card_le_card hUW).trans hW,?_,fun x => if x ∈ U then U.filter (R.Adj x) else ∅,?_,?_,?_,?_⟩⟩
  · intro x hx
    have hpos := (show 0 < a*(D:ℝ) by positivity).trans_le (hmin x hx)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(U.filter (R.Adj x)) by exact_mod_cast hpos)
    exact (mem_filter.mp hy).2.2.1
  · intro x; split_ifs <;> simp
  · intro x hx; simp [hx]
  · intro x hx; simpa only [if_pos hx] using hmin x hx
  · intro x y hy; split_ifs at hy <;> simp_all only [notMem_empty]
    exact (mem_filter.mp hy).2.2.2.2

end
end E571.TwoPath
