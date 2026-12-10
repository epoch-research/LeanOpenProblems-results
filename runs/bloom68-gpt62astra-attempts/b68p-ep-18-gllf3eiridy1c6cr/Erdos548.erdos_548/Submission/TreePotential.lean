import Mathlib

/-!
# Tree embeddings via deletion operators

The operator `X v` on functions of vertex sets deletes `v` with weight `1 / |S|` if
`v ∈ S`, and gives zero otherwise. These operators commute and `X v * X v = 0`.
Let `N G v` sum the deletion operators of neighbors of `v`. The finite geometric sum
`Bv G v` accounts for skipping any number of nonneighbors of `v` before choosing a
neighbor. The key identity is `1 - Bv G v * N G v = Bv G v * (1 - L n)`, where
`L n` sums the deletion operators of all vertices.

For a tree `F` with an edge, weight each homomorphism `f : F → G` by the product,
for `a ∈ V(F)`, of `X (f a) * (Bv G (f a)) ^ (deg_F(a) - 1)`. A collision kills
the weight. Evaluate the sum of weights on the function `g(S) = |S| + 1` at the
full vertex set: this is the `score`. On an initial edge the score is `2e(G)/n`.
Growing a leaf at `a` amounts to multiplying the old weight by `Bv G v * N G v`,
where `v = f a`, after summing over images of the leaf.

Since `(1 - L n) g = 1`, the score lost is thus the sum of the old weights with one
extra factor of `Bv G v`, evaluated on the constant one. The extra factor changes
the exponent at `a` so that every exponent is the number of children when rooting
at `a`. `RootBound` bounds this rooted sum, sliced by root image, by the respective
`X v` on the constant one. It is preserved on growing a leaf since `Bv G v * N G v`
acts contractively on one. Summing in `v` shows that at most one unit of score is
lost. Hence the average-degree hypothesis leaves positive score after the last leaf.
-/

namespace Erdos548.TreePotential
noncomputable section
open Finset
open scoped BigOperators IsMulCommutative

abbrev V (n : ℕ) := Fin n
abbrev B (n : ℕ) := Finset (V n) → ℚ
variable {n : ℕ}

def del (i : V n) : Module.End ℚ (B n) where
  toFun f S := if i ∈ S then f (S.erase i) / S.card else 0
  map_add' f g := by funext S; by_cases h : i ∈ S <;> simp [h,add_div]
  map_smul' c f := by funext S; by_cases h : i ∈ S <;> simp [h,mul_div_assoc]

@[simp] theorem del_apply (i : V n) (f : B n) (S : Finset (V n)) :
    del i f S = if i ∈ S then f (S.erase i) / S.card else 0 := rfl

theorem del_comm (i j : V n) : del i * del j = del j * del i := by
  apply LinearMap.ext; intro f; funext S; simp only [Module.End.mul_apply,del_apply]
  by_cases hij : i=j
  · subst j; rfl
  · have ex : (S.erase i).erase j = (S.erase j).erase i := by ext a; simp [and_left_comm]
    by_cases hi : i∈S <;> by_cases hj : j∈S <;>
      simp [hi,hj,hij,Ne.symm hij,ex,Finset.card_erase_of_mem]

abbrev alg (n : ℕ) := Algebra.adjoin ℚ (Set.range (@del n))
instance : IsMulCommutative (alg n) := Algebra.isMulCommutative_adjoin ℚ <| by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact del_comm i j
abbrev A (n : ℕ) := ↥(alg n)

def X (v : V n) : A n := ⟨del v, Algebra.subset_adjoin ⟨_,rfl⟩⟩
def act (a : A n) (f : B n) : B n := a.val f
@[simp] theorem act_X (v : V n) (f : B n) : act (X v) f = del v f := rfl
@[simp] theorem act_mul (a b : A n) (f : B n) : act (a*b) f = act a (act b f) := rfl
@[simp] theorem act_one (f : B n) : act (1 : A n) f = f := rfl
@[simp] theorem act_zero (f : B n) : act (0 : A n) f = 0 := rfl
@[simp] theorem act_add (a b : A n) (f : B n) : act (a+b) f = act a f + act b f := rfl
@[simp] theorem act_sub (a b : A n) (f : B n) : act (a-b) f = act a f - act b f := rfl
@[simp] theorem act_sub_arg (a : A n) (f g : B n) : act a (f-g) = act a f - act a g := a.val.map_sub _ _
@[simp] theorem act_sum {I} (s : Finset I) (a : I → A n) (f : B n) :
    act (∑ i ∈ s, a i) f = ∑ i ∈ s, act (a i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s h ih => simp [h,ih]
@[simp] theorem act_sum_arg {I} (s : Finset I) (a : A n) (f : I → B n) :
    act a (∑ i ∈ s, f i) = ∑ i ∈ s, act a (f i) := map_sum a.val _ _

theorem act_ext {a b : A n} (h : ∀ f S, act a f S = act b f S) : a=b := by
  apply Subtype.ext; ext f S; exact h _ _
@[simp] theorem X_sq (v : V n) : X v * X v = 0 := by
  apply act_ext; intros; simp

-- A positive linear operator, expressed as monotonicity on test vectors.
def Pos (a : A n) := Monotone (act a)
theorem pos_X (v : V n) : Pos (X v) := by
  intro f g h S; simp; split <;> simp_all [div_le_div_of_nonneg_right (h _) (by positivity : (0:ℚ)≤ S.card)]
theorem pos_zero : Pos (0 : A n) := by intro f g h; simp
theorem pos_one : Pos (1 : A n) := by intro f g h; simpa using h
theorem Pos.mul {a b : A n} (ha : Pos a) (hb : Pos b) : Pos (a*b) := by
  intro f g h; exact ha (hb h)
theorem Pos.pow {a : A n} (ha : Pos a) (j : ℕ) : Pos (a^j) := by
  induction j with | zero => simpa using pos_one | succ j ih => simpa [pow_succ] using ih.mul ha
theorem pos_sum {I} (s : Finset I) (a : I → A n) (h : ∀ i ∈ s, Pos (a i)) : Pos (∑ i ∈ s, a i) := by
  intro f g hfg; simpa only [act_sum] using Finset.sum_le_sum fun i hi => h i hi hfg

def C (s : Finset (V n)) : A n := ∑ i ∈ s, X i
abbrev L (n : ℕ) : A n := C univ

theorem pos_C (s : Finset (V n)) : Pos (C s) := pos_sum _ _ fun _ _ => pos_X _
theorem C_pow_vanish (s : Finset (V n)) (j : ℕ) (f : B n) (S : Finset (V n))
    (h : S.card < j) : act (C s ^ j) f S = 0 := by
  induction j generalizing S with
  | zero => omega
  | succ j ih =>
    rw [pow_succ',act_mul]; simp only [C,act_sum,Finset.sum_apply,act_X,del_apply]
    apply Finset.sum_eq_zero; intro i hi; split <;> rename_i hmem
    · change act (C s ^ j) f (S.erase i) / _ = 0
      rw [ih (S.erase i) (by have := S.card_erase_lt_of_mem hmem; omega),zero_div]
    · rfl

def R (s : Finset (V n)) : A n := ∑ j ∈ range (n+1), C s ^ j

theorem R_inv (s : Finset (V n)) : R s * (1 - C s) = 1 := by
  have hz : (C s)^(n+1)=0 := by
    apply act_ext; intro f S; exact C_pow_vanish s _ f S (by have := S.card_le_univ; simpa using Nat.lt_succ_of_le this)
  calc
    _ = 1 - (C s)^(n+1) := geom_sum_mul_neg (C s) (n+1)
    _ = 1 := by rw [hz]; exact sub_zero (1 : A n)

theorem pos_R (s : Finset (V n)) : Pos (R s) := pos_sum _ _ fun j _ => (pos_C s).pow j

def g (n : ℕ) : B n := fun S => (S.card:ℚ)+1

theorem L_one_le : act (L n) (1 : B n) ≤ 1 := by
  intro S; simp only [L,C,act_sum,Finset.sum_apply,act_X,del_apply,Pi.one_apply]
  rw [←Finset.sum_filter]; simp; by_cases h : S.card=0 <;> simp [h]

theorem L_g : act (1 - L n) (g n) = 1 := by
  ext S; simp only [L,C,act_sub,act_one,act_sum,Finset.sum_apply,act_X,del_apply,g,Pi.sub_apply,Pi.one_apply]
  rw [←Finset.sum_filter]; simp; by_cases h : S.card=0
  · have : S=∅ := card_eq_zero.mp h; simp [this]
  · have : ∀ i ∈ S, (((S.erase i).card:ℚ)+1)/(S.card:ℚ) = 1 := by
      intro i hi; have he : (((S.erase i).card:ℚ)+1) = S.card := by exact_mod_cast S.card_erase_add_one hi
      rw [he]; exact div_self (by exact_mod_cast h)
    rw [Finset.sum_congr rfl this]; simp

variable (G : SimpleGraph (V n)) [DecidableRel G.Adj]
abbrev N (v : V n) : A n := C (G.neighborFinset v)
abbrev Bv (v : V n) : A n := R (G.neighborFinset v)ᶜ

theorem resolve (v : V n) : 1 - Bv G v * N G v = Bv G v * (1-L n) := by
  have eqv : C (G.neighborFinset v)ᶜ + N G v = L n := by
    simpa [C,N,L,add_comm] using (Finset.sum_add_sum_compl (G.neighborFinset v) X)
  have z := R_inv (G.neighborFinset v)ᶜ
  change Bv G v * (1 - C (G.neighborFinset v)ᶜ) = 1 at z
  rw [←eqv]; linear_combination -z

theorem contract (v : V n) : act (Bv G v * N G v) (1 : B n) ≤ 1 := by
  have d := congrArg (fun a : A n => act a (1 : B n)) (resolve G v)
  simp only [act_sub,act_one,act_mul] at d
  have h0 : 0 ≤ (1 : B n) - act (L n) 1 := sub_nonneg.mpr L_one_le
  have hh := pos_R (G.neighborFinset v)ᶜ h0
  change act (Bv G v) 0 ≤ act (Bv G v) (1-act (L n) 1) at hh
  have ha : act (Bv G v) (0 : B n)=0 := (Bv G v).val.map_zero
  rw [ha,←d] at hh; exact sub_nonneg.mp hh

theorem edge_eval (i j : V n) (h : i ≠ j) : act (X i * X j) (g n) univ = (1:ℚ)/n := by
  simp only [act_mul,act_X,del_apply,mem_univ,if_true,mem_erase,ne_eq,Ne.symm h,not_false_eq_true,
    and_self,g,card_univ,Fintype.card_fin]
  have hj : j∈(univ.erase i : Finset (V n)) := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have e : ((((univ.erase i).erase j).card:ℚ)+1) = ((univ.erase i).card : ℚ) := by
    exact_mod_cast card_erase_add_one hj
  have hp : (0:ℚ) < ((univ.erase i).card:ℚ) := by exact_mod_cast card_pos.mpr ⟨j,hj⟩
  rw [e,div_self hp.ne']
end
end Erdos548.TreePotential

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace Erdos548.TreePotential
noncomputable section
open Finset
open scoped BigOperators IsMulCommutative
variable {n : ℕ} (G : SimpleGraph (V n)) [DecidableRel G.Adj]
variable {I : Type*} [Fintype I]

def stepX (u v : V n) : A n := if G.Adj u v then X v else 0

theorem step_pos (u v : V n) : Pos (stepX G u v) := by
  unfold stepX; split <;> first | exact pos_X _ | exact pos_zero

theorem sum_step (u : V n) : ∑ v, stepX G u v = N G u := by
  classical
  simp only [stepX,←Finset.sum_filter,N,C]; congr 1; ext; simp

def slice (M : I → A n) (p : I → V n) (v : V n) : A n := ∑ i, if p i=v then M i else 0

def RootBound (M : I → A n) (p : I → V n) :=
  ∀ v, act (slice M p v * Bv G v) (1 : B n) ≤ act (X v) 1

lemma regroup (M : I → A n) (p : I → V n) (z : V n → A n) :
    ∑ v, slice M p v * z v = ∑ i, M i * z (p i) := by
  classical
  simp only [slice,Finset.sum_mul,ite_mul,zero_mul]; rw [Finset.sum_comm]; simp

lemma upper (v : V n) : act (X v * (Bv G v * N G v)) (1 : B n) ≤ act (X v) 1 :=
  pos_X _ (contract G v)

def edge (uv : V n × V n) : A n := X uv.1 * stepX G uv.1 uv.2
lemma edge_sym (u v : V n) : edge G (u,v) = edge G (v,u) := by
  by_cases h : G.Adj u v <;> simp [edge,stepX,h,G.adj_comm v u,mul_comm]
lemma edge_pos (s : V n × V n) : Pos (edge G s) := (pos_X _).mul (step_pos G _ _)
lemma edge_nonzero {u v : V n} (h : edge G (u,v) ≠ 0) : G.Adj u v := by
  by_contra h'; simp [edge,stepX,h'] at h
lemma edge_kill_l (u v : V n) : edge G (u,v) * X u = 0 := by
  change X u * _ * X u = _; rw [mul_right_comm,X_sq,zero_mul]
lemma edge_kill_r (u v : V n) : edge G (u,v) * X v = 0 := by rw [edge_sym,edge_kill_l]

lemma edge_slice_l (v : V n) : slice (edge G) Prod.fst v = X v * N G v := by
  simp only [slice,Fintype.sum_prod_type]; rw [Finset.sum_comm]
  simp [edge,←Finset.mul_sum,sum_step]
lemma edge_slice_r (v : V n) : slice (edge G) Prod.snd v = X v * N G v := by
  rw [←edge_slice_l]; simp only [slice,Fintype.sum_prod_type]; rw [Finset.sum_comm];
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; rw [edge_sym G j i]
lemma edge_root_l : RootBound G (edge G) Prod.fst := by
  intro v; rw [edge_slice_l, mul_assoc,mul_comm (N G v)]; exact upper G v
lemma edge_root_r : RootBound G (edge G) Prod.snd := by
  intro v; rw [edge_slice_r, mul_assoc,mul_comm (N G v)]; exact upper G v

def score (M : I → A n) : ℚ := act (∑ i, M i) (g n) univ
lemma edge_score : score (edge G) = (2 * (G.edgeFinset.card:ℚ)) / n := by
  classical
  have hv (u v : V n) : act (edge G (u,v)) (g n) univ = if G.Adj u v then (1:ℚ)/n else 0 := by
    by_cases h : G.Adj u v
    · simpa only [edge,stepX,h,if_true] using edge_eval u v h.ne
    · simp [edge,stepX,h]
  simp only [score,act_sum,Finset.sum_apply,Fintype.sum_prod_type,hv]
  have hd (u : V n) : (∑ v:V n, if G.Adj u v then (1:ℚ)/n else 0) = G.degree u / (n:ℚ) := by
    simp only [← Finset.sum_filter]; have he : univ.filter (G.Adj u) = G.neighborFinset u := by ext; simp
    simp [he,div_eq_mul_inv]
  simp only [hd,←Finset.sum_div,←Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]

def next (M : I → A n) (p : I → V n) (uv : I × V n) : A n :=
  M uv.1 * Bv G (p uv.1) * stepX G (p uv.1) uv.2
lemma next_pos (M : I → A n) (p : I → V n) (h : ∀ i, Pos (M i)) (s : I × V n) : Pos (next G M p s) :=
  ((h _).mul (pos_R _)).mul (step_pos G _ _)
lemma next_nonzero {M : I → A n} {p : I → V n} {i : I} {y : V n} (h : next G M p (i,y) ≠ 0) :
    M i ≠ 0 ∧ G.Adj (p i) y := by
  constructor
  · intro h'; simp [next,h'] at h
  · by_contra h'; simp [next,stepX,h'] at h
lemma next_nocoll {M : I → A n} {p : I → V n} {i : I} {y : V n} (h : next G M p (i,y) ≠ 0) :
    M i * X y ≠ 0 := by
  have h' := (next_nonzero G h).2; simp only [next,stepX,h',if_true] at h
  rw [mul_right_comm] at h; intro hh; simp [hh] at h

lemma next_kill_old {M : I → A n} {p : I → V n} {i : I} {y t : V n} (h : M i * X t = 0) :
    next G M p (i,y) * X t = 0 := by
  calc _ = M i * X t * (Bv G (p i) * stepX G (p i) y) := by unfold next; dsimp only; ac_rfl
       _ = _ := by rw [h,zero_mul]
lemma next_kill_new {M : I → A n} {p : I → V n} (i : I) (y : V n) : next G M p (i,y) * X y = 0 := by
  by_cases h : G.Adj (p i) y <;> simp [next,stepX,h,mul_assoc]

lemma next_loss (M : I → A n) (p : I → V n) :
    (∑ i, M i) - (∑ s, next G M p s) = (∑ v, slice M p v * Bv G v) * (1 - L n) := by
  rw [regroup,Finset.sum_mul,Fintype.sum_prod_type,←Finset.sum_sub_distrib M (fun i => ∑ y, next G M p (i,y))]
  apply Finset.sum_congr rfl; intro i _
  have hh := congrArg (fun a : A n => M i * a) (resolve G (p i))
  change M i * (1 - Bv G (p i) * N G (p i)) = _ at hh
  rw [mul_sub (M i) (1 : A n) _,mul_one] at hh
  simpa only [next,←Finset.mul_sum,sum_step,mul_assoc] using hh

lemma next_score (M : I → A n) (p : I → V n) (hr : RootBound G M p) :
    score M - score (next G M p) ≤ 1 := by
  calc score M - score (next G M p) = act ((∑ i, M i) - (∑ s, next G M p s)) (g n) univ := rfl
       _ = act (∑ v, slice M p v * Bv G v) (1 : B n) univ := by rw [next_loss,act_mul,L_g]
       _ ≤ ∑ v, act (X v) (1 : B n) univ := by
         simp only [act_sum,Finset.sum_apply]; exact Finset.sum_le_sum fun v _ => hr v univ
       _ ≤ _ := by simpa only [L,C,act_sum,Finset.sum_apply,Pi.one_apply] using (L_one_le (n:=n) univ)

lemma next_old (M : I → A n) (p a : I → V n) (h : ∀ i, Pos (M i)) (hr : RootBound G M a) :
    RootBound G (next G M p) (fun s => a s.1) := by
  intro v; apply le_trans _ (hr v)
  simp only [slice,Fintype.sum_prod_type,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_mul,ite_mul,zero_mul,act_sum]
  apply Finset.sum_le_sum; intro i _; split
  · simp only [next,←Finset.sum_mul,←Finset.mul_sum,sum_step];
    have eqv : M i * Bv G (p i) * N G (p i) * Bv G v = (M i * Bv G v) * (Bv G (p i) * N G (p i)) := by ac_rfl
    rw [eqv]; exact ((h _).mul (pos_R _)) (contract G _)
  · exact le_refl _

lemma next_slice_new (M : I → A n) (p : I → V n) (y : V n) :
    slice (next G M p) Prod.snd y = X y * ∑ v ∈ G.neighborFinset y, slice M p v * Bv G v := by
  classical
  have hh : (∑ v ∈ G.neighborFinset y, slice M p v * Bv G v) =
      ∑ i, M i * (if G.Adj (p i) y then Bv G (p i) else 0) := by
    calc _ = ∑ v, slice M p v * (if G.Adj v y then Bv G v else 0) := by
           simp only [mul_ite,mul_zero,←Finset.sum_filter]; congr 1; ext; simp [G.adj_comm]
         _ = _ := regroup M p _
  rw [hh,Finset.mul_sum]; simp only [slice,Fintype.sum_prod_type,Fintype.sum_ite_eq']
  apply Finset.sum_congr rfl; intro i _; by_cases h : G.Adj (p i) y <;> simp [next,stepX,h,mul_comm]

lemma next_new (M : I → A n) (p : I → V n) (hr : RootBound G M p) :
    RootBound G (next G M p) Prod.snd := by
  intro v; rw [next_slice_new,mul_right_comm]
  calc act (X v * Bv G v * _) (1 : B n) ≤ act (X v * Bv G v) (act (N G v) 1) := by
         apply ((pos_X v).mul (pos_R (G.neighborFinset v)ᶜ) : Pos (X v * Bv G v))
         change act (∑ u ∈ G.neighborFinset v, slice M p u * Bv G u) (1 : B n) ≤ act (N G v) 1
         simp only [N,C,act_sum]; exact Finset.sum_le_sum fun i _ => hr i
       _ ≤ act (X v) 1 := upper G v

end
end Erdos548.TreePotential

namespace Erdos548.TreePotential
noncomputable section
open Finset SimpleGraph
open scoped BigOperators IsMulCommutative
variable {n : ℕ} (G : SimpleGraph (V n)) [DecidableRel G.Adj]
variable {W : Type} [Fintype W] (T : SimpleGraph W)

/-- A finite family of weighted partial assignments. Only its nonzero operators must give copies. -/
structure Cert where
  I : Type
  [finiteI : Fintype I]
  im : I → W → V n
  mass : I → A n
  pos : ∀ i, Pos (mass i)
  roots : ∀ a, RootBound G mass (fun i => im i a)
  kill : ∀ i a, mass i * X (im i a) = 0
  inj : ∀ i, mass i ≠ 0 → Function.Injective (im i)
  maps : ∀ i, mass i ≠ 0 → ∀ {a b}, T.Adj a b → G.Adj (im i a) (im i b)
  bound : 2*(G.edgeFinset.card:ℚ)/n - ((Fintype.card W:ℚ)-2) ≤ score mass
attribute [instance] Cert.finiteI

theorem cert_two (hc : Fintype.card W = 2) : Nonempty (Cert G T) := by
  classical
  let e : W ≃ Fin 2 := Fintype.equivFinOfCardEq hc
  have alt : ∀ x y : Fin 2, x ≠ y → (x=0 ∧ y≠0) ∨ (y=0 ∧ x≠0) := by decide
  let f (s : V n × V n) (a : W) := if e a=0 then s.1 else s.2
  refine ⟨{
    I := V n × V n
    im := f
    mass := edge G
    pos := edge_pos G
    roots := ?_
    kill := ?_
    inj := ?_
    maps := ?_
    bound := ?_ }⟩
  · intro a; by_cases h : e a=0
    · simpa only [f,h,if_true] using edge_root_l G
    · simpa only [f,h,if_false] using edge_root_r G
  · rintro ⟨u,v⟩ a; by_cases h : e a=0
    · simpa only [f,h,if_true] using edge_kill_l G u v
    · simpa only [f,h,if_false] using edge_kill_r G u v
  · rintro ⟨u,v⟩ h a b eq; by_contra neg
    have uv := (edge_nonzero G h).ne
    rcases alt _ _ (e.injective.ne neg) with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact uv (by simpa [f,ha,hb] using eq)
    · exact uv (by simpa [f,ha,hb] using eq.symm)
  · rintro ⟨u,v⟩ h a b hab
    rcases alt _ _ (e.injective.ne hab.ne) with ⟨ha,hb⟩|⟨hb,ha⟩
    · simpa [f,ha,hb] using edge_nonzero G h
    · simpa [f,ha,hb] using (edge_nonzero G h).symm
  · simp [hc,edge_score]

abbrev Rest (z : W) := {a : W // a ≠ z}
lemma card_rest [DecidableEq W] (z : W) : Fintype.card (Rest z) = Fintype.card W - 1 := by
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x : W => x = z)

theorem cert_leaf [DecidableEq W] (z : W) (p : Rest z)
    (hp : ∀ b, T.Adj z b → b = p.val) (C : Cert G (T.induce ({z}ᶜ : Set W)))
    (hc : Fintype.card (Rest z) + 1 = Fintype.card W) : Nonempty (Cert G T) := by
  classical
  let par (i : C.I) := C.im i p
  let f (s : C.I × V n) (x : W) := if hx : x=z then s.2 else C.im s.1 ⟨x,hx⟩
  have lz (s : C.I × V n) : f s z = s.2 := by simp [f]
  have lo (s : C.I × V n) (a : Rest z) : f s a.val = C.im s.1 a := by simp [f,a.prop]; rfl
  refine ⟨{
    I := C.I × V n
    im := f
    mass := Erdos548.TreePotential.next G C.mass par
    pos := next_pos G C.mass par C.pos
    roots := ?_
    kill := ?_
    inj := ?_
    maps := ?_
    bound := ?_ }⟩
  · intro a; by_cases ha : a=z
    · subst a; simpa only [lz] using next_new G C.mass par (C.roots p)
    · let old : Rest z := ⟨a,ha⟩
      change RootBound G _ (fun s => f s old.val)
      simp only [lo]; exact next_old G C.mass par (fun i => C.im i old) C.pos (C.roots old)
  · rintro ⟨i,y⟩ a; by_cases ha : a=z
    · subst a; rw [lz]; exact next_kill_new G i y
    · let old : Rest z := ⟨a,ha⟩
      change Erdos548.TreePotential.next G C.mass par (i,y) * X (f (i,y) old.val) = 0
      rw [lo]; exact next_kill_old G (C.kill i old)
  · rintro ⟨i,y⟩ h a b eq
    have hn := (next_nonzero G h).1; have hy := next_nocoll G h
    have diff (d : Rest z) : y ≠ C.im i d := by intro he; apply hy; rw [he]; exact C.kill i d
    by_cases ha : a=z <;> by_cases hb : b=z
    · exact ha.trans hb.symm
    · subst a; exfalso; apply diff ⟨b,hb⟩
      change f (i,y) z = f (i,y) (⟨b,hb⟩ : Rest z).val at eq
      rw [lz,lo] at eq; exact eq
    · subst b; exfalso; apply diff ⟨a,ha⟩
      change f (i,y) (⟨a,ha⟩ : Rest z).val = f (i,y) z at eq
      rw [lz,lo] at eq; exact eq.symm
    · have e : C.im i ⟨a,ha⟩ = C.im i ⟨b,hb⟩ := by simpa [f,ha,hb] using eq
      exact congrArg Subtype.val (C.inj i hn e)
  · rintro ⟨i,y⟩ h a b hab
    obtain ⟨hn,hy⟩ := next_nonzero G h
    by_cases ha : a=z
    · subst a; rw [hp b hab,lz,lo]; exact hy.symm
    · by_cases hb : b=z
      · subst b; rw [hp a hab.symm,lz,lo]; exact hy
      · change G.Adj (f _ (⟨a,ha⟩ : Rest z).val) (f _ (⟨b,hb⟩ : Rest z).val)
        rw [lo,lo]; exact C.maps i hn hab
  · have h1 := next_score G C.mass par (C.roots p)
    have h0 := C.bound
    have hq : (Fintype.card (Rest z) : ℚ) + 1 = Fintype.card W := by exact_mod_cast hc
    change 2*(G.edgeFinset.card:ℚ)/n - ((Fintype.card (Rest z):ℚ)-2) ≤ score C.mass at h0
    linarith

theorem cert_exists (m : ℕ) : ∀ (W : Type) [Fintype W] (T : SimpleGraph W),
    Fintype.card W = m → T.IsTree → 2 ≤ m → Nonempty (Cert G T) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W fi T he ht hm
    classical
    by_cases htwo : m=2
    · exact cert_two G T (he.trans htwo)
    let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨z,hz⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨b,hzb,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
    let p : Rest z := ⟨b,hzb.ne.symm⟩
    have hrest := card_rest z
    have hT : (T.induce ({z}ᶜ : Set W)).IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hz,
      ht.isAcyclic.induce _⟩
    obtain ⟨C⟩ := ih (m-1) (by omega) (Rest z) (T.induce ({z}ᶜ : Set W)) (by omega) hT (by omega)
    exact cert_leaf G T z p huniq C (by omega)

/-- A host graph of average degree strictly greater than `k - 1` contains every `k`-edge tree. -/
theorem erdos_sos (n k : ℕ) (hk : k+1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k:ℚ)-1)/2*n < (G.edgeSet.ncard:ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    rw [Subsingleton.elim (α:=SimpleGraph (Fin 1)) T ⊥,bot_isContained_iff_card_le]; simpa using hk
  | succ k =>
    obtain ⟨C⟩ := cert_exists G (k+1+1) (Fin (k+1+1)) T (Fintype.card_fin _) hT (by omega)
    have hn : 0 < (n:ℚ) := by exact_mod_cast (by omega : 0<n)
    have hm : (G.edgeFinset.card:ℚ) = G.edgeSet.ncard := by rw [edgeFinset_card,Set.fintypeCard_eq_ncard]
    have hpos : 0 < 2*(G.edgeFinset.card:ℚ)/n - ((Fintype.card (Fin (k+1+1)):ℚ)-2) := by
      apply sub_pos.mpr; apply (lt_div_iff₀ hn).mpr
      rw [hm,Fintype.card_fin]; push_cast at *; linarith
    have hs := hpos.trans_le C.bound
    have exists_nonzero : ∃ i, C.mass i ≠ 0 := by
      by_contra! hz
      have : score C.mass=0 := by simp [score,hz]
      linarith
    obtain ⟨i,hi⟩ := exists_nonzero
    exact ⟨⟨⟨C.im i, C.maps i hi⟩, C.inj i hi⟩⟩

end
end Erdos548.TreePotential
