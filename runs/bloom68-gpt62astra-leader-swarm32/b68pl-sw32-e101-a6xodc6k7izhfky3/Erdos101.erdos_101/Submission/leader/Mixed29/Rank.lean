import Submission.Mixed29.Limit

/-! Geometry-independent bridge from rank-two traces to honest marked line drawings. -/
noncomputable section
namespace Erdos101.Mixed29
open Matrix Submodule Module Function Finset Filter
open scoped Topology
variable {V E K I : Type*} [Field K]

/-- Every genuine edge spans a two-dimensional vector space, whose entire label
    trace is the edge. This does not require the *secondary plane* to be cap-four. -/
structure Trace (S : Finset E) (p : Fin 4 → E → V) (q : V → I → K) : Prop where
  distinct : ∀ e ∈ S, Injective (fun i => p i e)
  rays : ∀ i j : V, i ≠ j → LinearIndependent K ![q i, q j]
  trace : ∀ e ∈ S, ∀ v : V, q v ∈ span K {q (p 0 e), q (p 1 e)} ↔ ∃ i, p i e = v
  unique : ∀ e ∈ S, ∀ f ∈ S, ∀ i j : Fin 4, i ≠ j →
    (∃ a, p i e = p a f) → (∃ b, p j e = p b f) → e = f

variable {S : Finset E} {p : Fin 4 → E → V} {q : V → I → K}

def Three (q : V → I → K) (a b c : V) := ¬LinearIndependent K ![q a,q b,q c]

namespace Trace

lemma three_iff_mem (W : Trace S p q) {a b c : V} (hab : a ≠ b) :
    Three q a b c ↔ q c ∈ span K {q a, q b} := by
  classical
  rw [Three,linearIndependent_finSucc']
  have he : Fin.init ![q a, q b, q c] = ![q a, q b] := funext fun i => by fin_cases i <;> rfl
  simp [he, W.rays a b hab, Set.pair_comm]

lemma three_trace (W : Trace S p q) {e : E} (he : e ∈ S) (v : V) :
    Three q (p 0 e) (p 1 e) v ↔ ∃ i, p i e = v :=
  (W.three_iff_mem ((W.distinct e he).ne (by decide))).trans (W.trace e he v)

lemma flat (W : Trace S p q) {e : E} (he : e ∈ S) (a : Fin 3 → Fin 4) :
    ¬ LinearIndependent K (fun i => q (p (a i) e)) := by
  let v := ![q (p 0 e), q (p 1 e)]
  let Z := span K (Set.range v)
  let w (i : Fin 3) : Z := ⟨q (p (a i) e), by
    change q (p (a i) e) ∈ span K (Set.range ![q (p 0 e),q (p 1 e)])
    rw [Matrix.range_cons_cons_empty]; exact (W.trace e he _).2 ⟨a i,rfl⟩⟩
  intro li
  have hw : LinearIndependent K w := LinearIndependent.of_comp Z.subtype li
  have : FiniteDimensional K Z := Module.Finite.span_of_finite _ (Set.finite_range v)
  have h1 := hw.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := K) v
  change finrank K Z ≤ _ at h2
  simp only [Fintype.card_fin] at h1 h2
  omega

lemma restrict (W : Trace S p q) {T : Finset E} (ht : T ⊆ S) : Trace T p q :=
  ⟨fun e he => W.distinct e (ht he),W.rays,fun e he => W.trace e (ht he),
    fun e he f hf => W.unique e (ht he) f (ht hf)⟩

lemma pair (W : Trace S p q) {i j : Fin 4} (hij : i ≠ j) : Set.InjOn (fun e => (p i e, p j e)) ↑S :=
  fun _e he _f hf h => W.unique _ he _ hf _ _ hij ⟨i,congrArg Prod.fst h⟩ ⟨j,congrArg Prod.snd h⟩

/-- Build the exact-trace hypothesis using just an original ray cap and the
four homogeneous labels lying in the span of the first two. -/
theorem of_cap [Fintype V] [DecidableEq V]
    (distinct : ∀ e ∈ S, Injective (fun i => p i e))
    (rays : ∀ i j : V, i ≠ j → LinearIndependent K ![q i,q j])
    (unique : ∀ e ∈ S, ∀ f ∈ S, ∀ i j : Fin 4, i ≠ j →
      (∃ a, p i e = p a f) → (∃ b, p j e = p b f) → e = f)
    (inc : ∀ e ∈ S, ∀ i : Fin 4, q (p i e) ∈ span K {q (p 0 e),q (p 1 e)})
    (cap : ∀ a b : V, a ≠ b → {v : V | q v ∈ span K {q a,q b}}.ncard ≤ 4) : Trace S p q := by
  classical
  refine ⟨distinct,rays,?_,unique⟩
  intro e he v
  let A := univ.image (fun i => p i e)
  let B := univ.filter (fun v => q v ∈ span K {q (p 0 e),q (p 1 e)})
  have hsub : A ⊆ B := by rintro _ hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact mem_filter.mpr ⟨mem_univ _,inc _ he i⟩
  have hB : B.card ≤ 4 := by
    have eqB : {v : V | q v ∈ span K {q (p 0 e),q (p 1 e)}} = ↑B := by ext; simp [B]
    simpa only [eqB,Set.ncard_coe_finset] using cap _ _ ((distinct e he).ne (by decide : (0:Fin 4)≠1))
  have eqn : A = B := eq_of_subset_of_card_le hsub (by simpa [A,card_image_of_injective _ (distinct _ he)] using hB)
  have hm : v ∈ B ↔ v ∈ A := by rw [eqn]
  simpa [A,B] using hm

end Trace

/-- A planar two-class limit rank profile. `key s i j` is the actual complex line
through the images of distinct `i,j`, independent of the marked edge. -/
structure Profile (q : V → I → K) (hit : V → Bool) (S : Finset E) (p : Fin 4 → E → V) where
  sample : ℕ → V → Pt
  xlim : V → ℂ
  tends : ∀ i, Tendsto (fun n => (sample n i).1) atTop (𝓝 (xlim i))
  xsep : ∀ n i j, LinearIndependent K ![q i,q j] → (sample n i).1 ≠ (sample n j).1
  key : ℕ → V → V → Pt
  exactLine : ∀ n i j, LinearIndependent K ![q i,q j] → ∀ v,
      (sample n v).2 = (key n i j).1 * (sample n v).1 + (key n i j).2 ↔ Three q i j v
  binary : ∀ e ∈ S, (∃ i j, hit (p i e) ≠ hit (p j e)) →
      ∀ i j, xlim (p i e) = xlim (p j e) ↔ hit (p i e) = hit (p j e)

namespace Profile

variable {hit : V → Bool} (P : Profile q hit S p) (W : Trace S p q)

include W

lemma basis_pair {e : E} (he : e ∈ S) : LinearIndependent K ![q (p 0 e), q (p 1 e)] :=
  W.rays _ _ ((W.distinct _ he).ne (by decide))

lemma meets {e : E} (he : e ∈ S) (n : ℕ) (v : V) :
    (P.sample n v).2 = (P.key n (p 0 e) (p 1 e)).1 * (P.sample n v).1 + (P.key n (p 0 e) (p 1 e)).2 ↔
      ∃ i, p i e = v := (P.exactLine n _ _ (basis_pair W he) v).trans (W.three_trace he v)

/-- Coincident line tags would contain both labels 0 and 1 of each other;
thus the finite cap-faithful trace, not cap-faithfulness of a weak limit, suffices. -/
lemma line_inj (n : ℕ) : Set.InjOn (fun e => P.key n (p 0 e) (p 1 e)) ↑S := by
  intro e he f hf eqn
  have ha (i : Fin 4) : ∃ j,p i e = p j f := by
    have hs := (P.meets W he n _).2 ⟨i,rfl⟩
    change P.key n (p 0 e) (p 1 e) = P.key n (p 0 f) (p 1 f) at eqn
    rw [eqn] at hs
    obtain ⟨j,hj⟩ := (P.meets W hf n _).1 hs
    exact ⟨j,hj.symm⟩
  exact W.unique _ he _ hf 0 1 (by decide) (ha _) (ha _)

variable [Fintype V]

def draws : Draws S p where
  p := P.sample
  l n e := P.key n (p 0 e) (p 1 e)
  xlim := P.xlim
  tend := P.tends
  l_inj := P.line_inj W
  meets n _e he i := (P.meets W he n _).2 ⟨i,rfl⟩
  x_inj n e he := Function.injective_iff_pairwise_ne.mpr fun _i _j h =>
    P.xsep n _ _ (W.rays _ _ ((W.distinct e he).ne h))

end Profile
end Erdos101.Mixed29
