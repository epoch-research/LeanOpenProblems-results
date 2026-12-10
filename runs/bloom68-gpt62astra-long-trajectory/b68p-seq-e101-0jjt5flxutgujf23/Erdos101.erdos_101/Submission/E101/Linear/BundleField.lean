import Submission.E101.Linear.BundleRead

/-! # Read-system and generator presentations of Borel fields

`stratum` tests genuine finite dimensionality. In particular an unbounded
exceptional parent never passes the rank-zero test by `finrank`'s convention.
-/
namespace E101.Bundle
open Module Submodule LinearMap Set Function MeasureTheory Motion
noncomputable section

variable {Ω I J S : Type*} [MeasurableSpace Ω]

def HasDim (V : Submodule ℝ (I → ℝ)) (r : ℕ) := FiniteDimensional ℝ V ∧ finrank ℝ V = r

structure BorelField (Ω I : Type*) [MeasurableSpace Ω] where
  space : Ω → Submodule ℝ (I → ℝ)
  graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ space p.1}
  stratum : ∀ n, MeasurableSet {z | HasDim (space z) n}

namespace BorelField

/-- Restrict the **base** (as opposed to restricting the read indices). -/
def comap {Ω' : Type*} [MeasurableSpace Ω'] (V : BorelField Ω I) (f : Ω' → Ω) (hf : Measurable f) :
    BorelField Ω' I where
  space := V.space ∘ f
  graph := V.graph.preimage ((hf.comp measurable_fst).prodMk measurable_snd)
  stratum n := (V.stratum n).preimage hf

/-- A usable frame on each Borel dimension stratum. -/
def frameOn [StandardBorelSpace Ω] [Countable I] (V : BorelField Ω I) (r : ℕ) :
    ReadFrame (fun z : {z // HasDim (V.space z) r} => V.space z.val) r := by
  letI : StandardBorelSpace {z // HasDim (V.space z) r} := (V.stratum r).standardBorel
  exact (exists_readFrame_of_graph _ (V.comap Subtype.val measurable_subtype_coe).graph Subtype.property).some

end BorelField

theorem hasDim_read_iff (R : System J S) (a : I → Sparse S) (r : ℕ) :
    HasDim (LinearMap.range (read R a)) r ↔ ∃ f : Fin r → I, IsReadChart R a f := by
  constructor
  · rintro ⟨hfd,hd⟩
    have bound n (f : Fin n → I) : readRank R (a ∘ f) ≤ r := by
      have he : read R (a ∘ f) = (funLeft ℝ ℝ f).comp (read R a) := by ext w i; simp [Function.comp_def]
      rw [readRank, he, LinearMap.range_comp, ← hd]; exact finrank_map_le ..
    obtain ⟨n,_,f,hf⟩ := exists_readChart_of_bounded R a r bound
    have he := (LinearEquiv.ofBijective _ (chartMap_bijective R a f hf)).finrank_eq
    rw [hd, finrank_fin_fun] at he; subst n; exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    let e := LinearEquiv.ofBijective _ (chartMap_bijective R a f hf)
    exact ⟨Module.Finite.equiv e.symm,e.finrank_eq.trans (finrank_fin_fun ℝ)⟩

/-- Simultaneous, possibly varying, countably many readings of a countable
sparse parent. No finite-dimensionality is required of the full kernel. -/
def BorelField.ofReads [Countable J] [Countable S] [Countable I] (R : Ω → System J S)
    (a : Ω → I → Sparse S) (hR : MeasurableRows R) (ha : MeasurableRows a) : BorelField Ω I where
  space z := LinearMap.range (read (R z) (a z))
  graph := measurableSet_readGraph R a hR ha
  stratum n := by simp_rw [hasDim_read_iff]; exact (Measurable.exists fun f => measurable_isReadChart R a hR ha f).setOf

/-- Borel columns in a common product. Independence is **not** a premise. -/
structure Generators (Ω J I : Type*) [MeasurableSpace Ω] where
  col : Ω → J → I → ℝ
  meas : ∀ j i, Measurable fun z => col z j i

namespace Generators
variable (A : Generators Ω J I)

def space (z : Ω) := span ℝ (Set.range (A.col z))

/-- Append generators without assuming transversality to the old span. -/
def append {K : Type*} (B : Generators Ω K I) : Generators Ω (J ⊕ K) I where
  col z := Sum.elim (A.col z) (B.col z)
  meas := fun j => Sum.rec (A.meas) (B.meas) j

@[simp] theorem space_append {K : Type*} (B : Generators Ω K I) (z : Ω) :
    (A.append B).space z = A.space z ⊔ B.space z := by simp [space,append,Set.Sum.elim_range,span_union]

private def sparseGen [Fintype J] (z : Ω) (i : I) : Sparse J :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ J).symm fun j => A.col z j i

private theorem genRange [Fintype J] (z : Ω) :
    LinearMap.range (read (0 : System Empty J) (A.sparseGen z)) = A.space z := by
  rw [space, ← Fintype.range_linearCombination]
  have he (w : full (0 : System Empty J)) : read 0 (A.sparseGen z) w = Fintype.linearCombination ℝ (A.col z) w.val := by
    funext i
    simp only [read_apply, sparseGen, pairing, Finsupp.linearCombination_eq_fintype_linearCombination_apply,
      Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  ext x; constructor
  · rintro ⟨w,rfl⟩; exact ⟨w.val,(he w).symm⟩
  · rintro ⟨c,rfl⟩; exact ⟨⟨c,(mem_full_iff ..).2 nofun⟩, he _⟩

/-- Finite lists are read systems on *free coefficients*, not independent
frames. Rank drops and identically zero gauges require no special cases. -/
def finiteField [Fintype J] [Countable I] : BorelField Ω I := by
  let V := BorelField.ofReads (fun _ : Ω => (0 : System Empty J)) A.sparseGen (fun j => nomatch j)
    (fun i j => A.meas j i)
  exact { space := A.space, graph := by simpa only [V, BorelField.ofReads,A.genRange] using V.graph,
          stratum := fun n => by simpa only [V, BorelField.ofReads,A.genRange] using V.stratum n }

/-- A finite test using the specified generators indexed by `s`. -/
def subfamily (s : Finset J) : Generators Ω s I := ⟨fun z j => A.col z j, fun j => A.meas j⟩

theorem mem_space_iff (z : Ω) (w : I → ℝ) : w ∈ A.space z ↔ ∃ s : Finset J, w ∈ (A.subfamily s).space z := by
  classical
  constructor
  · rw [space, ← Finsupp.range_linearCombination]; rintro ⟨d,rfl⟩
    refine ⟨d.support,?_⟩; change _ ∈ span ℝ (Set.range fun j : d.support => A.col z j)
    have hi : A.col z '' (d.support : Set J) ⊆ Set.range (fun j : d.support => A.col z j) := by
      rintro _ ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    exact span_mono hi <| (Finsupp.mem_span_image_iff_linearCombination ℝ).mpr
      ⟨d,Finsupp.mem_supported_support ..,rfl⟩
  · rintro ⟨s,h⟩; exact (span_mono (show Set.range (fun j : s => A.col z j) ⊆ Set.range (A.col z) from fun _ ⟨j,e⟩ => ⟨j.val,e⟩)) h

private theorem hasDim_gen_iff (z : Ω) (n : ℕ) : HasDim (A.space z) n ↔
    ∃ s : Finset J, HasDim ((A.subfamily s).space z) n ∧ ∀ j, A.col z j ∈ (A.subfamily s).space z := by
  classical
  have eq_of (s : Finset J) (h : ∀ j, A.col z j ∈ (A.subfamily s).space z) :
      (A.subfamily s).space z = A.space z := le_antisymm (span_mono fun _ ⟨j,e⟩ => ⟨j.val,e⟩)
        (span_le.mpr (Set.forall_mem_range.mpr h))
  constructor
  · intro h; let _ : Module.Finite ℝ (span ℝ (Set.range (A.col z))) := h.1
    obtain ⟨u,hu,hs,_⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range (A.col z))
    choose l hl using hu
    let s := Finset.univ.image l
    have incl : A.space z ≤ (A.subfamily s).space z := by
      rw [space, ← hs]; apply span_mono
      rintro _ ⟨i,rfl⟩; exact ⟨⟨l i,Finset.mem_image_of_mem l (Finset.mem_univ _)⟩, hl i⟩
    have hall j := incl (subset_span (Set.mem_range_self j))
    exact ⟨s, eq_of s hall ▸ h, hall⟩
  · rintro ⟨s,hd,h⟩; rwa [← eq_of s h]

/-- Countably many Borel generators, with no global rank bound. -/
def field [Countable J] [Countable I] : BorelField Ω I where
  space := A.space
  graph := by
    convert (Measurable.exists fun s : Finset J => (A.subfamily s).finiteField.graph.mem).setOf using 1
    ext p; exact A.mem_space_iff p.1 p.2
  stratum n := by
    convert (Measurable.exists fun s : Finset J =>
      (measurableSet_setOfPred.mp ((A.subfamily s).finiteField.stratum n)).and
        (.forall fun j => (A.subfamily s).finiteField.graph.mem.comp
          (measurable_id.prodMk (measurable_pi_lambda _ (A.meas j))))).setOf using 1
    ext z; exact A.hasDim_gen_iff z n

end Generators

/-- The measured columns of an existing frame may be reused as generators. -/
def ReadFrame.generators {V : Ω → Submodule ℝ (I → ℝ)} {r} (F : ReadFrame V r) : Generators Ω (Fin r) I :=
  ⟨fun z j i => F.eval z i j, fun j i => F.measurable_column i j⟩

@[simp] theorem ReadFrame.generators_space {V : Ω → Submodule ℝ (I → ℝ)} {r} (F : ReadFrame V r) (z) :
    F.generators.space z = V z := F.span_columns z

end
end E101.Bundle
