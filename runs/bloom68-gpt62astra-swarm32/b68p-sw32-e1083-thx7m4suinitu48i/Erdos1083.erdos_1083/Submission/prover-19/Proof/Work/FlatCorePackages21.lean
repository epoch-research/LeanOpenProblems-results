import Submission.Proof.TopFlat17
import Submission.Proof.ProjCore17

/-! .                                                 

                                                                                     
                                                                                  
                                                                                 
                                                                                
-/

namespace Erdos1083.FlatCorePackages21
open Module
noncomputable section
open scoped Classical

/-- .                                                                          -/
def packageBound (h f E : ℕ) : ℕ :=
  (h + f + 1) ^ (h + 1) * (max E 1) ^ (h + f + 1)

variable {V σ ι α : Type*} [AddCommGroup V] [Module ℝ V]

/-- .                                      -/
abbrev flat (A : V →ₗ[ℝ] Dual ℝ (σ → ℝ)) (U : Submodule ℝ V) : Submodule ℝ (σ → ℝ) :=
  (U.map A).dualCoannihilator

/-- .                                                              -/
def neighbors [Fintype ι] (A : V →ₗ[ℝ] Dual ℝ (σ → ℝ)) (S : ι → Submodule ℝ V)
    (y : σ → ℝ) : Finset ι := Finset.univ.filter fun i ↦ y ∈ flat A (S i)

@[simp] theorem mem_neighbors [Fintype ι] {A : V →ₗ[ℝ] Dual ℝ (σ → ℝ)}
    {S : ι → Submodule ℝ V} {y : σ → ℝ} {i : ι} : i ∈ neighbors A S y ↔ y ∈ flat A (S i) := by
  simp [neighbors]

/-- .                                                                    -/
def noncore (S : ι → Submodule ℝ V) (Ks : Finset (Submodule ℝ V)) (N : Finset ι) : Finset ι :=
  N.filter fun i ↦ ¬ ∃ K ∈ Ks, K ≤ S i

@[simp] theorem mem_noncore {S : ι → Submodule ℝ V} {Ks : Finset (Submodule ℝ V)} {N : Finset ι}
    {i : ι} : i ∈ noncore S Ks N ↔ i ∈ N ∧ ¬ ∃ K ∈ Ks, K ≤ S i := Finset.mem_filter

/-- .                                                                                 
                                                                                 -/
structure RowGroups (D : ℕ) (S : ι → Submodule ℝ V) (N : α → Finset ι)
    (Ks : Finset (Submodule ℝ V)) where
  sparse : Finset α
  rows : Ks → Finset α
  mem_sparse : ∀ a, a ∈ sparse ↔ (N a).card ≤ D
  cover : ∀ a, a ∉ sparse ↔ ∃ k, a ∈ rows k
  disjoint : ∀ k l, k ≠ l → Disjoint (rows k) (rows l)
  fixed : ∀ k a, a ∈ rows k → ∀ i ∈ N a, k.val ≤ S i

private theorem groupRows [Fintype α] {D : ℕ} (S : ι → Submodule ℝ V) (N : α → Finset ι)
    (Ks : Finset (Submodule ℝ V))
    (alt : ∀ a, D < (N a).card → ∃ K ∈ Ks, ∀ i ∈ N a, K ≤ S i) :
    (∀ a, (noncore S Ks (N a)).card ≤ D) ∧ Nonempty (RowGroups D S N Ks) := by
  classical
  let H := {a : α // D < (N a).card}
  have hex (a : H) : ∃ k : Ks, ∀ i ∈ N a.val, k.val ≤ S i := by
    obtain ⟨K, hK, h⟩ := alt a a.prop
    exact ⟨⟨K, hK⟩, h⟩
  choose c hc using hex
  let rows (k : Ks) := Finset.univ.filter fun a ↦ ∃ ha : D < (N a).card, c ⟨a, ha⟩ = k
  have mem {k : Ks} {a : α} : a ∈ rows k ↔ ∃ ha : D < (N a).card, c ⟨a, ha⟩ = k := by simp [rows]
  constructor
  · intro a
    by_cases ha : (N a).card ≤ D
    · exact (Finset.card_filter_le ..).trans ha
    · obtain ⟨K, hK, hk⟩ := alt a (lt_of_not_ge ha)
      have h0 : noncore S Ks (N a) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi h ↦
        h ⟨K, hK, hk i hi⟩
      simp [h0]
  · refine ⟨⟨Finset.univ.filter fun a ↦ (N a).card ≤ D, rows, by simp, ?_, ?_, ?_⟩⟩
    · intro a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact ⟨fun ha ↦ ⟨_, mem.mpr ⟨ha, rfl⟩⟩, fun ⟨_, h⟩ ↦ (mem.mp h).choose⟩
    · intro k l hkl
      apply Finset.disjoint_left.mpr
      intro a hk hl
      obtain ⟨_, rfl⟩ := mem.mp hk
      exact hkl (mem.mp hl).choose_spec
    · intro k a hm
      obtain ⟨ha, rfl⟩ := mem.mp hm
      exact hc ⟨a, ha⟩

/-- .                                                   -/
theorem RowGroups.core_of_lt {D : ℕ} {S : ι → Submodule ℝ V} {N : α → Finset ι}
    {Ks : Finset (Submodule ℝ V)} (g : RowGroups D S N Ks) {a : α} (ha : D < (N a).card) :
    ∃ K ∈ Ks, ∀ i ∈ N a, K ≤ S i := by
  obtain ⟨k, hk⟩ := (g.cover a).mp (fun h ↦ (not_le.mpr ha) ((g.mem_sparse a).mp h))
  exact ⟨k.val, k.prop, g.fixed k a hk⟩

variable [Fintype σ]

/-- .                                                                                
                                                                                     -/
def PairRank (A : V →ₗ[ℝ] Dual ℝ (σ → ℝ)) (S : ι → Submodule ℝ V) : Prop :=
  ∀ i j, finrank ℝ ((S i ⊔ S j).map A) = min (finrank ℝ ↥(S i ⊔ S j)) (Fintype.card σ)

/-- .                                                                                  
                                                                              -/
theorem pair_injective {f : ℕ} (A : V →ₗ[ℝ] Dual ℝ (σ → ℝ)) (S : ι → Submodule ℝ V)
    (hinj : Function.Injective S) (hr : ∀ i, finrank ℝ (S i) = f + 1)
    (hm : f + 1 < Fintype.card σ)
    (hp : PairRank A S) : Function.Injective fun i ↦ flat A (S i) := by
  let _ (i : ι) : FiniteDimensional ℝ (S i) := Module.finite_of_finrank_eq_succ (hr i)
  intro i j e
  have hmap : (S i).map A = (S j).map A := by
    simpa only [flat, Subspace.dualCoannihilator_dualAnnihilator_eq] using
      congrArg Submodule.dualAnnihilator e
  have h := hp i j
  rw [Submodule.map_sup, hmap, sup_idem] at h
  have hle := (Submodule.finrank_map_le A (S j)).trans (hr j).le
  have hs : finrank ℝ ↥(S i ⊔ S j) ≤ f + 1 := by omega
  apply hinj
  exact (Submodule.eq_of_le_of_finrank_le le_sup_left (hs.trans (hr i).ge)).trans
    (Submodule.eq_of_le_of_finrank_le le_sup_right (hs.trans (hr j).ge)).symm

/-- .                                                                               
                                                                                   -/
private theorem lift_in_span [Finite ι] [Nonempty ι] {f : ℕ}
    (A : V →ₗ[ℝ] Dual ℝ (σ → ℝ)) (S : ι → Submodule ℝ V)
    (C : Submodule ℝ (Dual ℝ (σ → ℝ))) (hm : f + 3 ≤ Fintype.card σ)
    (hr : ∀ i, finrank ℝ (S i) = f + 1) (hC : finrank ℝ C = f) (himg : ∀ i, C ≤ (S i).map A)
    (hp : PairRank A S) :
    ∃ K : Submodule ℝ V, finrank ℝ K = f ∧ (∀ i, K ≤ S i) ∧ K.map A = C := by
  let B := ⨆ i, S i
  let _ (i : ι) : FiniteDimensional ℝ (S i) := Module.finite_of_finrank_eq_succ (hr i)
  let _ : FiniteDimensional ℝ B := Submodule.finite_iSup S
  have hB i : S i ≤ B := le_iSup S i
  let U i := (S i).submoduleOf B
  have back i : (U i).map B.subtype = S i :=
    (Submodule.map_comap_subtype B (S i)).trans (inf_eq_right.mpr (hB i))
  have img (L : Submodule ℝ B) : L.map (A.domRestrict B) = (L.map B.subtype).map A :=
    Submodule.map_comp B.subtype A L
  obtain ⟨K, hk, hall, hmap⟩ := ProjCore.exists_common_lift_of_pairwise_minrank (A.domRestrict B)
    U C hm (fun i ↦ (Submodule.submoduleOfEquivOfLe (hB i)).finrank_eq.trans (hr i)) hC
    (fun i ↦ by rw [img, back]; exact himg i) (fun i j ↦ by
      rw [img, ← Submodule.finrank_map_subtype_eq B (U i ⊔ U j), Submodule.map_sup, back, back]
      exact hp i j)
  refine ⟨K.map B.subtype, (Submodule.finrank_map_subtype_eq B K).trans hk, ?_, (img K).symm.trans hmap⟩
  intro i
  exact (Submodule.map_mono (hall i)).trans (back i).le

/-- .                                                                                  
                                                                                      -/
theorem exists_lift_for_top [Finite ι] {h f : ℕ} (A : V →ₗ[ℝ] Dual ℝ (σ → ℝ)) (S : ι → Submodule ℝ V)
    (hh : 2 ≤ h) (hm : Fintype.card σ = h + f + 1) (hr : ∀ i, finrank ℝ (S i) = f + 1)
    (hp : PairRank A S) (T : Submodule ℝ (σ → ℝ)) (ht : finrank ℝ T = h + 1)
    (hne : ∃ i, flat A (S i) ≤ T) :
    ∃ K : Submodule ℝ V, finrank ℝ K = f ∧ K.map A = T.dualAnnihilator ∧
      ∀ i, flat A (S i) ≤ T ↔ K ≤ S i := by
  let I := {i // flat A (S i) ≤ T}
  obtain ⟨a, ha⟩ := hne
  let _ : Nonempty I := ⟨⟨a, ha⟩⟩
  have ht' := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  rw [ht, finrank_pi, hm] at ht'
  have himg (i : I) : T.dualAnnihilator ≤ (S i.val).map A := by
    simpa only [flat, Subspace.dualCoannihilator_dualAnnihilator_eq] using
      Submodule.dualAnnihilator_anti i.prop
  obtain ⟨K, hk, hall, hmap⟩ := lift_in_span A
    (fun i : I ↦ S i.val) T.dualAnnihilator (f := f) (by omega)
    (fun i ↦ hr i.val) (by omega) himg (fun i j ↦ hp i.val j.val)
  refine ⟨K, hk, hmap, fun i ↦ ⟨fun hi ↦ hall ⟨i, hi⟩, fun hi ↦ ?_⟩⟩
  have h : ((S i).map A).dualCoannihilator ≤ (K.map A).dualCoannihilator :=
    Submodule.dualCoannihilator_anti (Submodule.map_mono hi)
  simpa only [hmap, Subspace.dualAnnihilator_dualCoannihilator_eq] using h

private theorem tangent_of_degree_zero (P : Set (MvPolynomial σ ℝ))
    (hd : ∀ p ∈ P, p.totalDegree = 0) (y : σ → ℝ) : FlatDivisor.tangent P y = ⊤ := by
  apply top_unique
  apply le_iInf
  rintro ⟨p, hp⟩ v _
  change FlatDivisor.grad p y v = 0
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hd p hp)]
  simp

/-- .                                                                                 
                                                                                         
                                                                                            
                                                                                      
                                                                             -/
theorem exists_core_packages (D E h f : ℕ) (hh : 2 ≤ h) [Fintype ι] [Fintype α]
    (hm : Fintype.card σ = h + f + 1) (A : V →ₗ[ℝ] Dual ℝ (σ → ℝ))
    (S : ι → Submodule ℝ V) (hinj : Function.Injective S) (hr : ∀ i, finrank ℝ (S i) = f + 1)
    (hp : PairRank A S) (x : α → σ → ℝ) (P : Set (MvPolynomial σ ℝ))
    (deg : ∀ p ∈ P, p.totalDegree ≤ D)
    (full : ∀ i, ∀ z ∈ flat A (S i), ∀ p ∈ P, MvPolynomial.eval z p = 0)
    (tan : ∀ a, finrank ℝ (FlatDivisor.tangent P (x a)) ≤ h + 1)
    (cert : ∀ j : Fin ((h + 1) + 1) ↪ σ, ∃ p : MvPolynomial (Fin ((h + 1) + 1)) ℝ,
      p ≠ 0 ∧ p.totalDegree ≤ E ∧ ∀ z, (∀ q ∈ P, MvPolynomial.eval z q = 0) →
        MvPolynomial.eval (z ∘ j) p = 0) :
    ∃ Ks : Finset (Submodule ℝ V), Ks.card ≤ packageBound h f E ∧
      (∀ K ∈ Ks, finrank ℝ K = f ∧ ∃ i, K ≤ S i) ∧
      (∀ a, (noncore S Ks (neighbors A S (x a))).card ≤ D) ∧
      Nonempty (RowGroups D S (fun a ↦ neighbors A S (x a)) Ks) := by
  classical
  let N (a : α) := neighbors A S (x a)
  have htarget : f + 1 < Fintype.card σ := by omega
  have hflat (i : ι) : finrank ℝ (flat A (S i)) = h := by
    have hi := hp i i
    rw [sup_idem, hr, min_eq_left htarget.le] at hi
    have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq ((S i).map A)
    rw [hi, finrank_pi, hm] at hd
    unfold flat
    omega
  obtain ⟨Z, hZ, hT, hrow⟩ := FlatDivisor.flat_divisor_packages D E h P deg x
    (fun i ↦ flat A (S i)) (pair_injective A S hinj hr htarget hp) full hflat tan cert
  --                                                                            
  --                                                                             
  obtain ⟨Z', hZ', rankZ, covers⟩ : ∃ Z' : Finset (Submodule ℝ (σ → ℝ)),
      Z'.card ≤ packageBound h f E ∧ (∀ T ∈ Z', finrank ℝ T = h + 1) ∧
      ∀ a, D < (N a).card → ∃ T ∈ Z', ∀ i ∈ N a, flat A (S i) ≤ T := by
    by_cases h0 : D = 0 ∧ Nonempty α
    · obtain ⟨rfl, ⟨a⟩⟩ := h0
      have htan := tan a
      rw [tangent_of_degree_zero P (fun p hp' ↦ Nat.eq_zero_of_le_zero (deg p hp')),
        finrank_top, finrank_pi, hm] at htan
      refine ⟨{⊤}, ?_, ?_, fun _ _ ↦ ⟨⊤, Finset.mem_singleton_self _, fun _ _ ↦ le_top⟩⟩
      · simp only [Finset.card_singleton, packageBound]
        change 0 < _
        positivity
      · intro T hT'
        rw [Finset.mem_singleton.mp hT', finrank_top, finrank_pi, hm]
        omega
    · refine ⟨Z, by simpa only [packageBound, hm] using hZ, fun T ht ↦ (hT T ht).1, ?_⟩
      intro a ha
      have hd : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (fun hz ↦ h0 ⟨hz, ⟨a⟩⟩)
      rcases hrow a with hs | ⟨T, hmT, -, h⟩
      · exact False.elim (ha.not_ge (by simpa [N, neighbors, max_eq_left hd] using hs))
      · exact ⟨T, hmT, fun i hi ↦ h i (mem_neighbors.mp hi)⟩
  --                                                                            
  let active := Z'.filter fun T ↦ ∃ i, flat A (S i) ≤ T
  have info (t : active) := Finset.mem_filter.mp t.prop
  choose k hdim _hmap hiff using fun t : active ↦
    exists_lift_for_top A S hh hm hr hp t.val (rankZ t (info t).1) (info t).2
  let Ks := active.attach.image k
  refine ⟨Ks, ?_, ?_, groupRows S N Ks (fun a ha ↦ ?_)⟩
  · calc Ks.card ≤ active.attach.card := Finset.card_image_le
         _ = active.card := Finset.card_attach
         _ ≤ Z'.card := Finset.card_filter_le ..
         _ ≤ packageBound h f E := hZ'
  · intro K hK
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨i, hi⟩ := (info t).2
    exact ⟨hdim t, i, (hiff t i).mp hi⟩
  · obtain ⟨T, hT', h⟩ := covers a ha
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ha)
    let t : active := ⟨T, Finset.mem_filter.mpr ⟨hT', i, h i hi⟩⟩
    exact ⟨k t, Finset.mem_image_of_mem _ (Finset.mem_attach _ t),
      fun j hj ↦ (hiff t j).mp (h j hj)⟩

end
end Erdos1083.FlatCorePackages21
