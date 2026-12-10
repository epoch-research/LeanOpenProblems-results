import Submission.Proof.CoverageGamma
import Submission.Proof.SingleWeakHeavy
import Submission.Proof.SingleWeakPorts

/-! Literal source assembly: ordinary physical heavy pairs (identity mark),
free-middle redundant fallback, and private-centre-to-OUTER-port grids. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector WeakSector.SourcePlan Subdivision SingleWeak
open scoped Classical
namespace Coverage
attribute [local instance 2000] WeakSector.graphDecidable sampleFintype
variable {V : Type*} [Fintype V]

noncomputable def Heavy (K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) :=
  markedHeavy (Gamma K B role w) (univ.filter fun v => role v=0) id heavyThreshold
noncomputable def Light (K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) :=
  markedLight (Gamma K B role w) (univ.filter fun v => role v=0) id heavyThreshold

theorem seed_of_heavy (K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) {J : Finset V}
    (hJ : (Heavy K B role w).IsNClique 8 J) :
    Nonempty (OrientedSeed K Set.univ) := by
  let Γ := Gamma K B role w
  let P := univ.filter fun v => role v = 0
  have hJP : J ⊆ P := clique_subset_shore (H := markedHeavy Γ P id heavyThreshold)
    (by decide : 2 ≤ 8) (fun h => h.2.1) hJ
  obtain ⟨p,hp,hpJ,hpair⟩ := enumerate_clique hJ
  have hpRole (i : Fin 8) : role (p i) = 0 := (mem_filter.1 (hJP (hpJ i))).2
  let S := univ.image p
  have hS : S.card ≤ 8 := card_image_le.trans (by simp)
  let BlockGood (j : Fin 8) (v : Fin 5 → V) := BlockCertificate K Set.univ
    (p (anchorBlock j)) (p (otherSlot (slot j 0))) (p (otherSlot (slot j 1))) v
  obtain ⟨f,hgood,hfresh,hfi⟩ := fresh_batches (p 0) S 8 8 5 hS BlockGood (by
    intro j W _ hW
    let x := p (anchorBlock j)
    let y := p (otherSlot (slot j 0))
    let z := p (otherSlot (slot j 1))
    let U := common Γ x y
    let Z := common Γ x z
    have hx : role x = 0 := hpRole _
    have hU : heavyThreshold ≤ U.card := by
      have h := (hpair (slot_endpoints_distinct (slot j 0))).2.2.2.2
      simpa only [slot_anchor] using h
    have hZ : heavyThreshold ≤ Z.card := by
      have h := (hpair (slot_endpoints_distinct (slot j 1))).2.2.2.2
      simpa only [slot_anchor] using h
    have hadj (A : V) (hA : A ∈ U ∪ Z) : Γ.Adj x A := by
      rcases mem_union.1 hA with h | h <;> exact ((mem_common Γ).1 h).1
    have hgoodA (A : V) (hA : A ∈ U ∪ Z) : Good K B role w x A :=
      (Gamma_at_P K B role w hx).1 (hadj A hA)
    obtain ⟨A₀,hA₀⟩ := card_pos.1 (show 0 < U.card from lt_of_lt_of_le (by norm_num [heavyThreshold]) hU)
    let M : Fin middleCount → V := fun i => middle w x i
    let g : V → Fin middleCount → V := fun A i => centre w x A i
    have hc (A : V) (hA : A ∈ U ∪ Z) (i : Fin middleCount) := (hgoodA A hA).1 i
    have hMW : Function.Injective M := (hgoodA A₀ (mem_union_left _ hA₀)).2.1
    have hmdata (i : Fin middleCount) : role (M i) = 3 ∧ K.Adj x (M i) := by
      have hi := hc A₀ (mem_union_left _ hA₀) i
      exact ⟨hi.2.2.2.2,hi.1.2.1⟩
    have hgdata (A : V) (hA : A ∈ U ∪ Z) : role A = 2 ∧ K.Adj x A ∧ Function.Injective (g A) ∧
        ∀ i, role (g A i) = 1 ∧ g A i ∈ Set.univ ∧ K.Adj (g A i) A ∧ K.Adj (g A i) (M i) := by
      have hi := hc A hA 0
      refine ⟨hi.2.2.1,hi.1.1,(hgoodA A hA).2.2,?_⟩
      intro i
      have hh := hc A hA i
      exact ⟨hh.2.2.2.1,Set.mem_univ _,
        ((mem_pool K B x A (M i) (g A i)).mp hh.1.2.2.2).1.symm,
        ((mem_pool K B x A (M i) (g A i)).mp hh.1.2.2.2).2.1.symm⟩
    have hw : W.card ≤ 160 := by have := j.isLt; omega
    have ht : 3*160+2 ≤ middleCount := by norm_num [middleCount]
    have hU' : 160+2+middleCount.choose 2 ≤ U.card := by rw [← heavyThreshold_eq]; exact hU
    have hZ' : 160+2+middleCount.choose 2 ≤ Z.card := by rw [← heavyThreshold_eq]; exact hZ
    exact fresh_two_port_block K Set.univ role x y z 160 middleCount ht U Z W hw hU' hZ'
      M g hMW hmdata hgdata
      (fun A hA => Gamma_le K B role w ((mem_common Γ).1 hA).2)
      (fun A hA => Gamma_le K B role w ((mem_common Γ).1 hA).2))
  exact seed_from_blocks K Set.univ p hp f hfi hfresh hgood


theorem seed_of_ports (K B : SimpleGraph V) (role : V → Fin 4)
    (p : Fin 8 → V) (Z : V → V) (A b : Fin 16 → V)
    (hp : Function.Injective p) (hB : Function.Injective (fun i => Z (p i)))
    (hA : Function.Injective A) (hb : Function.Injective b)
    (hc : ∀ i, Cell K B (p (anchorSlot i)) (A i) (b i) (Z (p (anchorSlot i))) ∧
      Roles role (p (anchorSlot i)) (A i) (b i) (Z (p (anchorSlot i))))
    (hq : ∀ i, K.Adj (p (otherSlot i)) (A i)) :
    Nonempty (OrientedSeed K Set.univ) := by
  have hi (i : Fin 16) := hc i
  have hProle (j : Fin 8) : role (p j) = 0 := by
    obtain ⟨i,rfl⟩ := anchorSlot_surjective j
    exact (hi i).2.1
  have hMrole (j : Fin 8) : role (Z (p j)) = 3 := by
    obtain ⟨i,rfl⟩ := anchorSlot_surjective j
    exact (hi i).2.2.2.2
  have hArole (i : Fin 16) : role (A i) = 2 := (hi i).2.2.1
  have hbrole (i : Fin 16) : role (b i) = 1 := (hi i).2.2.2.1
  have hpm (j : Fin 8) : K.Adj (p j) (Z (p j)) := by
    obtain ⟨i,rfl⟩ := anchorSlot_surjective j
    exact (hi i).1.2.1
  have hpa (i : Fin 16) : K.Adj (p (anchorSlot i)) (A i) := (hi i).1.1
  have hqa (i : Fin 16) : K.Adj (p (otherSlot i)) (A i) := hq i
  have hab (i : Fin 16) : K.Adj (A i) (b i) :=
    ((mem_pool K B _ _ _ _).mp (hi i).1.2.2.2).1
  have hbm (i : Fin 16) : K.Adj (b i) (Z (p (anchorSlot i))) :=
    ((mem_pool K B _ _ _ _).mp (hi i).1.2.2.2).2.1.symm
  have hMi : Function.Injective (fun i : Fin 8 => Z (p (anchorBlock i))) := hB.comp anchorBlock_injective
  have hinj : Function.Injective (MarkedPorts.seedValue p Z A b) := by
    intro x y he
    rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
      simp only [MarkedPorts.seedValue] at he
    all_goals first
      | exact congrArg (fun i => Sum.inl (Sum.inl i)) (hp he)
      | exact congrArg (fun i => Sum.inl (Sum.inr i)) (hA he)
      | exact congrArg (fun i => Sum.inr (Sum.inl i)) (hMi he)
      | exact congrArg (fun i => Sum.inr (Sum.inr i)) (hb he)
      | have hr := congrArg role he
        simp only [hProle,hMrole,hArole,hbrole] at hr
        have hv := congrArg Fin.val hr
        norm_num at hv
  have he : ∀ x y, SeedRequired x y →
      K.Adj (MarkedPorts.seedValue p Z A b x) (MarkedPorts.seedValue p Z A b y) := by
    intro x y h
    rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
      simp only [SeedRequired] at h <;> simp only [MarkedPorts.seedValue] <;> try contradiction
    · rcases h with rfl | rfl
      · exact hpa y
      · exact hqa y
    · subst x; exact hpm _
    · rcases h with rfl | rfl
      · exact (hpa x).symm
      · exact (hqa x).symm
    · subst y; exact hab x
    · subst y; exact (hpm _).symm
    · subst x; exact (hbm y).symm
    · subst y; exact (hab x).symm
    · subst y; exact hbm x
  let cp : seedGraph.Copy K := {
    toHom := {
      toFun := fun i => MarkedPorts.seedValue p Z A b (seedTag i)
      map_rel' := Finite713.edgeGraph_hom
        (f := fun i => MarkedPorts.seedValue p Z A b (seedTag i)) (es := seedEdges)
        (fun e he' => he _ _ (seed_edges_checked e he')) }
    injective' := hinj.comp seedTag_injective }
  exact ⟨⟨cp,fun _ => Set.mem_univ _⟩⟩

/-- Both endpoints are quantified as centre; the grid is in H, only the
prescribed edge is required in K. The bound is on ONE physical used set. -/
def Grids (K H : SimpleGraph V) : Prop := ∀ b a, K.Adj b a → ∀ W : Finset V,
  a ∈ W → b ∈ W → W.card ≤ 590 →
    ∃ φ : SquareCore.grid3.Copy H, φ 0=b ∧ φ 1=a ∧
      ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → φ i ∉ W

def lockPermutation : Fin 9 → Fin 9 := ![1,0,5,2,3,4,8,7,6]
lemma lockPermutation_injective : Function.Injective lockPermutation := by decide +kernel
lemma lockPermutation_certificate : Finite713.LockCertificate SquareCore.grid3 lockPermutation := by
  have spoke (j : Fin 9) (hj : j ∈ ({1,3,5,7} : Finset (Fin 9))) : SquareCore.grid3.Adj 0 j :=
    Or.inl ⟨rfl,hj⟩
  have rim (i j : Fin 8) (h : i-j=1 ∨ j-i=1) : SquareCore.grid3.Adj i.succ j.succ :=
    Or.inr (Or.inr ⟨i,j,rfl,rfl,SimpleGraph.cycleGraph_adj.mpr h⟩)
  refine ⟨lockPermutation_injective,(spoke 1 (by simp)).symm,spoke 5 (by simp),
    rim 1 2 (by decide),rim 2 3 (by decide),rim 7 6 (by decide),rim 6 5 (by decide),
    rim 0 1 (by decide),spoke 3 (by simp),rim 4 3 (by decide),rim 0 7 (by decide),
    spoke 7 (by simp),rim 4 5 (by decide)⟩

lemma grid_to_lock (H : SimpleGraph V) (W : Finset V) (a b : V)
    (φ : SquareCore.grid3.Copy H) (h0 : φ 0=b) (h1 : φ 1=a)
    (hf : ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → φ i ∉ W) : Nonempty (FreshLock H W a b) := by
  let v : Fin 9 → V := fun i => φ (lockPermutation i)
  have hc := lockPermutation_certificate
  have hadj {i j : Fin 9} (h : SquareCore.grid3.Adj (lockPermutation i) (lockPermutation j)) : H.Adj (v i) (v j) :=
    φ.toHom.map_adj h
  refine ⟨⟨v,?_,h1,h0,?_⟩⟩
  · exact ⟨φ.injective.comp hc.1,hadj hc.2.1,hadj hc.2.2.1,hadj hc.2.2.2.1,
      hadj hc.2.2.2.2.1,hadj hc.2.2.2.2.2.1,hadj hc.2.2.2.2.2.2.1,
      hadj hc.2.2.2.2.2.2.2.1,hadj hc.2.2.2.2.2.2.2.2.1,
      hadj hc.2.2.2.2.2.2.2.2.2.1,hadj hc.2.2.2.2.2.2.2.2.2.2.1,
      hadj hc.2.2.2.2.2.2.2.2.2.2.2.1,hadj hc.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro i hi0 hi1
    exact hf _ (fun h => hi1 (lockPermutation_injective (show lockPermutation i=lockPermutation 1 from h)))
      (fun h => hi0 (lockPermutation_injective (show lockPermutation i=lockPermutation 0 from h)))

theorem complete_supported_seed (K H : SimpleGraph V) (hKH : K ≤ H)
    (seed : OrientedSeed K Set.univ) (hg : Grids K H) :
    ∃ f : F160.graph.Copy H, ∀ i, f (seedSource i) = seed.copy i := by
  have hext (a b : V) (hba : K.Adj b a) (W : Finset V)
      (haW : a ∈ W) (hbW : b ∈ W) (hW : W.card ≤ 160) : Nonempty (FreshLock H W a b) := by
    obtain ⟨φ,h0,h1,hfresh⟩ := hg b a hba W haW hbW (by omega)
    exact grid_to_lock H W a b φ h0 h1 hfresh

  let S := univ.image (fun i : Fin 48 => seed.copy i)
  have hS : S.card ≤ 48 := card_image_le.trans (by simp)
  let P (i : Fin 16) (g : Fin 7 → V) := Finite713.LockCertificate H (earMap seed.copy g i)
  obtain ⟨f,hP,hfresh,hfi⟩ := fresh_batches (seed.copy 0) S 48 16 7 hS P (by
    intro i W hSW hW
    have hWi : W.card ≤ 160 := by have := i.isLt; omega
    have haW : seed.copy (outerIndex i) ∈ W := hSW (mem_image_of_mem _ (mem_univ _))
    have hbW : seed.copy (centerIndex i) ∈ W := hSW (mem_image_of_mem _ (mem_univ _))
    obtain ⟨L⟩ := hext (seed.copy (outerIndex i)) (seed.copy (centerIndex i)) 
      (seed.copy.toHom.map_adj (fixed_lock_edges i)).symm W haW hbW hWi
    let g : Fin 7 → V := fun j => L.image (earIndex j)
    refine ⟨g,L.certificate.1.comp earIndex_injective,?_,?_⟩
    · intro j
      apply L.fresh
      · intro h; have := congrArg Fin.val h; dsimp [earIndex] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [earIndex] at this; omega
    · have he : earMap seed.copy g i = L.image := by
        funext j
        fin_cases j <;> simp [earMap,g,earIndex,← L.fixed0,← L.fixed1]
      change Finite713.LockCertificate H (earMap seed.copy g i)
      rw [he]; exact L.certificate)
  let image : Tag → V := Sum.elim (fun i => seed.copy i) (fun p => f p.1 p.2)
  have hi : Function.Injective image := seed_batches_injective (fun i => seed.copy i) seed.copy.injective f hfi hfresh
  let cp : F160.graph.Copy H := {
    toHom := { toFun := fun v => image (tag v)
               map_rel' := Finite713.edgeGraph_hom (f := fun v => image (tag v)) (es := F160.sourceEdges) (by
                 intro e he
                 exact realize_required H seed.copy f (fun h => hKH (seed.copy.toHom.map_adj h)) hP _ _ (source_edges_checked e he)) }
    injective' := hi.comp tag_injective }
  refine ⟨cp,?_⟩
  intro i
  change image (tag (untag (.inl i))) = seed.copy i
  rw [tag_untag]
  rfl


end Coverage
