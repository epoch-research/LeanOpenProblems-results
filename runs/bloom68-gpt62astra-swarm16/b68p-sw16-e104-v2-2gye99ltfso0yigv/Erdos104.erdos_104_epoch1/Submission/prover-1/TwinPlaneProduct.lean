import Submission.TwinPlaneCuts
import Submission.TwinPlaneQuantiles

/-! # Plane partition: TwinPlaneProduct -/
noncomputable section
open Set MvPolynomial
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
namespace Erdos104.TwinPlane
abbrev Plane := Fin 2 → ℝ
structure Unary {J L : Type*} (S : Finset Plane) (P : J → PlanePoly) (label : Plane → L) where
  cuts : Finset Plane
  stays : ∀ a ∈ S, ∀ b ∈ S, ∀ V : Set Plane, V ⊆ cell (obs P) a → IsPreconnected V →
    (∀ z ∈ V, z ∉ cuts) → a ∈ V → b ∈ V → label a = label b
def word_unary {J : Type*} (S : Finset Plane) (P : J → PlanePoly) :
    Unary S P (word (obs P)) where
  cuts := ∅
  stays a _ _b _ _V h _ _ _ hb :=
    ((connectedComponentIn_subset {z | word (obs P) z = word (obs P) a} a) (h hb)).symm
theorem upright_unary {J : Type*} [Fintype J] (S : Finset Plane) (P : J → PlanePoly)
    (F : PlanePoly) {K : ℕ} (hK : 0 < K)
    (hreg : ∀ a ∈ S, ∀ z ∈ cell (obs P) a, eval z F = 0 ∧ eval z (pderiv 1 F) ≠ 0) :
    ∃ label : Plane → Set Plane × ℕ, ∃ M : Unary S P label,
      (∀ u, (S.filter (fun a => label a = u)).card ≤ K) ∧
      (S.image label).card ≤ (8*(∑ j, (P j).totalDegree)+9)^2 + S.card/K ∧
      M.cuts.card ≤ (8*(∑ j, (P j).totalDegree)+9)^2 + S.card/K := by
  let f := obs P
  let code := cell f
  let p (z : Plane) := z 0
  have hi i (hm : i ∈ S.image code) : ({z | code z = i} : Set Plane).InjOn p := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    exact (abscissa_injOn_regular isPreconnected_connectedComponentIn (hreg a ha)).mono
      (fun z h => by
        change z ∈ code a
        rw [← (show code z = code a from h)]
        exact mem_cell f z)
  have hf i (hm : i ∈ S.image code) : (Quantiles.fiber S code i : Set Plane).InjOn p :=
    (hi i hm).mono (fun _ h => (Finset.mem_filter.mp h).2)
  let l := Quantiles.name S code p K
  let M : Unary S P l := {
    cuts := Quantiles.cuts S code p K
    stays := fun a ha b hb V hV hc ht hav hbv => Quantiles.stays S code p hK hi ha hb hc
      (continuous_apply 0).continuousOn hav hbv (fun z hz => (cell_eq_of_mem (hV hz)).symm) ht }
  have hmaster := card_subrange P (S.image code) (by
    rintro _ h; obtain ⟨a,-,rfl⟩ := Finset.mem_image.mp h; exact Set.mem_range_self _)
  simp only [Fintype.card_fin, Nat.add_assoc] at hmaster
  have hk := (Quantiles.cut_count S code p hK hf).trans (Nat.add_le_add_right hmaster _)
  refine ⟨l,M,Quantiles.capacity S code p hK hf,?_,hk⟩
  change (S.image (Quantiles.name S code p K)).card ≤ _
  exact ((congrArg Finset.card (Quantiles.image_cuts S code p hK hf)).symm.le.trans
    Finset.card_image_le).trans hk
theorem finite_word_count {J : Type*} [Fintype J] (P : J → PlanePoly) (w : J → SignType)
    (hw : {z | word (obs P) z = w}.Finite) :
    {z | word (obs P) z = w}.ncard ≤ (8*(∑ j, (P j).totalDegree)+9)^2 := by
  let Z := {z | word (obs P) z = w}
  have inj : Z.InjOn (cell (obs P)) := by
    intro a ha b _ hb
    by_contra hne
    have hsub : cell (obs P) a ⊆ Z := by
      intro z hz
      have h : word (obs P) z = word (obs P) a :=
        (connectedComponentIn_subset {y | word (obs P) y = word (obs P) a} a) hz
      exact h.trans ha
    have hpc : IsPreconnected (cell (obs P) a) := isPreconnected_connectedComponentIn
    exact (hpc.infinite_of_nontrivial ⟨a,mem_cell _ a,b,hb.symm ▸ mem_cell _ b,hne⟩) (hw.subset hsub)
  obtain ⟨hf,hc⟩ := plane_components P
  exact inj.ncard_image.symm.le.trans
    ((Set.ncard_le_ncard (Set.image_subset_range ..) hf).trans hc)
private theorem subset_cell_of_word {J : Type*} (P : J → PlanePoly) {V : Set Plane} (hv : IsPreconnected V)
    {a : Plane} (ha : a ∈ V) (h : ∀ z ∈ V, word (obs P) z = word (obs P) a) : V ⊆ cell (obs P) a :=
  hv.subset_connectedComponentIn ha (fun z hz => h z hz)
theorem product_visits {I J H U V : Type*} [Fintype H] [DecidableEq U] [DecidableEq V]
    {A B : Finset Plane} {L : Plane → U} {R : Plane → V} {PA : I → PlanePoly} {PB : J → PlanePoly}
    (MA : Unary A PA L) (MB : Unary B PB R) (S : Finset Plane) (P : H → PlanePoly)
    (F : PlanePoly) (g : Plane → Plane) (d : ℕ) (sa : S ⊆ A) (sb : ∀ a ∈ S, g a ∈ B)
    (reg : ∀ a ∈ S, ∀ z ∈ cell (obs P) a, eval z F = 0 ∧ eval z (pderiv 1 F) ≠ 0)
    (cont : ∀ a ∈ S, ContinuousOn g (cell (obs P) a))
    (decA : ∀ a ∈ S, ∀ z ∈ cell (obs P) a, word (obs PA) z = word (obs PA) a)
    (decB : ∀ a ∈ S, ∀ z ∈ cell (obs P) a, word (obs PB) (g z) = word (obs PB) (g a))
    (fib : ∀ b ∈ MB.cuts, ∃ pre : Finset Plane, pre.card ≤ d ∧
      ∀ a ∈ S, ∀ z ∈ cell (obs P) a, g z = b → z ∈ pre) :
    (S.image (fun a => (L a,R (g a)))).card ≤
      (8*(∑ j, (P j).totalDegree)+9)^2 + 2*(MA.cuts.card + d*MB.cuts.card) := by
  have h b : ∃ pre : Finset Plane, pre.card ≤ d ∧ (b ∈ MB.cuts →
      ∀ a ∈ S, ∀ z ∈ cell (obs P) a, g z = b → z ∈ pre) := by
    by_cases hb : b ∈ MB.cuts
    · obtain ⟨pre,hc,hp⟩ := fib b hb
      exact ⟨pre,hc,fun _ => hp⟩
    · exact ⟨∅,by simp,fun e => (hb e).elim⟩
  choose pre hcard hpre using h
  let T := MA.cuts ∪ MB.cuts.biUnion pre
  have hT : T.card ≤ MA.cuts.card + d*MB.cuts.card := by
    apply (Finset.card_union_le ..).trans (Nat.add_le_add_left _ _)
    calc
      _ ≤ ∑ b ∈ MB.cuts, (pre b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ MB.cuts, d := Finset.sum_le_sum (fun b _ => hcard b)
      _ = _ := by simp [mul_comm]
  refine (wall_visits P F S T _ reg ?_).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hT) _)
  intro a ha b hb W hW hc ht haw hbw
  have hinA := subset_cell_of_word PA hc haw (fun z hz => decA a ha z (hW hz))
  have hgW := (cont a ha).mono hW
  have him := hc.image g hgW
  have hinB := subset_cell_of_word PB him (mem_image_of_mem _ haw) (by
    rintro _ ⟨z,hz,rfl⟩; exact decB a ha z (hW hz))
  have avoidA z (hz : z ∈ W) : z ∉ MA.cuts := fun he => ht z hz (Finset.mem_union_left _ he)
  have avoidB y (hy : y ∈ g '' W) : y ∉ MB.cuts := by
    obtain ⟨z,hz,rfl⟩ := hy
    intro he
    exact ht z hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g z,he,hpre _ he a ha z (hW hz) rfl⟩))
  exact Prod.ext (MA.stays a (sa ha) b (sa hb) W hinA hc avoidA haw hbw)
    (MB.stays _ (sb a ha) _ (sb b hb) _ hinB him avoidB (mem_image_of_mem _ haw) (mem_image_of_mem _ hbw))
end Erdos104.TwinPlane
