import Submission.Shell
import Submission.Reserve
import Submission.Reservoir

/-!
# A simultaneous small reservoir for the host and all its shells

The canonical tests in the cut-dense core and the backward-neighbor tests of
all positive-rank ports are sampled together. Busy vertices can be excluded
from the host even though they may have been in the original core or layers:
charge their number to the forbidden-vertex budget.
-/

namespace EGShell
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [instV : DecidableEq V] [Fintype V]

lemma HasConnector.mono {R R' used : SimpleGraph V} {U U' F : Finset V}
    {x y : V} {l l' : ℕ} (h : HasConnector R used U F x y l)
    (subR : R ≤ R') (subU : U ⊆ U') (hl : l ≤ l') : HasConnector R' used U' F x y l' := by
  obtain ⟨p,hp,plen,hpS⟩ := h
  let incl : R \ used ≤ R' \ used := sdiff_le_sdiff_right subR
  refine ⟨p.mapLe incl,hp.mapLe incl,by simpa only [Walk.length_mapLe] using plen.trans hl,?_⟩
  simpa only [Walk.support_mapLe_eq_support] using fun z hz ↦
    (hpS z hz).imp_right (Or.imp_right (Or.imp_right (fun hu ↦ subU hu)))

/-- Forbidding the busy vertices in a larger reserve graph allows the path
to be transferred to the graph formed after actually deleting them. -/
lemma HasConnector.removeBusy {G used : SimpleGraph V} {B U Z F : Finset V}
    {x y : V} {l : ℕ} (h : HasConnector (reserveGraph G B U) used U (F ∪ Z) x y l) :
    HasConnector (reserveGraph G (B\Z) (U\Z)) used (U\Z) F x y l := by
  obtain ⟨p,hp,pl,hS⟩ := h
  let R := reserveGraph G (B\Z) (U\Z)
  have safe {a : V} (ha : a ∈ p.support) : a ∉ Z :=
    fun h' ↦ (hS _ ha).1 (Finset.mem_union_right _ h')
  have keep : ∀ e ∈ p.edges, e ∈ (R \ used).edgeSet := by
    intro e he
    cases e using Sym2.ind with
    | _ a b =>
      have hh := p.edges_subset_edgeSet he
      change (G.Adj a b ∧ a∈B ∧ b∈B ∧ (a∈U ∨ b∈U)) ∧ ¬used.Adj a b at hh
      obtain ⟨⟨had,hb1,hb2,hU⟩,hused⟩ := hh
      have za := safe (p.fst_mem_support_of_mem_edges he)
      have zb := safe (p.snd_mem_support_of_mem_edges he)
      exact ⟨⟨had,mem_sdiff.mpr ⟨hb1,za⟩,mem_sdiff.mpr ⟨hb2,zb⟩,
        hU.imp (fun h ↦ mem_sdiff.mpr ⟨h,za⟩) (fun h ↦ mem_sdiff.mpr ⟨h,zb⟩)⟩,hused⟩
  refine ⟨p.transfer (R\used) keep, Walk.IsPath.transfer keep hp,by exact (p.length_transfer keep).le.trans pl,?_⟩
  intro z hz
  rw [Walk.support_transfer] at hz
  obtain ⟨hs,hv⟩ := hS z hz
  exact ⟨fun h ↦ hs (mem_union_left _ h),hv.imp_right (Or.imp_right (fun hu ↦ mem_sdiff.mpr ⟨hu,safe hz⟩))⟩

private lemma pred_used_le (used : SimpleGraph V) (H : Finset V) (z : V) :
    (EGRes.pred used H z).card ≤ used.degree z := by
  classical
  rw [← used.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun a ha ↦ (used.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp ha).2

/-- Choose a reservoir and provide the scheduler's connection oracle (for
arbitrary forbidden vertices and used edges). The hypothesis on test counts
is a convenient upper bound without exposing either family. `Z` is a set of
busy vertices to be kept outside the host entirely. -/
theorem Backed.choose_router {G : SimpleGraph V} {H B : Finset V} {d shellCap : ℕ}
    (b : Backed G H B d shellCap) (Z : Finset V) (κ τ K f C maskBits : ℕ)
    (hd : EGRes.Dense G H κ) (hk : 0<κ) (hH : 2≤H.card) (hτ : 16*κ*κ*τ≤H.card)
    (hf : 0<f) (hC : 0<C) (hAmbient : B.card≤C*f)
    (hcnt : (8*κ+1)*H.card^2+B.card < 2^maskBits)
    (hBigCore : K+f≤τ) (hBigArms : K + f ≤ shellCap) :
    ∃ U ⊆ B\Z, U.card ≤ K*(C*maskBits) ∧
      ∀ (used : SimpleGraph V) (F : Finset V) (r : ℕ),
        (∀ v ∈ B, used.degree v ≤ r) → F.card+Z.card+3*r < K →
        ∀ x ∈ B\Z, ∀ y ∈ B\Z, x ∉ F → y ∉ F →
        HasConnector (reserveGraph G (B\Z) U) used U F x y (2*d+(16*κ+2)) := by
  cases Subsingleton.elim (Classical.decEq V) instV
  classical
  let FC := EGRes.testFamily G H τ κ
  let FT := FC ∪ b.tests
  have hmc : FT.card < 2^maskBits := by
    exact ((card_union_le _ _).trans (add_le_add (EGRes.testFamily_size _ _ _ _) b.card_tests_le)).trans_lt hcnt
  have hms : ∀ t∈FT, t ⊆ B := by
    intro t ht
    rcases mem_union.mp ht with ha | hb
    · exact (EGRes.testFamily_prop ha).1.trans b.core_sub
    · exact (b.test_spec hb).1
  have hmb : ∀ t∈FT, K+f ≤ t.card := by
    intro t ht
    rcases mem_union.mp ht with ha | hb
    · exact hBigCore.trans (EGRes.testFamily_prop ha).2
    · exact hBigArms.trans (b.test_spec hb).2
  obtain ⟨U,hUB,hUc,hUT⟩ := EGNets.multiHit (F:=id) hf hC hAmbient hmc hms hmb
  refine ⟨U\Z, Finset.sdiff_subset_sdiff_left Z hUB, (card_le_card sdiff_subset).trans hUc,?_⟩
  intro used F r hused hbudget x hx y hy xf yf
  obtain ⟨xb,xz⟩ := mem_sdiff.mp hx; obtain ⟨yb,yz⟩ := mem_sdiff.mp hy
  let F' := F ∪ Z
  have hF : F'.card + 3*r < K :=
    lt_of_le_of_lt (Nat.add_le_add_right (card_union_le _ _) (3*r)) hbudget
  apply HasConnector.removeBusy
  apply b.route used F' (degBound:=r) (coreLen:=16*κ+2) le_rfl hused
  · intro t ht
    refine lt_of_le_of_lt (by omega : F'.card+r ≤ F'.card+3*r) (hF.trans_le ?_)
    exact hUT _ (mem_union_right _ ht)
  · intro a ah c ch af cf
    obtain ⟨p,hp,pl,ps⟩ := EGRes.path_using_hits hd hk hH hτ (U:=U) (r:=r) (F:=F') (T:=used)
      (fun t ht ↦ by rw [inter_comm]; exact hF.trans_le (hUT _ (mem_union_left _ ht)))
      (fun z hz ↦ (pred_used_le used H z).trans (hused _ (b.core_sub hz))) ah ch af cf
    apply HasConnector.mono (R:=reserveGraph G H U) (U:=U∩H) (l:=16*κ+2) ?_
      (reserve_mono G b.core_sub Finset.Subset.rfl) inter_subset_left le_rfl
    exact ⟨p,hp,pl,ps⟩
  · exact xb
  · exact fun h ↦ (mem_union.mp h).elim xf xz
  · exact yb
  · exact fun h ↦ (mem_union.mp h).elim yf yz

end EGShell
