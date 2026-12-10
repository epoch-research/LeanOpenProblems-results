import Submission.ClusterDefs
import Submission.Router184Tests
import Submission.Router184Forbidden
import Submission.Router184Walk

/-!
# Vertex tests for the greedy core router

The tests depend on the pools but not on labels, terminals chosen for a
request, or used edges. Once the tests are colored, find two short arms
from a common allowed vertex without modifying the used edge set. Only
a simple path in their union needs to be committed.
-/

namespace EG184.Routing

universe u v

namespace RouterConstruction

variable {V : Type u} {I : Type v} [Fintype I]
variable {C : I → Finset V} {H : I → Col → Finset (Sym2 V)} {s : ℕ} {lab : V → Label}

/-- Descend from any nonforbidden vertex of the routing color reached by
stage `k`. Vertices already present at the preceding stage need no edge
at this step. A newly added vertex uses its own test to take a fresh edge. -/
private theorem descend (i : I) (c : Col) (hT : TestColors (tests C H s) lab s)
    {F : Finset (Sym2 V)} {B : Finset V} {x : V} (hx : x ∈ C i) (hxl : lab x ≠ (c,true))
    (hBx : adj F x ⊆ B) (hlight : ∀ w ∈ C i, w ∉ B → (adj F w).card ≤ s^800)
    (hroom : B.card + s^800 < s^860) (k : ℕ) : k ≤ s^125 →
    ∀ v ∈ layer (H i c) (C i) s x k, lab v = (c,true) → v ∉ B →
      ∃ p : (freshGraph (H i c) F).Walk v x, p.length ≤ k+1 ∧
        ∀ u ∈ p.support, u ∈ C i ∧ (u = x ∨ lab u = (c,true)) := by
  classical
  induction k with
  | zero =>
    intro _ v hv hr hvB
    have hxv : x ≠ v := by rintro rfl; exact hxl hr
    have he := Finset.mem_filter.mp ((Finset.mem_insert.mp hv).resolve_left hxv.symm)
    have hf : s(x,v) ∉ F := fun h ↦ hvB (hBx (mem_used_adj.mpr ⟨h,hxv⟩))
    have ha := (fresh_adj he.2 hf hxv).symm
    refine ⟨ha.toWalk, ha.length_toWalk.le, ?_⟩
    intro u hu
    rw [ha.support_toWalk] at hu
    rcases List.mem_cons.mp hu with rfl | ht
    · exact ⟨he.1, Or.inr hr⟩
    · rcases List.mem_singleton.mp ht with rfl
      exact ⟨hx, Or.inl rfl⟩
  | succ k ih =>
    intro hk v hv hr hvB
    have hvC := layer_sub hx (k+1) hv
    rcases Finset.mem_union.mp hv with hold | hnew
    · obtain ⟨p,hp,hverts⟩ := ih (by omega) v hold hr hvB
      exact ⟨p, by omega, hverts⟩
    · let Z := layer (H i c) (C i) s x k
      let W := earlier (H i c) Z v
      have ht := hT W (earlier_mem_tests i c hx (by omega) hnew) c
      have hchoices : (B ∪ adj F v).card < (W.filter (fun u ↦ lab u = (c,true))).card := calc
        _ ≤ B.card + (adj F v).card := Finset.card_union_le ..
        _ ≤ B.card + s^800 := Nat.add_le_add_left (hlight v hvC hvB) _
        _ < s^860 := hroom
        _ ≤ _ := ht
      obtain ⟨w,hw,hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hchoices
      obtain ⟨hwW, hwr⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwZ, he⟩ := Finset.mem_filter.mp hwW
      have hne : v ≠ w := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hnew).1).2 (h ▸ hwZ)
      have hf : s(v,w) ∉ F := fun h ↦ hfree (Finset.mem_union_right _ (mem_used_adj.mpr ⟨h,hne⟩))
      have ha := fresh_adj he hf hne
      obtain ⟨p,hp,hverts⟩ := ih (by omega) w hwZ hwr (fun h ↦ hfree (Finset.mem_union_left _ h))
      refine ⟨.cons ha p, Nat.add_le_add_right hp 1, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | ht'
      · exact ⟨hvC, Or.inr hr⟩
      · exact hverts u ht'

/-- The deterministic routing implication. Only internal cut expansion is
used here; neither residual sparsity nor separation of the pools is needed. -/
theorem router_of_testColors (hs : 10 ≤ s) (hN : ∀ i, (C i).card ≤ s^1001)
    (hC : ∀ i, 2 ≤ (C i).card) (hexp : ∀ i c, expands (H i c) (C i) (s^940 : ℕ))
    (hT : TestColors (tests C H s) lab s) : Router C H lab s := by
  classical
  intro i c F x y hx hy hxl hyl _hxy hF hdx hdy
  obtain ⟨B,hBx,hBy,hlight,hroom⟩ := exists_forbidden hs (C i) hF hdx hdy
  have htc := hT _ (core_mem_tests i) c
  obtain ⟨z,hz,hzB⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show B.card < ((C i).filter (fun v ↦ lab v = (c,true))).card by omega)
  obtain ⟨hzC,hzr⟩ := Finset.mem_filter.mp hz
  have arm (a : V) (ha : a ∈ C i) (hal : lab a ≠ (c,true)) (hBa : adj F a ⊆ B) :
      ∃ p : (freshGraph (H i c) F).Walk z a, p.length ≤ s^125+1 ∧
        ∀ v ∈ p.support, v ∈ C i ∧ (v = a ∨ lab v = (c,true)) := by
    apply descend i c hT ha hal hBa hlight hroom _ le_rfl z _ hzr hzB
    rwa [layer_exhaust hs (hN i) (hC i) (hexp i c) ha]
  obtain ⟨p,lp,hp⟩ := arm x hx hxl hBx
  obtain ⟨q,lq,hq⟩ := arm y hy hyl hBy
  obtain ⟨w,hw,lw,hv,hsub,hd⟩ := join_arms p q
    (P := fun v ↦ v ∈ C i ∧ (v ≠ x → v ≠ y → lab v = (c,true)))
    (fun v h ↦ ⟨(hp v h).1, fun hn _ ↦ (hp v h).2.resolve_left hn⟩)
    (fun v h ↦ ⟨(hq v h).1, fun _ hn ↦ (hq v h).2.resolve_left hn⟩)
  refine ⟨w,hw,?_,fun v h ↦ (hv v h).1,fun v h ↦ (hv v h).2,hsub,hd⟩
  have hpos : 0 < s^125 := pow_pos (by omega) _
  have hslack : 5 * s^125 < s^130 := mul_pow_lt (by omega) (by omega) (by decide)
  omega

end RouterConstruction

open RouterConstruction

/-- Explicit cutoff and test family. This strengthened version does not
need properness, disjointness of the cores, or a lower bound on `U.card`. -/
theorem exists_router_tests_of_large {s : ℕ} (hs : 10 ≤ s) {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (H : I → Col → Finset (Sym2 V))
    (hN : U.card ≤ s^1001) (hI : Fintype.card I ≤ s^2) (hCU : ∀ i, C i ⊆ U)
    (hsize : ∀ i, s^999 ≤ (C i).card) (hpools : Pools E C H s) :
    ∃ T : Finset (Finset V), T.card ≤ s^4100 ∧ (∀ W ∈ T, W ⊆ U ∧ s^875 ≤ W.card) ∧
      ∀ lab : V → Label, TestColors T lab s → Router C H lab s := by
  refine ⟨tests C H s, tests_card hs hN hI hCU, tests_valid (by omega) hCU hsize, ?_⟩
  intro lab ht
  apply router_of_testColors hs (fun i ↦ (Finset.card_le_card (hCU i)).trans hN) _ hpools.expansion ht
  exact fun i ↦ (show 2 ≤ s by omega).trans ((Nat.le_pow (by decide)).trans (hsize i))

/-- Uniform vertex test sets yielding the greedy core router at all large
integer scales. The ambient vertex type need not be finite. -/
theorem exists_router_tests : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (H : I → Col → Finset (Sym2 V)),
    s^1000 ≤ U.card → U.card ≤ s^1001 → Fintype.card I ≤ s^2 →
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) → (∀ i, C i ⊆ U) →
    (∀ i, s^999 ≤ (C i).card) → proper E → supported E U → Pools E C H s →
    ∃ T : Finset (Finset V), T.card ≤ s^4100 ∧ (∀ W ∈ T, W ⊆ U ∧ s^875 ≤ W.card) ∧
      ∀ lab : V → Label, TestColors T lab s → Router C H lab s := by
  refine ⟨10, ?_⟩
  intro s hs V I inst U E C H _hNlo hN hI _hd hCU hsize _hproper _hsupp hpools
  exact exists_router_tests_of_large hs U E C H hN hI hCU hsize hpools

end EG184.Routing
