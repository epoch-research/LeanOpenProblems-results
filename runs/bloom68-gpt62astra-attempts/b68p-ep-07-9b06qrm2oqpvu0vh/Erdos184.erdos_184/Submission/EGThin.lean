import Submission.EGThinReduce
import Submission.EGThinNumbers
import Submission.EGBip

/-! # Standalone thinning for the near-band step (no CFS input)

`EG.thin_near` is the drop-in statement. The tuple contains the **remaining**
edges, not those packed. The ambient type need not be finite. On an arbitrary
maximum degree `M`, `EG.thin_log` gives the stronger logarithmic target at the
same linear price. `EG.Thin.near_of_bip` exposes the bipartite hypothesis.

The matching charge is `1 / min(h(x),h(y))` for original base degrees `h`.
Its sum is at most the number of base vertices (charge a lower-degree end).
A heterogeneous matching-port cycle collects constant charge: use Hall with
capped owners, orient with bounded-frequency requests, then find a heavy
cycle in the owner digraph. See `weighted_port` and `heavy_dicycle`. Discard
low-base-degree edges; a single matching stop then suffices on each shore,
without degree bands *within* the thinning theorem. Recurse on the untouched
small shore and the two matching covers. All mixed cycles use only real
edges of the input to thinning; no spoke from the outer proof is needed.

## Why the owner digraph works with different list sizes

Write `d(p)` for the smaller of the two guarantees at a matched edge. While
`|B| < K|P|`, a Hall violation by hubs `T` can be handled by deleting `T` and
every path touching `T`: fewer than `|T|/K` paths are lost and no end list of
a surviving path changes. Hall then assigns all surviving hubs to compatible
paths, at most `K` per owner. Each end list sees at least `d(p)/K` different
owners. Choose a representative hub per such owner. The port orientation
lemma, on disjoint blocks of witnesses in each list, makes at least `1/16`
of those owners *start* with their representative available. The bounded
frequency needed here follows because an owner has at most `K` hubs, and each
hub is listed at most `M` times (the paths are a matching in a host of maximum
degree `M`). Draw an arc to each available owner from a path's finish list.
A simple directed cycle lifts with distinct real hubs since its heads differ.

## Why a heavy cycle is independent of the host order

In the digraph, write `d(v)` for outdegree, `M'` for a bound on both degrees.
Grow a path in blocks of reciprocal-degree charge about `1/128`. In one
block `C` use the potential `F = M'² + ∑ᵥ (exp(k |C ∩ N(v)| / d(v)) - 1)`.
Here `256 ≤ k ≤ min d(v)` and `M'² ≤ exp(k/8)`. From `x` there are at most
`M'²` neighborhoods any next step can hit. Summed over candidate next steps,
the increase is at most `2k F`. If at least half the neighbors of `x` are
available, one choice therefore grows `F` by a factor at most `exp(4k/d(x))`.
Throughout a block this keeps its hits below a quarter of each outdegree.
Avoid the previous and current blocks: the required half is always available.
The first repeated vertex closes a simple cycle spanning a whole block. This
local baseline, rather than a sum of `1` over the entire graph, is important.

At stopping on a base shore the matching endpoints cover the remaining edges
and number at most `2|B|/16`. Two nested maximum cuts give the factor-two
spoke reserve. The two marked children plus the smaller shore have total
order at most `5|B|/4 ≤ 5n/8`. Both piece and sparse-error budgets sum
geometrically. No expansion, bounded-circumference partition, or general
path decomposition theorem is used.
-/

namespace EG.Thin
open Finset
variable {V : Type*} [DecidableEq V]

theorem degree_bound {E : Edges V} {S : Finset V} {M : ℕ} (he : On E S)
    (hd : ∀ v ∈ S, (nbr E S v).card ≤ M) (v : V) : (nbr E S v).card ≤ M := by
  by_cases hv : v ∈ S
  · exact hd v hv
  · have eqn : nbr E S v = ∅ := eq_empty_iff_forall_notMem.mpr (fun w hw ↦ hv (he v w (mem_nbr.mp hw).2).1)
    simp [eqn]

theorem count_edges (E : Edges V) (S : Finset V) (M : ℕ) (he : On E S) (hd : ∀ v ∈ S, (nbr E S v).card ≤ M) :
    E.card ≤ M*S.card := by
  have sub : E ⊆ S.biUnion (fun v ↦ cross E {v} S) := edge_sub (by
    intro x y hh; obtain ⟨hx,hy,_⟩ := he _ _ hh
    exact mem_biUnion.mpr ⟨x,hx,mem_cross.mpr ⟨hh,Or.inl ⟨mem_singleton_self _,hy⟩⟩⟩)
  calc _ ≤ _ := (card_le_card sub).trans card_biUnion_le
       _ ≤ ∑ _v ∈ S, M := sum_le_sum fun v hv ↦ (star_card E S v).le.trans (hd v hv)
       _ = _ := by simp [mul_comm]

/-- `Partial E a m` means `∃ R ⊆ E, R.card ≤ m ∧ Pack (E \\ R) a`. -/
theorem log_of_bip (bip : BipBound V) (E : Edges V) (S : Finset V) (M : ℕ) (he : On E S)
    (hd : ∀ v ∈ S, (nbr E S v).card ≤ M) : Partial E (100000*S.card) (1024*threshold M*S.card) := by
  by_cases hz : M=0
  · subst M; have h := count_edges E S 0 he hd; simp at h; subst E
    exact (Partial.ofPack (V:=V) Pack.empty).mono (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨ht,hn,hp⟩ := threshold_ok M
  exact at_threshold bip _ M (Nat.pos_of_ne_zero hz) ht hn hp E S he (degree_bound he hd)

/-- Conditional interface, with exactly the type of `EG.bip_pack` as input. -/
theorem near_of_bip (bip : BipBound V) (E : Edges V) (S : Finset V) (D : ℕ)
    (hD : 2^50 ≤ D) (he : On E S) (hd : ∀ v ∈ S, (nbr E S v).card ≤ D^4) :
    ∃ R ⊆ E, 2*R.card ≤ S.card*D.sqrt ∧ Pack (E\R) (100000*S.card) := by
  obtain ⟨R,hR,hs,p⟩ := log_of_bip bip E S (D^4) he hd
  refine ⟨R,hR,?_,p⟩
  calc _ ≤ 2*(1024*threshold (D^4)*S.card) := Nat.mul_le_mul_left _ hs
       _ = S.card*(2*(1024*threshold (D^4))) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (near_threshold hD)

/-- Paying for the subsequent *outer* matching cycles with the roundoff-free progress
bound in `EG.port_cycle`. Here `e` is the residual count from `thin_near`. -/
theorem near_loop_budget {D K m e n : ℕ} (hD : 0<D) (hK : K ≤ D.sqrt)
    (hr : 2*e ≤ n*D.sqrt) (hm : m*D ≤ 32*K*e) : m ≤ 16*n := by
  apply Nat.le_of_mul_le_mul_right _ hD
  calc m*D ≤ _ := hm
       _ = 16*K*(2*e) := by ring
       _ ≤ 16*K*(n*D.sqrt) := Nat.mul_le_mul_left _ hr
       _ = 16*n*(K*D.sqrt) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hK).trans (Nat.sqrt_le D))

end EG.Thin

namespace EG
open Thin
variable {V : Type*} [DecidableEq V]

/-- Remove at most `100000*|S|` pieces. Only `32768*(log₂ M+8)*|S|` edges remain,
where `M` is the maximum-degree bound. No finiteness is assumed off `S`. -/
theorem thin_log (E : Finset (Sym2 V)) (S : Finset V) (M : ℕ) (he : On E S)
    (hd : ∀ v ∈ S, (S.filter fun w ↦ s(v,w) ∈ E).card ≤ M) :
    ∃ R ⊆ E, R.card ≤ 32768*(M.log2+8)*S.card ∧ Pack (E\R) (100000*S.card) := by
  simpa only [Partial, threshold, Nat.mul_assoc, show (32768:ℕ) = 1024*32 by decide] using log_of_bip bip_pack E S M he hd

/-- Drop-in CFS-free replacement at every scale of the max-cut proof. -/
theorem thin_near (E : Finset (Sym2 V)) (S : Finset V) (D : ℕ) (hD : 2^50 ≤ D) (he : On E S)
    (hd : ∀ v ∈ S, (S.filter fun w ↦ s(v,w) ∈ E).card ≤ D^4) :
    ∃ R ⊆ E, 2*R.card ≤ S.card*D.sqrt ∧ Pack (E\R) (100000*S.card) :=
  near_of_bip bip_pack E S D hD he hd

/-- Optional scale-free interface, using a larger absolute constant only to cover small `D`. -/
theorem thin_any_scale (E : Finset (Sym2 V)) (S : Finset V) (D : ℕ) (he : On E S)
    (hd : ∀ v ∈ S, (S.filter fun w ↦ s(v,w) ∈ E).card ≤ D^4) :
    ∃ R ⊆ E, 2*R.card ≤ S.card*D.sqrt ∧ Pack (E\R) ((2^200+100000)*S.card) := by
  by_cases hD : 2^50 ≤ D
  · obtain ⟨R,hR,hc,hp⟩ := thin_near E S D hD he hd
    exact ⟨R,hR,hc,hp.mono (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩
  · have h := count_edges E S (D^4) he hd
    have hh : D^4 ≤ 2^200 := (Nat.pow_le_pow_left (le_of_not_ge hD) 4).trans (by rw [←pow_mul])
    refine ⟨∅,Finset.empty_subset _,by simp,?_⟩; rw [Finset.sdiff_empty]; exact (Pack.singles E).mono (h.trans (Nat.mul_le_mul_right _ (hh.trans (Nat.le_add_right _ 100000))))

end EG
